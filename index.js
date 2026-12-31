'use strict';

/**
 * Arène des jeux — serveur (un seul fichier)
 *
 * - Comptes : inscription / connexion (e-mail + pseudo + mot de passe), sessions par jeton
 * - Stockage : PostgreSQL si la variable DATABASE_URL existe (les comptes survivent aux redéploiements),
 *              sinon un fichier JSON (effacé à chaque redéploiement sur l'offre gratuite de Render)
 * - Temps réel (Socket.IO) : salon des joueurs libres, invitations, parties
 * - Jeux : Puissance 4, Pierre-Feuille-Ciseaux, Dames, Échecs, Ludo ; contre un joueur ou l'ordinateur (niveaux 1 à 3)
 * - Le site (index.html) est servi par ce serveur, ainsi que le manifeste et le service worker de l'application installable.
 *
 * Le serveur est l'arbitre : toutes les règles sont vérifiées ici, le navigateur ne fait qu'afficher.
 */

const fs = require('fs');
const path = require('path');
const http = require('http');
const crypto = require('crypto');
const { promisify } = require('util');

const randInt = (n) => Math.floor(Math.random() * n);

/* ================================================================== */
/* Puissance 4                                                         */
/* ================================================================== */

const C4 = (() => {
/**
 * Puissance 4 : règles + ordinateur (3 niveaux).
 *
 * Plateau : 6 lignes x 7 colonnes, board[r][c], r = 0 en haut.
 * 0 = vide, 1 / 2 = pions des joueurs.
 */

const ROWS = 6;
const COLS = 7;
const DIRS = [[0, 1], [1, 0], [1, 1], [1, -1]];
const CENTER_FIRST = [3, 2, 4, 1, 5, 0, 6];
const WIN_SCORE = 1_000_000;

// Les 69 fenêtres de 4 cases alignées, calculées une seule fois.
const WINDOWS = (() => {
  const out = [];
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      for (const [dr, dc] of DIRS) {
        const er = r + dr * 3;
        const ec = c + dc * 3;
        if (er < 0 || er >= ROWS || ec < 0 || ec >= COLS) continue;
        out.push([[r, c], [r + dr, c + dc], [r + dr * 2, c + dc * 2], [er, ec]]);
      }
    }
  }
  return out;
})();

const newBoard = () => Array.from({ length: ROWS }, () => new Array(COLS).fill(0));
const copyBoard = (b) => b.map((row) => row.slice());
const validMoves = (b) => {
  const moves = [];
  for (let c = 0; c < COLS; c++) if (b[0][c] === 0) moves.push(c);
  return moves;
};
const orderedMoves = (b) => CENTER_FIRST.filter((c) => b[0][c] === 0);
const isFull = (b) => b[0].every((v) => v !== 0);

/** Pose un pion dans la colonne ; renvoie la ligne d'arrivée, ou -1 si la colonne est pleine. */
function drop(b, col, player) {
  for (let r = ROWS - 1; r >= 0; r--) {
    if (b[r][col] === 0) {
      b[r][col] = player;
      return r;
    }
  }
  return -1;
}

function countDir(b, r, c, dr, dc, p) {
  let n = 0;
  r += dr;
  c += dc;
  while (r >= 0 && r < ROWS && c >= 0 && c < COLS && b[r][c] === p) {
    n++;
    r += dr;
    c += dc;
  }
  return n;
}

/** Le pion en (r, c) fait-il partie d'un alignement de 4 ou plus ? */
function winAt(b, r, c) {
  const p = b[r][c];
  if (!p) return false;
  for (const [dr, dc] of DIRS) {
    if (1 + countDir(b, r, c, dr, dc, p) + countDir(b, r, c, -dr, -dc, p) >= 4) return true;
  }
  return false;
}

/** Les cases de l'alignement passant par (r, c), ou null. */
function lineAt(b, r, c) {
  const p = b[r][c];
  if (!p) return null;
  for (const [dr, dc] of DIRS) {
    const fwd = countDir(b, r, c, dr, dc, p);
    const back = countDir(b, r, c, -dr, -dc, p);
    if (1 + fwd + back >= 4) {
      const cells = [];
      for (let s = -back; s <= fwd; s++) cells.push([r + dr * s, c + dc * s]);
      return cells;
    }
  }
  return null;
}

/** Joueur (1 ou 2) ayant un alignement sur le plateau, sinon 0. */
function winner(b) {
  for (const w of WINDOWS) {
    const p = b[w[0][0]][w[0][1]];
    if (p && w.every(([r, c]) => b[r][c] === p)) return p;
  }
  return 0;
}

/* ------------------------------------------------------------------ */
/* Ordinateur                                                          */
/* ------------------------------------------------------------------ */

const pick = (arr, rng) => arr[Math.floor(rng() * arr.length)];

function evaluate(b, me) {
  const opp = 3 - me;
  let score = 0;
  for (let r = 0; r < ROWS; r++) {
    if (b[r][3] === me) score += 3;
    else if (b[r][3] === opp) score -= 3;
  }
  for (const w of WINDOWS) {
    let m = 0;
    let o = 0;
    for (const [r, c] of w) {
      const v = b[r][c];
      if (v === me) m++;
      else if (v === opp) o++;
    }
    if (m && o) continue;
    if (m === 3) score += 5;
    else if (m === 2) score += 2;
    else if (o === 3) score -= 6;
    else if (o === 2) score -= 2;
  }
  return score;
}

function search(b, depth, alpha, beta, maximizing, me, lr, lc) {
  if (lr >= 0 && winAt(b, lr, lc)) return (b[lr][lc] === me ? 1 : -1) * (WIN_SCORE + depth);
  const moves = orderedMoves(b);
  if (moves.length === 0) return 0;
  if (depth === 0) return evaluate(b, me);
  const player = maximizing ? me : 3 - me;
  let best = maximizing ? -Infinity : Infinity;
  for (const c of moves) {
    const r = drop(b, c, player);
    const v = search(b, depth - 1, alpha, beta, !maximizing, me, r, c);
    b[r][c] = 0;
    if (maximizing) {
      if (v > best) best = v;
      if (best > alpha) alpha = best;
    } else {
      if (v < best) best = v;
      if (best < beta) beta = best;
    }
    if (alpha >= beta) break;
  }
  return best;
}

/** Niveau 3 : anticipe plusieurs coups (minimax avec élagage alpha-bêta). */
function minimaxMove(b, me, depth, rng) {
  let best = -Infinity;
  let bestMoves = [];
  for (const c of orderedMoves(b)) {
    const r = drop(b, c, me);
    const v = search(b, depth - 1, -Infinity, Infinity, false, me, r, c);
    b[r][c] = 0;
    if (v > best) {
      best = v;
      bestMoves = [c];
    } else if (v === best) {
      bestMoves.push(c);
    }
  }
  return pick(bestMoves, rng);
}

/** Niveau 2 : gagne si possible, bloque la plupart du temps, évite d'offrir une victoire. */
function heuristicMove(b, me, rng) {
  const opp = 3 - me;
  const moves = validMoves(b);
  const wouldWin = (c, p) => {
    const r = drop(b, c, p);
    const w = winAt(b, r, c);
    b[r][c] = 0;
    return w;
  };
  for (const c of moves) if (wouldWin(c, me)) return c;
  if (rng() < 0.8) for (const c of moves) if (wouldWin(c, opp)) return c;

  const safe = moves.filter((c) => {
    const r = drop(b, c, me);
    let ok = true;
    if (r > 0) {
      const r2 = drop(b, c, opp);
      if (winAt(b, r2, c)) ok = false;
      b[r2][c] = 0;
    }
    b[r][c] = 0;
    return ok;
  });
  const pool = safe.length ? safe : moves;
  const weights = pool.map((c) => 4 - Math.abs(3 - c)); // colonnes centrales favorisées
  let roll = rng() * weights.reduce((a, b2) => a + b2, 0);
  for (let i = 0; i < pool.length; i++) {
    roll -= weights[i];
    if (roll < 0) return pool[i];
  }
  return pool[pool.length - 1];
}

/**
 * Choisit la colonne jouée par l'ordinateur.
 * level 1 : au hasard · level 2 : tactique de base · level 3 : minimax profondeur 6
 */
function cpuMove(board, level, me, rng = Math.random) {
  const b = copyBoard(board);
  const moves = validMoves(b);
  if (moves.length === 0) return -1;
  if (level <= 1) return pick(moves, rng);
  if (level === 2) return heuristicMove(b, me, rng);
  return minimaxMove(b, me, 6, rng);
}

return {
  ROWS,
  COLS,
  newBoard,
  copyBoard,
  validMoves,
  isFull,
  drop,
  winAt,
  lineAt,
  winner,
  cpuMove,
};
})();

/* ================================================================== */
/* Pierre-Feuille-Ciseaux                                              */
/* ================================================================== */

const RPS = (() => {
/**
 * Pierre-Feuille-Ciseaux : règles + ordinateur (3 niveaux).
 *
 * Règles : on joue en plusieurs manches, le premier à 2 manches gagnées l'emporte.
 * En cas d'égalité, la manche est rejouée et ne compte pas.
 */

const MOVES = ['pierre', 'feuille', 'ciseaux'];
const TARGET = 2;

// BEATS[a] = ce que a bat
const BEATS = { pierre: 'ciseaux', feuille: 'pierre', ciseaux: 'feuille' };
// COUNTER[a] = le coup qui bat a
const COUNTER = { pierre: 'feuille', feuille: 'ciseaux', ciseaux: 'pierre' };

/** 0 si a gagne, 1 si b gagne, 'tie' en cas d'égalité. */
function outcome(a, b) {
  if (a === b) return 'tie';
  return BEATS[a] === b ? 0 : 1;
}

const pick = (arr, rng) => arr[Math.floor(rng() * arr.length)];

function mostFrequent(moves, rng) {
  const counts = { pierre: 0, feuille: 0, ciseaux: 0 };
  for (const m of moves) counts[m]++;
  const max = Math.max(...Object.values(counts));
  return pick(MOVES.filter((m) => counts[m] === max), rng);
}

/** Parmi les coups qui ont suivi `matches`, renvoie le plus fréquent s'il se détache nettement. */
function dominantNext(history, matches) {
  const counts = { pierre: 0, feuille: 0, ciseaux: 0 };
  let total = 0;
  for (let i = 0; i < history.length - 1; i++) {
    if (matches(history[i])) {
      counts[history[i + 1].h]++;
      total++;
    }
  }
  if (total < 2) return null;
  const sorted = MOVES.slice().sort((x, y) => counts[y] - counts[x]);
  return counts[sorted[0]] > counts[sorted[1]] ? sorted[0] : null;
}

/**
 * history : les manches précédentes de CE joueur contre l'ordinateur,
 * [{ h: coup du joueur, c: coup de l'ordinateur, r: 'w' | 'l' | 't' (du point de vue du joueur) }, ...]
 * L'ordinateur choisit toujours AVANT de connaître le coup en cours : il ne triche pas.
 *
 * level 1 : au hasard
 * level 2 : repère le coup préféré récent du joueur et tente de le contrer (une fois sur deux et demie)
 * level 3 : repère les enchaînements (ce que le joueur joue après tel coup / tel résultat), contre dans ~85 % des cas
 */
function cpuChoice(level, history, rng = Math.random) {
  if (level <= 1 || history.length === 0) return pick(MOVES, rng);

  if (level === 2) {
    const recent = history.slice(-12);
    if (recent.length < 3) return pick(MOVES, rng);
    const predicted = mostFrequent(recent.map((x) => x.h), rng);
    return rng() < 0.6 ? COUNTER[predicted] : pick(MOVES, rng);
  }

  const last = history[history.length - 1];
  let predicted = dominantNext(history, (x) => x.h === last.h && x.r === last.r);
  if (!predicted) predicted = dominantNext(history, (x) => x.h === last.h);
  if (!predicted && history.length >= 4) predicted = mostFrequent(history.slice(-15).map((x) => x.h), rng);
  if (!predicted) return pick(MOVES, rng);
  return rng() < 0.85 ? COUNTER[predicted] : pick(MOVES, rng);
}

return { MOVES, TARGET, outcome, cpuChoice, COUNTER };
})();
/* ================================================================== */
/* Échecs : règles complètes (roque, prise en passant, promotion, mat, */
/* pat, 50 coups, triple répétition, matériel insuffisant)             */
/* ================================================================== */

const Chess = (() => {
  const P = 1, N = 2, B = 3, R = 4, Q = 5, K = 6;
  const KN = [[-2, -1], [-2, 1], [-1, -2], [-1, 2], [1, -2], [1, 2], [2, -1], [2, 1]];
  const KG = [[-1, -1], [-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0], [1, 1]];
  const BD = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
  const RD = [[-1, 0], [1, 0], [0, -1], [0, 1]];
  const VALUE = [0, 100, 320, 330, 500, 900, 0];
  const MATE = 100000;

  const PST = [
    null,
    [0, 0, 0, 0, 0, 0, 0, 0, 50, 50, 50, 50, 50, 50, 50, 50, 10, 10, 20, 30, 30, 20, 10, 10, 5, 5, 10, 25, 25, 10, 5, 5, 0, 0, 0, 20, 20, 0, 0, 0, 5, -5, -10, 0, 0, -10, -5, 5, 5, 10, 10, -20, -20, 10, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0],
    [-50, -40, -30, -30, -30, -30, -40, -50, -40, -20, 0, 0, 0, 0, -20, -40, -30, 0, 10, 15, 15, 10, 0, -30, -30, 5, 15, 20, 20, 15, 5, -30, -30, 0, 15, 20, 20, 15, 0, -30, -30, 5, 10, 15, 15, 10, 5, -30, -40, -20, 0, 5, 5, 0, -20, -40, -50, -40, -30, -30, -30, -30, -40, -50],
    [-20, -10, -10, -10, -10, -10, -10, -20, -10, 0, 0, 0, 0, 0, 0, -10, -10, 0, 5, 10, 10, 5, 0, -10, -10, 5, 5, 10, 10, 5, 5, -10, -10, 0, 10, 10, 10, 10, 0, -10, -10, 10, 10, 10, 10, 10, 10, -10, -10, 5, 0, 0, 0, 0, 5, -10, -20, -10, -10, -10, -10, -10, -10, -20],
    [0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 10, 10, 10, 10, 10, 5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 5, 5, 0, 0, 0],
    [-20, -10, -10, -5, -5, -10, -10, -20, -10, 0, 0, 0, 0, 0, 0, -10, -10, 0, 5, 5, 5, 5, 0, -10, -5, 0, 5, 5, 5, 5, 0, -5, 0, 0, 5, 5, 5, 5, 0, -5, -10, 5, 5, 5, 5, 5, 0, -10, -10, 0, 5, 0, 0, 0, 0, -10, -20, -10, -10, -5, -5, -10, -10, -20],
    [-30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -20, -30, -30, -40, -40, -30, -30, -20, -10, -20, -20, -20, -20, -20, -20, -10, 20, 20, 0, 0, 0, 0, 20, 20, 20, 30, 10, 0, 0, 10, 30, 20],
  ];
  // Roi en fin de partie : il doit se centraliser.
  const KING_END = [-50, -40, -30, -20, -20, -30, -40, -50, -30, -20, -10, 0, 0, -10, -20, -30, -30, -10, 20, 30, 30, 20, -10, -30, -30, -10, 30, 40, 40, 30, -10, -30, -30, -10, 30, 40, 40, 30, -10, -30, -30, -10, 20, 30, 30, 20, -10, -30, -30, -30, 0, 0, 0, 0, -30, -30, -50, -30, -30, -30, -30, -30, -30, -50];

  function fromFEN(fen) {
    const [pl, stm, cas, ep, half] = fen.trim().split(/\s+/);
    const b = new Array(64).fill(0);
    const map = { p: 1, n: 2, b: 3, r: 4, q: 5, k: 6 };
    let i = 0;
    for (const ch of pl) {
      if (ch === '/') continue;
      if (/\d/.test(ch)) { i += Number(ch); continue; }
      const low = ch.toLowerCase();
      b[i++] = (ch === low ? -1 : 1) * map[low];
    }
    let castle = 0;
    if (cas.includes('K')) castle |= 1;
    if (cas.includes('Q')) castle |= 2;
    if (cas.includes('k')) castle |= 4;
    if (cas.includes('q')) castle |= 8;
    const epSq = ep && ep !== '-' ? (8 - Number(ep[1])) * 8 + (ep.charCodeAt(0) - 97) : -1;
    return { b, side: stm === 'w' ? 1 : -1, castle, ep: epSq, half: Number(half) || 0, ks: [b.indexOf(K), b.indexOf(-K)] };
  }
  const startPos = () => fromFEN('rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1');
  const kingOf = (pos, side) => pos.ks[side === 1 ? 0 : 1];

  /** La case sq est-elle attaquée par les pièces du camp `by` (1 ou -1) ? */
  function attacked(b, sq, by) {
    const r = sq >> 3, c = sq & 7;
    const pr = r + by;
    if (pr >= 0 && pr < 8) {
      if (c > 0 && b[pr * 8 + c - 1] === by * P) return true;
      if (c < 7 && b[pr * 8 + c + 1] === by * P) return true;
    }
    for (let k = 0; k < 8; k++) {
      let rr = r + KN[k][0], cc = c + KN[k][1];
      if (rr >= 0 && rr < 8 && cc >= 0 && cc < 8 && b[rr * 8 + cc] === by * N) return true;
      rr = r + KG[k][0]; cc = c + KG[k][1];
      if (rr >= 0 && rr < 8 && cc >= 0 && cc < 8 && b[rr * 8 + cc] === by * K) return true;
    }
    for (let k = 0; k < 4; k++) {
      let rr = r + BD[k][0], cc = c + BD[k][1];
      while (rr >= 0 && rr < 8 && cc >= 0 && cc < 8) {
        const v = b[rr * 8 + cc];
        if (v !== 0) { if (v === by * B || v === by * Q) return true; break; }
        rr += BD[k][0]; cc += BD[k][1];
      }
      rr = r + RD[k][0]; cc = c + RD[k][1];
      while (rr >= 0 && rr < 8 && cc >= 0 && cc < 8) {
        const v = b[rr * 8 + cc];
        if (v !== 0) { if (v === by * R || v === by * Q) return true; break; }
        rr += RD[k][0]; cc += RD[k][1];
      }
    }
    return false;
  }

  function pseudo(pos, capsOnly) {
    const { b, side, castle, ep } = pos;
    const out = [];
    for (let sq = 0; sq < 64; sq++) {
      const v = b[sq];
      if (v * side <= 0) continue;
      const t = Math.abs(v), r = sq >> 3, c = sq & 7;
      if (t === P) {
        const dir = side === 1 ? -1 : 1, startR = side === 1 ? 6 : 1, lastR = side === 1 ? 0 : 7;
        const r1 = r + dir;
        if (r1 < 0 || r1 > 7) continue;
        if (!capsOnly || r1 === lastR) {
          if (b[r1 * 8 + c] === 0) {
            if (r1 === lastR) for (const pr of [Q, R, B, N]) out.push({ from: sq, to: r1 * 8 + c, promo: pr });
            else if (!capsOnly) {
              out.push({ from: sq, to: r1 * 8 + c });
              if (r === startR && b[(r + 2 * dir) * 8 + c] === 0) out.push({ from: sq, to: (r + 2 * dir) * 8 + c, flag: 'dbl' });
            }
          }
        }
        for (let dc = -1; dc <= 1; dc += 2) {
          const cc = c + dc;
          if (cc < 0 || cc > 7) continue;
          const to = r1 * 8 + cc, tv = b[to];
          if (tv * side < 0) {
            if (r1 === lastR) for (const pr of [Q, R, B, N]) out.push({ from: sq, to, promo: pr });
            else out.push({ from: sq, to });
          } else if (to === ep && tv === 0) out.push({ from: sq, to, flag: 'ep' });
        }
      } else if (t === N || t === K) {
        const dirs = t === N ? KN : KG;
        for (let k = 0; k < 8; k++) {
          const rr = r + dirs[k][0], cc = c + dirs[k][1];
          if (rr < 0 || rr > 7 || cc < 0 || cc > 7) continue;
          const tv = b[rr * 8 + cc];
          if (tv * side <= 0 && (!capsOnly || tv !== 0)) out.push({ from: sq, to: rr * 8 + cc });
        }
        if (t === K && !capsOnly) {
          const home = side === 1 ? 60 : 4;
          if (sq === home) {
            const kBit = side === 1 ? 1 : 4, qBit = side === 1 ? 2 : 8;
            if ((castle & kBit) && b[home + 1] === 0 && b[home + 2] === 0 && b[home + 3] === side * R &&
                !attacked(b, home, -side) && !attacked(b, home + 1, -side)) out.push({ from: sq, to: home + 2, flag: 'castleK' });
            if ((castle & qBit) && b[home - 1] === 0 && b[home - 2] === 0 && b[home - 3] === 0 && b[home - 4] === side * R &&
                !attacked(b, home, -side) && !attacked(b, home - 1, -side)) out.push({ from: sq, to: home - 2, flag: 'castleQ' });
          }
        }
      } else {
        const dirs = t === B ? BD : t === R ? RD : null;
        const lists = dirs ? [dirs] : [BD, RD];
        for (const list of lists) {
          for (let k = 0; k < 4; k++) {
            let rr = r + list[k][0], cc = c + list[k][1];
            while (rr >= 0 && rr < 8 && cc >= 0 && cc < 8) {
              const tv = b[rr * 8 + cc];
              if (tv * side > 0) break;
              if (!capsOnly || tv !== 0) out.push({ from: sq, to: rr * 8 + cc });
              if (tv !== 0) break;
              rr += list[k][0]; cc += list[k][1];
            }
          }
        }
      }
    }
    return out;
  }

  function make(pos, m) {
    const b = pos.b.slice();
    const side = pos.side;
    const p = b[m.from];
    let cap = b[m.to];
    let castle = pos.castle, ep = -1, half = pos.half + 1;
    const ks = pos.ks.slice();
    b[m.from] = 0;
    if (Math.abs(p) === P) {
      half = 0;
      if (m.flag === 'ep') { b[(m.from >> 3) * 8 + (m.to & 7)] = 0; cap = -side; }
      if (m.flag === 'dbl') ep = (m.from + m.to) >> 1;
    }
    if (cap !== 0) half = 0;
    b[m.to] = m.promo ? m.promo * side : p;
    if (m.flag === 'castleK') { b[m.to - 1] = b[m.to + 1]; b[m.to + 1] = 0; }
    if (m.flag === 'castleQ') { b[m.to + 1] = b[m.to - 2]; b[m.to - 2] = 0; }
    if (Math.abs(p) === K) { castle &= side === 1 ? ~3 : ~12; ks[side === 1 ? 0 : 1] = m.to; }
    const touch = (sq) => {
      if (sq === 56) castle &= ~2; else if (sq === 63) castle &= ~1; else if (sq === 0) castle &= ~8; else if (sq === 7) castle &= ~4;
    };
    touch(m.from); touch(m.to);
    return { b, side: -side, castle, ep, half, ks };
  }

  const inCheck = (pos) => attacked(pos.b, kingOf(pos, pos.side), -pos.side);

  function legal(pos) {
    const out = [];
    const ksq = pos.side === 1 ? 0 : 1;
    for (const m of pseudo(pos, false)) {
      const np = make(pos, m);
      if (!attacked(np.b, np.ks[ksq], np.side)) out.push(m);
    }
    return out;
  }

  function perft(pos, depth) {
    if (depth === 0) return 1;
    const moves = legal(pos);
    if (depth === 1) return moves.length;
    let n = 0;
    for (const m of moves) n += perft(make(pos, m), depth - 1);
    return n;
  }

  /* ---------------- Évaluation et recherche ---------------- */

  function evaluate(pos) {
    const b = pos.b;
    let score = 0, minors = 0, queens = 0;
    for (let sq = 0; sq < 64; sq++) {
      const v = b[sq];
      if (!v) continue;
      const t = Math.abs(v);
      if (t === Q) queens++;
      if (t === N || t === B || t === R) minors++;
    }
    const endgame = queens === 0 || minors <= 3;
    for (let sq = 0; sq < 64; sq++) {
      const v = b[sq];
      if (!v) continue;
      const t = Math.abs(v);
      const white = v > 0;
      const idx = white ? sq : sq ^ 56;
      const table = t === K && endgame ? KING_END : PST[t];
      const s = VALUE[t] + table[idx];
      score += white ? s : -s;
    }
    return score * pos.side;
  }

  const isCapture = (pos, m) => pos.b[m.to] !== 0 || m.flag === 'ep';
  function orderMoves(pos, moves) {
    const b = pos.b;
    for (const m of moves) {
      let s = 0;
      const victim = Math.abs(b[m.to]);
      if (victim) s += 10 * VALUE[victim] - VALUE[Math.abs(b[m.from])];
      else if (m.flag === 'ep') s += 900;
      if (m.promo) s += VALUE[m.promo];
      m.s = s;
    }
    moves.sort((x, y) => y.s - x.s);
    return moves;
  }

  class Timeout extends Error {}

  function search(pos, depth, alpha, beta, ply, ctx) {
    if ((++ctx.nodes & 1023) === 0 && Date.now() > ctx.deadline) throw new Timeout();
    const moves = legal(pos);
    if (moves.length === 0) return inCheck(pos) ? -MATE + ply : 0;
    if (pos.half >= 100) return 0;
    if (depth <= 0) return ctx.quiesce ? qsearch(pos, alpha, beta, 0, ctx) : evaluate(pos);
    orderMoves(pos, moves);
    for (const m of moves) {
      const score = -search(make(pos, m), depth - 1, -beta, -alpha, ply + 1, ctx);
      if (score >= beta) return beta;
      if (score > alpha) alpha = score;
    }
    return alpha;
  }

  function qsearch(pos, alpha, beta, qd, ctx) {
    if ((++ctx.nodes & 1023) === 0 && Date.now() > ctx.deadline) throw new Timeout();
    const stand = evaluate(pos);
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    if (qd >= 4) return alpha;
    const ksq = pos.side === 1 ? 0 : 1;
    const caps = orderMoves(pos, pseudo(pos, true));
    for (const m of caps) {
      const np = make(pos, m);
      if (attacked(np.b, np.ks[ksq], np.side)) continue;
      const score = -qsearch(np, -beta, -alpha, qd + 1, ctx);
      if (score >= beta) return beta;
      if (score > alpha) alpha = score;
    }
    return alpha;
  }

  /** Choisit un coup légal. level 1 : hasard · 2 : 2 coups d'avance · 3 : jusqu'à ~1 s de réflexion + captures. */
  function bestMove(pos, level, rng = Math.random) {
    const moves = legal(pos);
    if (!moves.length) return null;
    if (level <= 1) return moves[Math.floor(rng() * moves.length)];
    const ctx = { nodes: 0, deadline: Date.now() + (level === 2 ? 400 : 700), quiesce: level >= 3 };
    orderMoves(pos, moves);
    let scored = moves.map((m) => ({ m, s: 0 }));
    const maxDepth = level === 2 ? 2 : 8;
    for (let d = 1; d <= maxDepth; d++) {
      try {
        const next = [];
        let alpha = -Infinity;
        for (const { m } of scored) {
          const s = -search(make(pos, m), d - 1, -Infinity, level === 2 ? Infinity : -alpha, 1, ctx);
          next.push({ m, s });
          if (s > alpha) alpha = s;
        }
        next.sort((x, y) => y.s - x.s);
        scored = next;
        if (Math.abs(scored[0].s) > MATE - 100) break;
      } catch (e) {
        if (e instanceof Timeout) break;
        throw e;
      }
    }
    if (level === 2) {
      const top = scored[0].s;
      const near = scored.filter((x) => x.s >= top - 15);
      return near[Math.floor(rng() * near.length)].m;
    }
    return scored[0].m;
  }

  /* ---------------- Fin de partie ---------------- */

  const posKey = (pos) => `${pos.b.join(',')}|${pos.side}|${pos.castle}|${pos.ep}`;
  function insufficient(pos) {
    const minors = [];
    for (const v of pos.b) {
      const t = Math.abs(v);
      if (t === 0 || t === K) continue;
      if (t === P || t === R || t === Q) return false;
      minors.push(t);
    }
    return minors.length <= 1;
  }

  /* ---------------- Interface avec le serveur ---------------- */

  const rc = (sq) => [sq >> 3, sq & 7];
  const sqOf = (a) => (Array.isArray(a) && a.length === 2 && Number.isInteger(a[0]) && Number.isInteger(a[1]) && a[0] >= 0 && a[0] < 8 && a[1] >= 0 && a[1] < 8 ? a[0] * 8 + a[1] : -1);

  function init(starter) {
    const pos = startPos();
    return { pos, starter, turn: starter, hist: [posKey(pos)], last: null, result: null, legal: legal(pos) };
  }

  function play(state, idx, p) {
    if (state.result) return 'La partie est terminée.';
    if (state.turn !== idx) return "Ce n'est pas ton tour.";
    const from = sqOf(p.from), to = sqOf(p.to);
    if (from < 0 || to < 0) return 'Coup invalide.';
    const cands = state.legal.filter((m) => m.from === from && m.to === to);
    if (!cands.length) return 'Coup illégal.';
    let m = cands[0];
    if (cands.length > 1) {
      const want = { q: Q, r: R, b: B, n: N }[p.promo] || Q;
      m = cands.find((x) => x.promo === want) || cands.find((x) => x.promo === Q);
    }
    const mover = state.turn;
    state.pos = make(state.pos, m);
    state.turn = 1 - state.turn;
    state.last = { from, to };
    state.hist.push(posKey(state.pos));
    state.legal = legal(state.pos);
    if (state.legal.length === 0) {
      state.result = inCheck(state.pos) ? { winner: mover, reason: 'checkmate' } : { winner: 'draw', reason: 'stalemate' };
    } else if (state.pos.half >= 100) {
      state.result = { winner: 'draw', reason: 'fifty' };
    } else if (state.hist.filter((k) => k === state.hist[state.hist.length - 1]).length >= 3) {
      state.result = { winner: 'draw', reason: 'repetition' };
    } else if (insufficient(state.pos)) {
      state.result = { winner: 'draw', reason: 'material' };
    }
    return null;
  }

  function view(state) {
    const seen = new Set();
    const legalList = [];
    if (!state.result) {
      for (const m of state.legal) {
        const key = m.from * 64 + m.to;
        if (seen.has(key)) continue;
        seen.add(key);
        legalList.push([m.from, m.to, m.promo ? 1 : 0]);
      }
    }
    return {
      board: state.pos.b,
      turn: state.turn,
      starter: state.starter,
      check: !state.result && inCheck(state.pos) ? kingOf(state.pos, state.pos.side) : -1,
      last: state.last,
      legal: legalList,
    };
  }

  function cpu(state, level, rng = Math.random) {
    const m = bestMove(state.pos, level, rng);
    const to = rc(m.to);
    const out = { from: rc(m.from), to };
    if (m.promo) out.promo = 'qrbn'[[Q, R, B, N].indexOf(m.promo)];
    return out;
  }

  function randomPayload(state) {
    return cpu(state, 1);
  }

  return { fromFEN, startPos, legal, make, perft, inCheck, evaluate, bestMove, init, play, view, cpu, randomPayload, isCapture };
})();
/* ================================================================== */
/* Dames internationales (10x10)                                       */
/* - le pion avance en diagonale, prend en avant et en arrière          */
/* - la prise est obligatoire, et il faut prendre le maximum de pièces  */
/* - la dame se déplace et prend de loin ("dame volante")               */
/* - une pièce prise est retirée à la fin de la rafle, jamais deux fois */
/* ================================================================== */

const Dames = (() => {
  const DIRS = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
  const MAN_VALUE = 100, KING_VALUE = 320;
  const MATE = 100000;

  // Plateau : tableau de 100 cases (r*10+c). >0 : blancs (1 pion, 2 dame), <0 : noirs. Blancs en bas, ils jouent en premier.
  function initialBoard() {
    const b = new Array(100).fill(0);
    for (let r = 0; r < 10; r++) {
      for (let c = 0; c < 10; c++) {
        if ((r + c) % 2 !== 1) continue;
        if (r <= 3) b[r * 10 + c] = -1;
        else if (r >= 6) b[r * 10 + c] = 1;
      }
    }
    return b;
  }

  function dfs(b, side, king, r, c, from, caps, path, out) {
    let found = false;
    for (let d = 0; d < 4; d++) {
      const dr = DIRS[d][0], dc = DIRS[d][1];
      if (!king) {
        const r1 = r + dr, c1 = c + dc, r2 = r + 2 * dr, c2 = c + 2 * dc;
        if (r2 < 0 || r2 > 9 || c2 < 0 || c2 > 9) continue;
        const i1 = r1 * 10 + c1;
        if (b[i1] * side >= 0) continue;
        if (caps.includes(i1)) continue;
        if (b[r2 * 10 + c2] !== 0) continue;
        found = true;
        caps.push(i1); path.push(r2 * 10 + c2);
        dfs(b, side, king, r2, c2, from, caps, path, out);
        caps.pop(); path.pop();
      } else {
        let rr = r + dr, cc = c + dc;
        while (rr >= 0 && rr < 10 && cc >= 0 && cc < 10 && b[rr * 10 + cc] === 0) { rr += dr; cc += dc; }
        if (rr < 0 || rr > 9 || cc < 0 || cc > 9) continue;
        const ei = rr * 10 + cc;
        if (b[ei] * side >= 0 || caps.includes(ei)) continue;
        let lr = rr + dr, lc = cc + dc;
        while (lr >= 0 && lr < 10 && lc >= 0 && lc < 10 && b[lr * 10 + lc] === 0) {
          found = true;
          caps.push(ei); path.push(lr * 10 + lc);
          dfs(b, side, king, lr, lc, from, caps, path, out);
          caps.pop(); path.pop();
          lr += dr; lc += dc;
        }
      }
    }
    if (!found && caps.length) out.push({ from, to: path[path.length - 1], caps: caps.slice(), path: path.slice() });
  }

  function genMoves(b, side) {
    // 1) rafles : obligatoires, et on ne garde que les plus longues
    let caps = [];
    for (let i = 0; i < 100; i++) {
      const p = b[i];
      if (p * side <= 0) continue;
      const saved = b[i];
      b[i] = 0;
      dfs(b, side, Math.abs(p) === 2, (i / 10) | 0, i % 10, i, [], [], caps);
      b[i] = saved;
    }
    if (caps.length) {
      let max = 0;
      for (const m of caps) if (m.caps.length > max) max = m.caps.length;
      return caps.filter((m) => m.caps.length === max);
    }
    // 2) déplacements simples
    const out = [];
    for (let i = 0; i < 100; i++) {
      const p = b[i];
      if (p * side <= 0) continue;
      const r = (i / 10) | 0, c = i % 10;
      if (Math.abs(p) === 1) {
        const dr = side === 1 ? -1 : 1;
        for (const dc of [-1, 1]) {
          const rr = r + dr, cc = c + dc;
          if (rr >= 0 && rr < 10 && cc >= 0 && cc < 10 && b[rr * 10 + cc] === 0) out.push({ from: i, to: rr * 10 + cc, caps: [], path: [rr * 10 + cc] });
        }
      } else {
        for (let d = 0; d < 4; d++) {
          let rr = r + DIRS[d][0], cc = c + DIRS[d][1];
          while (rr >= 0 && rr < 10 && cc >= 0 && cc < 10 && b[rr * 10 + cc] === 0) {
            out.push({ from: i, to: rr * 10 + cc, caps: [], path: [rr * 10 + cc] });
            rr += DIRS[d][0]; cc += DIRS[d][1];
          }
        }
      }
    }
    return out;
  }

  function apply(b, m, side) {
    const p = b[m.from];
    b[m.from] = 0;
    for (const c of m.caps) b[c] = 0;
    const r = (m.to / 10) | 0;
    b[m.to] = Math.abs(p) === 1 && ((side === 1 && r === 0) || (side === -1 && r === 9)) ? 2 * side : p;
  }

  /* ---------------- Ordinateur ---------------- */

  function evaluate(b, side) {
    let s = 0;
    for (let i = 0; i < 100; i++) {
      const p = b[i];
      if (!p) continue;
      const sg = p > 0 ? 1 : -1, r = (i / 10) | 0, c = i % 10;
      let v;
      if (Math.abs(p) === 2) v = KING_VALUE + (c >= 2 && c <= 7 && r >= 2 && r <= 7 ? 6 : 0);
      else {
        const adv = sg === 1 ? 9 - r : r;
        v = MAN_VALUE + adv * 3 + (c >= 3 && c <= 6 ? 3 : 0) + ((sg === 1 && r === 9) || (sg === -1 && r === 0) ? 4 : 0);
      }
      s += sg * v;
    }
    return s * side;
  }

  class Timeout extends Error {}

  function negamax(b, side, depth, alpha, beta, ply, ctx) {
    if ((++ctx.nodes & 511) === 0 && Date.now() > ctx.deadline) throw new Timeout();
    const moves = genMoves(b, side);
    if (!moves.length) return -MATE + ply;
    if (depth <= 0) return evaluate(b, side);
    moves.sort((x, y) => y.caps.length - x.caps.length);
    for (const m of moves) {
      const nb = b.slice();
      apply(nb, m, side);
      const score = -negamax(nb, -side, depth - 1, -beta, -alpha, ply + 1, ctx);
      if (score >= beta) return beta;
      if (score > alpha) alpha = score;
    }
    return alpha;
  }

  function bestMove(b, side, level, rng = Math.random) {
    const moves = genMoves(b, side);
    if (!moves.length) return null;
    if (level <= 1 || moves.length === 1) return moves[Math.floor(rng() * moves.length)];
    const ctx = { nodes: 0, deadline: Date.now() + (level === 2 ? 250 : 800) };
    let scored = moves.map((m) => ({ m, s: 0 }));
    const maxDepth = level === 2 ? 2 : 12;
    for (let d = 1; d <= maxDepth; d++) {
      try {
        const next = [];
        let alpha = -Infinity;
        for (const { m } of scored) {
          const nb = b.slice();
          apply(nb, m, side);
          const s = -negamax(nb, -side, d - 1, -Infinity, level === 2 ? Infinity : -alpha, 1, ctx);
          next.push({ m, s });
          if (s > alpha) alpha = s;
        }
        next.sort((x, y) => y.s - x.s);
        scored = next;
        if (Math.abs(scored[0].s) > MATE - 100) break;
      } catch (e) {
        if (e instanceof Timeout) break;
        throw e;
      }
    }
    if (level === 2) {
      const near = scored.filter((x) => x.s >= scored[0].s - 10);
      return near[Math.floor(rng() * near.length)].m;
    }
    return scored[0].m;
  }

  /* ---------------- Interface avec le serveur ---------------- */

  const rc = (i) => [(i / 10) | 0, i % 10];
  const idxOf = (a) => (Array.isArray(a) && a.length === 2 && Number.isInteger(a[0]) && Number.isInteger(a[1]) && a[0] >= 0 && a[0] < 10 && a[1] >= 0 && a[1] < 10 ? a[0] * 10 + a[1] : -1);
  const sideOf = (state, idx) => (idx === state.starter ? 1 : -1);

  function init(starter) {
    const board = initialBoard();
    return { board, starter, turn: starter, last: null, quiet: 0, result: null, legal: genMoves(board, 1) };
  }

  function play(state, idx, p) {
    if (state.result) return 'La partie est terminée.';
    if (state.turn !== idx) return "Ce n'est pas ton tour.";
    const from = idxOf(p.from), to = idxOf(p.to);
    if (from < 0 || to < 0) return 'Coup invalide.';
    const m = state.legal.find((x) => x.from === from && x.to === to);
    if (!m) return state.legal.some((x) => x.caps.length) ? 'Prise obligatoire (et la plus longue).' : 'Coup illégal.';
    const side = sideOf(state, idx);
    const wasKing = Math.abs(state.board[from]) === 2;
    apply(state.board, m, side);
    state.last = { from, to, caps: m.caps };
    state.quiet = m.caps.length || !wasKing ? 0 : state.quiet + 1;
    state.turn = 1 - state.turn;
    state.legal = genMoves(state.board, -side);
    if (!state.legal.length) state.result = { winner: idx, reason: 'win' };
    else if (state.quiet >= 50) state.result = { winner: 'draw', reason: 'fifty' };
    return null;
  }

  function view(state) {
    return {
      board: state.board,
      turn: state.turn,
      starter: state.starter,
      last: state.last,
      mustCapture: !state.result && state.legal.some((m) => m.caps.length > 0),
      legal: state.result ? [] : state.legal.map((m) => [m.from, m.to]),
    };
  }

  function cpu(state, level, rng = Math.random) {
    const m = bestMove(state.board, sideOf(state, state.turn), level, rng);
    return { from: rc(m.from), to: rc(m.to) };
  }

  return { initialBoard, genMoves, apply, evaluate, bestMove, init, play, view, cpu, randomPayload: (s) => cpu(s, 1) };
})();
/* ================================================================== */
/* Ludo à 2 joueurs (4 pions chacun)                                   */
/*  - il faut un 6 pour sortir un pion de l'écurie                      */
/*  - un 6, une capture ou l'arrivée d'un pion à la maison font rejouer */
/*  - on capture un pion adverse en tombant sur sa case, sauf sur une   */
/*    case étoile (départs et cases sûres) ; il retourne à l'écurie     */
/*  - il faut le nombre exact pour entrer à la maison                   */
/* ================================================================== */

const Ludo = (() => {
  const START = [0, 26]; // case de départ de chaque joueur sur la piste de 52 cases (opposées)
  const SAFE = new Set([8, 13, 21, 26, 34, 39, 47, 0]);
  const HOME = 56; // -1 : écurie · 0..50 : piste · 51..55 : couloir final · 56 : à la maison
  const abs = (i, rel) => (START[i] + rel) % 52;

  function init(starter) {
    return {
      starter,
      turn: starter,
      pawns: [[-1, -1, -1, -1], [-1, -1, -1, -1]],
      dice: null, // valeur lancée en attente du choix d'un pion
      lastRoll: null, // { by, v, note }
      lastMove: null,
      result: null,
    };
  }

  /** Pions que le joueur i peut jouer avec la valeur v. */
  function movable(state, i, v) {
    const out = [];
    state.pawns[i].forEach((p, k) => {
      if (p === HOME) return;
      if (p === -1) { if (v === 6) out.push(k); return; }
      if (p + v <= HOME) out.push(k);
    });
    return out;
  }

  function captureAt(state, i, rel) {
    if (rel < 0 || rel > 50) return [];
    const a = abs(i, rel);
    if (SAFE.has(a)) return [];
    const o = 1 - i, hit = [];
    state.pawns[o].forEach((q, k) => { if (q >= 0 && q <= 50 && abs(o, q) === a) hit.push(k); });
    return hit;
  }

  function play(state, idx, p) {
    if (state.result) return 'La partie est terminée.';
    if (state.turn !== idx) return "Ce n'est pas ton tour.";
    if (p.action === 'roll') {
      if (state.dice !== null) return 'Choisis un pion à déplacer.';
      const v = 1 + Math.floor(Math.random() * 6);
      const can = movable(state, idx, v);
      if (!can.length) {
        state.lastRoll = { by: idx, v, note: 'none' };
        state.lastMove = null;
        state.turn = 1 - idx;
      } else {
        state.dice = v;
        state.lastRoll = { by: idx, v, note: null };
      }
      return null;
    }
    if (state.dice === null) return "Lance d'abord le dé.";
    const k = p.pawn;
    if (!Number.isInteger(k) || !movable(state, idx, state.dice).includes(k)) return 'Ce pion ne peut pas bouger.';
    const v = state.dice;
    const from = state.pawns[idx][k];
    const to = from === -1 ? 0 : from + v;
    state.pawns[idx][k] = to;
    const hit = captureAt(state, idx, to);
    for (const q of hit) state.pawns[1 - idx][q] = -1;
    state.lastMove = { by: idx, pawn: k, from, to, captured: hit.length };
    state.dice = null;
    if (state.pawns[idx].every((x) => x === HOME)) {
      state.result = { winner: idx, reason: 'win' };
      return null;
    }
    const again = v === 6 || hit.length > 0 || to === HOME;
    if (!again) state.turn = 1 - idx;
    return null;
  }

  /* ---------------- Ordinateur ---------------- */

  /** Nombre de pions adverses qui pourraient atteindre la case absolue a avec un seul lancer (1 à 6). */
  function threats(state, i, a) {
    const o = 1 - i;
    let n = 0;
    for (const q of state.pawns[o]) {
      if (q < 0 || q > 50) continue;
      for (let v = 1; v <= 6; v++) {
        const t = q + v;
        if (t <= 50 && abs(o, t) === a) { n++; break; }
      }
    }
    return n;
  }

  function scoreMove(state, i, k, v, level) {
    const from = state.pawns[i][k];
    const to = from === -1 ? 0 : from + v;
    let s = Math.random() * 2;
    const hit = captureAt(state, i, to);
    if (hit.length) s += 100 + hit.reduce((acc, q) => acc + state.pawns[1 - i][q], 0);
    if (to === HOME) s += 70;
    else if (to >= 51) s += 35;
    if (from === -1) s += 45;
    s += to * 0.6;
    if (level >= 3) {
      if (to <= 50) {
        const a = abs(i, to);
        const safeNow = SAFE.has(a);
        const danger = safeNow ? 0 : threats(state, i, a);
        s -= danger * (35 + to * 0.4);
        if (safeNow) s += 12;
      }
      if (from >= 0 && from <= 50) {
        const a0 = abs(i, from);
        if (!SAFE.has(a0) && threats(state, i, a0)) s += 30 + from * 0.3; // fuir un pion menacé
      }
      // laisser un pion adverse proche de l'arrivée : le bloquer vaut cher, donc avancer ses pions de tête
      const lead = Math.max(...state.pawns[i]);
      if (from === lead) s += 4;
    }
    return s;
  }

  function cpu(state, level) {
    const i = state.turn;
    if (state.dice === null) return { action: 'roll' };
    const can = movable(state, i, state.dice);
    if (level <= 1) return { pawn: can[Math.floor(Math.random() * can.length)] };
    let best = can[0], bs = -Infinity;
    for (const k of can) {
      const s = scoreMove(state, i, k, state.dice, level);
      if (s > bs) { bs = s; best = k; }
    }
    return { pawn: best };
  }

  function view(state) {
    return {
      pawns: state.pawns,
      turn: state.turn,
      starter: state.starter,
      dice: state.dice,
      lastRoll: state.lastRoll,
      lastMove: state.lastMove,
      movable: state.dice !== null && !state.result ? movable(state, state.turn, state.dice) : [],
    };
  }

  return { init, play, cpu, view, movable, randomPayload: (s) => cpu(s, 1), START, SAFE };
})();
/* ================================================================== */
/* Amis, groupes et championnats (logique pure, sans réseau)           */
/* Partagée par le serveur et par la démonstration de l'artefact.       */
/* Barème des championnats : victoire 3 pts · nul 1 pt chacun · défaite 0 */
/* ================================================================== */

const Social = (() => {
  const PTS_WIN = 3;
  const PTS_DRAW = 1;
  const GROUP_MAX = 30;
  const REQ_MAX = 50;
  const COMP_STATUS = ['open', 'running', 'finished'];

  const empty = () => ({ friends: {}, reqs: [], groups: {}, comps: {} });
  const norm = (d) => {
    const x = d && typeof d === 'object' ? d : {};
    x.friends = x.friends || {};
    x.reqs = Array.isArray(x.reqs) ? x.reqs : [];
    x.groups = x.groups || {};
    x.comps = x.comps || {};
    return x;
  };
  const err = (error) => ({ error });
  const clean = (s, max) => (typeof s === 'string' ? s.normalize('NFKC').replace(/\s+/g, ' ').trim().slice(0, max) : '');

  /* ---------------- Amis ---------------- */

  const friendsOf = (d, uid) => d.friends[uid] || [];
  const areFriends = (d, a, b) => friendsOf(d, a).includes(b);

  function link(d, a, b) {
    for (const [x, y] of [[a, b], [b, a]]) {
      const l = d.friends[x] || (d.friends[x] = []);
      if (!l.includes(y)) l.push(y);
    }
    d.reqs = d.reqs.filter((r) => !((r.from === a && r.to === b) || (r.from === b && r.to === a)));
  }

  /** Envoie une demande d'ami. Si l'autre t'en avait déjà envoyé une, vous devenez amis tout de suite. */
  function request(d, from, to, id, now) {
    if (from === to) return err("Tu ne peux pas t'ajouter toi-même.");
    if (areFriends(d, from, to)) return err('Vous êtes déjà amis.');
    if (d.reqs.some((r) => r.from === from && r.to === to)) return err('Demande déjà envoyée.');
    if (d.reqs.some((r) => r.from === to && r.to === from)) {
      link(d, from, to);
      return { ok: true, friends: true };
    }
    if (d.reqs.filter((r) => r.from === from).length >= REQ_MAX) return err('Trop de demandes en attente.');
    d.reqs.push({ id, from, to, ts: now });
    return { ok: true, friends: false };
  }
  function respond(d, uid, id, accept) {
    const r = d.reqs.find((x) => x.id === id && x.to === uid);
    if (!r) return err("Cette demande n'existe plus.");
    if (accept) link(d, r.from, r.to);
    else d.reqs = d.reqs.filter((x) => x !== r);
    return { ok: true, from: r.from, accepted: !!accept };
  }
  function cancel(d, uid, id) {
    const r = d.reqs.find((x) => x.id === id && x.from === uid);
    if (!r) return err("Cette demande n'existe plus.");
    d.reqs = d.reqs.filter((x) => x !== r);
    return { ok: true, to: r.to };
  }
  function unfriend(d, a, b) {
    if (!areFriends(d, a, b)) return err("Ce joueur n'est pas dans tes amis.");
    d.friends[a] = friendsOf(d, a).filter((x) => x !== b);
    d.friends[b] = friendsOf(d, b).filter((x) => x !== a);
    return { ok: true };
  }
  const incoming = (d, uid) => d.reqs.filter((r) => r.to === uid);
  const outgoing = (d, uid) => d.reqs.filter((r) => r.from === uid);

  /* ---------------- Groupes de discussion ---------------- */
  // Règle : on ne peut ajouter à un groupe que des personnes de sa propre liste d'amis.

  const groupsOf = (d, uid) => Object.values(d.groups).filter((g) => g.members.includes(uid));

  function groupCreate(d, owner, name, members, id, now) {
    const nm = clean(name, 30);
    if (nm.length < 2) return err('Donne un nom au groupe (2 caractères minimum).');
    const list = [...new Set((Array.isArray(members) ? members : []).filter((m) => typeof m === 'string'))].filter((m) => m !== owner);
    if (!list.length) return err('Choisis au moins un ami à ajouter.');
    if (list.length + 1 > GROUP_MAX) return err(`Un groupe compte ${GROUP_MAX} membres au maximum.`);
    const stranger = list.find((m) => !areFriends(d, owner, m));
    if (stranger) return err('Tu ne peux ajouter que des personnes de ta liste d\'amis.');
    const g = { id, name: nm, owner, members: [owner, ...list], ts: now };
    d.groups[id] = g;
    return { ok: true, group: g };
  }
  function groupAdd(d, gid, by, target) {
    const g = d.groups[gid];
    if (!g || !g.members.includes(by)) return err('Groupe introuvable.');
    if (g.members.includes(target)) return err('Cette personne est déjà dans le groupe.');
    if (!areFriends(d, by, target)) return err("Tu ne peux ajouter que des personnes de ta liste d'amis.");
    if (g.members.length >= GROUP_MAX) return err(`Un groupe compte ${GROUP_MAX} membres au maximum.`);
    g.members.push(target);
    return { ok: true, group: g };
  }
  function groupRemove(d, gid, by, target) {
    const g = d.groups[gid];
    if (!g || g.owner !== by) return err("Seul le créateur du groupe peut retirer quelqu'un.");
    if (target === by || !g.members.includes(target)) return err('Membre introuvable.');
    g.members = g.members.filter((m) => m !== target);
    return { ok: true, group: g };
  }
  function groupLeave(d, gid, uid) {
    const g = d.groups[gid];
    if (!g || !g.members.includes(uid)) return err('Groupe introuvable.');
    g.members = g.members.filter((m) => m !== uid);
    if (!g.members.length) {
      delete d.groups[gid];
      return { ok: true, deleted: true, group: g };
    }
    if (g.owner === uid) g.owner = g.members[0]; // le plus ancien membre reprend le groupe
    return { ok: true, group: g };
  }

  /* ---------------- Championnats ---------------- */

  const pairKey = (a, b) => (a < b ? `${a}|${b}` : `${b}|${a}`);
  const pairCount = (c, a, b) => c.results.filter((r) => pairKey(r.p0, r.p1) === pairKey(a, b)).length;

  function compCreate(d, by, o, id, now, games) {
    const name = clean(o && o.name, 40);
    if (name.length < 3) return err('Donne un nom au championnat (3 caractères minimum).');
    if (!games.includes(o && o.game)) return err('Choisis un jeu.');
    const legs = Number(o && o.legs) === 2 ? 2 : 1;
    const c = { id, name, game: o.game, legs, status: 'open', by, ts: now, members: [], results: [], champion: null };
    d.comps[id] = c;
    return { ok: true, comp: c };
  }
  const getComp = (d, id) => d.comps[id] || null;
  function compJoin(d, id, uid) {
    const c = getComp(d, id);
    if (!c) return err('Championnat introuvable.');
    if (c.status !== 'open') return err('Les inscriptions sont closes.');
    if (c.members.includes(uid)) return err('Tu es déjà inscrit.');
    c.members.push(uid);
    return { ok: true, comp: c };
  }
  function compLeave(d, id, uid) {
    const c = getComp(d, id);
    if (!c || !c.members.includes(uid)) return err('Tu ne fais pas partie de ce championnat.');
    if (c.status !== 'open') return err('Le championnat a commencé : impossible de se retirer.');
    c.members = c.members.filter((m) => m !== uid);
    return { ok: true, comp: c };
  }
  function compStart(d, id) {
    const c = getComp(d, id);
    if (!c) return err('Championnat introuvable.');
    if (c.status !== 'open') return err('Ce championnat a déjà commencé.');
    if (c.members.length < 2) return err('Il faut au moins 2 participants.');
    c.status = 'running';
    return { ok: true, comp: c };
  }
  function compFinish(d, id) {
    const c = getComp(d, id);
    if (!c) return err('Championnat introuvable.');
    if (c.status === 'finished') return err('Ce championnat est déjà terminé.');
    if (c.status === 'open') return err("Démarre d'abord le championnat.");
    c.status = 'finished';
    const top = standings(c)[0];
    c.champion = top && top.p > 0 ? top.uid : null;
    return { ok: true, comp: c };
  }
  function compDelete(d, id) {
    if (!d.comps[id]) return err('Championnat introuvable.');
    delete d.comps[id];
    return { ok: true };
  }
  function compAdd(d, id, uid) {
    const c = getComp(d, id);
    if (!c) return err('Championnat introuvable.');
    if (c.status !== 'open') return err('Les inscriptions sont closes.');
    if (c.members.includes(uid)) return err('Déjà inscrit.');
    c.members.push(uid);
    return { ok: true, comp: c };
  }
  function compKick(d, id, uid) {
    const c = getComp(d, id);
    if (!c || !c.members.includes(uid)) return err('Participant introuvable.');
    if (c.status !== 'open') return err('Le championnat a commencé.');
    c.members = c.members.filter((m) => m !== uid);
    return { ok: true, comp: c };
  }

  /** Championnats dans lesquels un duel entre a et b, à ce jeu, compte encore. */
  function eligible(d, a, b, game) {
    return Object.values(d.comps).filter((c) => c.status === 'running' && c.game === game && c.members.includes(a) && c.members.includes(b) && pairCount(c, a, b) < c.legs);
  }

  /** Enregistre un duel terminé. winner : 0 | 1 | 'draw' (indice de p0 / p1). */
  function record(d, id, p0, p1, winner, reason, rid, now) {
    const c = getComp(d, id);
    if (!c || c.status !== 'running' || !c.members.includes(p0) || !c.members.includes(p1) || p0 === p1) return err('Duel non comptabilisé.');
    if (pairCount(c, p0, p1) >= c.legs) return err('Ce duel a déjà été joué.');
    const w = winner === 'draw' ? 'draw' : winner === 0 ? 0 : 1;
    c.results.push({ id: rid, ts: now, p0, p1, winner: w, reason: reason || null });
    const done = c.members.every((a, i) => c.members.slice(i + 1).every((b) => pairCount(c, a, b) >= c.legs));
    if (done) compFinish(d, id);
    return { ok: true, comp: c, finished: c.status === 'finished', pts: w === 'draw' ? [PTS_DRAW, PTS_DRAW] : w === 0 ? [PTS_WIN, 0] : [0, PTS_WIN] };
  }

  /** Classement : points, puis victoires, puis moins de matchs joués. */
  function standings(c) {
    const rows = new Map(c.members.map((uid) => [uid, { uid, p: 0, w: 0, d: 0, l: 0, pts: 0 }]));
    for (const r of c.results) {
      const a = rows.get(r.p0), b = rows.get(r.p1);
      if (!a || !b) continue;
      a.p++; b.p++;
      if (r.winner === 'draw') { a.d++; b.d++; a.pts += PTS_DRAW; b.pts += PTS_DRAW; }
      else if (r.winner === 0) { a.w++; b.l++; a.pts += PTS_WIN; }
      else { b.w++; a.l++; b.pts += PTS_WIN; }
    }
    return [...rows.values()].sort((x, y) => y.pts - x.pts || y.w - x.w || x.p - y.p || (x.uid < y.uid ? -1 : 1));
  }
  /** Adversaires que uid peut encore affronter dans ce championnat. */
  function remaining(c, uid) {
    if (c.status !== 'running' || !c.members.includes(uid)) return [];
    return c.members.filter((m) => m !== uid).map((m) => ({ uid: m, left: c.legs - pairCount(c, uid, m) })).filter((x) => x.left > 0);
  }
  const fixturesTotal = (c) => (c.members.length * (c.members.length - 1) / 2) * c.legs;

  /** Classement général d'un jeu, d'après les duels entre joueurs. */
  function rank(users, game) {
    return Object.values(users)
      .map((u) => {
        const s = (u.stats && u.stats[game] && u.stats[game].human) || { w: 0, l: 0, d: 0 };
        return { uid: u.id, p: s.w + s.d + s.l, w: s.w, d: s.d, l: s.l, pts: s.w * PTS_WIN + s.d * PTS_DRAW };
      })
      .filter((r) => r.p > 0)
      .sort((x, y) => y.pts - x.pts || y.w - x.w || x.p - y.p || (x.uid < y.uid ? -1 : 1));
  }

  return {
    PTS_WIN, PTS_DRAW, GROUP_MAX, COMP_STATUS, empty, norm,
    friendsOf, areFriends, request, respond, cancel, unfriend, incoming, outgoing,
    groupsOf, groupCreate, groupAdd, groupRemove, groupLeave,
    compCreate, getComp, compJoin, compLeave, compStart, compFinish, compDelete, compAdd, compKick,
    eligible, record, standings, remaining, fixturesTotal, rank, pairCount,
  };
})();

/* ================================================================== */
/* Gomoku (15 x 15, 5 pions alignés ou plus)                           */
/* ================================================================== */

const Gomoku = (() => {
  const N = 15;
  const DIRS = [[0, 1], [1, 0], [1, 1], [1, -1]];
  const colorOf = (s, idx) => (idx === s.starter ? 1 : 2);

  function init(starter) {
    return { board: new Array(N * N).fill(0), starter, turn: starter, last: null, moves: 0, winLine: null, result: null };
  }

  /** Cases alignées (dans les deux sens) passant par (r,c) pour la couleur v. */
  function lineCells(b, r, c, dr, dc, v) {
    const cells = [[r, c]];
    for (let k = 1; ; k++) {
      const rr = r + dr * k, cc = c + dc * k;
      if (rr < 0 || cc < 0 || rr >= N || cc >= N || b[rr * N + cc] !== v) break;
      cells.push([rr, cc]);
    }
    for (let k = 1; ; k++) {
      const rr = r - dr * k, cc = c - dc * k;
      if (rr < 0 || cc < 0 || rr >= N || cc >= N || b[rr * N + cc] !== v) break;
      cells.push([rr, cc]);
    }
    return cells;
  }

  function play(s, idx, p) {
    if (s.result) return 'La partie est terminée.';
    if (s.turn !== idx) return "Ce n'est pas ton tour.";
    const r = p && p.r, c = p && p.c;
    if (!Number.isInteger(r) || !Number.isInteger(c) || r < 0 || c < 0 || r >= N || c >= N) return 'Coup invalide.';
    if (s.board[r * N + c]) return 'Case déjà occupée.';
    const v = colorOf(s, idx);
    s.board[r * N + c] = v;
    s.last = [r, c];
    s.moves++;
    for (const [dr, dc] of DIRS) {
      const cells = lineCells(s.board, r, c, dr, dc, v);
      if (cells.length >= 5) {
        s.winLine = cells;
        s.result = { winner: idx, reason: 'win' };
        return null;
      }
    }
    if (s.moves >= N * N) { s.result = { winner: 'draw', reason: 'full' }; return null; }
    s.turn = 1 - idx;
    return null;
  }

  function view(s) {
    return { board: s.board, turn: s.turn, starter: s.starter, last: s.last, winLine: s.winLine, size: N };
  }

  /* ---- ordinateur ---- */
  function patScore(len, open) {
    if (len >= 5) return 1e6;
    if (len === 4) return open === 2 ? 1e5 : open === 1 ? 1e4 : 0;
    if (len === 3) return open === 2 ? 5e3 : open === 1 ? 500 : 0;
    if (len === 2) return open === 2 ? 200 : open === 1 ? 20 : 0;
    return open === 2 ? 10 : open === 1 ? 1 : 0;
  }
  /** Valeur de poser un pion de couleur v en (r,c) (sans le poser). */
  function pointScore(b, r, c, v) {
    let total = 0;
    for (const [dr, dc] of DIRS) {
      let len = 1, open = 0;
      let k = 1;
      for (; ; k++) {
        const rr = r + dr * k, cc = c + dc * k;
        if (rr < 0 || cc < 0 || rr >= N || cc >= N) break;
        const x = b[rr * N + cc];
        if (x === v) len++;
        else { if (x === 0) open++; break; }
      }
      for (k = 1; ; k++) {
        const rr = r - dr * k, cc = c - dc * k;
        if (rr < 0 || cc < 0 || rr >= N || cc >= N) break;
        const x = b[rr * N + cc];
        if (x === v) len++;
        else { if (x === 0) open++; break; }
      }
      total += patScore(len, open);
    }
    return total;
  }
  function candidates(b, moves) {
    if (moves === 0) return [[7, 7]];
    const out = [];
    const seen = new Uint8Array(N * N);
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        if (!b[r * N + c]) continue;
        for (let dr = -2; dr <= 2; dr++) {
          for (let dc = -2; dc <= 2; dc++) {
            const rr = r + dr, cc = c + dc;
            if (rr < 0 || cc < 0 || rr >= N || cc >= N || b[rr * N + cc] || seen[rr * N + cc]) continue;
            seen[rr * N + cc] = 1;
            out.push([rr, cc]);
          }
        }
      }
    }
    return out;
  }
  function ranked(b, moves, me) {
    const opp = 3 - me;
    return candidates(b, moves).map(([r, c]) => {
      const att = pointScore(b, r, c, me), def = pointScore(b, r, c, opp);
      return { r, c, att, def, s: att + def * 0.95 };
    }).sort((x, y) => y.s - x.s);
  }

  function cpu(s, level, rng = Math.random) {
    const me = colorOf(s, s.turn);
    const b = s.board;
    const list = ranked(b, s.moves, me);
    if (!list.length) return { r: 7, c: 7 };
    const win = list.find((m) => m.att >= 1e6);
    if (win) return { r: win.r, c: win.c };
    if (level === 1) {
      const block = list.find((m) => m.def >= 1e6);
      if (block && rng() < 0.6) return { r: block.r, c: block.c };
      const pick = list[Math.floor(rng() * Math.min(list.length, 14))];
      return { r: pick.r, c: pick.c };
    }
    if (level === 2) {
      const top = list.filter((m) => m.s >= list[0].s * 0.85).slice(0, 3);
      const pick = top[Math.floor(rng() * top.length)];
      return { r: pick.r, c: pick.c };
    }
    // niveau 3 : on regarde aussi la meilleure réponse de l'adversaire
    const opp = 3 - me;
    let best = null, bestV = -Infinity;
    for (const m of list.slice(0, 8)) {
      b[m.r * N + m.c] = me;
      const reply = ranked(b, s.moves + 1, opp).slice(0, 4);
      let worst = 0;
      for (const o of reply) {
        const v = o.att + o.def * 0.95; // l'adversaire joue au mieux (attaque + blocage de mon jeu)
        if (v > worst) worst = v;
      }
      b[m.r * N + m.c] = 0;
      const v = m.s - worst * 0.55 + rng();
      if (v > bestV) { bestV = v; best = m; }
    }
    return { r: best.r, c: best.c };
  }

  return { init, play, view, cpu, randomPayload: (s) => cpu(s, 1), N };
})();

/* ================================================================== */
/* Othello (Reversi) 8 x 8                                             */
/* ================================================================== */

const Othello = (() => {
  const DIRS = [[-1, -1], [-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0], [1, 1]];
  const colorOf = (s, idx) => (idx === s.starter ? 1 : 2); // 1 = noirs (premier joueur)
  const WEIGHTS = [
    120, -20, 20, 5, 5, 20, -20, 120,
    -20, -40, -5, -5, -5, -5, -40, -20,
    20, -5, 15, 3, 3, 15, -5, 20,
    5, -5, 3, 3, 3, 3, -5, 5,
    5, -5, 3, 3, 3, 3, -5, 5,
    20, -5, 15, 3, 3, 15, -5, 20,
    -20, -40, -5, -5, -5, -5, -40, -20,
    120, -20, 20, 5, 5, 20, -20, 120,
  ];

  function startBoard() {
    const b = new Array(64).fill(0);
    b[27] = 2; b[36] = 2; b[28] = 1; b[35] = 1;
    return b;
  }
  /** Cases retournées si `v` joue en i (liste vide : coup illégal). */
  function flips(b, i, v) {
    if (b[i]) return [];
    const r0 = (i / 8) | 0, c0 = i % 8, out = [];
    for (const [dr, dc] of DIRS) {
      let r = r0 + dr, c = c0 + dc;
      const line = [];
      while (r >= 0 && r < 8 && c >= 0 && c < 8 && b[r * 8 + c] === 3 - v) { line.push(r * 8 + c); r += dr; c += dc; }
      if (line.length && r >= 0 && r < 8 && c >= 0 && c < 8 && b[r * 8 + c] === v) out.push(...line);
    }
    return out;
  }
  const legal = (b, v) => { const out = []; for (let i = 0; i < 64; i++) if (!b[i] && flips(b, i, v).length) out.push(i); return out; };
  const count = (b) => { let x = 0, y = 0; for (let i = 0; i < 64; i++) { if (b[i] === 1) x++; else if (b[i] === 2) y++; } return [x, y]; };

  function init(starter) {
    return { board: startBoard(), starter, turn: starter, last: null, flipped: [], passed: null, result: null, legal: null };
  }
  function refreshLegal(s) { s.legal = s.result ? [] : legal(s.board, colorOf(s, s.turn)); }
  function finish(s) {
    const [a, b] = count(s.board); // a = noirs (starter), b = blancs
    const sw = a > b ? s.starter : b > a ? 1 - s.starter : 'draw';
    s.result = { winner: sw, reason: 'win', discs: [a, b] };
  }

  function play(s, idx, p) {
    if (s.result) return 'La partie est terminée.';
    if (s.turn !== idx) return "Ce n'est pas ton tour.";
    if (!s.legal) refreshLegal(s);
    const r = p && p.r, c = p && p.c;
    if (!Number.isInteger(r) || !Number.isInteger(c) || r < 0 || c < 0 || r >= 8 || c >= 8) return 'Coup invalide.';
    const i = r * 8 + c, v = colorOf(s, idx);
    const f = flips(s.board, i, v);
    if (!f.length) return 'Coup illégal : il doit retourner au moins un pion adverse.';
    s.board[i] = v;
    for (const k of f) s.board[k] = v;
    s.last = i; s.flipped = f; s.passed = null;
    // joueur suivant (passe automatique s'il ne peut pas jouer)
    if (legal(s.board, 3 - v).length) s.turn = 1 - idx;
    else if (legal(s.board, v).length) s.passed = 1 - idx; // l'adversaire passe, on rejoue
    else { finish(s); s.legal = []; return null; }
    refreshLegal(s);
    return null;
  }

  function view(s) {
    if (!s.legal) refreshLegal(s);
    const [a, b] = count(s.board);
    return { board: s.board, turn: s.turn, starter: s.starter, last: s.last, flipped: s.flipped, passed: s.passed, legal: s.result ? [] : s.legal, counts: [a, b], discs: s.result ? s.result.discs : null };
  }

  /* ---- ordinateur ---- */
  class Timeout extends Error {}
  function evaluate(b, v) {
    let pos = 0, mine = 0, theirs = 0;
    for (let i = 0; i < 64; i++) {
      if (b[i] === v) { pos += WEIGHTS[i]; mine++; } else if (b[i]) { pos -= WEIGHTS[i]; theirs++; }
    }
    const m1 = legal(b, v).length, m2 = legal(b, 3 - v).length;
    const mob = m1 + m2 ? (100 * (m1 - m2)) / (m1 + m2) : 0;
    const empties = 64 - mine - theirs;
    if (empties <= 8) return (mine - theirs) * 100 + pos * 0.2;
    return pos + mob * 1.5;
  }
  /** Négamax : valeur de la position du point de vue de `v` (le joueur dont c'est le tour). */
  function search(b, v, depth, alpha, beta, ctx) {
    if (ctx.deadline && Date.now() > ctx.deadline) throw new Timeout();
    const mv = legal(b, v);
    if (!mv.length) {
      if (!legal(b, 3 - v).length) { const [x, y] = count(b); return (v === 1 ? x - y : y - x) * 1000; }
      return -search(b, 3 - v, depth, -beta, -alpha, ctx);
    }
    if (depth === 0) return evaluate(b, v);
    mv.sort((p, q) => WEIGHTS[q] - WEIGHTS[p]);
    let best = -Infinity;
    for (const i of mv) {
      const nb = b.slice();
      nb[i] = v;
      for (const k of flips(b, i, v)) nb[k] = v;
      const sc = -search(nb, 3 - v, depth - 1, -beta, -alpha, ctx);
      if (sc > best) best = sc;
      if (best > alpha) alpha = best;
      if (alpha >= beta) break;
    }
    return best;
  }

  function cpu(s, level, rng = Math.random) {
    if (!s.legal) refreshLegal(s);
    const v = colorOf(s, s.turn);
    const mv = s.legal.slice();
    const toRC = (i) => ({ r: (i / 8) | 0, c: i % 8 });
    if (level === 1) {
      // débutant : retourne volontiers beaucoup de pions, sans plan
      const scored = mv.map((i) => ({ i, s: flips(s.board, i, v).length + rng() * 3 }));
      scored.sort((x, y) => y.s - x.s);
      return toRC(rng() < 0.5 ? scored[0].i : mv[Math.floor(rng() * mv.length)]);
    }
    const maxDepth = level === 2 ? 3 : 9;
    const ctx = { me: v, deadline: level === 3 ? Date.now() + 700 : 0 };
    let best = mv[0];
    mv.sort((p, q) => WEIGHTS[q] - WEIGHTS[p]);
    for (let d = 1; d <= maxDepth; d++) {
      let bi = mv[0], bs = -Infinity;
      try {
        for (const i of mv) {
          const nb = s.board.slice();
          nb[i] = v;
          for (const k of flips(s.board, i, v)) nb[k] = v;
          const sc = -search(nb, 3 - v, d - 1, -Infinity, Infinity, ctx);
          if (sc > bs || (level === 2 && sc === bs && rng() < 0.3)) { bs = sc; bi = i; }
        }
        best = bi;
      } catch (e) {
        if (e instanceof Timeout) break;
        throw e;
      }
    }
    return toRC(best);
  }

  return { init, play, view, cpu, randomPayload: (s) => { if (!s.legal) refreshLegal(s); const i = s.legal[Math.floor(Math.random() * s.legal.length)]; return { r: (i / 8) | 0, c: i % 8 }; } };
})();

/* ================================================================== */
/* Awalé (Oware) : 6 trous par joueur, 4 graines au départ             */
/* ================================================================== */

const Awale = (() => {
  /** Trous 0..5 : joueur 0 (de gauche à droite), trous 6..11 : joueur 1. Semis dans le sens des indices croissants. */
  const own = (p, i) => (p === 0 ? i >= 0 && i <= 5 : i >= 6 && i <= 11);
  const MAX_PLIES = 400;

  function init(starter) {
    return { pits: new Array(12).fill(4), store: [0, 0], starter, turn: starter, last: null, captured: [], plies: 0, result: null };
  }
  const sideSum = (pits, p) => { let t = 0; for (let i = p * 6; i < p * 6 + 6; i++) t += pits[i]; return t; };

  /** Trous jouables par p (règle « il faut nourrir l'adversaire affamé »). */
  function legalMoves(pits, p) {
    const base = p * 6, out = [];
    const starving = sideSum(pits, 1 - p) === 0;
    for (let k = 0; k < 6; k++) {
      const i = base + k, n = pits[i];
      if (!n) continue;
      if (starving) {
        // la dernière graine doit atteindre le camp adverse : distance jusqu'au premier trou adverse = 6 - k
        if (n < 6 - k) continue;
      }
      out.push(i);
    }
    return out;
  }

  /** Joue le trou i pour p sur pits/store (modifie). Renvoie la liste des trous capturés. */
  function sow(pits, store, p, i) {
    let seeds = pits[i];
    pits[i] = 0;
    let pos = i;
    while (seeds > 0) {
      pos = (pos + 1) % 12;
      if (pos === i) continue;
      pits[pos]++;
      seeds--;
    }
    const taken = [];
    if (!own(p, pos)) {
      // capture éventuelle en remontant (2 ou 3 graines), sauf si elle viderait tout le camp adverse
      const snap = pits.slice();
      let q = pos, total = 0;
      const list = [];
      while (!own(p, q) && (snap[q] === 2 || snap[q] === 3)) {
        total += snap[q]; list.push(q);
        q = (q + 11) % 12;
        if (own(p, q)) break;
      }
      const left = sideSum(pits, 1 - p) - total;
      if (list.length && left > 0) {
        for (const x of list) { pits[x] = 0; taken.push(x); }
        store[p] += total;
      }
    }
    return taken;
  }

  function endGame(s) {
    for (let p = 0; p < 2; p++) { s.store[p] += sideSum(s.pits, p); }
    for (let i = 0; i < 12; i++) s.pits[i] = 0;
    s.result = { winner: s.store[0] > s.store[1] ? 0 : s.store[1] > s.store[0] ? 1 : 'draw', reason: 'win' };
  }

  function play(s, idx, p) {
    if (s.result) return 'La partie est terminée.';
    if (s.turn !== idx) return "Ce n'est pas ton tour.";
    const k = p && p.pit;
    if (!Number.isInteger(k) || k < 0 || k > 5) return 'Coup invalide.';
    const i = idx * 6 + k;
    if (!s.pits[i]) return 'Ce trou est vide.';
    const legal = legalMoves(s.pits, idx);
    if (!legal.includes(i)) return "Tu dois nourrir l'adversaire : choisis un trou dont les graines arrivent chez lui.";
    s.captured = sow(s.pits, s.store, idx, i);
    s.last = i;
    s.plies++;
    if (s.store[idx] >= 25) { s.result = { winner: idx, reason: 'win' }; return null; }
    if (s.store[idx] === 24 && s.store[1 - idx] === 24) { s.result = { winner: 'draw', reason: 'win' }; return null; }
    if (!legalMoves(s.pits, 1 - idx).length || s.plies >= MAX_PLIES) { endGame(s); return null; }
    s.turn = 1 - idx;
    return null;
  }

  function view(s) {
    return { pits: s.pits, store: s.store, turn: s.turn, starter: s.starter, last: s.last, captured: s.captured, legal: s.result ? [] : legalMoves(s.pits, s.turn) };
  }

  /* ---- ordinateur ---- */
  class Timeout extends Error {}
  function evalPos(pits, store, p) {
    const mine = sideSum(pits, p), theirs = sideSum(pits, 1 - p);
    let vuln = 0; // trous adverses à 1 ou 2 graines (menaces)
    for (let i = (1 - p) * 6; i < (1 - p) * 6 + 6; i++) if (pits[i] === 1 || pits[i] === 2) vuln++;
    let mine1 = 0;
    for (let i = p * 6; i < p * 6 + 6; i++) if (pits[i] === 1 || pits[i] === 2) mine1++;
    return (store[p] - store[1 - p]) * 10 + (mine - theirs) * 0.8 + vuln * 1.5 - mine1 * 1.5;
  }
  function negamax(pits, store, p, depth, alpha, beta, ctx) {
    if (ctx.deadline && Date.now() > ctx.deadline) throw new Timeout();
    if (store[p] >= 25) return 10000 + depth;
    if (store[1 - p] >= 25) return -10000 - depth;
    const mv = legalMoves(pits, p);
    if (!mv.length) {
      const tot = store[p] + sideSum(pits, p), opp = store[1 - p] + sideSum(pits, 1 - p);
      return tot > opp ? 10000 : tot < opp ? -10000 : 0;
    }
    if (depth === 0) return evalPos(pits, store, p);
    let best = -Infinity;
    for (const i of mv) {
      const np = pits.slice(), ns = store.slice();
      sow(np, ns, p, i);
      const sc = -negamax(np, ns, 1 - p, depth - 1, -beta, -alpha, ctx);
      if (sc > best) best = sc;
      if (best > alpha) alpha = best;
      if (alpha >= beta) break;
    }
    return best;
  }

  function cpu(s, level, rng = Math.random) {
    const p = s.turn;
    const mv = legalMoves(s.pits, p);
    const toPit = (i) => ({ pit: i - p * 6 });
    if (level === 1) {
      // débutant : préfère prendre quand c'est évident, sinon au hasard
      const caps = mv.filter((i) => { const np = s.pits.slice(), ns = s.store.slice(); sow(np, ns, p, i); return ns[p] > s.store[p]; });
      return toPit(caps.length && rng() < 0.6 ? caps[Math.floor(rng() * caps.length)] : mv[Math.floor(rng() * mv.length)]);
    }
    const maxDepth = level === 2 ? 3 : 14;
    const ctx = { deadline: level === 3 ? Date.now() + 700 : 0 };
    let best = mv[0];
    for (let d = 1; d <= maxDepth; d++) {
      let bi = mv[0], bs = -Infinity;
      try {
        for (const i of mv) {
          const np = s.pits.slice(), ns = s.store.slice();
          sow(np, ns, p, i);
          const sc = -negamax(np, ns, 1 - p, d - 1, -Infinity, Infinity, ctx) + (level === 2 ? rng() * 4 : 0);
          if (sc > bs) { bs = sc; bi = i; }
        }
        best = bi;
        if (Math.abs(bs) >= 9000) break;
      } catch (e) {
        if (e instanceof Timeout) break;
        throw e;
      }
    }
    return toPit(best);
  }

  return { init, play, view, cpu, randomPayload: (s) => { const mv = legalMoves(s.pits, s.turn); return { pit: mv[Math.floor(Math.random() * mv.length)] - s.turn * 6 }; } };
})();

/* ================================================================== */
/* Go 9 x 9 (règles Tromp-Taylor : prises, ko, compte par surface)     */
/* ================================================================== */

const Go = (() => {
  const N = 9, NN = N * N, KOMI = 7, MAX_PLIES = 170;
  const colorOf = (s, idx) => (idx === s.starter ? 1 : 2); // 1 = noir (joue en premier)
  const NB = [], DG = [];
  for (let i = 0; i < NN; i++) {
    const r = (i / N) | 0, c = i % N, a = [], d = [];
    if (r > 0) a.push(i - N);
    if (r < N - 1) a.push(i + N);
    if (c > 0) a.push(i - 1);
    if (c < N - 1) a.push(i + 1);
    for (const [dr, dc] of [[-1, -1], [-1, 1], [1, -1], [1, 1]]) {
      const rr = r + dr, cc = c + dc;
      if (rr >= 0 && rr < N && cc >= 0 && cc < N) d.push(rr * N + cc);
    }
    NB.push(a); DG.push(d);
  }

  // --- groupes et libertés (tampons réutilisés pour aller vite) ---
  const stack = new Int16Array(NN), mark = new Int32Array(NN), GS = new Int16Array(NN);
  let stamp = 0, GN = 0;
  function libertiesOf(b, i) {
    stamp++;
    const col = b[i];
    let sp = 0, libs = 0;
    GN = 0;
    stack[sp++] = i; mark[i] = stamp;
    while (sp) {
      const p = stack[--sp];
      GS[GN++] = p;
      const nb = NB[p];
      for (let k = 0; k < nb.length; k++) {
        const q = nb[k];
        if (mark[q] === stamp) continue;
        const x = b[q];
        if (x === 0) { mark[q] = stamp; libs++; } else if (x === col) { mark[q] = stamp; stack[sp++] = q; }
      }
    }
    return libs;
  }

  /** Pose une pierre. Renvoie la liste des pierres capturées, ou null si le coup est interdit (case occupée / suicide). Modifie b. */
  function place(b, i, col) {
    if (b[i]) return null;
    b[i] = col;
    const opp = 3 - col, taken = [];
    const nb = NB[i];
    for (let k = 0; k < nb.length; k++) {
      const q = nb[k];
      if (b[q] === opp && libertiesOf(b, q) === 0) {
        for (let m = 0; m < GN; m++) { taken.push(GS[m]); }
        for (const x of taken) b[x] = 0;
      }
    }
    if (!taken.length && libertiesOf(b, i) === 0) { b[i] = 0; return null; }
    return taken;
  }

  function areaScore(b) {
    let black = 0, white = 0;
    const seen = new Uint8Array(NN);
    for (let i = 0; i < NN; i++) {
      if (b[i] === 1) black++;
      else if (b[i] === 2) white++;
      else if (!seen[i]) {
        let sp = 0, size = 0, touchB = false, touchW = false;
        stack[sp++] = i; seen[i] = 1;
        while (sp) {
          const p = stack[--sp];
          size++;
          for (const q of NB[p]) {
            if (b[q] === 0) { if (!seen[q]) { seen[q] = 1; stack[sp++] = q; } } else if (b[q] === 1) touchB = true; else touchW = true;
          }
        }
        if (touchB && !touchW) black += size;
        else if (touchW && !touchB) white += size;
      }
    }
    return [black, white];
  }

  const key = (b) => { let s = ''; for (let i = 0; i < NN; i++) s += b[i]; return s; };

  function init(starter) {
    const board = new Array(NN).fill(0);
    return { board, starter, turn: starter, last: null, passes: 0, plies: 0, caps: [0, 0], seen: new Set([key(board)]), result: null };
  }

  function finish(s) {
    const [bl, wh] = areaScore(s.board);
    const diff = bl - wh - KOMI; // > 0 : noir gagne
    const winner = diff > 0 ? s.starter : diff < 0 ? 1 - s.starter : 'draw';
    s.result = { winner, reason: 'score', score: [bl, wh] };
  }

  function play(s, idx, p) {
    if (s.result) return 'La partie est terminée.';
    if (s.turn !== idx) return "Ce n'est pas ton tour.";
    const col = colorOf(s, idx);
    if (p && p.pass === true) {
      s.passes++;
      s.last = null;
      s.plies++;
      if (s.passes >= 2) { finish(s); return null; }
      s.turn = 1 - idx;
      return null;
    }
    const r = p && p.r, c = p && p.c;
    if (!Number.isInteger(r) || !Number.isInteger(c) || r < 0 || c < 0 || r >= N || c >= N) return 'Coup invalide.';
    const i = r * N + c;
    if (s.board[i]) return 'Case déjà occupée.';
    const nb = s.board.slice();
    const taken = place(nb, i, col);
    if (!taken) return 'Coup interdit : une pierre sans liberté ne peut pas être posée (sauf si elle capture).';
    const k = key(nb);
    if (s.seen.has(k)) return 'Ko : ce coup recréerait une position déjà jouée.';
    s.board = nb;
    s.seen.add(k);
    s.caps[idx] += taken.length;
    s.last = i;
    s.passes = 0;
    s.plies++;
    if (s.plies >= MAX_PLIES) { finish(s); return null; }
    s.turn = 1 - idx;
    return null;
  }

  function view(s) {
    const [bl, wh] = areaScore(s.board);
    return { board: s.board, turn: s.turn, starter: s.starter, last: s.last, passes: s.passes, caps: s.caps, area: [bl, wh], komi: KOMI, plies: s.plies, maxPlies: MAX_PLIES, size: N, score: s.result ? s.result.score : null };
  }

  /* ---- ordinateur : Monte-Carlo (parties aléatoires) ---- */
  const isEye = (b, i, col) => {
    const nb = NB[i];
    for (let k = 0; k < nb.length; k++) if (b[nb[k]] !== col) return false;
    const dg = DG[i];
    let bad = 4 - dg.length; // les diagonales hors plateau comptent comme « mauvaises »
    for (let k = 0; k < dg.length; k++) if (b[dg[k]] !== col) bad++;
    return bad < 2;
  };

  /** Termine la partie au hasard ; renvoie noir - blanc - komi. */
  function playout(b0, toMove, passedLast, maxMoves, rng) {
    const b = b0.slice();
    let col = toMove, passes = passedLast ? 1 : 0, ko = -1, moves = 0;
    const empt = new Int16Array(NN);
    while (passes < 2 && moves < maxMoves) {
      let ne = 0;
      for (let i = 0; i < NN; i++) if (!b[i] && i !== ko) empt[ne++] = i;
      let played = false;
      while (ne > 0) {
        const j = (rng() * ne) | 0;
        const i = empt[j];
        empt[j] = empt[--ne];
        if (isEye(b, i, col)) continue;
        const taken = place(b, i, col);
        if (!taken) continue;
        ko = -1;
        if (taken.length === 1 && libertiesOf(b, i) === 1 && GN === 1) ko = taken[0];
        played = true;
        break;
      }
      if (played) passes = 0; else { passes++; ko = -1; }
      col = 3 - col;
      moves++;
    }
    const [bl, wh] = areaScore(b);
    return bl - wh - KOMI;
  }

  function legalRoot(s, col) {
    const out = [];
    for (let i = 0; i < NN; i++) {
      if (s.board[i]) continue;
      const nb = s.board.slice();
      if (!place(nb, i, col)) continue;
      if (s.seen.has(key(nb))) continue;
      out.push({ i, eye: isEye(s.board, i, col) });
    }
    return out;
  }

  function cpu(s, level, rng = Math.random) {
    const col = colorOf(s, s.turn);
    const [bl, wh] = areaScore(s.board);
    const lead = (col === 1 ? bl - wh - KOMI : wh + KOMI - bl);
    const oppPassed = s.passes >= 1;
    const all = legalRoot(s, col);
    const moves = all.filter((m) => !m.eye);
    // l'adversaire a passé et je suis déjà devant : on finit la partie
    if (oppPassed && lead > 0) return { pass: true };
    if (!moves.length) return { pass: true };
    const toRC = (i) => ({ r: (i / N) | 0, c: i % N });
    if (level === 1) {
      // débutant : coups au hasard, mais évite de remplir ses propres yeux et prend s'il peut
      const caps = moves.filter((m) => { const nb = s.board.slice(); const t = place(nb, m.i, col); return t && t.length; });
      const pool = caps.length && rng() < 0.7 ? caps : moves;
      return toRC(pool[(rng() * pool.length) | 0].i);
    }
    const stats = moves.map((m) => ({ i: m.i, w: 0, n: 0 }));
    const passOpt = oppPassed ? { i: -1, w: 0, n: 0 } : null;
    if (passOpt) stats.push(passOpt);
    const t0 = Date.now();
    const maxSims = level === 2 ? 350 : 9000;
    const budget = level === 2 ? 400 : 1000;
    let total = 0;
    while (total < maxSims && (total < 40 || Date.now() - t0 < budget)) {
      let pick = null, bestU = -Infinity;
      for (const st of stats) {
        const u = st.n === 0 ? 1e9 + rng() : st.w / st.n + 0.6 * Math.sqrt(Math.log(total + 1) / st.n);
        if (u > bestU) { bestU = u; pick = st; }
      }
      let d;
      if (pick.i < 0) {
        d = playout(s.board, 3 - col, true, 140, rng);
      } else {
        const nb = s.board.slice();
        place(nb, pick.i, col);
        d = playout(nb, 3 - col, false, 140, rng);
      }
      const mine = col === 1 ? d : -d;
      pick.w += mine > 0 ? 1 : mine === 0 ? 0.5 : 0;
      pick.n++;
      total++;
    }
    let best = stats[0];
    for (const st of stats) if (st.n > best.n) best = st;
    if (best.i < 0) return { pass: true };
    return toRC(best.i);
  }

  return { init, play, view, cpu, randomPayload: () => ({ pass: true }), N, KOMI };
})();

/* ================================================================== */
/* Bataille navale (10 x 10, flotte 5-4-3-3-2)                         */
/* ================================================================== */

const Navale = (() => {
  const N = 10, FLEET = [5, 4, 3, 3, 2];
  const rnd = (n) => Math.floor(Math.random() * n);

  function cellsOf(sh) {
    const out = [];
    for (let k = 0; k < sh.len; k++) out.push((sh.dir === 'h' ? sh.r : sh.r + k) * N + (sh.dir === 'h' ? sh.c + k : sh.c));
    return out;
  }
  /** Renvoie les bateaux validés (avec leurs cases) ou null. */
  function validFleet(f) {
    if (!Array.isArray(f) || f.length !== FLEET.length) return null;
    const lens = f.map((x) => x && x.len).sort((a, b) => b - a);
    if (lens.join() !== FLEET.join()) return null;
    const used = new Set(), ships = [];
    for (const sh of f) {
      if (!sh || !Number.isInteger(sh.r) || !Number.isInteger(sh.c) || (sh.dir !== 'h' && sh.dir !== 'v')) return null;
      if (sh.r < 0 || sh.c < 0 || sh.r >= N || sh.c >= N) return null;
      if (sh.dir === 'h' ? sh.c + sh.len > N : sh.r + sh.len > N) return null;
      const cells = cellsOf(sh);
      for (const x of cells) { if (used.has(x)) return null; used.add(x); }
      ships.push({ len: sh.len, cells, hits: 0, sunk: false });
    }
    return ships;
  }
  function randomFleet() {
    for (;;) {
      const used = new Set(), f = [];
      let ok = true;
      for (const len of FLEET) {
        let placed = false;
        for (let t = 0; t < 200 && !placed; t++) {
          const dir = rnd(2) ? 'h' : 'v';
          const r = rnd(dir === 'v' ? N - len + 1 : N), c = rnd(dir === 'h' ? N - len + 1 : N);
          const sh = { r, c, len, dir };
          const cells = cellsOf(sh);
          if (cells.some((x) => used.has(x))) continue;
          cells.forEach((x) => used.add(x));
          f.push(sh);
          placed = true;
        }
        if (!placed) { ok = false; break; }
      }
      if (ok) return f;
    }
  }

  function init(starter) {
    return { phase: 'place', starter, turn: starter, fleets: [null, null], shots: [new Array(N * N).fill(0), new Array(N * N).fill(0)], last: null, result: null };
  }

  function play(s, idx, p) {
    if (s.result) return 'La partie est terminée.';
    if (s.phase === 'place') {
      if (s.fleets[idx]) return 'Ta flotte est déjà placée : attends ton adversaire.';
      const ships = validFleet(p && p.fleet);
      if (!ships) return 'Placement invalide.';
      s.fleets[idx] = ships;
      if (s.fleets[0] && s.fleets[1]) { s.phase = 'war'; s.turn = s.starter; } else s.turn = s.fleets[0] ? 1 : 0;
      return null;
    }
    if (s.turn !== idx) return "Ce n'est pas ton tour.";
    const r = p && p.r, c = p && p.c;
    if (!Number.isInteger(r) || !Number.isInteger(c) || r < 0 || c < 0 || r >= N || c >= N) return 'Tir invalide.';
    const i = r * N + c;
    if (s.shots[idx][i]) return 'Tu as déjà tiré ici.';
    const target = s.fleets[1 - idx];
    const ship = target.find((sh) => sh.cells.includes(i));
    let res = 'miss';
    if (ship) {
      s.shots[idx][i] = 2;
      ship.hits++;
      res = 'hit';
      if (ship.hits === ship.len) { ship.sunk = true; res = 'sunk'; }
    } else s.shots[idx][i] = 1;
    s.last = { by: idx, i, res };
    if (target.every((sh) => sh.sunk)) { s.result = { winner: idx, reason: 'fleet' }; return null; }
    s.turn = 1 - idx;
    return null;
  }

  function view(s, idx) {
    const me = idx === 0 || idx === 1 ? idx : 0;
    const mine = new Array(N * N).fill(0);
    const my = s.fleets[me];
    if (my) for (const sh of my) for (const x of sh.cells) mine[x] = 1;
    const enemy = s.fleets[1 - me];
    const sunk = enemy ? enemy.filter((sh) => sh.sunk).map((sh) => sh.cells) : [];
    const out = {
      phase: s.phase, turn: s.turn, starter: s.starter, size: N,
      placed: [!!s.fleets[0], !!s.fleets[1]], youPlaced: !!s.fleets[me],
      mine, incoming: s.shots[1 - me], outgoing: s.shots[me], sunk, last: s.last,
      enemyLeft: enemy ? enemy.filter((sh) => !sh.sunk).map((sh) => sh.len) : FLEET.slice(),
      myLeft: my ? my.filter((sh) => !sh.sunk).map((sh) => sh.len) : FLEET.slice(),
      mySunk: my ? my.filter((sh) => sh.sunk).map((sh) => sh.cells) : [],
    };
    if (s.result && enemy) out.reveal = enemy.map((sh) => sh.cells);
    return out;
  }

  /* ---- ordinateur ---- */
  function cpu(s, level, rng = Math.random) {
    if (s.phase === 'place') return { fleet: randomFleet() };
    const me = s.turn, shots = s.shots[me], enemy = s.fleets[1 - me];
    const free = [];
    for (let i = 0; i < N * N; i++) if (!shots[i]) free.push(i);
    const toRC = (i) => ({ r: (i / N) | 0, c: i % N });
    // cases touchées mais dont le bateau n'est pas coulé
    const sunkCells = new Set();
    for (const sh of enemy) if (sh.sunk) sh.cells.forEach((x) => sunkCells.add(x));
    const openHits = [];
    for (let i = 0; i < N * N; i++) if (shots[i] === 2 && !sunkCells.has(i)) openHits.push(i);
    if (level === 1) return toRC(free[(rng() * free.length) | 0]);
    const adj = (i) => {
      const r = (i / N) | 0, c = i % N, out = [];
      if (r > 0) out.push(i - N);
      if (r < N - 1) out.push(i + N);
      if (c > 0) out.push(i - 1);
      if (c < N - 1) out.push(i + 1);
      return out;
    };
    if (level === 2) {
      // chasse en damier ; dès qu'un bateau est touché, on explore autour
      const tgt = [];
      for (const h of openHits) for (const a of adj(h)) if (!shots[a]) tgt.push(a);
      if (tgt.length) return toRC(tgt[(rng() * tgt.length) | 0]);
      const par = free.filter((i) => (((i / N) | 0) + (i % N)) % 2 === 0);
      const pool = par.length ? par : free;
      return toRC(pool[(rng() * pool.length) | 0]);
    }
    // niveau 3 : carte de probabilités (toutes les positions encore possibles des bateaux restants)
    const left = enemy.filter((sh) => !sh.sunk).map((sh) => sh.len);
    const score = new Float64Array(N * N);
    for (const len of left) {
      for (let r = 0; r < N; r++) {
        for (let c = 0; c < N; c++) {
          for (const dir of ['h', 'v']) {
            if (dir === 'h' ? c + len > N : r + len > N) continue;
            const cells = cellsOf({ r, c, len, dir });
            let ok = true, hits = 0;
            for (const x of cells) {
              if (shots[x] === 1 || sunkCells.has(x)) { ok = false; break; }
              if (shots[x] === 2) hits++;
            }
            if (!ok) continue;
            const w = hits ? 1 + hits * 14 : 1;
            for (const x of cells) if (!shots[x]) score[x] += w;
          }
        }
      }
    }
    let best = [], bs = -1;
    for (const i of free) {
      const v = score[i] + (((((i / N) | 0) + (i % N)) % 2 === 0) ? 0.01 : 0);
      if (v > bs + 1e-9) { bs = v; best = [i]; } else if (Math.abs(v - bs) < 1e-9) best.push(i);
    }
    return toRC(best[(rng() * best.length) | 0]);
  }

  function randomPayload(s) {
    if (s.phase === 'place') return { fleet: randomFleet() };
    const shots = s.shots[s.turn], free = [];
    for (let i = 0; i < N * N; i++) if (!shots[i]) free.push(i);
    const i = free[rnd(free.length)];
    return { r: (i / N) | 0, c: i % N };
  }

  return { init, play, view, cpu, randomPayload, randomFleet, N, FLEET };
})();

/* ================================================================== */
/* Mémoire : retrouve les paires de cartes                             */
/* ================================================================== */

const Memoire = (() => {
  const PAIRS = 10, TOTAL = PAIRS * 2, COLS = 4;
  const SYMBOLS = ['🦁', '🐘', '🦒', '🦓', '🐆', '🐊', '🦜', '🐒', '🦏', '🐪'];
  const shuffle = (a) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };

  function init(starter) {
    const cards = [];
    for (let k = 0; k < PAIRS; k++) cards.push(k, k);
    shuffle(cards);
    return { cards, owner: new Array(TOTAL).fill(-1), flipped: [], seenAt: new Array(TOTAL).fill(false), pairs: [0, 0], starter, turn: starter, last: null, result: null };
  }

  function play(s, idx, p) {
    if (s.result) return 'La partie est terminée.';
    if (s.turn !== idx) return "Ce n'est pas ton tour.";
    const i = p && p.i;
    if (!Number.isInteger(i) || i < 0 || i >= TOTAL) return 'Carte invalide.';
    if (s.owner[i] !== -1) return 'Cette paire est déjà trouvée.';
    if (s.flipped.length === 2) s.flipped = []; // les deux cartes ratées du tour précédent se retournent
    if (s.flipped.includes(i)) return 'Carte déjà retournée.';
    s.flipped.push(i);
    s.seenAt[i] = true;
    s.last = i;
    if (s.flipped.length === 2) {
      const [a, b] = s.flipped;
      if (s.cards[a] === s.cards[b]) {
        s.owner[a] = s.owner[b] = idx;
        s.pairs[idx]++;
        s.flipped = [];
        s.found = [a, b];
        if (s.pairs[0] + s.pairs[1] === PAIRS) {
          s.result = { winner: s.pairs[0] > s.pairs[1] ? 0 : s.pairs[1] > s.pairs[0] ? 1 : 'draw', reason: 'win' };
        }
        return null; // on rejoue
      }
      s.found = null;
      s.turn = 1 - idx;
    }
    return null;
  }

  function view(s) {
    const cards = s.cards.map((v, i) => (s.owner[i] !== -1 || s.flipped.includes(i) ? v : -1));
    return { cards, owner: s.owner, flipped: s.flipped, pairs: s.pairs, turn: s.turn, starter: s.starter, last: s.last, found: s.found || null, cols: COLS, symbols: SYMBOLS };
  }

  function cpu(s, level, rng = Math.random) {
    const mem = level === 1 ? 0 : level === 2 ? 0.55 : 0.97;
    const fl = s.flipped.length === 2 ? [] : s.flipped; // les deux cartes ratées de l'adversaire vont se retourner
    const open = []; // cartes encore en jeu et non retournées
    for (let i = 0; i < TOTAL; i++) if (s.owner[i] === -1 && !fl.includes(i)) open.push(i);
    const remembered = (i) => s.seenAt[i] && rng() < mem;
    const known = open.filter(remembered);
    if (fl.length === 1) {
      const v = s.cards[fl[0]];
      const m = known.find((i) => s.cards[i] === v);
      if (m !== undefined) return { i: m };
      const unseen = open.filter((i) => !s.seenAt[i]);
      const pool = unseen.length ? unseen : open;
      return { i: pool[(rng() * pool.length) | 0] };
    }
    // premier choix : une paire connue ? sinon une carte jamais vue
    const byVal = new Map();
    for (const i of known) { const v = s.cards[i]; if (byVal.has(v)) return { i: byVal.get(v) }; byVal.set(v, i); }
    const unseen = open.filter((i) => !s.seenAt[i]);
    const pool = unseen.length ? unseen : open;
    return { i: pool[(rng() * pool.length) | 0] };
  }

  function randomPayload(s) {
    const fl = s.flipped.length === 2 ? [] : s.flipped;
    const open = [];
    for (let i = 0; i < TOTAL; i++) if (s.owner[i] === -1 && !fl.includes(i)) open.push(i);
    return { i: open[Math.floor(Math.random() * open.length)] };
  }

  return { init, play, view, cpu, randomPayload, TOTAL, COLS, SYMBOLS };
})();

/* ================================================================== */
/* Quiz duel : 10 questions, 2 points par bonne réponse, +1 au plus    */
/* rapide quand les deux ont juste                                     */
/* ================================================================== */

const Quiz = (() => {
  const ROUNDS = 10;
  const CPU_TIME = Symbol('cpuTime');
  // [question, [bonne réponse, 3 autres choix], catégorie]
  const BANK = [
    ['Quelle est la capitale officielle du Bénin ?', ['Porto-Novo', 'Cotonou', 'Abomey', 'Parakou'], 'Bénin'],
    ['Comment s\'appelait le Bénin avant 1975 ?', ['Dahomey', 'Togo', 'Haute-Volta', 'Soudan'], 'Bénin'],
    ['En quelle année le Bénin est-il devenu indépendant ?', ['1960', '1958', '1962', '1975'], 'Bénin'],
    ['Quelle est la plus grande ville du Bénin ?', ['Cotonou', 'Porto-Novo', 'Ouidah', 'Natitingou'], 'Bénin'],
    ['Quelle ville béninoise est connue pour ses palais royaux classés à l\'UNESCO ?', ['Abomey', 'Ouidah', 'Kandi', 'Lokossa'], 'Bénin'],
    ['Quelle cité lacustre béninoise est surnommée « la Venise de l\'Afrique » ?', ['Ganvié', 'Grand-Popo', 'Cotonou', 'Bohicon'], 'Bénin'],
    ['Quelle est la langue officielle du Bénin ?', ['Le français', 'L\'anglais', 'Le fon', 'Le portugais'], 'Bénin'],
    ['Quelle est la monnaie utilisée au Bénin ?', ['Le franc CFA', 'Le naira', 'Le cedi', 'Le dalasi'], 'Bénin'],
    ['Quel parc national du nord du Bénin abrite éléphants, lions et hippopotames ?', ['La Pendjari', 'Le Serengeti', 'Le Kruger', 'Le Tsavo'], 'Bénin'],
    ['Lequel de ces pays n\'est PAS voisin du Bénin ?', ['Le Ghana', 'Le Togo', 'Le Nigeria', 'Le Niger'], 'Bénin'],
    ['Quelle religion traditionnelle, née dans l\'ancien Dahomey, est fêtée chaque 10 janvier au Bénin ?', ['Le Vodoun', 'Le Candomblé', 'Le Rastafari', 'Le Bwiti'], 'Bénin'],
    ['Quel roi du Dahomey a résisté à la conquête française à la fin du XIXe siècle ?', ['Béhanzin', 'Soundiata Keïta', 'Chaka', 'Samory Touré'], 'Bénin'],
    ['Quelle chanteuse béninoise a remporté plusieurs Grammy Awards ?', ['Angélique Kidjo', 'Aya Nakamura', 'Yemi Alade', 'Tiwa Savage'], 'Bénin'],
    ['Quel est le plus long fleuve d\'Afrique ?', ['Le Nil', 'Le Congo', 'Le Niger', 'Le Zambèze'], 'Afrique'],
    ['Quel est le plus grand désert chaud du monde ?', ['Le Sahara', 'Le Kalahari', 'Le Namib', 'Le Gobi'], 'Afrique'],
    ['Quelle est la plus haute montagne d\'Afrique ?', ['Le Kilimandjaro', 'Le mont Kenya', 'Le mont Cameroun', 'Le Toubkal'], 'Afrique'],
    ['Quelle est la capitale du Nigeria ?', ['Abuja', 'Lagos', 'Kano', 'Ibadan'], 'Afrique'],
    ['Quelle est la capitale du Ghana ?', ['Accra', 'Kumasi', 'Tamale', 'Takoradi'], 'Afrique'],
    ['Quel est le pays le plus peuplé d\'Afrique ?', ['Le Nigeria', 'L\'Égypte', 'L\'Éthiopie', 'L\'Afrique du Sud'], 'Afrique'],
    ['Quelle est la capitale du Sénégal ?', ['Dakar', 'Saint-Louis', 'Thiès', 'Touba'], 'Afrique'],
    ['Quelle est la capitale du Togo ?', ['Lomé', 'Kara', 'Sokodé', 'Atakpamé'], 'Afrique'],
    ['Quelle est la capitale du Kenya ?', ['Nairobi', 'Mombasa', 'Kisumu', 'Nakuru'], 'Afrique'],
    ['Quel est le plus grand pays d\'Afrique par la superficie ?', ['L\'Algérie', 'La RD Congo', 'Le Soudan', 'La Libye'], 'Afrique'],
    ['Qui fut le premier président du Ghana indépendant ?', ['Kwame Nkrumah', 'Léopold Senghor', 'Félix Houphouët-Boigny', 'Jomo Kenyatta'], 'Afrique'],
    ['Quel est le plus grand lac d\'Afrique ?', ['Le lac Victoria', 'Le lac Tchad', 'Le lac Malawi', 'Le lac Tanganyika'], 'Afrique'],
    ['De quel pays Nelson Mandela a-t-il été président ?', ['L\'Afrique du Sud', 'Le Zimbabwe', 'La Namibie', 'Le Mozambique'], 'Afrique'],
    ['Dans quel pays se trouvent les pyramides de Gizeh ?', ['L\'Égypte', 'Le Soudan', 'La Libye', 'Le Maroc'], 'Afrique'],
    ['Quelle est la capitale de l\'Australie ?', ['Canberra', 'Sydney', 'Melbourne', 'Perth'], 'Monde'],
    ['Quelle est la capitale du Canada ?', ['Ottawa', 'Toronto', 'Montréal', 'Vancouver'], 'Monde'],
    ['Quelle est la capitale du Brésil ?', ['Brasilia', 'Rio de Janeiro', 'São Paulo', 'Salvador'], 'Monde'],
    ['Quel est le plus grand océan du monde ?', ['L\'océan Pacifique', 'L\'océan Atlantique', 'L\'océan Indien', 'L\'océan Arctique'], 'Monde'],
    ['Quel fleuve traverse Paris ?', ['La Seine', 'La Loire', 'Le Rhône', 'La Garonne'], 'Monde'],
    ['Quel est le plus petit pays du monde ?', ['Le Vatican', 'Monaco', 'Saint-Marin', 'Malte'], 'Monde'],
    ['Quel est le plus haut sommet du monde ?', ['L\'Everest', 'Le K2', 'Le Mont Blanc', 'L\'Aconcagua'], 'Monde'],
    ['Quel est le plus grand continent du monde ?', ['L\'Asie', 'L\'Afrique', 'L\'Amérique', 'L\'Europe'], 'Monde'],
    ['Quelle est la capitale du Japon ?', ['Tokyo', 'Kyoto', 'Osaka', 'Séoul'], 'Monde'],
    ['En quelle année a débuté la Première Guerre mondiale ?', ['1914', '1918', '1905', '1939'], 'Histoire'],
    ['En quelle année s\'est terminée la Seconde Guerre mondiale ?', ['1945', '1939', '1950', '1944'], 'Histoire'],
    ['En quelle année a eu lieu la Révolution française ?', ['1789', '1815', '1750', '1848'], 'Histoire'],
    ['Quel explorateur a atteint l\'Amérique en 1492 ?', ['Christophe Colomb', 'Vasco de Gama', 'Magellan', 'Marco Polo'], 'Histoire'],
    ['Qui a été le premier homme à marcher sur la Lune ?', ['Neil Armstrong', 'Buzz Aldrin', 'Youri Gagarine', 'John Glenn'], 'Histoire'],
    ['En quelle année le mur de Berlin est-il tombé ?', ['1989', '1961', '1975', '1991'], 'Histoire'],
    ['Sur quelle île Napoléon est-il mort en exil ?', ['Sainte-Hélène', 'L\'île d\'Elbe', 'La Corse', 'Malte'], 'Histoire'],
    ['Quelle est la formule chimique de l\'eau ?', ['H2O', 'CO2', 'O2', 'NaCl'], 'Sciences'],
    ['Quelle est la planète la plus proche du Soleil ?', ['Mercure', 'Vénus', 'Mars', 'La Terre'], 'Sciences'],
    ['Quelle planète est surnommée la planète rouge ?', ['Mars', 'Jupiter', 'Vénus', 'Saturne'], 'Sciences'],
    ['Combien d\'os compte le corps d\'un adulte ?', ['206', '150', '300', '98'], 'Sciences'],
    ['Quel gaz les plantes absorbent-elles pour la photosynthèse ?', ['Le dioxyde de carbone', 'L\'oxygène', 'L\'azote', 'L\'hydrogène'], 'Sciences'],
    ['Quel est le symbole chimique de l\'or ?', ['Au', 'Ag', 'Or', 'Fe'], 'Sciences'],
    ['Quel organe pompe le sang dans le corps ?', ['Le cœur', 'Le foie', 'Les poumons', 'Le cerveau'], 'Sciences'],
    ['Quelle est la plus grande planète du système solaire ?', ['Jupiter', 'Saturne', 'Neptune', 'La Terre'], 'Sciences'],
    ['À quelle température l\'eau bout-elle au niveau de la mer ?', ['100 °C', '90 °C', '120 °C', '80 °C'], 'Sciences'],
    ['Combien de pattes une araignée a-t-elle ?', ['8', '6', '10', '4'], 'Sciences'],
    ['Quel est l\'animal terrestre le plus rapide ?', ['Le guépard', 'Le lion', 'L\'antilope', 'Le cheval'], 'Sciences'],
    ['Quel est le plus grand animal terrestre ?', ['L\'éléphant d\'Afrique', 'La girafe', 'Le rhinocéros', 'L\'hippopotame'], 'Sciences'],
    ['Quelle est la racine carrée de 144 ?', ['12', '14', '16', '10'], 'Maths'],
    ['Combien font 7 × 8 ?', ['56', '54', '58', '64'], 'Maths'],
    ['Combien de côtés a un hexagone ?', ['6', '5', '8', '7'], 'Maths'],
    ['Quelle valeur approchée a le nombre π ?', ['3,14', '2,71', '1,62', '4,13'], 'Maths'],
    ['Quel pays a remporté la Coupe du monde de football en 2022 ?', ['L\'Argentine', 'La France', 'Le Brésil', 'La Croatie'], 'Sport'],
    ['Quel pays a remporté la Coupe du monde de football en 2018 ?', ['La France', 'La Croatie', 'La Belgique', 'L\'Allemagne'], 'Sport'],
    ['Dans quelle ville ont eu lieu les Jeux olympiques d\'été de 2024 ?', ['Paris', 'Tokyo', 'Los Angeles', 'Londres'], 'Sport'],
    ['Combien de joueurs une équipe de football aligne-t-elle sur le terrain ?', ['11', '9', '10', '12'], 'Sport'],
    ['Quel pays a remporté la CAN disputée début 2022 ?', ['Le Sénégal', 'L\'Égypte', 'Le Cameroun', 'Le Nigeria'], 'Sport'],
    ['Dans quel sport Usain Bolt est-il devenu une légende ?', ['L\'athlétisme', 'La natation', 'Le cyclisme', 'Le tennis'], 'Sport'],
    ['Combien d\'anneaux comporte le symbole olympique ?', ['5', '4', '6', '7'], 'Sport'],
    ['Combien de points vaut un panier derrière la ligne à trois points au basket ?', ['3', '2', '4', '1'], 'Sport'],
    ['Quel footballeur détient le record de Ballons d\'or remportés ?', ['Lionel Messi', 'Cristiano Ronaldo', 'Michel Platini', 'Pelé'], 'Sport'],
    ['Quel pays accueille la CAN 2025 ?', ['Le Maroc', 'La Côte d\'Ivoire', 'L\'Algérie', 'L\'Égypte'], 'Sport'],
    ['Qui a écrit « Les Misérables » ?', ['Victor Hugo', 'Émile Zola', 'Molière', 'Balzac'], 'Culture'],
    ['Qui a peint la Joconde ?', ['Léonard de Vinci', 'Michel-Ange', 'Picasso', 'Van Gogh'], 'Culture'],
    ['Quelle langue compte le plus de locuteurs natifs dans le monde ?', ['Le mandarin', 'L\'anglais', 'L\'espagnol', 'L\'hindi'], 'Culture'],
    ['Combien de couleurs compte l\'arc-en-ciel ?', ['7', '5', '6', '8'], 'Culture'],
    ['De quel pays vient le chanteur Burna Boy ?', ['Le Nigeria', 'Le Ghana', 'L\'Afrique du Sud', 'Le Kenya'], 'Culture'],
    ['Quel pays est le berceau du tango ?', ['L\'Argentine', 'L\'Espagne', 'Le Mexique', 'Le Portugal'], 'Culture'],
    ['De quel pays le sushi est-il originaire ?', ['Le Japon', 'La Chine', 'La Corée', 'La Thaïlande'], 'Culture'],
    ['Quel dessin animé met en scène le lion Simba ?', ['Le Roi Lion', 'Madagascar', 'Bambi', 'Tarzan'], 'Culture'],
    ['Que signifie le sigle HTML ?', ['HyperText Markup Language', 'High Tech Modern Language', 'Home Tool Markup Language', 'HyperTransfer Mail Link'], 'Informatique'],
    ['Quel langage sert à mettre en forme les pages web ?', ['CSS', 'SQL', 'Python', 'Java'], 'Informatique'],
    ['Qui est le créateur du noyau Linux ?', ['Linus Torvalds', 'Bill Gates', 'Steve Jobs', 'Mark Zuckerberg'], 'Informatique'],
    ['Combien de bits compte un octet ?', ['8', '4', '16', '10'], 'Informatique'],
    ['Quel langage s\'exécute directement dans le navigateur ?', ['JavaScript', 'C++', 'Rust', 'COBOL'], 'Informatique'],
    ['Quelle entreprise fabrique l\'iPhone ?', ['Apple', 'Samsung', 'Google', 'Huawei'], 'Informatique'],
    ['À quoi sert le langage SQL ?', ['À interroger des bases de données', 'À dessiner des images', 'À créer des animations', 'À compresser des fichiers'], 'Informatique'],
    ['Quel moteur JavaScript fait fonctionner Node.js ?', ['V8', 'Gecko', 'WebKit', 'Trident'], 'Informatique'],
    ['Comment appelle-t-on le symbole « @ » en français ?', ['Arobase', 'Esperluette', 'Dièse', 'Barre oblique'], 'Informatique'],
    ['Que signifie le sigle « www » ?', ['World Wide Web', 'Web With Wires', 'World Web Window', 'Wide Web Wire'], 'Informatique'],
    ['Que signifie le sigle PDF ?', ['Portable Document Format', 'Personal Data File', 'Print Document Form', 'Public Digital File'], 'Informatique'],
  ];

  const shuffle = (a) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };

  function pickQuestions() {
    return shuffle(BANK.slice()).slice(0, ROUNDS).map(([q, opts, cat]) => {
      const choices = shuffle(opts.map((t, k) => ({ t, ok: k === 0 })));
      return { q, cat, opts: choices.map((x) => x.t), c: choices.findIndex((x) => x.ok) };
    });
  }

  function init(starter) {
    return { qs: pickQuestions(), i: 0, answers: [null, null], scores: [0, 0], rights: [0, 0], t0: Date.now(), last: null, turn: 0, starter, result: null };
  }

  function resolve(s) {
    const q = s.qs[s.i];
    const [a, b] = s.answers;
    const ok = [a.choice === q.c, b.choice === q.c];
    const gain = [ok[0] ? 2 : 0, ok[1] ? 2 : 0];
    let faster = -1;
    if (ok[0] && ok[1] && a.t !== b.t) { faster = a.t < b.t ? 0 : 1; gain[faster] += 1; }
    s.scores[0] += gain[0]; s.scores[1] += gain[1];
    s.rights[0] += ok[0] ? 1 : 0; s.rights[1] += ok[1] ? 1 : 0;
    s.last = { q: q.q, opts: q.opts, correct: q.c, choices: [a.choice, b.choice], gain, faster, times: [a.t, b.t] };
    s.i++;
    s.answers = [null, null];
    s.t0 = Date.now();
    s.turn = 0;
    if (s.i >= ROUNDS) {
      s.result = { winner: s.scores[0] > s.scores[1] ? 0 : s.scores[1] > s.scores[0] ? 1 : 'draw', reason: 'win' };
    }
  }

  function play(s, idx, p) {
    if (s.result) return 'La partie est terminée.';
    const ch = p && p.choice;
    if (!Number.isInteger(ch) || ch < 0 || ch > 3) return 'Réponse invalide.';
    if (s.answers[idx]) return 'Tu as déjà répondu.';
    const t = p[CPU_TIME] !== undefined ? p[CPU_TIME] : Date.now() - s.t0;
    s.answers[idx] = { choice: ch, t };
    if (s.answers[0] && s.answers[1]) resolve(s);
    else s.turn = s.answers[0] ? 1 : 0;
    return null;
  }

  function view(s, idx) {
    const me = idx === 0 || idx === 1 ? idx : 0;
    const q = s.result ? null : s.qs[s.i];
    return {
      round: Math.min(s.i + 1, ROUNDS), rounds: ROUNDS, turn: s.turn, starter: s.starter,
      q: q ? { text: q.q, opts: q.opts, cat: q.cat } : null,
      youChose: s.answers[me] ? s.answers[me].choice : null,
      opponentAnswered: !!s.answers[1 - me],
      scores: s.scores, rights: s.rights, last: s.last,
    };
  }

  function cpu(s, level, rng = Math.random) {
    const q = s.qs[s.i];
    const pRight = level === 1 ? 0.4 : level === 2 ? 0.7 : 0.9;
    let ch = q.c;
    if (rng() >= pRight) { const wrong = [0, 1, 2, 3].filter((k) => k !== q.c); ch = wrong[(rng() * 3) | 0]; }
    const ms = (level === 1 ? 6000 : level === 2 ? 3500 : 1800) + rng() * 5000;
    return { choice: ch, [CPU_TIME]: ms };
  }

  function randomPayload(s) { return { choice: Math.floor(Math.random() * 4) }; }

  /** Temps écoulé : ceux qui n'ont pas répondu répondent au hasard. */
  function timeout(s) {
    for (let idx = 0; idx < 2; idx++) {
      if (!s.result && !s.answers[idx]) play(s, idx, { choice: Math.floor(Math.random() * 4), [CPU_TIME]: 30000 });
    }
  }

  return { init, play, view, cpu, randomPayload, timeout, ROUNDS, BANK };
})();

/* ================================================================== */
/* Monde (exploration + créatures originales d'Afrique de l'Ouest)     */
/* ================================================================== */
const World = (() => {
  const TYPES = ['Terre', 'Forêt', 'Feu', 'Eau', 'Vent', 'Esprit'];
  // Deux triangles : Feu > Forêt > Eau > Feu ; Terre > Vent > Esprit > Terre
  const BEATS = { Feu: 'Forêt', Forêt: 'Eau', Eau: 'Feu', Terre: 'Vent', Vent: 'Esprit', Esprit: 'Terre' };
  const mult = (atk, def) => (atk === 'Normal' ? 1 : BEATS[atk] === def ? 1.5 : BEATS[def] === atk ? 0.67 : 1);

  const MOVES = {
    charge: { n: 'Charge', t: 'Normal', p: 40, a: 100 },
    Terre: [{ n: 'Secousse', t: 'Terre', p: 45, a: 100 }, { n: 'Avalanche', t: 'Terre', p: 78, a: 90 }],
    Forêt: [{ n: 'Fouet de liane', t: 'Forêt', p: 45, a: 100 }, { n: 'Tempête de feuilles', t: 'Forêt', p: 78, a: 90 }],
    Feu: [{ n: 'Étincelle', t: 'Feu', p: 45, a: 100 }, { n: 'Brasier', t: 'Feu', p: 78, a: 90 }],
    Eau: [{ n: 'Jet de lagune', t: 'Eau', p: 45, a: 100 }, { n: 'Raz-de-marée', t: 'Eau', p: 78, a: 90 }],
    Vent: [{ n: 'Rafale', t: 'Vent', p: 45, a: 100 }, { n: 'Harmattan', t: 'Vent', p: 78, a: 90 }],
    Esprit: [{ n: 'Murmure', t: 'Esprit', p: 45, a: 100 }, { n: 'Hantise', t: 'Esprit', p: 78, a: 90 }],
  };

  // b = [pv, attaque, défense, vitesse] ; c = facilité de capture (0..1) ; hab = tuiles où elle apparaît
  const SP = {
    sogo: { n: 'Sogo', e: '🐢', t: 'Terre', b: [52, 45, 62, 25], c: 0.75, evo: ['sogoroc', 16], hab: [1, 5], desc: 'Petite tortue qui porte une termitière sur le dos.' },
    sogoroc: { n: 'Sogoroc', e: '🦏', t: 'Terre', b: [78, 72, 98, 34], c: 0.3, desc: 'Sa termitière est devenue une forteresse de terre rouge.' },
    kela: { n: 'Kéla', e: '🐿️', t: 'Forêt', b: [44, 52, 45, 58], c: 0.75, evo: ['kelaba', 16], hab: [1], desc: 'Écureuil des fromagers, il lance des graines.' },
    kelaba: { n: 'Kélaba', e: '🦧', t: 'Forêt', b: [72, 82, 66, 70], c: 0.3, desc: 'Gardien des grands arbres, il manie les lianes.' },
    kpon: { n: 'Kpon', e: '🦎', t: 'Feu', b: [42, 56, 42, 62], c: 0.75, evo: ['kponflam', 16], hab: [5], desc: "Agama aux écailles chauffées par le soleil." },
    kponflam: { n: 'Kponflam', e: '🐉', t: 'Feu', b: [70, 88, 62, 78], c: 0.3, desc: 'Une crête de braises court le long de son dos.' },
    lagui: { n: 'Lagui', e: '🐟', t: 'Eau', b: [48, 46, 50, 50], c: 0.75, evo: ['lagunor', 16], hab: [9], desc: 'Poisson-esprit des lagunes du golfe.' },
    lagunor: { n: 'Lagunor', e: '🦈', t: 'Eau', b: [80, 80, 70, 64], c: 0.3, desc: 'Maître des eaux calmes, il invoque les raz-de-marée.' },
    harmi: { n: 'Harmi', e: '🐦', t: 'Vent', b: [38, 50, 40, 78], c: 0.7, evo: ['harmadji', 16], hab: [1, 5], desc: "Oisillon né des vents secs de l'harmattan." },
    harmadji: { n: 'Harmadji', e: '🦅', t: 'Vent', b: [66, 80, 58, 100], c: 0.3, desc: 'Il plane des jours entiers au-dessus du Sahel.' },
    sekpo: { n: 'Sèkpo', e: '🦇', t: 'Esprit', b: [46, 54, 46, 56], c: 0.6, evo: ['sekpoli', 18], hab: [9, 1], desc: 'Petit esprit nocturne qui chuchote aux voyageurs.' },
    sekpoli: { n: 'Sèkpoli', e: '👻', t: 'Esprit', b: [72, 84, 66, 76], c: 0.25, desc: "Esprit gardien des vieux villages." },
    soleya: { n: 'Soleya', e: '🦁', t: 'Feu', b: [66, 78, 60, 70], c: 0.18, hab: [5], rare: true, desc: 'Lion de lumière, rare et fier.' },
    ouro: { n: 'Ouro', e: '🐍', t: 'Esprit', b: [62, 72, 64, 72], c: 0.18, hab: [9], rare: true, desc: "Serpent d'eau et d'ombre, gardien des gués." },
  };
  const SP_IDS = Object.keys(SP);
  const STARTERS = ['sogo', 'kela', 'kpon'];

  /* ---------- Carte ---------- */
  // Tuiles : 0 herbe, 1 haute herbe, 2 arbre, 3 eau, 4 chemin, 5 sable, 6 case, 7 soin, 8 boutique, 9 rive
  const W = 48, H = 36, VX = 24, VY = 18;
  const WALK = new Set([0, 1, 4, 5, 9]);
  function buildMap() {
    let seed = 20261216;
    const rnd = () => ((seed = (seed * 1664525 + 1013904223) >>> 0) / 4294967296);
    const g = Array.from({ length: H }, () => new Array(W).fill(0));
    const noise = (x, y) => Math.sin(x * 0.45 + 1) + Math.sin(y * 0.55) + Math.sin((x + y) * 0.27 + 2) + Math.sin((x - y) * 0.33);
    for (let y = 0; y < H; y++)
      for (let x = 0; x < W; x++) {
        if (x < 2 || y < 2 || x >= W - 2 || y >= H - 2) { g[y][x] = 2; continue; }
        if (noise(x, y) > 1.25) g[y][x] = 1;
        if (y > 20 && x < 16 && noise(x + 9, y + 4) > -0.4) g[y][x] = 5; // désert (sud-ouest)
        if (y < 11 && x > 5 && x < 30) g[y][x] = rnd() < 0.3 ? 2 : (noise(x, y) > 0.2 ? 1 : 0); // forêt (nord)
        if (g[y][x] === 0 && rnd() < 0.05) g[y][x] = 2;
        const dx = (x - 40) / 6.5, dy = (y - 12) / 8.5; // lagune (est)
        if (dx * dx + dy * dy < 1) g[y][x] = 3;
      }
    // routes
    for (let x = 2; x < W - 2; x++) g[VY][x] = 4;
    for (let y = 2; y < H - 2; y++) g[y][VX] = 4;
    // village : place dégagée
    for (let y = VY - 4; y <= VY + 4; y++) for (let x = VX - 6; x <= VX + 6; x++) g[y][x] = 0;
    for (let x = VX - 4; x <= VX + 4; x++) g[VY - 2][x] = 4;
    for (let y = VY - 2; y <= VY + 4; y++) { g[y][VX] = 4; g[y][VX - 1] = 4; }
    for (let x = VX - 6; x <= VX + 6; x++) g[VY + 1][x] = 4;
    const house = (x0, y0) => { for (let y = 0; y < 2; y++) for (let x = 0; x < 3; x++) g[y0 + y][x0 + x] = 6; };
    house(VX - 6, VY - 4); house(VX + 4, VY - 4); house(VX - 6, VY + 3); house(VX + 4, VY + 3);
    g[VY - 3][VX - 2] = 7; g[VY - 3][VX + 2] = 8;
    // rives
    const out = g.map((r) => r.slice());
    for (let y = 1; y < H - 1; y++) for (let x = 1; x < W - 1; x++) {
      if (g[y][x] === 3 || g[y][x] === 4 || g[y][x] === 6 || g[y][x] === 7 || g[y][x] === 8 || g[y][x] === 2) continue;
      let nearW = false;
      for (let dy = -2; dy <= 2 && !nearW; dy++) for (let dx = -2; dx <= 2; dx++) if (g[y + dy] && g[y + dy][x + dx] === 3) { nearW = true; break; }
      if (nearW) out[y][x] = 9;
    }
    return out;
  }
  const MAP = buildMap();
  const MAP_ROWS = MAP.map((r) => r.join(''));
  const SPAWN = { x: VX, y: VY + 2 };
  const DIRS = { up: [0, -1], down: [0, 1], left: [-1, 0], right: [1, 0] };

  /* ---------- Créatures ---------- */
  const rint = (a, b) => a + Math.floor(Math.random() * (b - a + 1));
  const stat = (b, lvl) => Math.floor((b * 2 * lvl) / 100) + 5;
  const maxHp = (sp, lvl) => Math.floor((SP[sp].b[0] * 2 * lvl) / 100) + lvl + 10;
  const xpNeed = (lvl) => lvl * lvl + 10;
  function movesOf(sp, lvl) {
    const t = SP[sp].t;
    const m = [MOVES.charge, MOVES[t][0]];
    if (lvl >= 12) m.push(MOVES[t][1]);
    return m;
  }
  function mk(sp, lvl) {
    return { sp, lvl, xp: 0, hp: maxHp(sp, lvl) };
  }
  function pubMon(c) {
    const s = SP[c.sp];
    return { sp: c.sp, n: s.n, e: s.e, t: s.t, lvl: c.lvl, hp: c.hp, max: maxHp(c.sp, c.lvl), xp: c.xp, need: xpNeed(c.lvl), moves: movesOf(c.sp, c.lvl).map((m) => ({ n: m.n, t: m.t, p: m.p })) };
  }
  function damage(att, def, mv) {
    const a = stat(SP[att.sp].b[1], att.lvl), d = stat(SP[def.sp].b[2], def.lvl);
    const m = mult(mv.t, SP[def.sp].t);
    const stab = mv.t === SP[att.sp].t ? 1.2 : 1;
    const base = Math.floor(((((2 * att.lvl) / 5 + 2) * mv.p * a) / d) / 50 + 2);
    return { dmg: Math.max(1, Math.floor(base * m * stab * (0.85 + Math.random() * 0.15))), m };
  }

  /* ---------- Profil de joueur ---------- */
  function ensure(u) {
    const w = (u.world = u.world && typeof u.world === 'object' ? u.world : {});
    if (!Number.isInteger(w.x) || !Number.isInteger(w.y) || !WALK.has(MAP[w.y] && MAP[w.y][w.x])) { w.x = SPAWN.x; w.y = SPAWN.y; }
    if (!Array.isArray(w.team)) w.team = [];
    if (!Array.isArray(w.box)) w.box = [];
    w.balls = Number.isInteger(w.balls) ? w.balls : 8;
    w.potions = Number.isInteger(w.potions) ? w.potions : 3;
    w.coins = Number.isInteger(w.coins) ? w.coins : 50;
    if (!Array.isArray(w.seen)) w.seen = [];
    if (!Array.isArray(w.caught)) w.caught = [];
    w.steps = Number.isInteger(w.steps) ? w.steps : 0;
    w.wins = Number.isInteger(w.wins) ? w.wins : 0;
    return w;
  }
  function pubWorld(w) {
    return { x: w.x, y: w.y, team: w.team.map(pubMon), box: w.box.map(pubMon), balls: w.balls, potions: w.potions, coins: w.coins, seen: w.seen, caught: w.caught, total: SP_IDS.length, wins: w.wins };
  }
  function note(list, sp) { if (!list.includes(sp)) list.push(sp); }
  function pickStarter(w, sp) {
    if (w.team.length || !STARTERS.includes(sp)) return false;
    w.team.push(mk(sp, 5)); note(w.seen, sp); note(w.caught, sp);
    return true;
  }
  function healAll(w) { for (const c of [...w.team, ...w.box]) c.hp = maxHp(c.sp, c.lvl); }
  const near = (w, tile) => {
    for (const [dx, dy] of Object.values(DIRS)) if (MAP[w.y + dy] && MAP[w.y + dy][w.x + dx] === tile) return true;
    return false;
  };
  function nearVillage(w) { return Math.abs(w.x - VX) <= 7 && Math.abs(w.y - VY) <= 5; }

  /* ---------- Rencontres ---------- */
  function rollEncounter(w) {
    const tile = MAP[w.y][w.x];
    if (tile !== 1 && tile !== 5 && tile !== 9) return null;
    if (Math.random() > 0.13) return null;
    const d = Math.max(Math.abs(w.x - VX), Math.abs(w.y - VY));
    const pool = SP_IDS.filter((s) => SP[s].hab && SP[s].hab.includes(tile) && !(SP[s].rare && Math.random() > 0.2));
    if (!pool.length) return null;
    const sp = pool[Math.floor(Math.random() * pool.length)];
    let lvl = Math.min(40, 2 + Math.floor(d / 4) + rint(0, 2));
    if (SP[sp].evo && lvl >= SP[sp].evo[1] && Math.random() < 0.7) lvl = SP[sp].evo[1] - 1;
    const foe = mk(sp, lvl);
    return foe;
  }
  const battles = new Map(); // uid -> combat en cours
  function firstAlive(team, skip = -1) { return team.findIndex((c, i) => c.hp > 0 && i !== skip); }
  function startBattle(uid, w, foe) {
    const act = firstAlive(w.team);
    if (act < 0) return null;
    note(w.seen, foe.sp);
    const b = { foe, act, log: [`Un ${SP[foe.sp].n} sauvage apparaît !`], over: null, gain: null, ctr: 0 };
    battles.set(uid, b);
    return b;
  }
  function bview(b, w) {
    return {
      foe: pubMon(b.foe), act: b.act, you: pubMon(w.team[b.act]), team: w.team.map(pubMon),
      log: b.log.slice(-8), over: b.over, gain: b.gain, balls: w.balls, potions: w.potions, coins: w.coins,
    };
  }
  function gainXp(w, mon, foe, b) {
    const xp = Math.floor((foe.lvl * 9 + 10) * (SP[foe.sp].rare ? 1.5 : 1));
    mon.xp += xp; b.log.push(`${SP[mon.sp].n} gagne ${xp} points d'expérience.`);
    while (mon.xp >= xpNeed(mon.lvl) && mon.lvl < 50) {
      mon.xp -= xpNeed(mon.lvl); mon.lvl++;
      const old = maxHp(mon.sp, mon.lvl - 1); mon.hp = Math.min(maxHp(mon.sp, mon.lvl), mon.hp + (maxHp(mon.sp, mon.lvl) - old));
      b.log.push(`${SP[mon.sp].n} passe au niveau ${mon.lvl} !`);
      const e = SP[mon.sp].evo;
      if (e && mon.lvl >= e[1]) {
        const from = SP[mon.sp].n; const before = maxHp(mon.sp, mon.lvl);
        mon.sp = e[0]; mon.hp = Math.min(maxHp(mon.sp, mon.lvl), mon.hp + (maxHp(mon.sp, mon.lvl) - before));
        note(w.seen, mon.sp); note(w.caught, mon.sp);
        b.log.push(`✨ ${from} évolue en ${SP[mon.sp].n} !`);
      }
    }
  }
  function foeTurn(w, b) {
    const me = w.team[b.act];
    const ms = movesOf(b.foe.sp, b.foe.lvl);
    const mv = ms[Math.floor(Math.random() * ms.length)];
    if (Math.random() * 100 > mv.a) { b.log.push(`${SP[b.foe.sp].n} rate ${mv.n}.`); return; }
    const r = damage(b.foe, me, mv);
    me.hp = Math.max(0, me.hp - r.dmg);
    b.log.push(`${SP[b.foe.sp].n} utilise ${mv.n} (-${r.dmg})${r.m > 1 ? ' — très efficace !' : r.m < 1 ? " — peu efficace." : ''}`);
    if (me.hp <= 0) {
      b.log.push(`${SP[me.sp].n} est K.O. !`);
      const nx = firstAlive(w.team);
      if (nx < 0) lose(w, b); else { b.act = nx; b.log.push(`${SP[w.team[nx].sp].n} entre en scène !`); }
    }
  }
  function lose(w, b) {
    b.over = 'lose';
    const lost = Math.floor(w.coins * 0.1); w.coins -= lost;
    healAll(w); w.x = SPAWN.x; w.y = SPAWN.y;
    b.log.push(`Tu n'as plus de créature en forme… tu es ramené au village${lost ? ` (-${lost} pièces)` : ''}.`);
  }
  function win(uid, w, b) {
    b.over = 'win'; w.wins++;
    const coins = rint(6, 12) + b.foe.lvl * 2; w.coins += coins; b.gain = { coins };
    b.log.push(`${SP[b.foe.sp].n} sauvage est vaincu ! +${coins} pièces.`);
    gainXp(w, w.team[b.act], b.foe, b);
  }
  /** a : fight | ball | potion | swap | run */
  function act(uid, w, a, i) {
    const b = battles.get(uid);
    if (!b || b.over) return { err: 'Aucun combat en cours.' };
    const me = w.team[b.act];
    b.log = [];
    if (a === 'fight') {
      const mv = movesOf(me.sp, me.lvl)[i];
      if (!mv) return { err: 'Attaque inconnue.' };
      const meFirst = stat(SP[me.sp].b[3], me.lvl) >= stat(SP[b.foe.sp].b[3], b.foe.lvl);
      const hit = () => {
        if (Math.random() * 100 > mv.a) { b.log.push(`${SP[me.sp].n} rate ${mv.n}.`); return; }
        const r = damage(me, b.foe, mv);
        b.foe.hp = Math.max(0, b.foe.hp - r.dmg);
        b.log.push(`${SP[me.sp].n} utilise ${mv.n} (-${r.dmg})${r.m > 1 ? ' — très efficace !' : r.m < 1 ? ' — peu efficace.' : ''}`);
      };
      if (meFirst) { hit(); if (b.foe.hp > 0) foeTurn(w, b); } else { foeTurn(w, b); if (!b.over && me.hp > 0) hit(); }
      if (!b.over && b.foe.hp <= 0) win(uid, w, b);
    } else if (a === 'ball') {
      if (w.balls < 1) return { err: "Tu n'as plus de calebasses." };
      w.balls--;
      const ratio = b.foe.hp / maxHp(b.foe.sp, b.foe.lvl);
      const p = Math.min(0.95, (0.12 + 0.75 * (1 - ratio)) * (SP[b.foe.sp].c + 0.25));
      b.log.push('Tu lances une calebasse… 🎯');
      if (Math.random() < p) {
        b.over = 'caught'; note(w.caught, b.foe.sp);
        const c = mk(b.foe.sp, b.foe.lvl); c.hp = b.foe.hp;
        if (w.team.length < 6) w.team.push(c); else w.box.push(c);
        b.log.push(`${SP[b.foe.sp].n} est capturé !${w.team.length >= 6 && w.box.includes(c) ? ' (envoyé à la case)' : ''}`);
      } else { b.log.push(`${SP[b.foe.sp].n} s'échappe de la calebasse !`); foeTurn(w, b); }
    } else if (a === 'potion') {
      if (w.potions < 1) return { err: "Tu n'as plus de potions." };
      const mx = maxHp(me.sp, me.lvl);
      if (me.hp >= mx) return { err: 'Ses PV sont déjà au maximum.' };
      w.potions--; const heal = Math.min(35, mx - me.hp); me.hp += heal;
      b.log.push(`${SP[me.sp].n} récupère ${heal} PV.`); foeTurn(w, b);
    } else if (a === 'swap') {
      const t = w.team[i];
      if (!t || t.hp <= 0 || i === b.act) return { err: 'Échange impossible.' };
      b.act = i; b.log.push(`${SP[t.sp].n} entre en scène !`); foeTurn(w, b);
    } else if (a === 'run') {
      const ok = Math.random() < 0.7 + Math.min(0.25, (stat(SP[me.sp].b[3], me.lvl) - stat(SP[b.foe.sp].b[3], b.foe.lvl)) / 100);
      if (ok) { b.over = 'ran'; b.log.push('Tu prends la fuite !'); } else { b.log.push('Impossible de fuir !'); foeTurn(w, b); }
    } else return { err: 'Action inconnue.' };
    const v = bview(b, w);
    if (b.over) battles.delete(uid);
    return { view: v };
  }
  function step(uid, w, dir) {
    if (battles.has(uid)) return { err: 'Tu es en plein combat.' };
    if (!w.team.length) return { err: "Choisis d'abord ta première créature." };
    const d = DIRS[dir]; if (!d) return { err: 'Direction inconnue.' };
    const nx = w.x + d[0], ny = w.y + d[1];
    const t = MAP[ny] && MAP[ny][nx];
    if (!WALK.has(t)) return { blocked: true };
    w.x = nx; w.y = ny; w.steps++;
    if (nearVillage(w) && w.team.some((c) => c.hp > 0) === false) healAll(w);
    const foe = rollEncounter(w);
    if (!foe) return { ok: true };
    const b = startBattle(uid, w, foe);
    return b ? { ok: true, view: bview(b, w) } : { ok: true };
  }
  function interact(w) {
    if (near(w, 7)) { healAll(w); return { msg: "L'infirmière du village soigne toute ton équipe. 💚" }; }
    if (near(w, 8)) return { shop: true };
    return { msg: 'Rien à faire ici. Approche-toi de la 🏥 ou de la 🛒 du village.' };
  }
  const PRICES = { ball: 20, potion: 25 };
  function buy(w, item, qty) {
    if (!near(w, 8)) return { err: 'Va à la boutique du village.' };
    const n = Math.max(1, Math.min(20, qty | 0)), p = PRICES[item];
    if (!p) return { err: 'Article inconnu.' };
    if (w.coins < p * n) return { err: 'Pas assez de pièces.' };
    w.coins -= p * n;
    if (item === 'ball') w.balls += n; else w.potions += n;
    return { msg: `Achat : ${n} ${item === 'ball' ? 'calebasse' : 'potion'}${n > 1 ? 's' : ''}.` };
  }
  function setFirst(w, i) {
    if (!w.team[i] || battles.size < 0) return false;
    const [c] = w.team.splice(i, 1); w.team.unshift(c); return true;
  }
  function drop(uid) { battles.delete(uid); }
  return { SP, MAP_ROWS, W, H, WALK, STARTERS, PRICES, ensure, pubWorld, pickStarter, step, act, interact, buy, setFirst, drop, battles, healAll, mk, maxHp, startBattle, bview, SPAWN, TYPES, mult, damage };
})();

/* ================================================================== */
/* Comptes et sessions                                                 */
/* - mots de passe hachés avec scrypt (module crypto natif)            */
/* - jetons de session stockés sous forme de hash SHA-256              */
/* - persistance : PostgreSQL (DATABASE_URL) ou fichier JSON           */
/* ================================================================== */

const scrypt = promisify(crypto.scrypt);

const CHAT_MAX = 200; // messages conservés par conversation
const SESSION_MS = 30 * 24 * 3600 * 1000;
const RESERVED_PSEUDOS = new Set(['ordinateur', 'robot', 'admin', 'administrateur', 'moderateur', 'modérateur']);

const AVATARS = ['🦊', '🐼', '🐯', '🦁', '🐸', '🐙', '🦄', '🐧', '🐨', '🐵', '🦉', '🐢', '🐬', '🦖', '🚀', '⚡'];
const GAME_TYPES = ['p4', 'rps', 'dames', 'echecs', 'ludo', 'awale', 'othello', 'gomoku', 'go', 'navale', 'memoire', 'quiz'];

const emptyBucket = () => ({ w: 0, l: 0, d: 0 });
const emptyGameStats = () => ({ human: emptyBucket(), cpu: emptyBucket() });
const emptyStats = () => Object.fromEntries(GAME_TYPES.map((g) => [g, emptyGameStats()]));

const normPseudo = (p) => p.normalize('NFKC').toLowerCase();
const sha256 = (s) => crypto.createHash('sha256').update(s).digest('hex');

function validateRegistration(body) {
  const b = body && typeof body === 'object' ? body : {};

  const email = typeof b.email === 'string' ? b.email.trim().toLowerCase() : '';
  if (!email || email.length > 254 || !/^[^\s@]+@[^\s@]+\.[^\s@]{2,}$/.test(email)) {
    return { error: 'Adresse e-mail invalide.', field: 'email' };
  }

  const pseudo = typeof b.pseudo === 'string' ? b.pseudo.normalize('NFKC').trim().replace(/\s+/g, ' ') : '';
  if (pseudo.length < 3 || pseudo.length > 16) {
    return { error: 'Le pseudo doit faire entre 3 et 16 caractères.', field: 'pseudo' };
  }
  if (!/^[\p{L}\p{N}_\- ]+$/u.test(pseudo)) {
    return { error: 'Le pseudo ne peut contenir que des lettres, chiffres, espaces, _ et -.', field: 'pseudo' };
  }
  if (RESERVED_PSEUDOS.has(normPseudo(pseudo))) {
    return { error: 'Ce pseudo est réservé.', field: 'pseudo' };
  }

  const password = typeof b.password === 'string' ? b.password : '';
  if (password.length < 8 || password.length > 128) {
    return { error: 'Le mot de passe doit faire entre 8 et 128 caractères.', field: 'password' };
  }

  const avatar = AVATARS.includes(b.avatar) ? b.avatar : AVATARS[Math.floor(Math.random() * AVATARS.length)];
  return { email, pseudo, password, avatar };
}

class Store {
  constructor(file, opts = {}) {
    this.file = file;
    this.databaseUrl = opts.databaseUrl || null;
    this.mode = this.databaseUrl ? 'postgres' : 'fichier';
    this.pool = null;
    this.writing = Promise.resolve();
    this.users = {};
    this.sessions = {};
    this.social = Social.empty();
    this.byEmail = new Map();
    this.byPseudo = new Map();
    this.timer = null;
    this.dirty = false;
    // Messagerie : textes dans « chat », photos/vidéos à part (table arene_media ou dossier media/)
    this.chat = { convs: {}, reads: {}, blocks: {} };
    this.chatTimer = null;
    this.chatDirty = false;
    this.chatFile = `${file}.chat.json`;
    this.mediaDir = path.join(path.dirname(file), 'media');
    this.media = new Map(); // id -> { id, uid, conv, mime, size, ts, att }
    if (!this.databaseUrl) this.load();
  }

  /** À appeler une fois avant d'accepter des connexions (charge la base PostgreSQL si elle est configurée). */
  async init() {
    if (!this.databaseUrl) return this.mode;
    let pg;
    try {
      pg = require('pg');
    } catch {
      throw new Error("le module 'pg' est introuvable (il doit figurer dans package.json)");
    }
    // Les hébergeurs (Neon, Supabase…) exigent SSL ; on retire sslmode de l'URL pour que notre réglage s'applique.
    const url = this.databaseUrl.replace(/([?&])sslmode=[^&]*&?/, '$1').replace(/[?&]$/, '');
    const local = /@(localhost|127\.0\.0\.1)[:/]/.test(url);
    this.pool = new pg.Pool({
      connectionString: url,
      ssl: local ? false : { rejectUnauthorized: false },
      max: 3,
      idleTimeoutMillis: 30000,
      connectionTimeoutMillis: 15000,
    });
    this.pool.on('error', (e) => console.error('[postgres]', e.message));
    await this.pool.query('CREATE TABLE IF NOT EXISTS arene_kv (k text PRIMARY KEY, v jsonb NOT NULL)');
    const res = await this.pool.query("SELECT v FROM arene_kv WHERE k = 'db'");
    if (res.rows.length) this.hydrate(res.rows[0].v);
    const chatRes = await this.pool.query("SELECT v FROM arene_kv WHERE k = 'chat'");
    if (chatRes.rows.length) this.hydrateChat(chatRes.rows[0].v);
    await this.pool.query('CREATE TABLE IF NOT EXISTS arene_media (id text PRIMARY KEY, uid text NOT NULL, conv text NOT NULL, mime text NOT NULL, size integer NOT NULL, ts bigint NOT NULL, att boolean NOT NULL DEFAULT false, data bytea NOT NULL)');
    const mres = await this.pool.query('SELECT id, uid, conv, mime, size, ts, att FROM arene_media');
    for (const r of mres.rows) this.media.set(r.id, { id: r.id, uid: r.uid, conv: r.conv, mime: r.mime, size: Number(r.size), ts: Number(r.ts), att: !!r.att });
    this.mode = 'postgres';
    return this.mode;
  }

  /** Repli sur le fichier si PostgreSQL est injoignable (le site démarre, mais les comptes ne seront pas durables). */
  fallbackToFile() {
    this.databaseUrl = null;
    this.pool = null;
    this.mode = 'fichier';
    this.media.clear();
    this.chat = { convs: {}, reads: {}, blocks: {} };
    this.social = Social.empty();
    this.load();
  }

  hydrateChat(data) {
    const d = data && typeof data === 'object' ? data : {};
    this.chat = { convs: d.convs || {}, reads: d.reads || {}, blocks: d.blocks || {} };
  }

  hydrate(data) {
    this.users = (data && data.users) || {};
    this.sessions = (data && data.sessions) || {};
    this.social = Social.norm(data && data.social);
    this.byEmail.clear();
    this.byPseudo.clear();
    const now = Date.now();
    for (const [key, s] of Object.entries(this.sessions)) if (!s || s.exp < now) delete this.sessions[key];
    for (const u of Object.values(this.users)) {
      // Les anciens comptes n'ont pas de statistiques pour les jeux ajoutés plus tard.
      const base = emptyStats();
      u.stats = Object.assign(base, u.stats || {});
      for (const g of GAME_TYPES) {
        u.stats[g] = Object.assign(emptyGameStats(), u.stats[g]);
        u.stats[g].human = Object.assign(emptyBucket(), u.stats[g].human);
        u.stats[g].cpu = Object.assign(emptyBucket(), u.stats[g].cpu);
      }
      this.byEmail.set(u.email, u.id);
      this.byPseudo.set(normPseudo(u.pseudo), u.id);
    }
  }

  load() {
    this.loadChatFiles();
    let raw;
    try {
      raw = fs.readFileSync(this.file, 'utf8');
    } catch (e) {
      if (e.code === 'ENOENT') return;
      throw e;
    }
    let data;
    try {
      data = JSON.parse(raw);
    } catch {
      const backup = `${this.file}.corrupt-${Date.now()}`;
      fs.renameSync(this.file, backup);
      console.error(`Base illisible : sauvegardée dans ${backup}. Démarrage avec une base vide.`);
      return;
    }
    this.hydrate(data);
  }

  /** Mode fichier : relit les messages et l'index des médias. */
  loadChatFiles() {
    try {
      this.hydrateChat(JSON.parse(fs.readFileSync(this.chatFile, 'utf8')));
    } catch { /* pas encore de messages */ }
    try {
      for (const f of fs.readdirSync(this.mediaDir)) {
        if (!f.endsWith('.json')) continue;
        try {
          const m = JSON.parse(fs.readFileSync(path.join(this.mediaDir, f), 'utf8'));
          if (m && m.id) this.media.set(m.id, m);
        } catch { /* fiche illisible : ignorée */ }
      }
    } catch { /* pas encore de médias */ }
  }

  save() {
    this.dirty = true;
    if (this.timer) return;
    this.timer = setTimeout(() => this.flush(), 250);
    this.timer.unref();
  }

  /** Écrit la base (fichier : synchrone ; PostgreSQL : la promesse retournée se termine à la fin de l'écriture). */
  flush() {
    clearTimeout(this.timer);
    this.timer = null;
    if (!this.dirty) return this.writing;
    this.dirty = false;
    const payload = JSON.stringify({ users: this.users, sessions: this.sessions, social: this.social });
    if (this.pool) {
      this.writing = this.writing
        .then(() => this.pool.query("INSERT INTO arene_kv (k, v) VALUES ('db', $1::jsonb) ON CONFLICT (k) DO UPDATE SET v = EXCLUDED.v", [payload]))
        .catch((e) => {
          console.error('Écriture PostgreSQL impossible (nouvel essai dans 5 s) :', e.message);
          this.dirty = true;
          if (!this.timer) {
            this.timer = setTimeout(() => this.flush(), 5000);
            this.timer.unref();
          }
        });
      return this.writing;
    }
    try {
      fs.mkdirSync(path.dirname(this.file), { recursive: true });
      const tmp = `${this.file}.tmp`;
      fs.writeFileSync(tmp, payload, { mode: 0o600 });
      fs.renameSync(tmp, this.file);
    } catch (e) {
      console.error('Écriture de la base impossible :', e.message);
    }
    return Promise.resolve();
  }

  saveChat() {
    this.chatDirty = true;
    if (this.chatTimer) return;
    this.chatTimer = setTimeout(() => this.flushChat(), 400);
    this.chatTimer.unref();
  }

  flushChat() {
    clearTimeout(this.chatTimer);
    this.chatTimer = null;
    if (!this.chatDirty) return this.writing;
    this.chatDirty = false;
    const payload = JSON.stringify(this.chat);
    if (this.pool) {
      this.writing = this.writing
        .then(() => this.pool.query("INSERT INTO arene_kv (k, v) VALUES ('chat', $1::jsonb) ON CONFLICT (k) DO UPDATE SET v = EXCLUDED.v", [payload]))
        .catch((e) => {
          console.error('Écriture des messages impossible (nouvel essai dans 5 s) :', e.message);
          this.chatDirty = true;
          if (!this.chatTimer) {
            this.chatTimer = setTimeout(() => this.flushChat(), 5000);
            this.chatTimer.unref();
          }
        });
      return this.writing;
    }
    try {
      fs.mkdirSync(path.dirname(this.chatFile), { recursive: true });
      const tmp = `${this.chatFile}.tmp`;
      fs.writeFileSync(tmp, payload, { mode: 0o600 });
      fs.renameSync(tmp, this.chatFile);
    } catch (e) {
      console.error('Écriture des messages impossible :', e.message);
    }
    return Promise.resolve();
  }

  /* ---- Messagerie : messages ---- */

  convMessages(cid) {
    return this.chat.convs[cid] || [];
  }
  /** Ajoute un message ; renvoie les messages les plus anciens supprimés pour respecter la limite. */
  addMessage(cid, msg) {
    const list = this.chat.convs[cid] || (this.chat.convs[cid] = []);
    list.push(msg);
    const removed = list.length > CHAT_MAX ? list.splice(0, list.length - CHAT_MAX) : [];
    this.saveChat();
    return removed;
  }
  removeMessage(cid, id) {
    const list = this.chat.convs[cid] || [];
    const i = list.findIndex((m) => m.id === id);
    if (i < 0) return null;
    const [m] = list.splice(i, 1);
    this.saveChat();
    return m;
  }
  markRead(uid, cid, ts) {
    const r = this.chat.reads[uid] || (this.chat.reads[uid] = {});
    if ((r[cid] || 0) >= ts) return;
    r[cid] = ts;
    this.saveChat();
  }
  unreadIn(uid, cid) {
    const since = (this.chat.reads[uid] && this.chat.reads[uid][cid]) || 0;
    let n = 0;
    for (const m of this.convMessages(cid)) if (m.ts > since && m.from !== uid && !m.sys) n++;
    return n;
  }
  isBlocked(by, uid) {
    const l = this.chat.blocks[by];
    return !!(l && l.includes(uid));
  }
  setBlocked(by, uid, on) {
    const l = this.chat.blocks[by] || (this.chat.blocks[by] = []);
    const i = l.indexOf(uid);
    if (on && i < 0) l.push(uid);
    if (!on && i >= 0) l.splice(i, 1);
    this.saveChat();
  }

  /* ---- Messagerie : photos et vidéos ---- */

  async putMedia(meta, buf) {
    const m = { id: meta.id, uid: meta.uid, conv: meta.conv, mime: meta.mime, size: buf.length, ts: meta.ts, att: false };
    if (this.pool) {
      await this.pool.query('INSERT INTO arene_media (id, uid, conv, mime, size, ts, att, data) VALUES ($1, $2, $3, $4, $5, $6, false, $7)', [m.id, m.uid, m.conv, m.mime, m.size, m.ts, buf]);
    } else {
      fs.mkdirSync(this.mediaDir, { recursive: true });
      fs.writeFileSync(path.join(this.mediaDir, m.id), buf, { mode: 0o600 });
      fs.writeFileSync(path.join(this.mediaDir, `${m.id}.json`), JSON.stringify(m), { mode: 0o600 });
    }
    this.media.set(m.id, m);
    return m;
  }

  async attachMedia(id) {
    const m = this.media.get(id);
    if (!m || m.att) return;
    m.att = true;
    try {
      if (this.pool) await this.pool.query('UPDATE arene_media SET att = true WHERE id = $1', [id]);
      else fs.writeFileSync(path.join(this.mediaDir, `${id}.json`), JSON.stringify(m), { mode: 0o600 });
    } catch (e) {
      console.error('[média]', e.message);
    }
  }

  async readMedia(id) {
    const m = this.media.get(id);
    if (!m) return null;
    try {
      if (this.pool) {
        const r = await this.pool.query('SELECT data FROM arene_media WHERE id = $1', [id]);
        return r.rows.length ? { meta: m, buf: r.rows[0].data } : null;
      }
      return { meta: m, buf: fs.readFileSync(path.join(this.mediaDir, id)) };
    } catch {
      return null;
    }
  }

  async deleteMedia(id) {
    this.media.delete(id);
    try {
      if (this.pool) await this.pool.query('DELETE FROM arene_media WHERE id = $1', [id]);
      else {
        fs.rmSync(path.join(this.mediaDir, id), { force: true });
        fs.rmSync(path.join(this.mediaDir, `${id}.json`), { force: true });
      }
    } catch (e) {
      console.error('[média]', e.message);
    }
  }

  mediaBytes() {
    let n = 0;
    for (const m of this.media.values()) n += m.size;
    return n;
  }

  async close() {
    await this.flush();
    await this.flushChat();
    if (this.pool) await this.pool.end().catch(() => {});
  }

  getUser(id) {
    return this.users[id] || null;
  }
  findByEmail(email) {
    const id = this.byEmail.get(email);
    return id ? this.users[id] : null;
  }
  emailTaken(email) {
    return this.byEmail.has(email);
  }
  pseudoTaken(pseudo) {
    return this.byPseudo.has(normPseudo(pseudo));
  }

  async createUser({ email, pseudo, password, avatar }) {
    const salt = crypto.randomBytes(16);
    const hash = await scrypt(password, salt, 64);
    // Revérification après l'attente : deux inscriptions simultanées ne doivent pas passer toutes les deux.
    if (this.emailTaken(email)) throw Object.assign(new Error('email'), { code: 'EMAIL_TAKEN' });
    if (this.pseudoTaken(pseudo)) throw Object.assign(new Error('pseudo'), { code: 'PSEUDO_TAKEN' });
    const user = {
      id: crypto.randomBytes(8).toString('hex'),
      email,
      pseudo,
      avatar,
      salt: salt.toString('hex'),
      hash: hash.toString('hex'),
      createdAt: Date.now(),
      stats: emptyStats(),
    };
    this.users[user.id] = user;
    this.byEmail.set(email, user.id);
    this.byPseudo.set(normPseudo(pseudo), user.id);
    this.save();
    return user;
  }

  async verifyPassword(user, password) {
    if (!user) {
      // Même durée de calcul que pour un vrai compte, pour ne pas révéler quels e-mails existent.
      await scrypt(password, Buffer.alloc(16), 64);
      return false;
    }
    const hash = await scrypt(password, Buffer.from(user.salt, 'hex'), 64);
    return crypto.timingSafeEqual(hash, Buffer.from(user.hash, 'hex'));
  }

  createSession(userId) {
    const token = crypto.randomBytes(32).toString('hex');
    const now = Date.now();
    const keys = Object.keys(this.sessions);
    if (keys.length > 5000) for (const k of keys) if (this.sessions[k].exp < now) delete this.sessions[k];
    this.sessions[sha256(token)] = { uid: userId, exp: now + SESSION_MS };
    this.save();
    return token;
  }

  getSession(token) {
    if (typeof token !== 'string') return null;
    const key = sha256(token);
    const s = this.sessions[key];
    if (!s) return null;
    if (s.exp < Date.now()) {
      delete this.sessions[key];
      return null;
    }
    return this.users[s.uid] || null;
  }

  deleteSession(token) {
    if (typeof token !== 'string') return;
    delete this.sessions[sha256(token)];
    this.save();
  }
}
/* ================================================================== */
/* Application installable (PWA) : manifeste, service worker, icônes    */
/* Tout est servi directement par le serveur : aucun autre fichier.     */
/* ================================================================== */

const MANIFEST = {
  name: 'Arène des jeux',
  short_name: 'Arène',
  description: "Puissance 4, Dames, Échecs, Ludo et Pierre-Feuille-Ciseaux : défie tes amis ou l'ordinateur.",
  lang: 'fr',
  start_url: '/',
  scope: '/',
  display: 'standalone',
  orientation: 'portrait',
  background_color: '#f1f5fb',
  theme_color: '#2563eb',
  icons: [
    { src: '/icons/icon-192.png', sizes: '192x192', type: 'image/png', purpose: 'any' },
    { src: '/icons/icon-512.png', sizes: '512x512', type: 'image/png', purpose: 'any' },
    { src: '/icons/icon-maskable-512.png', sizes: '512x512', type: 'image/png', purpose: 'maskable' },
  ],
};

const SERVICE_WORKER = `'use strict';
// Service worker minimal : l'application s'installe et son interface s'ouvre même avec un réseau lent.
// Les parties exigent une connexion : /socket.io et /api ne sont jamais mis en cache.
const CACHE = 'arene-v8';
self.addEventListener('install', (e) => { e.waitUntil(self.skipWaiting()); });
self.addEventListener('activate', (e) => {
  e.waitUntil(caches.keys().then((keys) => Promise.all(keys.filter((k) => k !== CACHE).map((k) => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener('fetch', (e) => {
  const url = new URL(e.request.url);
  if (e.request.method !== 'GET' || url.origin !== location.origin) return;
  if (url.pathname.startsWith('/socket.io') || url.pathname.startsWith('/api') || url.pathname.startsWith('/media') || url.pathname === '/healthz') return;
  e.respondWith(
    fetch(e.request)
      .then((res) => {
        if (res.ok) { const copy = res.clone(); caches.open(CACHE).then((c) => c.put(e.request, copy)); }
        return res;
      })
      .catch(() => caches.match(e.request).then((r) => r || caches.match('/'))),
  );
});
`;

const ICONS = {
  'icon-192.png': Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAMAAAADACAIAAADdvvtQAAAE9klEQVR42u3dMY4lRQyA4dkWRyAnIuEASAQcBImMI3COvQUSByFA4gDkxHAI8tHQ1KuyXe7u7w93Jdvt+qf69esZ16evf/r7DZjl0AIQCAQCgUAggEAgEAgEAgEEAoFAIBAIIBAIBAKBQACBQCAQCAQCgQACgUAgEAgEEAgEQnO+6FDEb5+//K//+v7nf/rU06qYXfW849PG6RwnrdnSrPF6WhWz16Q9Ar3UnYJOzdXTqphdGm0QaLpBGW1aLKZbPfUOlQq0vlqxnYqqp1UxxRodV7QnJFpgPa2KCY/WQqCMS1qJGV5Pq2IqHTouas9K5KR6WhVT5tDjvkhMbWvlvaMJx6UX7OprdoPmHDdY3fEsBfW0KqYgi3dh6CpQ5c1lJFdZPa2Kyc5lBwKBcD+B6h+OzjMW19OqmNSMdiAQCAQCgUAggEAgEAgEAq1Q/9vd5xmL62lVTGpGOxAIhFsKVLlRj+Qqq6dVMdm57EBoLFDNz9l4loJ6WhVTkOW4+gV0mFDx5OY87haW2tNL29xXoLy2zkVOqqdVMWU2H9f9uV+JGV5Pq2Iq98K6W1jsJa1HC6ynVTHFd1LzgcwHuppAbyaUXao5HQWa6JQZiT2f/nYKNNIsU1pNacWd8S4MBAKBQCAQCCAQCAQC4Rk4L+wD/vjrhw///duvftWcd3gX9v/ebDHJu7Cw7hR0alydAo28jU/pTlKn5tRJ0qhbc9p9iI4a9RgVZ92eqCANm9NOoG5HYkUtfEgo54VtuKSVmIH2rAd0Xti2i5mLHG7PSljnhW2+jFfjJ9kzF9xxT3g6zzovLHX7eTWF88KAJ50XVrD9jCdyXhhAILQVqNuRWGX3r5F0zgsDCAQCgUAgEAgEEAg3EqjbiUbFf5Fzns5xTwCB0Fygbicald3FRhI57gnIF6jbiUYFm9B4Csc9Ac87Lyx1E3o1uPPCNl/GXOQkh+bCOu5p28WsxAx3aCWg4542XNJ6tECH1kNd97in0g/RURcWFSfEoSgRuzVnEAOm3t4MmLqcQBOdMuKumzr7BRppliGbhmzizvgmGgQCgUAgEAggEAgEAuEZtDju6eQdwpYvf//88bsP//2bX37vU8yuet6x85vol15hFph0slT1KzdezF6T9gg0PS8sSaOXVit72eaK2aXRBoEWp83FOjS9WknLtlhPvUOlAgUOKgzRaN2ewGWLKqZYo+OK9oREC1yw9VCBxYRHayFQxpDUlZjhLV4JmLHeZQ4dF7VnJXJSc+fC5q10jUOP+yIxta2V944mpAuUPeG7eIL4tYQrEPq4weqOZylo6HiKmu0qO4t3YegqUOXNZSRX2QeUkUSVn5ZSc9mBQCDcT6D6h6PzjMUP2Ofp6p/28zLagUAgEAgEAoEAAoFAIBAItEL933OdZyz+bfPzdPW/+p6X0Q4EAuGWAlXexUZyld04RhJV3sVSc9mB0Figmk1oPEvBz/14ippNKDvL0Wd1r/K4d6HVLXD0cbew1J52mLdyw6ewvE1iLnLSMs+FzXOuxuaiHSjDoZWY4c1dCZix0mV7Yd0tLNah9WiBLV4PFbvelXdS84HMB7qaQG8mlOU49JQJZXMamZHY8+mvxXFPprTOmfT0Ka24Ad6FgUAgEAgEAgEEAoFAIBAIIBAIBAKBQACBQCAQCAQCCAQCgUAgEAgEEAgEAoFAIIBAIBC68y8OVpQ5m3xNawAAAABJRU5ErkJggg==', 'base64'),
  'icon-512.png': Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAIAAAB7GkOtAAANbElEQVR42u3dvW2bSRQFUHLhEpQrYuICBDhQIQKcsQTVoS4MqBAFBlSAc8VUEdsCA4nv554TO/je9czcb8jl+ng6Xw4A5PlPBAAKAAAFAIACAEABAKAAAFAAACgAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgAABQCAAgBAAQCgAABQAAAoAAAFAIACAEABAKAAAFAAACgAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgAABQCAAgBAAQCgAABQAAAoAAAUAIACAEABAKAAAFAAACgAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgAABQCAAgBAAQCgAABQAAAoAAAUAAAKAAAFAKAAAFAAACgAABQAAAoAAAUAgAIAYJQfIrixt5e7K//k4/OnuCQveb7P8XS+SKHJ6rc3JC95ySsAG8DGkLzkJa8AbANbQvKSl7wCsAfsCslLXvIKwDawJSQveTWgAGyDvC0hecmrgS/hdwCrdkLnB5O85CXvBmAbeC2SvOQl7wZgJ3hUyRtH8m4A1pbXIslLXvJuAHaCh/fwHt5VQAFYTNkjSN5j6wAFYBklDiJ5D2wQBWABJY4jeY9qHAVg6SQOJXkPaSgFYNEkjiZ5j2c0BWC5JA4oeQ9mQAVgoSSOKXmPZEwFYIkkDit5D2NYBWBxJI4seckbWQEAoAC8F8QMLnnJG1wBWBCJ40te8sZXAAAoAO8CMSFIXvI2vgKwCBKjkLzkbX8FAIAC0P8xgUhe8g4BBQCAAtD8MbFIXvKOAgUAgAIAQAG49O0OR/KSdyAoAAAUgLaPiUjykncsKAAAFAAACgAABfCNfBhaFZTkJe9wUAAAKAAAFAAACgAABfDVfBtWFZfkJe+IUAAAKAAAFAAACgAABQCAAgBAAQCgAABQAAAoAAAUAAAKAAAFAEBeATw+f/orL4lL8pJ3RCgAABQAAAoAAAUAgAL4Hr4TqwpK8pJ3OCgAABQAAAoAAAXw7XwkWhWR5CXvWFAAACgAbR8WjuQl70BQAAAoAAAUgEtfQiySl7yjQAEAoAA0f1ggkpe8Q0ABAKAA9H9YFJKXvO2vACyC3BAkL3kbXwEAoAC8C4SNL3nJG18BWBC5g0te8gZXAAAoAO8FYSNLXvJGVgAWR+6wkvcwhlUAlkjumJL3SMZUABZK7oCS92AGVACWS+5okvd4RlMAFk3uUJL3kIZSAJZO7jiS96jGUQAWUO4gkvfABlEAllHuCJL32E5/BWAxeXgP7+Gd/l/veDpfpHC9t5c720Dykpe8G4CrgEc1juQ9qhuAq4BtIHnJS94NwFXAg0le8h7MDcBVwDaQvOQlrwBsCdtA8pKXvAKwK+wByUte8grAlrANJC95ySsAG8MGkLzkJa8A7A2rX/KSRwEA8F38DgBAAQCgAABQAAAoAAAUAAAKAAAFAIACAEABAKAAAFAAACgAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgCAw+FwOPwQwY29vdxd+Scfnz/F9YXeP56u/JMP96/isuYTHE/nixSarH57o+rE1wfWvAKg3QawMaoOfWVgzSsA2m0DW6Lq6FcD1rwCoH4P2BVV574msOYVAI22QfKWqD36k2vAmlcANNoGaVuiz9GfVgPW/DJ+B7BqJ3R+sN2nf+cHs+ZxA4hbbftei6acsPuuAta8GwDD3jWWvRYNer9edhWw5t0AGLy2pr8WzT1Pp18FrHk3AMa/WYx++NFv06Mf3ppXACxZTENHWPBZytARrHkFwKplNG6QNZ+kjxvEmlcALFxAg8ZZ9j3qoHGseQXA2qUzYqiV/0H9iKGseQXA8kXTfLTFP6dqPpo1rwCIWC5tB1z/Y9q2A1rzCoCghdJwzPWnf9sxrXkFQNwSaTVsyOnfcFhrXgEQujiajBx1+rca2ZpXAAAoAK//Bvf6HzO4NY8CsCAqx489/cvHt+adewoAQAF4FxCC1/+YS4A1LwQFYBFURuH0r4rCmheFAgBwA9D/3DwQr/9VgVjzAlEAAAQXgFehqli8/lfFYs2LRQEAoAAAFIBLH7cJx+c/VeFY88JRAAAEF4BXoaqIvP5XRWTNi0gBAKAAABSACAAUQAQfhlYF5QuAqqCseUEpAAAUAAAKAEABAKAA9vJtWFVcvgGuisuaF5cCAEABAKAAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgAABVDn8fnTX3lJXA/3r/IsicuaF5cCAEABAKAAABQAAApgO9+JVQXle+CqoKx5QSkAABQAAAoAQAEE8ZFoVUS+BqiKyJoXkQIAIL4AvBBVheMSUBWONS8cBQCAAgBQAC593DIWnwJVxWLNi0UBABBfAF6IqgJxCagKxJoXiAIAIL4AvBBVReESUBWFNS8KBWAR1IegA6pCsOaFoAAAFIB3gex3gcLxwy8BheNb8849BWBB1A8e2wHlg1vzKAAABeASkPde0GTkwEtAk5GteQVA6OJoNWxUB7Qa1ppXAMQtkYZjhnRAwzGteQVA0EJpO+D6Dmg7oDWvAIhYLs1HW9wBzUez5hUAyxfNiKFWdsCIoax5BcDapTNonGUdMGgca14BsHABjRtkTQeMG8SaVwCsWkZDR1jQAUNHsOYVAEsW0+iHH90Box/emk9wPJ0vUrje28udbVDi/ePJ0W/NO/rdACyvxJ0w6Ehd9g22Ne8GwKTXot3boPNVYPcP2ax5NwC6L7j1O6HtIbv+Z8zWvBsAfV+L0rZBn6tA2v/N1JpXADTaEsnboLYGkv9FM2teAVC5K+yBqibwz9lb8wqAsi1hG1TVgKPfmlcAFGwMG6CqDBz61rwC4NZ7w+qv6gMnvjWvAADYzO8AABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgAABQCAAgBAAQCgAABQAAAoAAAUAAAKAAAFAIACAEABAKAAADgcDofDDxHc2PvH05V/8uH+VVxf6N/vX1f+yZ9//opL8gmOp/NFCk1OfH1Qde44lSSvAGh36CuDqqPHkSR5BUC7o18NVB1ADiPJKwDqz31NUHX6OI8krwBodPQn10DtAZR8GEleAdDo6E+rgT4HUNphJPll/A5g1enf+cF2n0GdH0zyuAHEnbD7rgJT9vm+F1LJuwEw7P162VVg0FveshdSybsBMPg8nX4VmLurp7+QSt4NgPFv06MffvQ7nYf38ArA6W+E3G08dATJKwCWnP5DB1mzgccNInkFwKrTf9w4vkf1qMZRAI7LxKFWbtoRQ0leAbD29B8x2uLt2nw0ySsAlp/+zQf0Y1oPZkAF4HBMHDNkizYcU/IKgKDTv+GwUZuz1bCSVwDEnf6tRg7clk1GlrwCAEABeP03uDeymMEljwKIPv3Lxw/fioXjS965pwAAFID3XyF4C4t5FZW8EBSA078yCtuvKgrJi0IBALgBeOfl5oF486oKRPICUQAABBeA1/+qWLyEVsUiebEoAAAUAIACSOPzn6pwfApRFY7khaMAAAguAK//VRF5Ca2KSPIiUgAAKAAABSACAAUQwRcAVUH5GLoqKMkLSgEAoAAAUAAACgAABbCXb4Cr4vI9ZFVckheXAgBAAQCgAAAUAAAKAAAFAIACAEABAKAAAFAAACgAABQAAAoAAAVQ5+H+1V95SVw///yVZ0lckheXAgBAAQCgAAAUAAAKYDvfA1cF5dvIqqAkLygFAIACAEABACiAIL4GqIrIh9FVEUleRAoAgPgCcAmoCseraFU4kheOAgBAAQAogEw+BaqKxWcRVbFIXiwKAID4AnAJqArEq2hVIJIXiAIAIL4AXAKqovAqWhWF5EWhAHRAfQi2X1UIkheCAgBQAN5/sy8BheOHv4UVji95554C0AH1g8duxfLBJY8CAFAALgF5l4AmIwe+kTUZWfIKgNAOaDVs1LZsNazkFQBxHdBwzJDN2XBMySsAgjqg7YDrt2jbASWvAIjogOajLd6ozUeTvAJgeQeMGGrldh0xlOQVAGs7YNA4yzbtoHEkrwBY2AHjBlmzdccNInkFwKoOGDrCgg08dATJKwCWdMDohx+9jT28h2/ueDpfpHC9948nR3+Jf79/OYAk7+h3A3Ckxp3+B9+jGsfp7wbgKhB49A96Id19AEneDYDuh+z6nzH7Ma0Bnf5uAK4CcUd/2xfStANI8gqARjWQ/C+a1R5GyQeQ5BUAlU3gn7OvOo+cPpJXAJTVgKO/6jByAEleAVBQBg79qiPJ0SN5BcCt+8CJX3UqOXckrwAA2MzvAAAUAAAKAAAFAIACAEABAKAAAFAAACgAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgAABQCAAgBAAQCgAABQAAAKAAAFAIACAEABAKAAAFAAACgAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFAAACgAABQCAAgBAAQCgAABQAAAoAAAFIAIABQCAAgBAAQCgAABQAAAoAAAUAAAKAAAFAIACAEABAKAAAFAAACgAABQAAAoAAAUAgAIAQAEAoAAAUAAAKAAAFACAAgBAAQCgAABQAAAoAAAUAAAKAIBZ/gc+2L6J0gPpJwAAAABJRU5ErkJggg==', 'base64'),
  'icon-maskable-512.png': Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAIAAAB7GkOtAAAK+0lEQVR42u3dPU4cWxeGUbfFEMiJOvEAkBwwECRnPQTGwSwsMRACSwzAOXEziBsgObgJrT71s89+14qv5FNbVfupwv4+DsfT+RsAeb4bAYAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAOzixgjae32+/fK/eXj6MAqjyBxFssPxdDaFzMc75LE3CqNAAOz9rGfeKIwCAbD64x54ozAKBMDqj3vgjcIoEACrP+6BNwqj4Ar+GajtX/0PNQqjwBcAhZ63Ii99RmEU+AKw/ROPYRRGgQDY/omHMQqjQABs/8QjGYVRIAC2f+LBjMIoEADbP/F4RmEUCIDtn3hIozAKBMD2TzyqURgFAgCAAHj9jzmwURgFAmD7Jx7bKIwCAQBAALz+xxzeKIwCAQBAALz+x1yCURgFAgCAAHj9j7kQozAKBAAAAQBAAFpq9oE8cjlGYRQIAAACAIAAACAAfbT82eh1F2UURoEAACAAAAgAAAIAgAAAIAAACAAAAgCAAAAgAAACAIAAsIuHpw8XZRRGgQAAIAAACAAAAtBTs5+NjlyOURgFAgCAAAAgAI21+UAevxCjMAoEAAAB8BEQdglGYRQIAAAC4CMg7PBGYRQIAAAC4CMg7NhGYRQIgAbkHtgojAIBAEAAfASEHdUojAIB0IDcQxqFUSAAGpB7PKMwCgRAA3IPZhRGgQBoQO6RjMIoEAANyD2MURgFAqABuccwCqNg0OF4OpvCjF6fbz3kRmEU+ALwKRD9nBuFUeALwKdA+kNuFEaBAMhA9ENuFEaBAMhA9ENuFEaBAChB+hNuFEaBAIiBx9sojAIBAMA/AwUQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAGANN0bQnt/99M/b++OX/8393Yu7IuquSOY3guU+3iGP/SVLPyQG7goEwN6PeOZH9n6zErgrEACrP+WBX3b1T50BdwUCYPWnPPDrrf7pMuCuQACs/pQHfpvVP0UG3BVczj8Dtf2r/6EFt/9ef6i7Al8AVv/+z1uRl74KW7jIp4C7Al8Atn/QMYq8g1c4hrsCAbD9gw5T6icw+x7GXYEA2P5BRyr48/e9juSuQABs/6CD1fzb110O5q5AAGz/oOOV3f7bH89dgQDY/kGHLL79tzykuwIBsP2DjjrF9t/mqO4KBAAAAfD63/3AE73+r31gdwUCYPsHHXu67b/esd0VCAAAAuD1v/vhJ339X+Pw7goEAAAB8Prf/RKmfv1f9hLcFQgAAALg9b/7hTR4/V/qQtwVCAAAAgCAAHTS7AN55HLa/Pxn/HLcFQgAAAIAgAAAIADTa/mz0esuqtlfAIxclLsCAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAEAAABAAAAWBLD08fLurT/d1Lv1Fcd1HuCgQAAAEAQAAAEIAmmv1sdORymv01wMjluCsQAAAEAAAB6KfNB/L4hbT5KdD4hbgrEAAABMBHQMYlNPgIWOoS3BUIAAAC4CMg4/BTfwQse3h3BQIAgAD4CMg49qQfAWsc212BAGhA3IGna8B6B3ZXIAAACICPgIyjTvQRsPZR3RUIgAbEHXKKBmxzSHcFAqABcccr3oAtj+euQAA0IO5gZRuw/cHcFQiABsQdqWAD9jqSuwIB0IC4w5RqwL6HcVcgABoQd4wiDahwDHcF1zkcT2dTmNHr862H/NPb+6OvEHcFvgB8CiQ+57ss4pp/F+2uwBeAT4HQh3ybT4Ep/ucI7goEQAYSH/L1MjDd/yWRuwIBkIHEh3zZDEz9awncFQiAEoQ+4SMlaPOL6d0VCIAYpD/el8Sg2dJ3VyAAAPyffwYKIAAACAAAAgCAAAAgAAAIAAACAIAAACAAAAgAAAIAgAAAIAAACAAAAgDA8m6MoD2/Buufv79+fvnf/Pj9xyiiRpHMbwTLXfohMbhk04VsQKNAAOz9iBKMLLtm688oEACrPyUDy+67qXefUSAAVn9KBtbbd9PtPqNAAKz+lAxss++m2H1GweX8M1Dbv/ofWnDl7fWHGgW+AKz+/bdwkU+BCqunyPuvUeALwPYPOkaRF88KxzAKBMD2DzpMqV2z72GMAgGw/YOOVHDL7HUko0AAbP+gg5XdL9sfzCgQANs/6HjFN8uWxzMKBMD2DzrkFDtlm0MaBQJg+wcddaJtsvZRjQIBAEAAvP53P/B0L5LrHdgoEADbP+jYk26QNY5tFAgAAALg9b/74ad+eVz28EaBAAAgAF7/u19Cg9fGpS7BKBAAAATA63/3C2nzwjh+IUaBAAAgAAAIQCdtfv4zfjnNflYwcjlGgQAAIAAACAAAAjC9Zn8BMHJRLX9MfN1FGQUCAIAAACAAAAgAAAIAgAAAIAAACAAAAgAgAAAIAAACwJbu715c1Kcfv//0G8V1F2UUCAAAAgCAAAAgAE00+2uAkctp9mPikcsxCgQAAAEAQAD6afNToPELafOzgvELMQoEAAAB8BGQcQkNXhiXugSjQAAAEAAfARmHn/q1cdnDGwUCAIAA+AjIOPakL49rHNsoEAANiDvwdBtkvQMbBQIAgAD4CMg46kQvkmsf1SgQAA2IO+QU22SbQxoFAqABcccrvlO2PJ5RIAAaEHewsptl+4MZBQKgAXFHKrhf9jqSUSAAGhB3mFJbZt/DGAUCoAFxxyiyayocwyi4zuF4OpvCjN7eH32FfPr766d9ZxT4AvApELf999o+NVeeUeALwKdAyurf5f13in1nFAiADKSs/m1233T7zigQABlIWf3r7b6p951RIABKELH3l11/zZadUSAAYtB/6Y9swJBNZxQIAEAu/wwUQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAQACMAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABABAAAAQAAAEAQAAAEAAABAAAAQBAAAAQAAAEAAABAEAAANjHf1WZxxOwHCSxAAAAAElFTkSuQmCC', 'base64'),
};
ICONS['apple-touch-icon.png'] = ICONS['icon-192.png'];
/* Page web intégrée (générée depuis web/index.html par build.sh) */
const EMBEDDED_HTML = "<!doctype html>\n<html lang=\"fr\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, viewport-fit=cover\">\n<meta name=\"theme-color\" content=\"#2563eb\">\n<meta name=\"apple-mobile-web-app-capable\" content=\"yes\">\n<meta name=\"apple-mobile-web-app-title\" content=\"Arène\">\n<title>Arène des jeux</title>\n<link rel=\"manifest\" href=\"/manifest.webmanifest\">\n<link rel=\"icon\" type=\"image/png\" href=\"/icons/icon-192.png\">\n<link rel=\"apple-touch-icon\" href=\"/apple-touch-icon.png\">\n<style>\n:root{\n  --bg:#eef3fb; --card:#ffffff; --soft:#f3f7fe; --line:#d6e0f0; --text:#0f1f3d; --muted:#586a88;\n  --primary:#1d5cf0; --primary-d:#1648c4; --on-primary:#ffffff; --primary-soft:#e3ecff;\n  --good:#12a150; --bad:#e03131; --warn:#f59f00;\n  --red:#ef4444; --yellow:#facc15; --blue:#2563eb;\n  --sq-light:#e6eeff; --sq-dark:#5b8cf5; --radius:16px;\n  --shadow:0 2px 6px rgba(20,50,110,.08),0 10px 24px rgba(20,50,110,.08);\n}\n*{box-sizing:border-box}\n[hidden]{display:none!important}\nhtml,body{margin:0;min-height:100%}\nbody{background:var(--bg);color:var(--text);font:16px/1.45 system-ui,-apple-system,\"Segoe UI\",Roboto,\"Helvetica Neue\",sans-serif;-webkit-tap-highlight-color:transparent}\nh1,h2,h3{margin:0 0 .5rem;line-height:1.2}\nh1{font-size:1.8rem}h2{font-size:1.1rem}\n.muted{color:var(--muted)}.small{font-size:.88rem}\nbutton{font:inherit}\n\n.topbar{display:flex;align-items:center;justify-content:space-between;gap:.6rem;padding:.65rem 1rem;padding-top:calc(.65rem + env(safe-area-inset-top,0px));background:linear-gradient(135deg,#1d5cf0,#3b82f6);color:#fff;position:sticky;top:0;z-index:5;box-shadow:0 2px 10px rgba(29,92,240,.35)}\n.brand{font-weight:800;font-size:1.15rem;letter-spacing:.2px;display:flex;align-items:center;gap:.5rem}\n.brand{white-space:nowrap}\n@media(max-width:520px){.brand .bt{display:none}.who{max-width:none;flex:1}.topbar-right{flex:1;justify-content:flex-end}}\n.brand .logo{width:1.7rem;height:1.7rem;border-radius:8px;background:#fff;display:grid;place-items:center;font-size:1.05rem}\n.topbar-right{display:flex;align-items:center;gap:.5rem;min-width:0}\n.who{font-weight:600;font-size:.95rem;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:9rem}\nmain{max-width:980px;margin:0 auto;padding:1rem;padding-left:max(1rem,env(safe-area-inset-left,0px));padding-right:max(1rem,env(safe-area-inset-right,0px));padding-bottom:calc(1.5rem + env(safe-area-inset-bottom,0px))}\n.card{background:var(--card);border:1px solid var(--line);border-radius:var(--radius);padding:1.1rem;margin-bottom:1rem;box-shadow:var(--shadow)}\n.row{display:flex;align-items:center;gap:.6rem}.between{justify-content:space-between}\n\n.btn{appearance:none;border:1px solid var(--line);background:#fff;color:var(--text);padding:.62rem 1rem;border-radius:12px;font-weight:700;cursor:pointer;transition:transform .08s,background .15s,border-color .15s,box-shadow .15s}\n.btn:hover{border-color:var(--primary)}\n.btn:active{transform:translateY(1px)}\n.btn:disabled{opacity:.55;cursor:not-allowed}\n.btn.primary{background:var(--primary);color:var(--on-primary);border-color:var(--primary);box-shadow:0 4px 12px rgba(29,92,240,.3)}\n.btn.primary:hover{background:var(--primary-d)}\n.btn.good{background:var(--good);color:#fff;border-color:var(--good)}\n.btn.danger{color:var(--bad);border-color:#f3c0c0}\n.btn.light{background:rgba(255,255,255,.18);color:#fff;border-color:rgba(255,255,255,.45)}\n.btn.small{padding:.35rem .7rem;font-size:.88rem;border-radius:10px}\n:focus-visible{outline:3px solid #ffb703;outline-offset:2px}\n\n/* Connexion */\n.auth-wrap{max-width:440px;margin:3vh auto 0}\n.hero{text-align:center;margin-bottom:1rem}\n.hero .logo-big{width:4.2rem;height:4.2rem;border-radius:20px;margin:0 auto .6rem;background:linear-gradient(135deg,#1d5cf0,#3b82f6);display:grid;place-items:center;font-size:2.2rem;box-shadow:0 8px 20px rgba(29,92,240,.35)}\n.tabs{display:flex;gap:.4rem;margin:1rem 0;background:var(--soft);padding:.3rem;border-radius:12px}\n.tab{flex:1;border:0;background:transparent;color:var(--muted);padding:.55rem;border-radius:9px;font-weight:700;cursor:pointer}\n.tab.active{background:#fff;color:var(--primary);box-shadow:0 1px 4px rgba(20,50,110,.15)}\n.form{display:grid;gap:.8rem}\n.form label,.form .label{display:grid;gap:.3rem;font-size:.92rem;color:var(--muted);font-weight:600}\ninput[type=text],input[type=email],input[type=password],input[type=search]{width:100%;padding:.7rem .8rem;border-radius:12px;border:1px solid var(--line);background:#fff;color:var(--text);font:inherit}\ninput:focus{outline:3px solid var(--primary-soft);border-color:var(--primary)}\n.err{color:var(--bad);font-size:.85rem;font-weight:600}\n.warnbox{background:#fff7e0;border:1px solid #ffd666;color:#7a5200;border-radius:12px;padding:.7rem .85rem;font-size:.88rem;margin-bottom:.8rem}\n.avatars{display:flex;flex-wrap:wrap;gap:.4rem}\n.avatar-opt{width:2.6rem;height:2.6rem;border-radius:12px;border:2px solid transparent;background:var(--soft);font-size:1.4rem;cursor:pointer;line-height:1}\n.avatar-opt.selected{border-color:var(--primary);background:var(--primary-soft)}\n\n/* Salon */\n.lobby-grid{display:grid;grid-template-columns:1fr 1.1fr;gap:1rem;align-items:start}\n@media(max-width:760px){.lobby-grid{grid-template-columns:1fr}}\n.me-head{display:flex;align-items:center;gap:.8rem}\n.big-avatar{font-size:2.2rem;background:var(--primary-soft);border-radius:18px;width:3.6rem;height:3.6rem;display:grid;place-items:center;border:0;cursor:pointer}\n.me-name{font-size:1.2rem;font-weight:800}\n.stats{width:100%;border-collapse:collapse;margin-top:.9rem;font-size:.88rem}\n.stats th,.stats td{text-align:left;padding:.4rem .3rem;border-bottom:1px solid var(--line)}\n.stats thead th{color:var(--muted);font-weight:700;font-size:.78rem}\n.stats td{font-variant-numeric:tabular-nums;white-space:nowrap}\n.pill{background:var(--primary-soft);color:var(--primary);border-radius:999px;padding:.15rem .65rem;font-size:.82rem;font-weight:700}\n.gamegrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(8.2rem,1fr));gap:.5rem;margin:.6rem 0}\n.gbtn{border:2px solid var(--line);background:#fff;border-radius:14px;padding:.6rem .4rem;font-weight:700;cursor:pointer;display:grid;gap:.15rem;justify-items:center;text-align:center;font-size:.9rem}\n.gbtn .ic{font-size:1.5rem;line-height:1}\n.gbtn[aria-pressed=true]{border-color:var(--primary);background:var(--primary-soft);color:var(--primary-d)}\n.gbtn:hover{border-color:var(--primary)}\n.levels{display:grid;grid-template-columns:repeat(3,1fr);gap:.5rem}\n.level{display:grid;gap:.1rem;padding:.7rem .4rem;border-radius:12px;border:0;background:var(--primary);color:#fff;cursor:pointer;text-align:center;box-shadow:0 4px 10px rgba(29,92,240,.25)}\n.level:nth-child(2){background:#7c3aed;box-shadow:0 4px 10px rgba(124,58,237,.25)}\n.level:nth-child(3){background:#e8590c;box-shadow:0 4px 10px rgba(232,89,12,.25)}\n.level strong{font-size:1rem}.level span{font-size:.78rem;opacity:.9}\n.players{list-style:none;margin:.8rem 0 0;padding:0;display:grid;gap:.5rem;max-height:55vh;overflow:auto}\n.player{display:flex;align-items:center;gap:.6rem;padding:.55rem .65rem;border-radius:12px;background:var(--soft);border:1px solid var(--line)}\n.player .av{font-size:1.5rem}\n.player .nm{font-weight:700;flex:1;min-width:0;overflow-wrap:anywhere}\n.linkbtn{background:none;border:0;color:var(--primary);font-weight:700;cursor:pointer;padding:0;text-decoration:underline}\n\n/* Partie */\n.game-card{max-width:640px;margin:0 auto}\n.game-title{display:flex;align-items:center;justify-content:space-between;gap:.5rem;margin-bottom:.6rem}\n.game-head{display:grid;grid-template-columns:minmax(0,1fr) auto minmax(0,1fr);align-items:center;gap:.4rem;margin-bottom:.7rem}\n.gp{display:flex;align-items:center;gap:.5rem;padding:.45rem .55rem;border-radius:12px;border:2px solid transparent;background:var(--soft);min-width:0}\n.gp.right{justify-content:flex-end;text-align:right;flex-direction:row-reverse}\n.gp.active{border-color:var(--primary);background:var(--primary-soft)}\n.gp .av{font-size:1.5rem}\n.gp .info{min-width:0}\n.gp .nm{font-weight:800;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:.95rem}\n.gp .sub{font-size:.75rem;color:var(--muted)}\n.token{width:.85rem;height:.85rem;border-radius:50%;display:inline-block;vertical-align:middle;border:1px solid rgba(0,0,0,.25)}\n.token.t0{background:var(--red)}.token.t1{background:var(--yellow)}.token.white{background:#fff}.token.black{background:#1f2937}\n.vs{color:var(--muted);font-weight:800;font-size:.85rem}\n.status{text-align:center;min-height:1.7rem;font-weight:800;margin-bottom:.6rem}\n.status .timer{color:var(--muted);font-weight:600;margin-left:.4rem;font-variant-numeric:tabular-nums}\n.status .timer.low{color:var(--bad)}\n.alert{color:var(--bad)}\n\n.board4{display:grid;grid-template-columns:repeat(7,1fr);gap:6px;background:var(--blue);padding:8px;border-radius:16px;max-width:460px;margin:0 auto;box-shadow:0 8px 0 #1648c4}\n.colbtn{display:grid;gap:6px;padding:0;border:0;background:transparent;cursor:pointer;border-radius:10px}\n.colbtn:disabled{cursor:default}\n.colbtn.can:hover{background:rgba(255,255,255,.2)}\n.cell{aspect-ratio:1;border-radius:50%;background:#eaf1ff;box-shadow:inset 0 3px 5px rgba(0,0,0,.25)}\n.cell.p1{background:var(--red);box-shadow:inset 0 -4px 0 rgba(0,0,0,.2)}\n.cell.p2{background:var(--yellow);box-shadow:inset 0 -4px 0 rgba(0,0,0,.15)}\n.cell.last{outline:3px solid #fff;outline-offset:-3px}\n.cell.win{animation:pulse .8s infinite alternate;outline:4px solid #fff;outline-offset:-4px}\n@keyframes pulse{to{transform:scale(.88)}}\n\n.rps-scores{display:flex;justify-content:center;align-items:baseline;gap:1rem;font-size:2.4rem;font-weight:900;font-variant-numeric:tabular-nums;margin:.2rem 0 .8rem}\n.rps-scores small{font-size:.9rem;color:var(--muted);font-weight:600}\n.rps-reveal{display:flex;justify-content:center;align-items:center;gap:1.4rem;font-size:3.4rem;min-height:5rem;margin-bottom:.4rem}\n.rps-reveal .who2{display:grid;text-align:center;font-size:.8rem;color:var(--muted)}\n.rps-reveal .win{filter:drop-shadow(0 0 10px var(--good));transform:scale(1.12)}\n.rps-choices{display:grid;grid-template-columns:repeat(3,1fr);gap:.6rem}\n.rps-btn{padding:1rem .4rem;border-radius:16px;border:2px solid var(--line);background:#fff;color:var(--text);font-weight:700;cursor:pointer;display:grid;gap:.3rem;justify-items:center}\n.rps-btn .em{font-size:2.6rem;line-height:1}\n.rps-btn:hover:not(:disabled){border-color:var(--primary)}\n.rps-btn.chosen{border-color:var(--good);background:#e6f8ee}\n.rps-btn:disabled{cursor:default;opacity:.75}\n\n/* Échecs et dames */\n.chess,.draughts{display:grid;margin:0 auto;border:3px solid #173a8a;border-radius:8px;overflow:hidden;width:100%;max-width:520px;aspect-ratio:1;box-shadow:var(--shadow)}\n.chess{grid-template-columns:repeat(8,minmax(0,1fr));grid-template-rows:repeat(8,minmax(0,1fr))}.draughts{grid-template-columns:repeat(10,minmax(0,1fr));grid-template-rows:repeat(10,minmax(0,1fr))}\n.sq{position:relative;border:0;padding:0;margin:0;display:grid;place-items:center;cursor:default;background:var(--sq-light);font:inherit;min-width:0;min-height:0;overflow:hidden}\n.sq.dark{background:var(--sq-dark)}\n.sq.last{background:#fbe88a}.sq.dark.last{background:#e3bc2f}\n.sq.sel{background:#ffd43b}.sq.dark.sel{background:#f5a400}\n.sq.check{background:#ff8a80}.sq.dark.check{background:#e53935}\n.sq.clickable{cursor:pointer}\n.sq.tgt::after{content:\"\";position:absolute;width:30%;height:30%;border-radius:50%;background:rgba(15,31,61,.35)}\n.sq.tgt.cap::after{width:88%;height:88%;background:transparent;border:5px solid rgba(15,31,61,.4)}\n.pc{font-size:min(8.6vw,3rem);line-height:1;z-index:1;user-select:none}\n.pc.w{color:#fff;text-shadow:0 0 2px #0b1b3f,0 0 2px #0b1b3f,0 1px 3px rgba(0,0,0,.6)}\n.pc.b{color:#101a33;text-shadow:0 0 1px rgba(255,255,255,.7)}\n.dm{width:78%;aspect-ratio:1;border-radius:50%;z-index:1;display:grid;place-items:center;font-size:min(4vw,1.4rem);box-shadow:inset 0 -4px 0 rgba(0,0,0,.25),0 2px 4px rgba(0,0,0,.35)}\n.dm.w{background:#fff;color:#c28a00;border:2px solid #cdd6ea}\n.dm.b{background:#1b2540;color:#ffd43b;border:2px solid #0b1224}\n\n/* Ludo */\n.ludo{position:relative;display:grid;grid-template-columns:repeat(15,1fr);grid-template-rows:repeat(15,1fr);aspect-ratio:1;width:100%;max-width:540px;margin:0 auto;border:3px solid #173a8a;border-radius:10px;overflow:hidden;background:#fff}\n.yard{border:0;display:grid;place-items:center}\n.yard.y0{background:#fecaca}.yard.y1{background:#fef08a}.yard.yx{background:#e8edf6}\n.yard::before{content:\"\";width:62%;height:62%;background:rgba(255,255,255,.8);border-radius:14px}\n.tk{background:#fff;border:1px solid #cfd9ec;display:grid;place-items:center;font-size:min(2.6vw,.9rem);color:#7a8aa8}\n.tk.s0{background:#fca5a5}.tk.s1{background:#fde047}\n.hc0{background:#fca5a5;border:1px solid #f08a8a}.hc1{background:#fde047;border:1px solid #e8c800}\n.centerbox{background:conic-gradient(from 45deg,#fecaca 0 25%,#fde68a 25% 50%,#fecaca 50% 75%,#fde68a 75% 100%);border:1px solid #cfd9ec;display:grid;place-items:center;font-size:min(5vw,1.6rem)}\n.slot{border-radius:50%;background:rgba(255,255,255,.95);width:78%;height:78%;align-self:center;justify-self:center;box-shadow:inset 0 2px 4px rgba(0,0,0,.2)}\n.pawn{align-self:center;justify-self:center;width:84%;aspect-ratio:1;border-radius:50%;border:2px solid #fff;padding:0;z-index:2;cursor:default;display:grid;place-items:center;font-weight:900;font-size:min(3vw,.95rem);color:#fff;box-shadow:0 2px 4px rgba(0,0,0,.45);text-shadow:0 1px 1px rgba(0,0,0,.5)}\n.pawn.p0{background:#dc2626}.pawn.p1{background:#d99a00}\n.pawn.can{cursor:pointer;animation:halo 1s infinite;box-shadow:0 0 0 3px #1d5cf0,0 0 0 3px rgba(29,92,240,.55)}\n@keyframes halo{to{box-shadow:0 0 0 3px #1d5cf0,0 0 0 11px rgba(29,92,240,0)}}\n.dice-zone{display:flex;align-items:center;justify-content:center;gap:1rem;margin:.9rem 0 .2rem;flex-wrap:wrap}\n.die{font-size:3.6rem;line-height:1;width:5rem;height:5rem;display:grid;place-items:center;background:#fff;border:2px solid var(--line);border-radius:16px;box-shadow:var(--shadow)}\n.die.rolling{animation:spin .5s linear}\n@keyframes spin{from{transform:rotate(0)}to{transform:rotate(360deg)}}\n.pawnpick{display:flex;gap:.5rem;justify-content:center;flex-wrap:wrap;margin-top:.6rem}\n.legend{display:flex;gap:1rem;justify-content:center;font-size:.8rem;color:var(--muted);margin-top:.5rem;flex-wrap:wrap}\n\n.banner{margin:1rem 0 .2rem;padding:.9rem;border-radius:14px;text-align:center;font-weight:800;font-size:1.15rem;background:var(--soft)}\n.banner.win{background:#e0f7ea;color:#0b7a3b}.banner.lose{background:#fde8e8;color:#b42323}\n.game-actions{display:flex;flex-wrap:wrap;gap:.6rem;justify-content:center;margin-top:.9rem}\n.notice{text-align:center;color:var(--muted);font-size:.88rem;margin-top:.6rem}\n\n.overlay{position:fixed;inset:0;background:rgba(10,25,60,.55);display:grid;place-items:center;z-index:20;padding:1rem}\n.modal{background:#fff;border-radius:20px;padding:1.3rem;max-width:400px;width:100%;max-height:88vh;overflow:auto;box-shadow:0 20px 50px rgba(0,0,0,.3)}\n.modal.center{text-align:center}\n.modal .big{font-size:3rem}\n.modal .actions{display:flex;gap:.6rem;justify-content:center;margin-top:1rem;flex-wrap:wrap}\n.modal ul.rules{margin:.5rem 0 0;padding-left:1.1rem;display:grid;gap:.35rem;font-size:.95rem}\n.bar{height:6px;border-radius:6px;background:var(--soft);overflow:hidden;margin-top:.9rem}\n.bar>i{display:block;height:100%;width:100%;background:var(--primary);transform-origin:left}\n.promo{display:flex;gap:.5rem;justify-content:center;margin-top:.8rem}\n.promo button{width:3.6rem;height:3.6rem;font-size:2.2rem;border-radius:12px;border:2px solid var(--line);background:var(--sq-light);cursor:pointer}\n.promo button:hover{border-color:var(--primary)}\n.picklist{display:grid;gap:.5rem;margin-top:.8rem}\n.picklist .btn{display:flex;align-items:center;gap:.7rem;text-align:left}\n\n.toasts{position:fixed;bottom:calc(5.2rem + env(safe-area-inset-bottom,0px));left:50%;transform:translateX(-50%);display:grid;gap:.5rem;z-index:30;width:min(92vw,420px)}\n.ingame .toasts{bottom:calc(1rem + env(safe-area-inset-bottom,0px))}\n.toast{background:#10224a;color:#fff;padding:.7rem 1rem;border-radius:12px;font-weight:600;box-shadow:0 6px 20px rgba(0,0,0,.3)}\n.toast.error{background:var(--bad)}\n\n/* Messagerie */\n.iconbtn{position:relative;appearance:none;border:1px solid rgba(255,255,255,.45);background:rgba(255,255,255,.18);color:#fff;border-radius:10px;width:2.3rem;height:2.1rem;font-size:1.05rem;cursor:pointer;line-height:1}\n.badge{position:absolute;top:-.45rem;right:-.45rem;min-width:1.15rem;height:1.15rem;padding:0 .25rem;border-radius:999px;background:#ff3b3b;color:#fff;font-size:.72rem;font-weight:800;display:grid;place-items:center;border:2px solid #2a6af2}\n.chat-card{max-width:720px;margin:0 auto;padding:0;overflow:hidden;display:flex;flex-direction:column}\n.chat-head{display:flex;align-items:center;gap:.6rem;padding:.7rem .9rem;border-bottom:1px solid var(--line);background:var(--soft)}\n.chat-head h2{margin:0;flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.chat-head .btn{flex:none}\n.chat-body{padding:.9rem}\n.sec-title{font-size:.78rem;font-weight:800;color:var(--muted);text-transform:uppercase;letter-spacing:.04em;margin:.9rem 0 .4rem}\n.conv{display:flex;align-items:center;gap:.65rem;width:100%;text-align:left;background:#fff;border:1px solid var(--line);border-radius:14px;padding:.6rem .7rem;margin-bottom:.45rem;cursor:pointer;font:inherit;color:inherit}\n.conv:hover{border-color:var(--primary)}\n.conv .av{font-size:1.6rem;flex:none}\n.conv .mid{flex:1;min-width:0}\n.conv .nm{font-weight:800;display:flex;gap:.4rem;align-items:center}\n.conv .pv{color:var(--muted);font-size:.86rem;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.conv .un{background:var(--primary);color:#fff;border-radius:999px;font-size:.75rem;font-weight:800;min-width:1.35rem;height:1.35rem;display:grid;place-items:center;padding:0 .35rem;flex:none}\n.dot{width:.6rem;height:.6rem;border-radius:50%;background:#c5cfe2;display:inline-block;flex:none}.dot.on{background:var(--good)}\n.msgs{height:min(62dvh,560px);min-height:260px;overflow-y:auto;padding:.8rem;display:flex;flex-direction:column;gap:.45rem;background:linear-gradient(#f7faff,#eef3fb)}\n.msg{display:flex;flex-direction:column;align-items:flex-start;max-width:86%}\n.msg.mine{align-self:flex-end;align-items:flex-end}\n.msg-from{background:none;border:0;padding:0 .3rem .1rem;font-size:.78rem;font-weight:800;color:var(--primary);cursor:pointer}\n.bubble{background:#fff;border:1px solid var(--line);border-radius:16px 16px 16px 4px;padding:.45rem .65rem;box-shadow:0 1px 2px rgba(20,50,110,.08);max-width:100%;min-width:0}\n.msg.mine .bubble{background:var(--primary);border-color:var(--primary);color:#fff;border-radius:16px 16px 4px 16px}\n.bubble .txt{white-space:pre-wrap;overflow-wrap:anywhere}\n.bubble img,.bubble video{display:block;max-width:100%;max-height:300px;border-radius:10px;margin-bottom:.3rem;background:#0b1224}\n.bubble img{cursor:zoom-in}\n.bubble .gone{font-size:.86rem;opacity:.75;font-style:italic}\n.bubble .meta{display:flex;gap:.5rem;justify-content:flex-end;align-items:center;font-size:.7rem;opacity:.7;margin-top:.1rem}\n.bubble .del{background:none;border:0;color:inherit;cursor:pointer;padding:0;font-size:.8rem}\n.empty-chat{margin:auto;color:var(--muted);text-align:center;font-size:.92rem;padding:1rem}\n.composer{border-top:1px solid var(--line);padding:.55rem .6rem;background:#fff}\n.crow{display:flex;gap:.45rem;align-items:center}\n.crow input[type=text]{flex:1;min-width:0}\n.sq-btn{flex:none;width:2.6rem;height:2.6rem;border-radius:12px;border:1px solid var(--line);background:var(--soft);font-size:1.15rem;cursor:pointer;display:grid;place-items:center}\n.sq-btn.send{background:var(--primary);border-color:var(--primary);color:#fff}\n.sq-btn.rec{background:#fde8e8;border-color:var(--bad);color:var(--bad);animation:blink 1s infinite}\n@keyframes blink{50%{opacity:.55}}\n.chip{display:flex;align-items:center;gap:.5rem;background:var(--primary-soft);border-radius:10px;padding:.35rem .5rem;margin-bottom:.45rem;font-size:.86rem}\n.chip img{width:2.6rem;height:2.6rem;object-fit:cover;border-radius:8px}\n.chip .nm{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.modal.wide{max-width:min(96vw,900px);padding:.6rem;text-align:center}\n.modal.wide img{max-width:100%;max-height:78dvh;border-radius:12px}\n.gc{max-width:640px;margin:0 auto;padding:0;overflow:hidden}\n.gc .chat-head{padding:.5rem .8rem}\n.gc .chat-head h2{font-size:1rem}\n.gc .msgs{height:11rem;min-height:0}\n.gc audio{display:block;max-width:100%;height:2.4rem}\n.rule-note{font-size:.8rem;color:var(--muted);margin:.4rem 0 0}\n\n/* ===== Nouvelle interface : onglets, accueil, cartes de jeux, amis, championnats ===== */\n:root{--bg:#f2f4ff;--primary:#3552ff;--primary-d:#2a3fd6;--primary-soft:#e6eaff;--grad:linear-gradient(135deg,#4a2ff0 0%,#2f6bff 55%,#22b8ff 100%)}\nbody{background:radial-gradient(1200px 500px at 50% -120px,#dfe5ff 0,transparent 70%),var(--bg);background-attachment:fixed}\n.topbar{background:var(--grad);box-shadow:0 4px 18px rgba(53,82,255,.35)}\n.meBtn{display:flex;align-items:center;gap:.45rem;background:rgba(255,255,255,.18);border:1px solid rgba(255,255,255,.45);border-radius:999px;color:#fff;padding:.2rem .7rem .2rem .25rem;cursor:pointer;font-weight:700;min-width:0}\n.meBtn .av{width:1.9rem;height:1.9rem;border-radius:50%;background:#fff;display:grid;place-items:center;font-size:1.15rem}\nmain{padding-bottom:calc(6rem + env(safe-area-inset-bottom,0px))}\nbody.ingame main{padding-bottom:calc(1.5rem + env(safe-area-inset-bottom,0px))}\n.tabbar{position:fixed;left:0;right:0;bottom:0;z-index:8;display:flex;justify-content:center;padding:.4rem max(.6rem,env(safe-area-inset-right,0px)) calc(.4rem + env(safe-area-inset-bottom,0px)) max(.6rem,env(safe-area-inset-left,0px));background:rgba(255,255,255,.94);backdrop-filter:blur(10px);border-top:1px solid var(--line);box-shadow:0 -6px 24px rgba(40,60,160,.12)}\n.tabbar .inner{display:grid;grid-template-columns:repeat(5,1fr);gap:.2rem;width:100%;max-width:620px}\n.tabbtn{position:relative;appearance:none;border:0;background:none;color:var(--muted);display:grid;justify-items:center;gap:.1rem;padding:.35rem .1rem;border-radius:14px;cursor:pointer;font-size:.7rem;font-weight:700}\n.tabbtn .ti{font-size:1.45rem;line-height:1;transition:transform .15s}\n.tabbtn.active{color:var(--primary);background:var(--primary-soft)}\n.tabbtn.active .ti{transform:translateY(-2px) scale(1.12)}\n.tabbtn .badge{top:.05rem;right:calc(50% - 1.5rem);border-color:#fff}\n.page-title{display:flex;align-items:center;justify-content:space-between;gap:.6rem;margin:.2rem 0 .8rem}\n.page-title h1{font-size:1.5rem;margin:0}\n.hero2{position:relative;overflow:hidden;border-radius:22px;padding:1.2rem 1.1rem 1.1rem;color:#fff;background:var(--grad);box-shadow:0 14px 32px rgba(53,82,255,.35);margin-bottom:1.2rem}\n.hero2::before,.hero2::after{content:\"\";position:absolute;border-radius:50%;background:rgba(255,255,255,.12)}\n.hero2::before{width:11rem;height:11rem;right:-3rem;top:-4rem}.hero2::after{width:7rem;height:7rem;right:3.5rem;bottom:-4rem;background:rgba(255,255,255,.09)}\n.hero2 h1{color:#fff;font-size:1.55rem;margin:0 0 .15rem;position:relative}\n.hero2 p{margin:0;opacity:.92;position:relative}\n.chips{display:flex;flex-wrap:wrap;gap:.45rem;margin-top:.85rem;position:relative}\n.chip2{background:rgba(255,255,255,.2);border:1px solid rgba(255,255,255,.35);border-radius:999px;padding:.28rem .75rem;font-weight:800;font-size:.86rem}\n.sec-h{display:flex;align-items:baseline;justify-content:space-between;margin:1.2rem .1rem .6rem}\n.sec-h h2{font-size:1.15rem;margin:0}\n.games-grid{display:grid;grid-template-columns:1fr 1fr;gap:.8rem}\n@media(min-width:760px){.games-grid{grid-template-columns:repeat(3,1fr);gap:1rem}}\n.gcard{position:relative;overflow:hidden;appearance:none;border:0;border-radius:22px;padding:1rem .95rem .9rem;min-height:11.5rem;color:#fff;text-align:left;cursor:pointer;display:flex;flex-direction:column;justify-content:flex-end;box-shadow:0 12px 26px rgba(20,30,90,.28);transition:transform .18s,box-shadow .18s}\n.gcard:hover{transform:translateY(-4px) rotate(-.4deg);box-shadow:0 18px 34px rgba(20,30,90,.34)}\n.gcard:active{transform:scale(.97)}\n.gcard.wide{grid-column:1/-1;min-height:9.5rem}\n@media(min-width:760px){.gcard.wide{grid-column:auto;min-height:11.5rem}}\n.gcard .wm{position:absolute;right:-.8rem;top:-1rem;font-size:8.2rem;line-height:1;opacity:.22;transform:rotate(14deg);pointer-events:none;filter:saturate(1.3)}\n.gcard .fg{position:absolute;left:.9rem;top:.8rem;font-size:3rem;line-height:1;filter:drop-shadow(0 6px 6px rgba(0,0,0,.3));animation:floaty 3.6s ease-in-out infinite}\n.gcard:nth-child(2n) .fg{animation-delay:-1.2s}.gcard:nth-child(3n) .fg{animation-delay:-2.2s}\n@keyframes floaty{50%{transform:translateY(-6px) rotate(-4deg)}}\n.gcard::after{content:\"\";position:absolute;inset:0;background:linear-gradient(115deg,transparent 40%,rgba(255,255,255,.28) 50%,transparent 60%);transform:translateX(-120%);transition:transform .6s}\n.gcard:hover::after{transform:translateX(120%)}\n.gcard .gn{font-size:1.2rem;font-weight:900;line-height:1.15;text-shadow:0 2px 6px rgba(0,0,0,.25);position:relative}\n.gcard .gt{font-size:.8rem;opacity:.95;margin:.15rem 0 .55rem;position:relative}\n.gcard .go{align-self:flex-start;background:rgba(255,255,255,.95);color:#1a2350;border-radius:999px;padding:.3rem .85rem;font-weight:900;font-size:.82rem;position:relative}\n.th-p4{background:linear-gradient(140deg,#1d4ed8,#06b6d4)}\n.th-rps{background:linear-gradient(140deg,#f97316,#ec4899)}\n.th-dames{background:linear-gradient(140deg,#7c3aed,#4338ca)}\n.th-echecs{background:linear-gradient(140deg,#0f766e,#22c55e)}\n.th-ludo{background:linear-gradient(140deg,#ef4444,#f59e0b)}\n.sheet-head{margin:-1.3rem -1.3rem 1rem;padding:1.2rem 1.3rem;color:#fff;border-radius:20px 20px 0 0;display:flex;align-items:center;gap:.8rem}\n.sheet-head .ic{font-size:2.6rem;line-height:1}\n.sheet-head h2{margin:0;font-size:1.3rem;color:#fff}\n.sheet-head p{margin:0;opacity:.9;font-size:.88rem}\n.lv3{display:grid;grid-template-columns:repeat(3,1fr);gap:.5rem}\n.seg{display:flex;gap:.3rem;background:#fff;border:1px solid var(--line);border-radius:14px;padding:.25rem;margin-bottom:.8rem;box-shadow:var(--shadow)}\n.seg button{flex:1;position:relative;border:0;background:none;padding:.5rem .3rem;border-radius:10px;font-weight:800;color:var(--muted);cursor:pointer;font-size:.9rem}\n.seg button.on{background:var(--primary);color:#fff;box-shadow:0 4px 10px rgba(53,82,255,.3)}\n.seg .badge{top:-.3rem;right:.2rem;border-color:#fff}\n.prow{display:flex;align-items:center;gap:.65rem;padding:.6rem .7rem;border-radius:16px;background:#fff;border:1px solid var(--line);margin-bottom:.5rem;box-shadow:0 1px 3px rgba(20,50,110,.06)}\n.prow.dim{opacity:.7}\n.prow .av{position:relative;font-size:1.7rem;width:2.8rem;height:2.8rem;border-radius:50%;background:var(--primary-soft);display:grid;place-items:center;flex:none}\n.prow .pd{position:absolute;right:-1px;bottom:-1px;width:.8rem;height:.8rem;border-radius:50%;border:2px solid #fff;background:#c5cfe2}\n.pd.free{background:var(--good)!important}.pd.playing,.pd.invite{background:var(--warn)!important}\n.prow .mid{flex:1;min-width:0}\n.prow .nm{font-weight:800;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.prow .st{font-size:.78rem;color:var(--muted)}\n.prow .acts{display:flex;gap:.35rem;flex:none;flex-wrap:wrap;justify-content:flex-end}\n.btn.icon{padding:.35rem .55rem;min-width:2.1rem}\n.pillbtn{border:0;border-radius:999px;padding:.3rem .7rem;font-weight:800;font-size:.8rem;background:var(--soft);color:var(--muted)}\n.empty-box{text-align:center;color:var(--muted);padding:1.5rem 1rem;background:#fff;border:1px dashed var(--line);border-radius:16px}\n.empty-box .big{font-size:2.4rem}\n.ccard{display:flex;gap:.8rem;align-items:center;width:100%;text-align:left;background:#fff;border:1px solid var(--line);border-radius:18px;padding:.8rem;margin-bottom:.6rem;cursor:pointer;color:inherit;font:inherit;box-shadow:var(--shadow)}\n.ccard:hover{border-color:var(--primary)}\n.ccard .cic{width:3.2rem;height:3.2rem;border-radius:16px;display:grid;place-items:center;font-size:1.7rem;color:#fff;flex:none}\n.ccard .mid{flex:1;min-width:0}\n.ccard .cn{font-weight:900;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.ccard .cs{font-size:.8rem;color:var(--muted)}\n.pill2{display:inline-block;border-radius:999px;padding:.12rem .6rem;font-size:.72rem;font-weight:900}\n.pill2.open{background:#dcfce7;color:#166534}.pill2.running{background:#dbeafe;color:#1e40af}.pill2.finished{background:#f1f5f9;color:#475569}\n.mini-bar{height:6px;border-radius:6px;background:var(--soft);overflow:hidden;margin-top:.35rem}.mini-bar i{display:block;height:100%;background:var(--grad)}\n.stand{width:100%;border-collapse:collapse;font-size:.9rem}\n.stand th{font-size:.72rem;color:var(--muted);text-align:center;padding:.3rem .2rem;font-weight:800}\n.stand td{padding:.45rem .2rem;text-align:center;border-top:1px solid var(--line);font-variant-numeric:tabular-nums}\n.stand td.pl{text-align:left;font-weight:800;max-width:8.5rem;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.stand td.pts{font-weight:900;color:var(--primary)}\n.stand tr.me td{background:var(--primary-soft)}\n.stand td.rk{font-weight:900;width:2rem}\n.podium{display:grid;grid-template-columns:1fr 1fr 1fr;gap:.5rem;align-items:end;margin:.4rem 0 1rem;text-align:center}\n.podium .pc2{border-radius:16px 16px 6px 6px;padding:.6rem .3rem;color:#fff;font-weight:900;display:grid;gap:.1rem;justify-items:center}\n.podium .pc2 .av{font-size:1.8rem}.podium .pc2 .nm{font-size:.82rem;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}\n.podium .p1{background:linear-gradient(#f59e0b,#d97706);min-height:7.2rem}.podium .p2{background:linear-gradient(#94a3b8,#64748b);min-height:6rem}.podium .p3{background:linear-gradient(#c2763d,#9a5424);min-height:5.2rem}\n.rule-pill{background:#fff8e1;border:1px solid #ffe08a;color:#7a5a00;border-radius:12px;padding:.5rem .7rem;font-size:.82rem;font-weight:700;margin-bottom:.8rem}\n.field{display:grid;gap:.3rem;margin-top:.7rem;font-weight:700;font-size:.9rem;color:var(--muted)}\n.pickrow{display:flex;gap:.4rem;flex-wrap:wrap}\n.pickrow button{border:2px solid var(--line);background:#fff;border-radius:12px;padding:.45rem .7rem;font-weight:800;cursor:pointer}\n.pickrow button.on{border-color:var(--primary);background:var(--primary-soft);color:var(--primary-d)}\n.chk{display:flex;align-items:center;gap:.6rem;padding:.45rem .5rem;border-radius:12px;background:var(--soft);margin-top:.4rem;font-weight:700}\n.chk input{width:1.15rem;height:1.15rem}\n.sysmsg{align-self:center;background:#e8ecfa;color:var(--muted);border-radius:999px;padding:.2rem .8rem;font-size:.78rem;font-weight:700;text-align:center;max-width:90%}\n.gbanner{display:flex;align-items:center;gap:.5rem;justify-content:center;background:linear-gradient(90deg,#fff7d6,#ffeaa7);border:1px solid #ffd166;color:#7a5200;border-radius:12px;padding:.4rem .7rem;font-weight:800;font-size:.85rem;margin-bottom:.6rem}\n.big-av{font-size:3.2rem;width:5.2rem;height:5.2rem;border-radius:50%;background:#fff;display:grid;place-items:center;border:0;cursor:pointer;box-shadow:0 6px 16px rgba(0,0,0,.2)}\n.profile-hero{display:flex;align-items:center;gap:1rem;color:#fff;position:relative}\n.profile-hero h1{margin:0;color:#fff}\n.tag-admin{display:inline-block;background:#ffd43b;color:#5b4300;border-radius:999px;padding:.1rem .6rem;font-weight:900;font-size:.75rem;margin-left:.4rem;vertical-align:middle}\n@media(prefers-reduced-motion:reduce){.cell.win,.pawn.can,.die.rolling,.gcard .fg{animation:none}*{transition:none!important}}\n/* ---- nouveaux jeux ---- */\n.th-awale{background:linear-gradient(140deg,#b45309,#f59e0b)}\n.th-othello{background:linear-gradient(140deg,#065f46,#10b981)}\n.th-gomoku{background:linear-gradient(140deg,#b91c1c,#f97316)}\n.th-go{background:linear-gradient(140deg,#111827,#4b5563)}\n.th-navale{background:linear-gradient(140deg,#0c4a6e,#0ea5e9)}\n.th-memoire{background:linear-gradient(140deg,#be185d,#f472b6)}\n.th-quiz{background:linear-gradient(140deg,#6d28d9,#c026d3)}\n.stoneb{display:grid;margin:0 auto;width:100%;max-width:520px;aspect-ratio:1;background:#e8b960;border:3px solid #7a4d12;border-radius:8px;box-shadow:var(--shadow);overflow:hidden}\n.stoneb .pt{position:relative;border:0;padding:0;margin:0;background:transparent;min-width:0;min-height:0;cursor:default;font:inherit}\n.stoneb .pt::before{content:\"\";position:absolute;left:0;right:0;top:50%;height:1px;background:#5b3a0b}\n.stoneb .pt::after{content:\"\";position:absolute;top:0;bottom:0;left:50%;width:1px;background:#5b3a0b}\n.stoneb .pt.er::before{right:50%}.stoneb .pt.el::before{left:50%}.stoneb .pt.et::after{top:50%}.stoneb .pt.eb::after{bottom:50%}\n.stoneb .pt.can{cursor:pointer}\n.stoneb .star{position:absolute;left:50%;top:50%;width:22%;height:22%;margin:-11% 0 0 -11%;border-radius:50%;background:#5b3a0b;z-index:1}\n.stoneb .stn{position:absolute;inset:7%;border-radius:50%;z-index:2;box-shadow:0 2px 3px rgba(0,0,0,.45)}\n.stoneb .stn.s1{background:radial-gradient(circle at 35% 30%,#555,#050505 70%)}\n.stoneb .stn.s2{background:radial-gradient(circle at 35% 30%,#fff,#d5d9e2 75%);border:1px solid #9aa3b5}\n.stoneb .stn.last::after{content:\"\";position:absolute;inset:34%;border-radius:50%;background:#ef4444}\n.stoneb .stn.win{box-shadow:0 0 0 3px #22c55e,0 0 12px #22c55e}\n.stoneb .gh{position:absolute;inset:7%;border-radius:50%;opacity:0;z-index:2;pointer-events:none}\n.stoneb .gh.s1{background:#000}.stoneb .gh.s2{background:#fff}\n.stoneb .pt.can:hover .gh{opacity:.4}\n.gobar{display:flex;flex-wrap:wrap;gap:.5rem .9rem;align-items:center;justify-content:center;margin:.7rem auto 0;font-weight:800;font-size:.92rem}\n.gobar .sc{background:var(--primary-soft);border-radius:999px;padding:.25rem .75rem}\n.othb{display:grid;grid-template-columns:repeat(8,minmax(0,1fr));grid-template-rows:repeat(8,minmax(0,1fr));aspect-ratio:1;width:100%;max-width:520px;margin:0 auto;background:#064e2f;border:4px solid #064e2f;border-radius:10px;gap:2px;box-shadow:var(--shadow)}\n.oc{position:relative;border:0;padding:0;margin:0;background:#16a05f;display:grid;place-items:center;min-width:0;min-height:0;cursor:default}\n.oc.can{cursor:pointer}.oc.can::after{content:\"\";width:24%;aspect-ratio:1;border-radius:50%;background:rgba(0,0,0,.28)}\n.oc.can:hover{background:#1bb36c}\n.od{width:82%;aspect-ratio:1;border-radius:50%;box-shadow:0 3px 5px rgba(0,0,0,.45)}\n.od.s1{background:radial-gradient(circle at 35% 30%,#555,#050505 70%)}.od.s2{background:radial-gradient(circle at 35% 30%,#fff,#cfd5e0 75%)}\n.oc.last{box-shadow:inset 0 0 0 3px #ffd43b}.oc.flip .od{animation:flipd .45s}\n@keyframes flipd{0%{transform:rotateY(90deg) scale(.8)}100%{transform:none}}\n.awale{background:linear-gradient(#8b5a2b,#6b4423);border-radius:24px;padding:.8rem;box-shadow:var(--shadow);max-width:600px;margin:0 auto;display:grid;grid-template-columns:1fr 1fr;gap:.6rem;align-items:center;color:#fff}.awale .awrows{grid-column:1/3;grid-row:2}.awale .awstore:not(.me){grid-row:1;grid-column:1}.awale .awstore.me{grid-row:1;grid-column:2}\n.awstore{min-height:3rem;border-radius:40px;background:#3e2610;display:grid;place-items:center;text-align:center;font-weight:900;font-size:1.5rem;line-height:1.1;padding:.3rem 0}\n.awstore small{display:block;font-size:.62rem;font-weight:700;opacity:.85}\n.awstore.me{background:#14532d}\n.awrows{display:grid;gap:.55rem}.awrow{display:grid;grid-template-columns:repeat(6,minmax(0,1fr));gap:.4rem}\n.pit{position:relative;aspect-ratio:1;border-radius:50%;background:radial-gradient(circle at 50% 35%,#4a2e12,#2c1a08);border:3px solid #2a1807;color:#fff;font:inherit;padding:0;display:grid;place-items:center;cursor:default;min-width:0}\n.pit .seeds{display:flex;flex-wrap:wrap;gap:2px;justify-content:center;align-content:center;padding:14%;width:100%;height:100%}\n.pit .seed{width:20%;aspect-ratio:1;border-radius:50%;background:radial-gradient(circle at 35% 30%,#ffe9a8,#e09a1c)}\n.pit .n{position:absolute;right:3px;bottom:1px;font-weight:900;font-size:.8rem;background:rgba(0,0,0,.55);border-radius:8px;padding:0 .3rem}\n.pit.can{border-color:#ffd43b;cursor:pointer;animation:halo 1s infinite}\n.pit.last{box-shadow:0 0 0 3px #38bdf8}.pit.cap{box-shadow:0 0 0 3px #ef4444}\n.navwrap{display:grid;gap:.9rem}\n.navb{display:grid;grid-template-columns:repeat(10,minmax(0,1fr));grid-template-rows:repeat(10,minmax(0,1fr));aspect-ratio:1;width:100%;max-width:440px;margin:0 auto;background:#083b5c;border:3px solid #083b5c;border-radius:8px;gap:1px;box-shadow:var(--shadow)}\n.navb.small{max-width:250px}\n.nc{position:relative;border:0;padding:0;margin:0;background:#1d82c0;min-width:0;min-height:0;cursor:default;display:grid;place-items:center;font-size:.8rem;color:#fff}\n.nc.can{cursor:crosshair}.nc.can:hover{background:#38a3e0}\n.nc.ship{background:#64748b}.nc.miss::after{content:\"\";width:28%;aspect-ratio:1;border-radius:50%;background:rgba(255,255,255,.85)}\n.nc.hit{background:#f97316}.nc.hit::after{content:\"✹\";font-size:1.05em}.nc.sunk{background:#7f1d1d}.nc.sunk::after{content:\"✖\"}\n.nc.lastshot{box-shadow:inset 0 0 0 2px #ffd43b}\n.navtitle{font-weight:900;text-align:center;margin:.1rem 0 .3rem;font-size:.95rem}\n.fleetrow{display:flex;gap:.3rem;justify-content:center;flex-wrap:wrap;margin-top:.35rem}\n.ship-chip{display:inline-flex;gap:2px;background:#e8edf7;border-radius:6px;padding:3px 5px}.ship-chip i{width:.55rem;height:.55rem;background:#475569;border-radius:2px;display:block}\n.ship-chip.dead{opacity:.35}\n.memb{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:.55rem;max-width:420px;margin:0 auto}\n.mc{aspect-ratio:3/4;border-radius:14px;border:0;font-size:min(11vw,3rem);color:#fff;background:linear-gradient(135deg,#7c3aed,#ec4899);box-shadow:0 4px 0 rgba(0,0,0,.2);cursor:default;display:grid;place-items:center;padding:0;font-family:inherit;transition:transform .2s}\n.mc.can{cursor:pointer}.mc.can:hover{transform:translateY(-3px)}\n.mc.back::after{content:\"?\";font-weight:900;opacity:.65}\n.mc.up{background:#fff;border:3px solid #cfd9ec;box-shadow:0 4px 0 rgba(0,0,0,.12)}\n.mc.m-me{background:#dcfce7;border:3px solid #16a34a}.mc.m-opp{background:#ffedd5;border:3px solid #f97316}\n.quiz{max-width:640px;margin:0 auto;display:grid;gap:.7rem}\n.qtop{display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:.4rem;font-weight:800}\n.qq{background:var(--grad);color:#fff;border-radius:18px;padding:1.1rem 1rem;font-weight:800;font-size:1.12rem;line-height:1.3;text-align:center}\n.qcat{font-size:.72rem;background:rgba(255,255,255,.22);border-radius:999px;padding:.1rem .6rem;display:inline-block;margin-bottom:.4rem}\n.qopts{display:grid;gap:.5rem}\n.qopt{appearance:none;text-align:left;border:2px solid var(--line);background:#fff;border-radius:14px;padding:.8rem .9rem;font:inherit;font-weight:700;cursor:pointer;display:flex;gap:.6rem;align-items:center}\n.qopt:hover:not(:disabled){border-color:var(--primary);background:var(--primary-soft)}\n.qopt b{width:1.7rem;height:1.7rem;border-radius:50%;background:var(--primary-soft);color:var(--primary-d);display:grid;place-items:center;flex:none}\n.qopt.chosen{border-color:var(--primary);background:var(--primary-soft)}\n.qopt.right{border-color:#16a34a;background:#dcfce7}.qopt.wrong{border-color:#dc2626;background:#fee2e2}\n.qopt:disabled{cursor:default;opacity:.95}\n.qlast{background:#f8faff;border:1px solid var(--line);border-radius:14px;padding:.7rem .85rem;font-size:.88rem}\n.qlast .ok{color:#15803d;font-weight:800}.qlast .ko{color:#b91c1c;font-weight:800}\n.navbtns{display:flex;gap:.5rem;justify-content:center;flex-wrap:wrap}\n\n/* ===== Monde d'Ayito ===== */\n.worldban{display:flex;align-items:center;gap:.8rem;width:100%;border:0;text-align:left;color:#fff;cursor:pointer;margin:.2rem 0 1rem;padding:.9rem 1rem;border-radius:20px;background:linear-gradient(135deg,#0f766e,#16a34a 55%,#ca8a04);box-shadow:var(--shadow);position:relative;overflow:hidden}\n.worldban .wbe{font-size:2.6rem;line-height:1}.worldban .wbt{flex:1;display:flex;flex-direction:column}.worldban strong{font-size:1.1rem}.worldban small{opacity:.92;font-size:.82rem;line-height:1.25}\n.worldban .go{background:rgba(255,255,255,.95);color:#065f46;font-weight:800;padding:.35rem .7rem;border-radius:999px;font-size:.85rem;white-space:nowrap}\n#world{max-width:560px;margin:0 auto;display:flex;flex-direction:column;gap:.6rem;position:relative;min-height:calc(100vh - 5rem)}\n.whud{display:flex;align-items:center;gap:.5rem;justify-content:space-between}\n.wbtn{border:0;background:#fff;border-radius:12px;padding:.45rem .7rem;font-weight:700;box-shadow:var(--shadow);cursor:pointer}\n.wmenu{display:flex;gap:.4rem}.wstats{display:flex;gap:.5rem;flex-wrap:wrap;font-weight:800;font-size:.85rem;justify-content:center;flex:1}\n.wstats span{background:#fff;border-radius:999px;padding:.2rem .55rem;box-shadow:var(--shadow)}\n.wview{display:flex;justify-content:center;background:#10261b;border-radius:18px;padding:4px;box-shadow:var(--shadow)}\n#wcanvas{border-radius:14px;display:block;touch-action:none}\n.wctl{display:flex;justify-content:space-between;align-items:center;padding:.4rem .6rem}\n.wdpad{display:grid;grid-template-columns:repeat(3,4rem);grid-template-rows:repeat(2,4rem);gap:.3rem}\n.wpad{border:0;border-radius:18px;background:linear-gradient(#fff,#e3ecff);font-size:1.4rem;color:#1d5cf0;box-shadow:0 3px 0 #b6c8ee,var(--shadow);touch-action:none;user-select:none;-webkit-user-select:none}\n.wpad:active{transform:translateY(2px);box-shadow:none}\n.wp-up{grid-column:2;grid-row:1}.wp-left{grid-column:1;grid-row:2}.wp-down{grid-column:2;grid-row:2}.wp-right{grid-column:3;grid-row:2}\n.wact{width:5rem;height:5rem;border-radius:50%;border:0;font-size:1.8rem;font-weight:900;color:#fff;background:linear-gradient(#f59f00,#e8590c);box-shadow:0 4px 0 #a63e07,var(--shadow);display:flex;flex-direction:column;align-items:center;justify-content:center;line-height:1}\n.wact small{font-size:.6rem;font-weight:700}\n.wsprite{display:inline-grid;place-items:center;line-height:1;background:radial-gradient(circle,color-mix(in srgb,var(--c) 35%,#fff),transparent 70%);border-radius:50%;padding:.2em}\n.wbar{height:.55rem;border-radius:8px;background:#dde5f2;overflow:hidden;margin:.2rem 0}.wbar i{display:block;height:100%;transition:width .5s}\n.wtype{color:#fff;border-radius:999px;font-size:.65rem;font-weight:800;padding:.08rem .45rem;vertical-align:middle}\n.moncard{display:flex;align-items:center;gap:.6rem;padding:.5rem;border-radius:14px;background:var(--soft);margin:.4rem 0}.grow{flex:1;min-width:0}\n.starters{display:grid;gap:.6rem}.starter{display:grid;grid-template-columns:auto 1fr;gap:.1rem .6rem;text-align:left;padding:.6rem;border-radius:16px;border:2px solid var(--line);background:#fff;cursor:pointer;align-items:center}\n.starter .wsprite{grid-row:1/4}.starter small{color:var(--muted)}\n.dexgrid{display:grid;grid-template-columns:repeat(3,1fr);gap:.5rem;margin:.5rem 0}.dexc{background:var(--soft);border-radius:14px;padding:.5rem .2rem;text-align:center;display:flex;flex-direction:column;align-items:center;gap:.15rem}\n.dexc.got{background:#e6f9ec}.dexc .de{font-size:2rem}\n.shoprow{display:flex;align-items:center;gap:.6rem;margin:.5rem 0}.shoprow .se{font-size:1.8rem}\n.cimg{display:block;object-fit:contain;image-rendering:auto}\n.wsprite{display:none}\n.moncard .cimg{flex:none}.starter .cimg{grid-row:1/4}.dexc .de{display:block;line-height:0}.bico{width:1.3rem;height:1.3rem;vertical-align:-.3rem}\n.wbattle{position:fixed;inset:0;z-index:20;display:flex;flex-direction:column;background:#0e2a1a;overflow:auto;padding-bottom:env(safe-area-inset-bottom,0px)}\n.bscene{position:relative;flex:1 1 52%;min-height:300px;overflow:hidden;padding-top:env(safe-area-inset-top,0px)}\n.bsky{position:absolute;inset:0;background:linear-gradient(#6ec6ff 0%,#b8e6ff 48%,#e5f7d0 49%)}\n.bsky::before{content:'';position:absolute;left:8%;top:12%;width:70px;height:24px;border-radius:30px;background:#fff;box-shadow:30px -8px 0 6px #fff,70px 4px 0 0 #fff;opacity:.9}\n.bhill{position:absolute;border-radius:50%}.bhill.h1{left:-20%;right:30%;top:36%;height:34%;background:#7fd067}.bhill.h2{left:40%;right:-25%;top:40%;height:30%;background:#69c257}\n.bfield{position:absolute;left:0;right:0;top:52%;bottom:0;background:repeating-linear-gradient(90deg,#8fdc6a 0 44px,#80d15d 44px 88px);border-top:4px solid #5db84b}\n.bplat{position:absolute;border-radius:50%;background:radial-gradient(ellipse at 50% 40%,#c9f29c,#7bc95a 70%);box-shadow:0 6px 0 #4d9e3a,0 12px 14px rgba(0,0,0,.25)}\n.bplat.pf{width:46%;height:42px;right:4%;top:42%}.bplat.pm{width:58%;height:54px;left:-4%;bottom:7%}\n.bsp{position:absolute;filter:drop-shadow(0 8px 6px rgba(0,0,0,.25));animation:bob 2.2s ease-in-out infinite}\n.bsp.foe{right:11%;top:calc(42% - 118px)}.bsp.you{left:6%;bottom:calc(7% + 14px)}.bsp.you .cimg{transform:scaleX(-1);width:180px!important;height:180px!important}\n.bsp.enter-r{animation:inr .6s ease-out,bob 2.2s .6s ease-in-out infinite}.bsp.enter-l{animation:inl .6s ease-out,bob 2.2s .6s ease-in-out infinite}\n.bsp.hit{animation:hit .5s}.bsp.faint{animation:faint .8s forwards}\n.bsp.caught{animation:none}.cball{width:64px;height:64px;margin:60px 40px 0;animation:wob 1s ease-in-out 3}\n@keyframes bob{50%{translate:0 -6px}}@keyframes inr{from{translate:140% 0;opacity:0}}@keyframes inl{from{translate:-140% 0;opacity:0}}\n@keyframes hit{0%,100%{translate:0 0}15%{translate:-10px 0;filter:brightness(3) drop-shadow(0 0 8px #fff)}30%{translate:10px 0}45%{translate:-8px 0;filter:brightness(2.2)}60%{translate:6px 0}}\n@keyframes faint{to{translate:0 60px;opacity:0;scale:.6}}@keyframes wob{25%{rotate:-22deg}75%{rotate:22deg}}\n.hpbox{position:absolute;background:#fffdf3;border:3px solid #2a2140;border-radius:14px 14px 14px 4px;padding:.35rem .55rem;min-width:11rem;box-shadow:0 4px 0 rgba(0,0,0,.2)}\n.hpbox:not(.mine){left:3%;top:calc(10px + env(safe-area-inset-top,0px))}.hpbox.mine{right:3%;bottom:6%;border-radius:14px 4px 14px 14px;min-width:12.5rem}\n.hpn{display:flex;justify-content:space-between;gap:.6rem;font-size:.95rem}.hpl{font-weight:800;color:#555}\n.hprow{display:flex;align-items:center;gap:.35rem;margin-top:.15rem}.hplab{font-size:.65rem;font-weight:900;color:#e8590c}\n.hpbar{flex:1;height:.6rem;border-radius:8px;background:#2a2140;padding:2px;box-sizing:border-box}.hpbar i{display:block;height:100%;border-radius:6px;transition:width .6s}\n.hpnum{text-align:right;font-size:.78rem;font-weight:800;color:#333}.xpbar{height:.3rem;background:#cfd8e6;border-radius:4px;margin-top:.15rem;overflow:hidden}.xpbar i{display:block;height:100%;background:#4dabf7}\n.blog{margin:.5rem .6rem 0;background:#fffdf3;border:3px solid #2a2140;border-radius:14px;color:#2a2140;padding:.55rem .8rem;min-height:4.2rem;font-weight:700;font-size:.92rem;box-shadow:0 4px 0 rgba(0,0,0,.25)}\n.bctl{display:flex;flex-direction:column;gap:.5rem;padding:.6rem .6rem calc(.7rem + env(safe-area-inset-bottom,0px));background:#0e2a1a}\n.bmoves{display:grid;grid-template-columns:1fr 1fr;gap:.5rem}\n.bmove{border:3px solid #2a2140;border-bottom-width:5px;background:#fff;border-radius:14px;padding:.5rem;font-weight:800;display:flex;flex-direction:column;align-items:center;cursor:pointer;box-shadow:inset 0 0 0 3px color-mix(in srgb,var(--tc,#888) 55%,#fff)}\n.bmove small{font-weight:700;color:#555}.bmove:disabled{opacity:.45}.bmove.swp{flex-direction:row;gap:.5rem;justify-content:flex-start}.bmove.swp small{margin-left:auto}\n.bitems{display:grid;grid-template-columns:1fr 1fr;gap:.4rem}.bover{text-align:center;font-size:1.4rem;font-weight:900;background:#fff;border-radius:14px;padding:.6rem}\n</style>\n</head>\n<body>\n<header class=\"topbar\" id=\"topbar\" hidden>\n  <div class=\"brand\"><span class=\"logo\">🎮</span><span class=\"bt\">Arène des jeux</span></div>\n  <div class=\"topbar-right\">\n    <button class=\"btn small light\" id=\"install\" hidden>Installer</button>\n    <button class=\"meBtn\" id=\"top-me\" aria-label=\"Mon profil\"><span class=\"av\" id=\"top-av\"></span><span class=\"who\" id=\"who\"></span></button>\n  </div>\n</header>\n\n<main id=\"app\">\n  <section id=\"screen-auth\" class=\"screen\" hidden>\n    <div class=\"auth-wrap\">\n      <div class=\"hero\">\n        <div class=\"logo-big\">🎮</div>\n        <h1>Arène des jeux</h1>\n        <p class=\"muted\">Puissance 4, Dames, Échecs, Ludo et Pierre-Feuille-Ciseaux.<br>Défie tes amis ou l'ordinateur.</p>\n      </div>\n      <div class=\"card\">\n        <div class=\"warnbox\" id=\"warn-storage\" hidden>⚠️ Les comptes ne sont pas conservés sur ce serveur : ils sont effacés à chaque redémarrage. Si ton compte ne marche plus, inscris-toi à nouveau.</div>\n        <div class=\"tabs\" role=\"tablist\">\n          <button class=\"tab active\" data-tab=\"register\" role=\"tab\">Inscription</button>\n          <button class=\"tab\" data-tab=\"login\" role=\"tab\">Connexion</button>\n        </div>\n        <form id=\"form-register\" class=\"form\" novalidate>\n          <label>Adresse e-mail<input type=\"email\" name=\"email\" autocomplete=\"email\" required><span class=\"err\" data-for=\"email\"></span></label>\n          <label>Pseudo (3 à 16 caractères)<input type=\"text\" name=\"pseudo\" autocomplete=\"nickname\" maxlength=\"16\" required><span class=\"err\" data-for=\"pseudo\"></span></label>\n          <label>Mot de passe (8 caractères minimum)<input type=\"password\" name=\"password\" autocomplete=\"new-password\" required><span class=\"err\" data-for=\"password\"></span></label>\n          <div class=\"label\">Ton avatar</div>\n          <div class=\"avatars\" id=\"avatar-register\"></div>\n          <div class=\"err\" id=\"err-register\"></div>\n          <button class=\"btn primary\" type=\"submit\">Créer mon profil</button>\n        </form>\n        <form id=\"form-login\" class=\"form\" novalidate hidden>\n          <label>Adresse e-mail<input type=\"email\" name=\"email\" autocomplete=\"email\" required></label>\n          <label>Mot de passe<input type=\"password\" name=\"password\" autocomplete=\"current-password\" required></label>\n          <div class=\"err\" id=\"err-login\"></div>\n          <button class=\"btn primary\" type=\"submit\">Se connecter</button>\n        </form>\n      </div>\n    </div>\n  </section>\n\n  <section id=\"screen-home\" class=\"screen\" hidden><div id=\"home\"></div></section>\n  <section id=\"screen-online\" class=\"screen\" hidden><div id=\"online\"></div></section>\n  <section id=\"screen-comps\" class=\"screen\" hidden><div id=\"comps\"></div></section>\n  <section id=\"screen-profile\" class=\"screen\" hidden><div id=\"profile\"></div></section>\n\n  <section id=\"screen-game\" class=\"screen\" hidden>\n    <div class=\"card game-card\" id=\"game\"></div>\n    <div class=\"card gc\" id=\"gamechat\" hidden></div>\n  </section>\n\n  <section id=\"screen-world\" class=\"screen\" hidden><div id=\"world\"></div></section>\n\n  <section id=\"screen-chat\" class=\"screen\" hidden>\n    <div class=\"card chat-card\" id=\"chat\"></div>\n  </section>\n</main>\n\n<nav class=\"tabbar\" id=\"tabbar\" hidden aria-label=\"Navigation\">\n  <div class=\"inner\">\n    <button class=\"tabbtn\" data-tab=\"home\"><span class=\"ti\">🎮</span>Jeux</button>\n    <button class=\"tabbtn\" data-tab=\"online\"><span class=\"ti\">🟢</span>En ligne<span class=\"badge\" id=\"friend-badge\" hidden>0</span></button>\n    <button class=\"tabbtn\" data-tab=\"chat\"><span class=\"ti\">💬</span>Messages<span class=\"badge\" id=\"chat-badge\" hidden>0</span></button>\n    <button class=\"tabbtn\" data-tab=\"comps\"><span class=\"ti\">🏆</span>Ligues</button>\n    <button class=\"tabbtn\" data-tab=\"profile\"><span class=\"ti\">👤</span>Profil</button>\n  </div>\n</nav>\n\n<div class=\"overlay\" id=\"overlay\" hidden><div class=\"modal\" id=\"modal\" role=\"dialog\" aria-modal=\"true\"></div></div>\n<div class=\"toasts\" id=\"toasts\" aria-live=\"polite\"></div>\n\n<script src=\"/socket.io/socket.io.js\"></script>\n<script>\n'use strict';\n(() => {\n  const TOKEN_KEY = 'arene.token';\n  const GAMES = {\n    p4: { name: 'Puissance 4', icon: '🔴', rules: ['Aligne 4 pions de ta couleur : en ligne, en colonne ou en diagonale.', 'Chacun son tour, tu choisis une colonne et le pion tombe tout en bas.', 'Grille pleine sans alignement : match nul.', 'Contre un joueur : 30 secondes par coup (sinon un coup au hasard est joué).'] },\n    rps: { name: 'Pierre-Feuille-Ciseaux', icon: '✊', rules: ['Pierre bat ciseaux, ciseaux bat feuille, feuille bat pierre.', 'Le premier à gagner 2 manches remporte la partie.', 'En cas d\\'égalité, la manche est rejouée.', 'Contre un joueur : 15 secondes par manche.'] },\n    dames: { name: 'Dames', icon: '⚫', rules: ['Dames internationales sur un plateau de 10 × 10. Les blancs commencent.', 'Un pion avance d\\'une case en diagonale et prend en avant comme en arrière.', 'La prise est obligatoire, et il faut prendre le plus de pièces possible.', 'Un pion qui termine son coup sur la dernière rangée devient dame.', 'La dame se déplace et prend de loin, en diagonale.', 'Tu perds si tu n\\'as plus de pièces ou plus de coup possible. Contre un joueur : 60 secondes par coup.'] },\n    echecs: { name: 'Échecs', icon: '♞', rules: ['Règles complètes : roque, prise en passant, promotion du pion.', 'Touche une pièce, puis une case marquée pour la jouer. Le roi en échec est signalé en rouge.', 'Échec et mat : tu gagnes. Pat, répétition de position, règle des 50 coups ou matériel insuffisant : match nul.', 'Le joueur qui commence a les blancs. Contre un joueur : 2 minutes par coup.'] },\n    awale: { name: 'Awalé', icon: '🌰', rules: ['Jeu de semis africain : 6 trous par joueur, 4 graines dans chaque trou. Tu ne joues que dans tes trous (en bas).', 'Choisis un trou : tu ramasses toutes ses graines et tu les sèmes une par une dans les trous suivants, dans le sens inverse des aiguilles d\\'une montre.', 'Si ta dernière graine tombe chez l\\'adversaire dans un trou qui contient alors 2 ou 3 graines, tu les capturées, ainsi que celles des trous précédents qui en contiennent aussi 2 ou 3.', 'Tu dois nourrir l\\'adversaire s\\'il n\\'a plus de graines. Le premier à capturer 25 graines gagne (24-24 : match nul).', 'Contre un joueur : 45 secondes par coup.'] },\n    othello: { name: 'Othello', icon: '⚫', rules: ['Plateau 8 × 8. Les noirs commencent, chacun pose un pion à son tour.', 'Un pion doit encadrer en ligne (ligne, colonne ou diagonale) un ou plusieurs pions adverses : ils sont alors retournés à ta couleur.', 'Les points sont les cases marquées. Si tu ne peux pas jouer, tu passes ton tour automatiquement.', 'La partie s\\'arrête quand plus personne ne peut jouer : celui qui a le plus de pions gagne. Les coins sont très précieux !', 'Contre un joueur : 45 secondes par coup.'] },\n    gomoku: { name: 'Gomoku', icon: '⭕', rules: ['Plateau 15 × 15. Les noirs commencent, chacun pose un pion à son tour sur une intersection.', 'Le premier qui aligne 5 pions ou plus (ligne, colonne ou diagonale) gagne.', 'Plateau plein sans alignement : match nul.', 'Astuce : crée deux menaces en même temps, ton adversaire ne pourra pas bloquer les deux !', 'Contre un joueur : 45 secondes par coup.'] },\n    go: { name: 'Go', icon: '⚪', rules: ['Go 9 × 9. Noir commence. Pose une pierre sur une intersection libre.', 'Un groupe de pierres sans aucune liberté (case vide voisine) est capturé. Une pierre ne peut pas être posée sans liberté, sauf si elle capture.', 'Règle du ko : un coup qui recrée une position déjà jouée est interdit.', 'Passe quand tu ne vois plus rien à gagner. Deux passes de suite terminent la partie.', 'Comptage : chaque pierre + chaque case vide entourée par tes seules pierres. Blanc reçoit 7 points de komi. Avant de passer, capture les pierres adverses qui sont chez toi : tout ce qui reste compte.', 'Contre un joueur : 90 secondes par coup.'] },\n    navale: { name: 'Bataille navale', icon: '🚢', rules: ['Chacun place sa flotte de 5 bateaux (5, 4, 3, 3 et 2 cases) sur une grille 10 × 10, sans que l\\'autre la voie.', 'Utilise « Mélanger » pour changer la disposition, puis « Valider ».', 'À tour de rôle, tirez sur une case de l\\'adversaire : touché ou à l\\'eau ? Un bateau dont toutes les cases sont touchées est coulé.', 'Le premier qui coule toute la flotte adverse gagne.', 'Contre un joueur : 45 secondes par action.'] },\n    memoire: { name: 'Mémoire', icon: '🃏', rules: ['20 cartes face cachée : 10 paires d\\'animaux.', 'À ton tour, retourne deux cartes. Si c\\'est une paire, tu la gardes et tu rejoues. Sinon c\\'est à ton adversaire.', 'Une fois toutes les paires trouvées, celui qui en a le plus gagne (égalité : match nul).', 'Contre un joueur : 30 secondes par carte.'] },\n    quiz: { name: 'Quiz duel', icon: '🧠', rules: ['10 questions de culture générale (Bénin, Afrique, monde, sciences, sport, informatique…).', 'Vous répondez en même temps à la même question : 2 points par bonne réponse.', 'Si vous avez juste tous les deux, le plus rapide gagne 1 point de plus.', 'Le meilleur score gagne (égalité : match nul).', 'Contre un joueur : 20 secondes par question.'] },\n    ludo: { name: 'Ludo', icon: '🎲', rules: ['2 joueurs, 4 pions chacun. Lance le dé : il faut un 6 pour sortir un pion.', 'Un 6, une capture ou l\\'arrivée d\\'un pion à la maison te font rejouer.', 'Tu captures un pion adverse en tombant sur sa case (sauf sur une case ★ ou une case de départ) : il retourne à l\\'écurie.', 'Il faut le nombre exact pour entrer dans la maison. Le premier qui rentre ses 4 pions gagne.', 'Contre un joueur : 40 secondes par action.'] },\n  };\n  const GAME_IDS = Object.keys(GAMES);\n  const EMOJI = { pierre: '✊', feuille: '✋', ciseaux: '✌️' };\n  const LABEL = { pierre: 'Pierre', feuille: 'Feuille', ciseaux: 'Ciseaux' };\n  const VS = '︎'; // force l'affichage \"texte\" des symboles d'échecs (pas d'emoji)\n  const CHESS = { 1: '♟', 2: '♞', 3: '♝', 4: '♜', 5: '♛', 6: '♚' };\n  const DIE = ['', '⚀', '⚁', '⚂', '⚃', '⚄', '⚅'];\n  const REASONS = {\n    checkmate: 'Échec et mat !', stalemate: 'Pat : personne ne peut jouer, match nul.', fifty: 'Nulle : trop de coups sans progrès.',\n    repetition: 'Nulle : même position répétée 3 fois.', material: 'Nulle : matériel insuffisant pour mater.', full: 'Grille pleine.', score: 'Comptage final des territoires.', fleet: 'Toute la flotte est coulée !',\n  };\n\n  const $ = (s, r = document) => r.querySelector(s);\n  const $$ = (s, r = document) => Array.from(r.querySelectorAll(s));\n\n  /** Crée un élément ; tout le texte passe par textContent (aucune injection HTML possible). */\n  // replaceChildren qui ignore null/false (sinon le texte « null » s'affiche)\n  const origRC = Element.prototype.replaceChildren;\n  Element.prototype.replaceChildren = function (...n) { return origRC.apply(this, n.flat(2).filter((x) => x != null && x !== false)); };\n  function h(tag, props, ...children) {\n    const el = document.createElement(tag);\n    for (const [k, v] of Object.entries(props || {})) {\n      if (v == null || v === false) continue;\n      if (k === 'class') el.className = v;\n      else if (k === 'on') for (const [ev, fn] of Object.entries(v)) el.addEventListener(ev, fn);\n      else if (k === 'grid') { el.style.gridRow = String(v[0]); el.style.gridColumn = String(v[1]); }\n      else if (k in el && k !== 'list') el[k] = v;\n      else el.setAttribute(k, v === true ? '' : v);\n    }\n    for (const c of children.flat()) {\n      if (c == null || c === false) continue;\n      el.append(c.nodeType ? c : document.createTextNode(String(c)));\n    }\n    return el;\n  }\n\n  const store = {\n    get() { try { return localStorage.getItem(TOKEN_KEY); } catch { return null; } },\n    set(t) { try { localStorage.setItem(TOKEN_KEY, t); } catch { /* indisponible */ } },\n    clear() { try { localStorage.removeItem(TOKEN_KEY); } catch { /* ignore */ } },\n  };\n\n  const state = {\n    token: store.get(), socket: null, me: null, lobby: { players: [], online: 0 }, game: null, gameDeadline: null,\n    invite: null, inviteDeadline: null, registerAvatar: null, ignoreDisconnect: false,\n    sel: null, // case sélectionnée (échecs / dames)\n    rolling: false, installEvent: null,\n    chat: { open: false, view: 'list', key: null, peer: null, convs: [], blocked: [], msgs: [], more: false, unread: 0, pending: null, sending: false, qTimer: null },\n    gc: { opp: null, urls: [], unread: 0, muted: false, open: true, dom: null, rec: null },\n    tab: 'home', onlineSeg: 'all', onlineQ: '', pending: 0,\n    friends: { friends: [], incoming: [], outgoing: [] },\n    comps: { list: [], admin: false, view: 'list', id: null, seg: 'comps', rankGame: 'p4', rank: [], detail: null },\n  };\n  const emptyStats = () => Object.fromEntries(GAME_IDS.map((g) => [g, { human: { w: 0, l: 0, d: 0 }, cpu: { w: 0, l: 0, d: 0 } }]));\n\n  /* ---------------- Interface générale ---------------- */\n\n  function toast(msg, kind) {\n    const t = h('div', { class: `toast ${kind || ''}`, role: 'status' }, msg);\n    $('#toasts').append(t);\n    setTimeout(() => t.remove(), 3800);\n  }\n  function showScreen(name) {\n    for (const s of $$('.screen')) s.hidden = s.id !== `screen-${name}`;\n    $('#topbar').hidden = name === 'auth';\n    $('#tabbar').hidden = name === 'auth' || name === 'game' || name === 'world';\n    document.body.classList.toggle('ingame', name === 'game');\n  }\n  function openModal(...nodes) {\n    $('#modal').className = 'modal';\n    $('#modal').replaceChildren(...nodes.flat(2).filter((n) => n != null && n !== false));\n    $('#overlay').hidden = false;\n  }\n  function closeModal() {\n    delete $('#overlay').dataset.lock;\n    $('#overlay').hidden = true;\n    $('#modal').replaceChildren();\n  }\n\n  function api(path, body) {\n    return fetch(path, {\n      method: 'POST',\n      headers: { 'Content-Type': 'application/json', ...(state.token ? { Authorization: `Bearer ${state.token}` } : {}) },\n      body: JSON.stringify(body || {}),\n    }).then(async (r) => {\n      let data = {};\n      try { data = await r.json(); } catch { /* corps vide */ }\n      if (!r.ok) throw Object.assign(new Error(data.error || 'Erreur réseau.'), { field: data.field });\n      return data;\n    });\n  }\n  function emit(event, payload) {\n    return new Promise((resolve) => {\n      if (!state.socket) return resolve({ ok: false });\n      state.socket.timeout(8000).emit(event, payload || {}, (err, res) => {\n        if (err) { toast('Le serveur ne répond pas.', 'error'); return resolve({ ok: false }); }\n        if (res && !res.ok && res.error) toast(res.error, 'error');\n        resolve(res || { ok: false });\n      });\n    });\n  }\n\n  function showRules(gameId) {\n    const g = GAMES[gameId];\n    openModal(h('h2', {}, `${g.icon} ${g.name}`), h('ul', { class: 'rules' }, g.rules.map((r) => h('li', {}, r))),\n      h('div', { class: 'actions' }, h('button', { class: 'btn primary', on: { click: closeModal } }, 'Compris')));\n  }\n\n  /* ---------------- Bouton « retour » du téléphone ---------------- */\n  // Pile d'historique : [base, app]. Un appui sur « retour » ramène à « base » : on le traite, puis on remet « app ».\n  const nav = { armed: false, timer: null };\n  function initHistory() {\n    try {\n      history.replaceState({ s: 'base' }, '');\n      history.pushState({ s: 'app' }, '');\n    } catch { return; }\n    window.addEventListener('popstate', () => {\n      if (!$('#overlay').hidden) { // une fenêtre est ouverte : retour = la fermer\n        closeModal();\n        history.pushState({ s: 'app' }, '');\n        return;\n      }\n      const g0 = state.game;\n      if (!g0 && state.tab !== 'home') { // dans un onglet : retour = sous-page → onglet → accueil\n        history.pushState({ s: 'app' }, '');\n        if (state.tab === 'chat' && state.chat.view === 'conv') { state.chat.view = 'list'; state.chat.key = null; renderChatList(); loadList(); }\n        else if (state.tab === 'comps' && state.comps.view === 'detail') { state.comps.view = 'list'; renderComps(); }\n        else setTab('home');\n        return;\n      }\n      const g = state.game;\n      if (g) {\n        history.pushState({ s: 'app' }, '');\n        if (g.over || g.vsCpu) return leave(true);\n        return askLeave();\n      }\n      if (nav.armed) { // deuxième appui rapproché : on laisse sortir\n        clearTimeout(nav.timer);\n        return history.back();\n      }\n      nav.armed = true;\n      toast('Appuie encore sur « retour » pour quitter');\n      nav.timer = setTimeout(() => { nav.armed = false; }, 2500);\n      history.pushState({ s: 'app' }, '');\n    });\n  }\n  function askLeave() {\n    openModal(h('h2', {}, 'Quitter la partie ?'), h('p', { class: 'muted' }, 'Si tu quittes maintenant, tu perds la partie.'),\n      h('div', { class: 'actions' },\n        h('button', { class: 'btn', on: { click: closeModal } }, 'Continuer à jouer'),\n        h('button', { class: 'btn danger', on: { click: () => { closeModal(); leave(true); } } }, 'Quitter')));\n  }\n\n  /* ---------------- Authentification ---------------- */\n\n  function renderAvatarPicker(container, avatars, onPick) {\n    container.replaceChildren();\n    for (const a of avatars) {\n      const b = h('button', { type: 'button', class: 'avatar-opt', 'aria-label': `Avatar ${a}`, on: { click: () => onPick(a) } }, a);\n      b.dataset.avatar = a;\n      container.append(b);\n    }\n  }\n  const markAvatar = (container, sel) => { for (const b of $$('.avatar-opt', container)) b.classList.toggle('selected', b.dataset.avatar === sel); };\n\n  async function initAuthScreen() {\n    let avatars = ['🦊', '🐼', '🐯', '🦁', '🐸', '🐙'];\n    try {\n      const cfg = await (await fetch('/api/config')).json();\n      avatars = cfg.avatars || avatars;\n      $('#warn-storage').hidden = cfg.persistent !== false;\n    } catch { /* valeurs par défaut */ }\n    state.registerAvatar = avatars[Math.floor(Math.random() * avatars.length)];\n    const box = $('#avatar-register');\n    renderAvatarPicker(box, avatars, (a) => { state.registerAvatar = a; markAvatar(box, a); });\n    markAvatar(box, state.registerAvatar);\n\n    for (const tab of $$('.tab')) {\n      tab.addEventListener('click', () => {\n        $$('.tab').forEach((t) => t.classList.toggle('active', t === tab));\n        $('#form-register').hidden = tab.dataset.tab !== 'register';\n        $('#form-login').hidden = tab.dataset.tab !== 'login';\n      });\n    }\n    $('#form-register').addEventListener('submit', async (e) => {\n      e.preventDefault();\n      const f = e.target;\n      $$('.err', f).forEach((x) => (x.textContent = ''));\n      const btn = $('button[type=submit]', f);\n      btn.disabled = true;\n      try {\n        onAuthenticated(await api('/api/register', { email: f.email.value, pseudo: f.pseudo.value, password: f.password.value, avatar: state.registerAvatar }));\n      } catch (err) {\n        const target = err.field ? $(`.err[data-for=\"${err.field}\"]`, f) : null;\n        (target || $('#err-register')).textContent = err.message;\n      } finally { btn.disabled = false; }\n    });\n    $('#form-login').addEventListener('submit', async (e) => {\n      e.preventDefault();\n      const f = e.target;\n      $('#err-login').textContent = '';\n      const btn = $('button[type=submit]', f);\n      btn.disabled = true;\n      try { onAuthenticated(await api('/api/login', { email: f.email.value, password: f.password.value })); }\n      catch (err) { $('#err-login').textContent = err.message; }\n      finally { btn.disabled = false; }\n    });\n  }\n\n  function onAuthenticated(res) {\n    state.token = res.token;\n    store.set(res.token);\n    state.me = res.me;\n    connect();\n  }\n\n  function logoutLocal(message) {\n    state.ignoreDisconnect = true;\n    if (state.socket) state.socket.disconnect();\n    state.socket = null; state.token = null; state.me = null; state.game = null; state.invite = null;\n    state.tab = 'home'; state.chat.convs = []; state.chat.msgs = []; state.friends = { friends: [], incoming: [], outgoing: [] }; setUnread(0); setPending(0); resetGameChat();\n    store.clear();\n    closeModal();\n    showScreen('auth');\n    if (message) toast(message);\n  }\n\n  /* ---------------- Temps réel ---------------- */\n\n  function connect() {\n    if (state.socket) state.socket.disconnect();\n    state.ignoreDisconnect = false;\n    const socket = io({ auth: { token: state.token }, reconnectionDelayMax: 3000 });\n    state.socket = socket;\n    socket.on('connect_error', (err) => { if (err && err.message === 'unauthorized') logoutLocal('Session expirée, reconnecte-toi.'); });\n    socket.on('init', (d) => {\n      state.me = d.me; state.lobby = d.lobby; state.game = d.game; state.sel = null;\n      state.gameDeadline = d.game && d.game.timeLeft != null ? Date.now() + d.game.timeLeft : null;\n      state.invite = null;\n      closeModal();\n      setUnread(d.unread || 0); setPending(d.pendingFriends || 0);\n      if (d.invite) onInviteNew(d.invite);\n      renderAll();\n      loadFriends(); loadComps(); loadHidden();\n      if (chatVisible() && state.chat.view === 'list') loadList();\n    });\n    socket.on('lobby:update', (l) => { state.lobby = l; onLobbyUpdate(); });\n    socket.on('me:update', (u) => { Object.assign(state.me, u); updateTop(); if (!state.game && state.tab === 'profile') renderProfile(); if (!state.game && state.tab === 'home') renderHome(); });\n    socket.on('friends:update', (u) => { if (u && u.note) toast(u.note); loadFriends(); });\n    socket.on('group:update', () => { if (state.tab === 'chat' && !state.game) { loadList().then(() => { if (state.chat.view === 'conv' && state.chat.key && state.chat.key.startsWith('grp:')) refreshGroupHeader(); }); } else loadList(); });\n    socket.on('comp:update', () => loadComps());\n    socket.on('comp:notify', (n) => toast(n.text));\n    socket.on('invite:new', onInviteNew);\n    socket.on('invite:ended', onInviteEnded);\n    socket.on('game:state', (g) => {\n      const prev = state.game;\n      const rolled = prev && prev.id === g.id && g.type === 'ludo' && g.lastRoll && (!prev.lastRoll || prev.lastRoll.v !== g.lastRoll.v || prev.lastRoll.by !== g.lastRoll.by || prev.dice !== g.dice);\n      state.game = g; state.sel = null;\n      state.gameDeadline = g.timeLeft != null ? Date.now() + g.timeLeft : null;\n      state.rolling = !!rolled;\n      closeModal(); state.invite = null;\n      renderAll();\n    });\n    socket.on('chat:new', onChatNew);\n    socket.on('chat:deleted', onChatDeleted);\n    socket.on('gamechat:msg', onGameChat);\n    socket.on('session:replaced', () => logoutLocal(\"Tu t'es connecté ailleurs : cette fenêtre est déconnectée.\"));\n    socket.on('disconnect', () => { if (!state.ignoreDisconnect) toast('Connexion perdue, reconnexion…'); });\n  }\n\n  /* ---------------- Invitations ---------------- */\n\n  function onInviteNew(inv) {\n    state.invite = inv;\n    state.inviteDeadline = Date.now() + inv.timeLeft;\n    const incoming = inv.to.id === state.me.id;\n    const other = incoming ? inv.from : inv.to;\n    const g = GAMES[inv.game];\n    openModal(\n      h('div', { class: 'big' }, other.avatar),\n      incoming\n        ? h('div', {}, h('h2', {}, `${other.pseudo} te défie !`), h('p', { class: 'muted' }, `${g.icon} ${g.name}`))\n        : h('div', {}, h('h2', {}, `En attente de ${other.pseudo}…`), h('p', { class: 'muted' }, `Invitation envoyée : ${g.icon} ${g.name}`)),\n      inv.comps && inv.comps.length ? h('p', { class: 'gbanner' }, `🏆 Compte pour : ${inv.comps.map((c) => c.name).join(', ')}`) : null,\n      h('div', { class: 'bar' }, h('i', { id: 'invite-bar' })),\n      h('div', { class: 'actions' }, incoming\n        ? [h('button', { class: 'btn good', on: { click: () => emit('invite:respond', { id: inv.id, accept: true }) } }, 'Accepter'),\n           h('button', { class: 'btn danger', on: { click: () => emit('invite:respond', { id: inv.id, accept: false }) } }, 'Refuser')]\n        : h('button', { class: 'btn', on: { click: () => emit('invite:cancel', { id: inv.id }) } }, 'Annuler')),\n    );\n    $('#modal').classList.add('center');\n  }\n  function onInviteEnded({ id, reason }) {\n    const inv = state.invite;\n    if (!inv || inv.id !== id) return;\n    state.invite = null;\n    closeModal();\n    if (reason === 'accepted') return;\n    const iSent = inv.from.id === state.me.id;\n    const other = iSent ? inv.to : inv.from;\n    const msgs = {\n      declined: `${other.pseudo} a refusé le défi.`,\n      expired: iSent ? `${other.pseudo} n'a pas répondu à temps.` : `L'invitation de ${other.pseudo} a expiré.`,\n      cancelled: iSent ? null : `${other.pseudo} a annulé son invitation.`,\n      unavailable: `${other.pseudo} n'est plus disponible.`,\n    };\n    if (msgs[reason]) toast(msgs[reason]);\n  }\n\n  /* ---------------- Outils d'interface ---------------- */\n\n  function statsRows(stats) {\n    const cell = (b) => (b ? `${b.w} · ${b.d} · ${b.l}` : '0 · 0 · 0');\n    return GAME_IDS.map((g) => {\n      const s = (stats && stats[g]) || {};\n      return h('tr', {}, h('th', {}, `${GAMES[g].icon} ${GAMES[g].name}`), h('td', {}, cell(s.human)), h('td', {}, cell(s.cpu)));\n    });\n  }\n  async function openAvatarModal() {\n    let avatars = [];\n    try { avatars = (await (await fetch('/api/config')).json()).avatars || []; } catch { return; }\n    const box = h('div', { class: 'avatars' });\n    renderAvatarPicker(box, avatars, async (a) => { closeModal(); await emit('profile:avatar', { avatar: a }); });\n    markAvatar(box, state.me.avatar);\n    openModal(h('h2', {}, 'Choisis ton avatar'), box, h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n  /* ---------------- Navigation par onglets ---------------- */\n\n  const TABS = ['home', 'online', 'chat', 'comps', 'profile'];\n  const chatVisible = () => state.tab === 'chat' && !state.game;\n  function setTab(tab) {\n    if (!TABS.includes(tab)) tab = 'home';\n    if (tab === 'chat') { state.chat.view = 'list'; state.chat.key = null; }\n    if (tab === 'comps') { state.comps.view = 'list'; }\n    state.tab = tab;\n    renderAll();\n    if (tab === 'chat') loadList();\n    if (tab === 'online') loadFriends();\n    if (tab === 'comps') loadComps();\n  }\n  function updateTabs() {\n    for (const b of $$('.tabbtn')) b.classList.toggle('active', b.dataset.tab === state.tab);\n  }\n  function updateTop() {\n    $('#who').textContent = state.me.pseudo;\n    $('#top-av').textContent = state.me.avatar;\n  }\n  const totalWins = (stats) => GAME_IDS.reduce((n, g) => n + (((stats || {})[g] || {}).human || { w: 0 }).w + (((stats || {})[g] || {}).cpu || { w: 0 }).w, 0);\n  const totalPts = (stats) => GAME_IDS.reduce((n, g) => { const b = ((stats || {})[g] || {}).human || { w: 0, d: 0 }; return n + b.w * 3 + b.d; }, 0);\n  const freePlayers = () => state.lobby.players.filter((p) => p.id !== state.me.id && p.status === 'free');\n  const isFriend = (id) => state.friends.friends.some((f) => f.id === id);\n\n  /* ---------------- Accueil : les jeux ---------------- */\n\n  const THEME = {\n    p4: { fg: '🔴', wm: '🟡', tag: 'Aligne 4 pions avant ton rival' },\n    rps: { fg: '✌️', wm: '✊', tag: 'Pierre, feuille, ciseaux : au meilleur des 3' },\n    dames: { fg: '⚫', wm: '⚪', tag: 'Dames internationales 10 × 10' },\n    echecs: { fg: '♞', wm: '♛', tag: 'Règles complètes, du roque au mat' },\n    ludo: { fg: '🎲', wm: '🎯', tag: 'Chaque dé peut tout changer' },\n    awale: { fg: '🌰', wm: '🪘', tag: 'Le grand jeu de semis africain', cat: 'Africains' },\n    othello: { fg: '⚫', wm: '⚪', tag: 'Retourne les pions adverses', cat: 'Stratégie' },\n    gomoku: { fg: '⭕', wm: '❌', tag: 'Aligne 5 pions avant lui', cat: 'Stratégie' },\n    go: { fg: '⚪', wm: '🏯', tag: 'Le jeu de territoire millénaire', cat: 'Classiques' },\n    navale: { fg: '🚢', wm: '⚓', tag: 'Coule toute la flotte ennemie', cat: 'Stratégie' },\n    memoire: { fg: '🃏', wm: '🧠', tag: 'Retrouve les paires', cat: 'Mémoire & quiz' },\n    quiz: { fg: '🧠', wm: '❓', tag: '10 questions : sois le plus rapide', cat: 'Mémoire & quiz' },\n  };\n  Object.assign(THEME.p4, { cat: 'Stratégie' }); Object.assign(THEME.rps, { cat: 'Chance' }); Object.assign(THEME.dames, { cat: 'Classiques' });\n  Object.assign(THEME.echecs, { cat: 'Classiques' }); Object.assign(THEME.ludo, { cat: 'Chance' });\n  const CATS = ['Tous', 'Classiques', 'Stratégie', 'Africains', 'Chance', 'Mémoire & quiz'];\n  function renderHome() {\n    const me = state.me;\n    const shown = GAME_IDS.filter((g) => !state.homeCat || state.homeCat === 'Tous' || THEME[g].cat === state.homeCat);\n    const cards = shown.map((g, i) => {\n      const t = THEME[g];\n      return h('button', { class: `gcard th-${g} ${i === shown.length - 1 && shown.length % 2 === 1 ? 'wide' : ''}`, on: { click: () => openGameSheet(g) }, 'aria-label': `Jouer à ${GAMES[g].name}` },\n        h('span', { class: 'wm' }, VS + t.wm), h('span', { class: 'fg' }, t.fg + (g === 'echecs' ? VS : '')),\n        h('span', { class: 'gn' }, GAMES[g].name), h('span', { class: 'gt' }, t.tag), h('span', { class: 'go' }, 'Jouer ▸'));\n    });\n    $('#home').replaceChildren(\n      h('div', { class: 'hero2' },\n        h('h1', {}, `Salut ${me.pseudo} 👋`),\n        h('p', {}, 'À quel jeu veux-tu jouer aujourd\\'hui ?'),\n        h('div', { class: 'chips' },\n          h('span', { class: 'chip2', id: 'home-online' }, `🟢 ${state.lobby.online} en ligne`),\n          h('span', { class: 'chip2' }, `🏆 ${totalWins(me.stats)} victoire${totalWins(me.stats) > 1 ? 's' : ''}`),\n          h('span', { class: 'chip2' }, `⭐ ${totalPts(me.stats)} pts`))),\n      h('button', { class: 'worldban', on: { click: openWorld } }, h('span', { class: 'wbe' }, '🌍'), h('span', { class: 'wbt' }, h('strong', {}, \"Ayito — le monde sauvage\"), h('small', {}, \"Explore, capture des créatures d'Afrique de l'Ouest, combats !\")), h('span', { class: 'go' }, 'Explorer ▸')),\n      h('div', { class: 'sec-h' }, h('h2', {}, `🎮 Choisis ton jeu (${GAME_IDS.length})`)),\n      h('div', { class: 'pickrow', style: 'margin-bottom:.8rem' }, CATS.map((c) => h('button', { class: (state.homeCat || 'Tous') === c ? 'on' : '', on: { click: () => { state.homeCat = c; renderHome(); } } }, c))),\n      h('div', { class: 'games-grid' }, cards),\n      h('div', { class: 'sec-h' }, h('h2', {}, '🏆 Championnats'), h('button', { class: 'linkbtn', on: { click: () => setTab('comps') } }, 'Voir tout')),\n      h('div', { id: 'home-comps' }));\n    renderHomeComps();\n  }\n  function renderHomeComps() {\n    const box = $('#home-comps');\n    if (!box) return;\n    const live = state.comps.list.filter((c) => c.status !== 'finished').slice(0, 2);\n    box.replaceChildren(...(live.length ? live.map(compCard) : [h('div', { class: 'empty-box' }, 'Aucun championnat en cours pour le moment.')]));\n  }\n  function openGameSheet(g) {\n    const info = GAMES[g], t = THEME[g];\n    const free = freePlayers().sort((a, b) => Number(isFriend(b.id)) - Number(isFriend(a.id))).slice(0, 5);\n    const levels = [['Niveau 1', 'Débutant'], ['Niveau 2', 'Malin'], ['Niveau 3', 'Redoutable']].map(([n, d], i) =>\n      h('button', { class: 'level', on: { click: () => { closeModal(); emit('cpu:start', { game: g, level: i + 1 }); } } }, h('strong', {}, n), h('span', {}, d)));\n    openModal(\n      h('div', { class: `sheet-head th-${g}` }, h('span', { class: 'ic' }, t.fg + (g === 'echecs' ? VS : '')), h('div', {}, h('h2', {}, info.name), h('p', {}, t.tag))),\n      h('div', { class: 'sec-title', style: 'margin-top:0' }, '🤖 Contre l\\'ordinateur'),\n      h('div', { class: 'lv3' }, levels),\n      h('div', { class: 'sec-title' }, '⚔️ Défier un joueur'),\n      free.length ? free.map((p) => h('div', { class: 'prow' }, h('span', { class: 'av' }, p.avatar, h('i', { class: 'pd free' })),\n        h('div', { class: 'mid' }, h('div', { class: 'nm' }, p.pseudo), h('div', { class: 'st' }, isFriend(p.id) ? 'Ami · disponible' : 'Disponible')),\n        h('div', { class: 'acts' }, h('button', { class: 'btn small primary', on: { click: () => { closeModal(); emit('lobby:challenge', { targetId: p.id, game: g }); } } }, 'Défier'))))\n        : h('div', { class: 'empty-box' }, 'Personne n\\'est disponible pour l\\'instant.', h('div', {}, h('button', { class: 'linkbtn', on: { click: () => { closeModal(); setTab('online'); } } }, 'Voir qui est en ligne'))),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: () => showRules(g) } }, '📖 Règles'), h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n\n  /* ---------------- En ligne : joueurs, amis, demandes ---------------- */\n\n  const STATUS_TXT = { free: 'Disponible', playing: 'En partie', invite: 'Dans un défi', offline: 'Hors ligne' };\n  async function loadFriends() {\n    const res = await emit('friends:list');\n    if (res.ok) applyFriends(res);\n  }\n  function applyFriends(res) {\n    state.friends = { friends: res.friends, incoming: res.incoming, outgoing: res.outgoing };\n    setPending(res.incoming.length);\n    if (state.tab === 'online' && !state.game) renderOnlineList();\n  }\n  function setPending(n) {\n    state.pending = n;\n    const b = $('#friend-badge');\n    b.hidden = n === 0;\n    b.textContent = String(n);\n  }\n  function liveStatus(id) {\n    const p = state.lobby.players.find((x) => x.id === id);\n    return p ? p.status : 'offline';\n  }\n  function renderOnline() {\n    const seg = (id, label, badge) => h('button', { class: state.onlineSeg === id ? 'on' : '', on: { click: () => { state.onlineSeg = id; renderOnline(); } } }, label, badge ? h('span', { class: 'badge' }, String(badge)) : null);\n    $('#online').replaceChildren(\n      h('div', { class: 'page-title' }, h('h1', {}, '🟢 En ligne'), h('span', { class: 'pill', id: 'online-count' }, `${state.lobby.online} connecté${state.lobby.online > 1 ? 's' : ''}`)),\n      h('div', { class: 'seg' }, seg('all', 'Joueurs'), seg('friends', `Amis (${state.friends.friends.length})`), seg('requests', 'Demandes', state.friends.incoming.length)),\n      state.onlineSeg !== 'requests' ? h('input', { type: 'search', id: 'online-q', placeholder: 'Chercher un joueur…', 'aria-label': 'Chercher un joueur', value: state.onlineQ, style: 'margin-bottom:.8rem',\n        on: { input: (e) => { state.onlineQ = e.target.value; renderOnlineList(); } } }) : null,\n      h('div', { id: 'online-list' }));\n    renderOnlineList();\n  }\n  function friendBtn(p) {\n    if (isFriend(p.id)) return h('span', { class: 'pillbtn' }, '✓ Ami');\n    if (state.friends.outgoing.some((r) => r.to.id === p.id)) return h('span', { class: 'pillbtn' }, 'Demande envoyée');\n    const inc = state.friends.incoming.find((r) => r.from.id === p.id);\n    if (inc) return h('button', { class: 'btn small good', on: { click: () => respondFriend(inc.id, true) } }, 'Accepter');\n    return h('button', { class: 'btn small icon', title: 'Ajouter en ami', 'aria-label': `Ajouter ${p.pseudo} en ami`, on: { click: () => requestFriend(p) } }, '➕ Ami');\n  }\n  /* ---------- Administrateur : masquer un membre ---------- */\n  const isHiddenId = (p) => !!(p && (p.hidden || (state.hiddenIds && state.hiddenIds.has(p.id))));\n  async function loadHidden() {\n    state.hiddenIds = new Set(); state.hiddenUsers = [];\n    if (!state.me || !state.me.admin) return;\n    const r = await emit('admin:hidden', {});\n    if (r.ok) { state.hiddenIds = new Set(r.users.map((u) => u.id)); state.hiddenUsers = r.users; }\n    if (state.tab === 'profile' && !state.game) renderProfile();\n  }\n  async function setHidden(p, on) {\n    const r = await emit('admin:hide', { target: p.id, on });\n    if (!r.ok) return false;\n    await loadHidden();\n    toast(on ? `🙈 ${p.pseudo} est masqué : il n'apparaît plus qu'à toi et ne voit que toi.` : `👀 ${p.pseudo} est de nouveau visible.`);\n    if (state.tab === 'online' && !state.game) renderOnlineList();\n    return true;\n  }\n  function hideBtn(p) {\n    if (!state.me || !state.me.admin || p.id === state.me.id) return null;\n    const hid = isHiddenId(p);\n    return h('button', { class: 'btn small icon', title: hid ? 'Réafficher' : 'Masquer', 'aria-label': `${hid ? 'Réafficher' : 'Masquer'} ${p.pseudo}`,\n      on: { click: () => hid ? setHidden(p, false)\n        : confirmModal(`Masquer ${p.pseudo} ?`, `${p.pseudo} disparaîtra de toutes les listes des autres joueurs et ne verra plus personne d'autre que toi. Il ne sera pas prévenu. Tu pourras le réafficher à tout moment.`, '🙈 Masquer', () => setHidden(p, true)) } }, hid ? '👀' : '🙈');\n  }\n  function hideMemberModal() {\n    const list = h('div', {}); const q = h('input', { type: 'search', placeholder: 'Chercher un membre…', 'aria-label': 'Chercher un membre' });\n    const draw = async () => {\n      const r = await emit('chat:users', { q: q.value });\n      if (!r.ok) return;\n      list.replaceChildren(...(r.users.length ? r.users.map((u) => h('div', { class: 'prow' }, h('span', { class: 'av' }, u.avatar), h('div', { class: 'mid' }, h('div', { class: 'nm' }, u.pseudo), h('div', { class: 'st' }, isHiddenId(u) ? '🙈 Masqué' : '')),\n        h('div', { class: 'acts' }, h('button', { class: `btn small ${isHiddenId(u) ? '' : 'danger'}`, on: { click: async (e) => { e.target.disabled = true; const hid = isHiddenId(u); if (await setHidden(u, !hid)) draw(); else e.target.disabled = false; } } }, isHiddenId(u) ? 'Réafficher' : 'Masquer'))))\n        : [h('div', { class: 'empty-box' }, 'Aucun membre trouvé.')]));\n    };\n    q.addEventListener('input', draw);\n    openModal(h('h2', {}, '🙈 Masquer un membre'), h('p', { class: 'muted small' }, 'Un membre masqué disparaît pour tout le monde sauf toi, et ne voit plus que toi.'), q, list, h('div', { class: 'actions' }, h('button', { class: 'btn primary', on: { click: closeModal } }, 'Terminé')));\n    draw();\n  }\n  function personRow(p, status, extra) {\n    const free = status === 'free';\n    return h('div', { class: `prow ${status === 'offline' ? 'dim' : ''}` },\n      h('span', { class: 'av' }, p.avatar, h('i', { class: `pd ${status}` })),\n      h('div', { class: 'mid' }, h('div', { class: 'nm' }, p.pseudo), h('div', { class: 'st' }, (isHiddenId(p) ? '🙈 Masqué · ' : '') + (STATUS_TXT[status] || ''))),\n      h('div', { class: 'acts' },\n        hideBtn(p),\n        free ? h('button', { class: 'btn small primary', on: { click: () => chooseGameFor(p) } }, '⚔️ Défier') : null,\n        h('button', { class: 'btn small icon', title: 'Écrire', 'aria-label': `Écrire à ${p.pseudo}`, on: { click: () => openDm(p) } }, '💬'),\n        extra));\n  }\n  function renderOnlineList() {\n    const box = $('#online-list');\n    if (!box) return;\n    const q = state.onlineQ.trim().toLowerCase();\n    const match = (p) => !q || p.pseudo.toLowerCase().includes(q);\n    const nodes = [];\n    if (state.onlineSeg === 'all') {\n      const others = state.lobby.players.filter((p) => p.id !== state.me.id && match(p));\n      const free = others.filter((p) => p.status === 'free'), busy = others.filter((p) => p.status !== 'free');\n      nodes.push(h('div', { class: 'sec-title' }, `Disponibles (${free.length})`));\n      nodes.push(...(free.length ? free.map((p) => personRow(p, 'free', friendBtn(p))) : [h('div', { class: 'empty-box' }, h('div', { class: 'big' }, '🕹️'), q ? 'Aucun joueur disponible ne correspond.' : \"Personne d'autre n'est disponible pour l'instant. Partage le lien du site à tes amis !\")]));\n      if (busy.length) { nodes.push(h('div', { class: 'sec-title' }, `En partie (${busy.length})`)); nodes.push(...busy.map((p) => personRow(p, p.status, friendBtn(p)))); }\n    } else if (state.onlineSeg === 'friends') {\n      const list = state.friends.friends.filter(match).map((f) => ({ ...f, status: liveStatus(f.id) }));\n      list.sort((a, b) => Number(b.status === 'free') - Number(a.status === 'free') || Number(b.status !== 'offline') - Number(a.status !== 'offline') || a.pseudo.localeCompare(b.pseudo));\n      nodes.push(...(list.length ? list.map((f) => personRow(f, f.status, h('button', { class: 'btn small icon', title: 'Options', 'aria-label': `Options pour ${f.pseudo}`, on: { click: () => friendMenu(f) } }, '⋯')))\n        : [h('div', { class: 'empty-box' }, h('div', { class: 'big' }, '🤝'), state.friends.friends.length ? 'Aucun ami ne correspond.' : 'Tu n\\'as pas encore d\\'ami. Ajoute des joueurs avec « ➕ Ami » dans l\\'onglet Joueurs.')]));\n    } else {\n      const inc = state.friends.incoming, out = state.friends.outgoing;\n      nodes.push(h('div', { class: 'sec-title' }, `Reçues (${inc.length})`));\n      nodes.push(...(inc.length ? inc.map((r) => h('div', { class: 'prow' }, h('span', { class: 'av' }, r.from.avatar), h('div', { class: 'mid' }, h('div', { class: 'nm' }, r.from.pseudo), h('div', { class: 'st' }, 'veut devenir ton ami')),\n        h('div', { class: 'acts' }, h('button', { class: 'btn small good', on: { click: () => respondFriend(r.id, true) } }, 'Accepter'), h('button', { class: 'btn small danger', on: { click: () => respondFriend(r.id, false) } }, 'Refuser'))))\n        : [h('div', { class: 'empty-box' }, 'Aucune demande reçue.')]));\n      if (out.length) {\n        nodes.push(h('div', { class: 'sec-title' }, `Envoyées (${out.length})`));\n        nodes.push(...out.map((r) => h('div', { class: 'prow' }, h('span', { class: 'av' }, r.to.avatar), h('div', { class: 'mid' }, h('div', { class: 'nm' }, r.to.pseudo), h('div', { class: 'st' }, 'en attente de réponse')),\n          h('div', { class: 'acts' }, h('button', { class: 'btn small', on: { click: async () => { const res = await emit('friends:cancel', { id: r.id }); if (res.ok) applyFriends(res); } } }, 'Annuler')))));\n      }\n    }\n    box.replaceChildren(...nodes);\n    const oc = $('#online-count');\n    if (oc) oc.textContent = `${state.lobby.online} connecté${state.lobby.online > 1 ? 's' : ''}`;\n  }\n  async function requestFriend(p) {\n    const res = await emit('friends:request', { target: p.id });\n    if (!res.ok) return;\n    applyFriends(res);\n    toast(res.becameFriends ? `🎉 Toi et ${p.pseudo} êtes amis !` : `Demande envoyée à ${p.pseudo}.`);\n  }\n  async function respondFriend(id, accept) {\n    const res = await emit('friends:respond', { id, accept });\n    if (res.ok) { applyFriends(res); toast(accept ? '🎉 Nouvel ami ajouté !' : 'Demande refusée.'); }\n  }\n  function friendMenu(f) {\n    openModal(h('div', { class: 'big', style: 'text-align:center' }, f.avatar), h('h2', { style: 'text-align:center' }, f.pseudo),\n      h('div', { class: 'picklist' },\n        h('button', { class: 'btn', on: { click: () => { closeModal(); openDm(f); } } }, '💬 Écrire'),\n        h('button', { class: 'btn danger', on: { click: async () => { closeModal(); const res = await emit('friends:remove', { target: f.id }); if (res.ok) { applyFriends(res); toast(`${f.pseudo} n'est plus dans tes amis.`); } } } }, '🗑️ Retirer des amis')),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n  function chooseGameFor(p, preset) {\n    if (preset) return emit('lobby:challenge', { targetId: p.id, game: preset });\n    openModal(h('h2', {}, `Défier ${p.pseudo}`), h('p', { class: 'muted' }, 'Choisis le jeu :'),\n      h('div', { class: 'picklist' }, GAME_IDS.map((g) =>\n        h('button', { class: 'btn', on: { click: () => { closeModal(); emit('lobby:challenge', { targetId: p.id, game: g }); } } }, h('span', {}, GAMES[g].icon), GAMES[g].name))),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Annuler')));\n  }\n  function openDm(p) {\n    state.tab = 'chat'; state.chat.view = 'list'; state.chat.key = null;\n    renderAll();\n    openConv(p.id, p);\n  }\n  function onLobbyUpdate() {\n    if (state.game) return;\n    if (state.tab === 'online') renderOnlineList();\n    if (state.tab === 'home') { const el = $('#home-online'); if (el) el.textContent = `🟢 ${state.lobby.online} en ligne`; }\n  }\n\n  /* ---------------- Profil ---------------- */\n\n  function renderProfile() {\n    const me = state.me;\n    $('#profile').replaceChildren(\n      h('div', { class: 'hero2' }, h('div', { class: 'profile-hero' },\n        h('button', { class: 'big-av', title: \"Changer d'avatar\", 'aria-label': \"Changer d'avatar\", on: { click: openAvatarModal } }, me.avatar),\n        h('div', {}, h('h1', {}, me.pseudo, me.admin ? h('span', { class: 'tag-admin' }, 'ADMIN') : null), h('p', {}, 'Touche ton avatar pour le changer')))),\n      h('div', { class: 'card' },\n        h('h2', {}, '📊 Mes statistiques'),\n        h('table', { class: 'stats' },\n          h('thead', {}, h('tr', {}, h('th', {}, 'Victoires · nuls · défaites'), h('th', {}, 'Joueurs'), h('th', {}, 'Ordi'))),\n          h('tbody', {}, statsRows(me.stats))),\n        h('p', { class: 'muted small' }, `Points contre des joueurs (3 par victoire, 1 par nul) : ${totalPts(me.stats)}`)),\n      me.admin ? h('div', { class: 'card' }, h('h2', {}, '🛡️ Administrateur'),\n        h('p', { class: 'muted small' }, 'Un membre masqué disparaît de toutes les listes des autres joueurs et ne voit plus que toi.'),\n        (state.hiddenUsers || []).length ? (state.hiddenUsers || []).map((u) => h('div', { class: 'prow' }, h('span', { class: 'av' }, u.avatar), h('div', { class: 'mid' }, h('div', { class: 'nm' }, u.pseudo), h('div', { class: 'st' }, '🙈 Masqué')),\n          h('div', { class: 'acts' }, h('button', { class: 'btn small', on: { click: () => setHidden(u, false) } }, 'Réafficher')))) : h('div', { class: 'empty-box' }, 'Aucun membre masqué.'),\n        h('div', { style: 'margin-top:.6rem' }, h('button', { class: 'btn', on: { click: hideMemberModal } }, '🙈 Masquer un membre'))) : null,\n      h('div', { class: 'card' },\n        h('div', { class: 'row', style: 'flex-wrap:wrap' },\n          state.installEvent ? h('button', { class: 'btn primary', on: { click: installApp } }, '📲 Installer l\\'application') : null,\n          h('button', { class: 'btn danger', on: { click: doLogout } }, 'Déconnexion'))));\n  }\n  async function doLogout() {\n    try { await api('/api/logout'); } catch { /* déconnexion locale quand même */ }\n    logoutLocal();\n  }\n  async function installApp() {\n    const e = state.installEvent; if (!e) return;\n    e.prompt(); try { await e.userChoice; } catch { /* ignoré */ }\n    state.installEvent = null; $('#install').hidden = true;\n    if (state.tab === 'profile') renderProfile();\n  }\n\n  /* ---------------- Championnats ---------------- */\n\n  const cstat = { open: 'Inscriptions ouvertes', running: 'En cours', finished: 'Terminé' };\n  async function loadComps() {\n    const res = await emit('comp:list');\n    if (!res.ok) return;\n    state.comps.list = res.comps; state.comps.admin = res.admin;\n    if (state.me) { const was = state.me.admin; state.me.admin = res.admin; if (res.admin && !was) loadHidden(); }\n    if (state.comps.view === 'detail' && state.comps.id) openComp(state.comps.id, true); // met à jour les données même pendant une partie\n    else if (state.tab === 'comps' && !state.game) renderComps();\n    if (state.tab === 'home' && !state.game) renderHomeComps();\n  }\n  function compCard(c) {\n    const info = GAMES[c.game];\n    const pct = c.total ? Math.round((c.played / c.total) * 100) : 0;\n    let line = `${c.members} participant${c.members > 1 ? 's' : ''}`;\n    if (c.status === 'running') line += ` · ${c.played}/${c.total} matchs`;\n    if (c.status === 'finished' && c.champion) line = `🥇 ${c.champion.pseudo}`;\n    return h('button', { class: 'ccard', on: { click: () => { state.tab = 'comps'; state.comps.view = 'detail'; state.comps.id = c.id; renderAll(); openComp(c.id); } } },\n      h('span', { class: `cic th-${c.game}` }, info.icon),\n      h('span', { class: 'mid' },\n        h('span', { class: 'cn', style: 'display:block' }, c.name),\n        h('span', { class: 'cs', style: 'display:block' }, `${info.name} · ${line}`),\n        c.status === 'running' ? h('span', { class: 'mini-bar', style: 'display:block' }, h('i', { style: `width:${pct}%` })) : null),\n      h('span', { style: 'text-align:right' }, h('span', { class: `pill2 ${c.status}` }, cstat[c.status]),\n        c.joined && c.rank ? h('span', { class: 'cs', style: 'display:block;margin-top:.2rem' }, `${c.rank}ᵉ · ${c.pts} pts`) : c.joined ? h('span', { class: 'cs', style: 'display:block;margin-top:.2rem' }, 'Inscrit ✓') : null));\n  }\n  function renderComps() {\n    if (state.comps.view === 'detail' && state.comps.detail) return renderCompDetail(state.comps.detail);\n    const seg = (id, label) => h('button', { class: state.comps.seg === id ? 'on' : '', on: { click: () => { state.comps.seg = id; renderComps(); if (id === 'rank') loadRank(); } } }, label);\n    $('#comps').replaceChildren(\n      h('div', { class: 'page-title' }, h('h1', {}, '🏆 Championnats'),\n        state.comps.admin ? h('button', { class: 'btn small primary', on: { click: createCompModal } }, '＋ Créer') : null),\n      h('div', { class: 'seg' }, seg('comps', 'Championnats'), seg('rank', 'Classement général')),\n      h('div', { class: 'rule-pill' }, '🏅 Victoire : 3 pts · Match nul : 1 pt chacun · Défaite : 0 pt'),\n      h('div', { id: 'comps-body' }));\n    if (state.comps.seg === 'rank') return renderRank();\n    const list = state.comps.list;\n    $('#comps-body').replaceChildren(...(list.length ? list.map(compCard) : [h('div', { class: 'empty-box' }, h('div', { class: 'big' }, '🏟️'),\n      state.comps.admin ? 'Aucun championnat. Crée le premier avec « ＋ Créer » !' : \"Aucun championnat pour l'instant. L'administrateur en créera bientôt.\")]));\n  }\n  async function loadRank() {\n    const res = await emit('rank:get', { game: state.comps.rankGame });\n    if (!res.ok) return;\n    state.comps.rank = res.rows;\n    if (state.tab === 'comps' && state.comps.seg === 'rank' && state.comps.view === 'list') renderRank();\n  }\n  function standingsTable(rows, withPlayed) {\n    return h('table', { class: 'stand' },\n      h('thead', {}, h('tr', {}, h('th', {}, '#'), h('th', { style: 'text-align:left' }, 'Joueur'), h('th', {}, 'J'), h('th', {}, 'V'), h('th', {}, 'N'), h('th', {}, 'D'), h('th', {}, 'Pts'))),\n      h('tbody', {}, rows.map((r) => h('tr', { class: r.id === state.me.id ? 'me' : '' },\n        h('td', { class: 'rk' }, r.rank === 1 ? '🥇' : r.rank === 2 ? '🥈' : r.rank === 3 ? '🥉' : String(r.rank)),\n        h('td', { class: 'pl' }, `${r.avatar} ${r.pseudo}`), h('td', {}, String(r.p)), h('td', {}, String(r.w)), h('td', {}, String(r.d)), h('td', {}, String(r.l)), h('td', { class: 'pts' }, String(r.pts))))));\n  }\n  function podium(rows) {\n    const top = rows.slice(0, 3);\n    if (top.length < 2 || top[0].pts === 0) return null;\n    const cell = (r, cls, medal) => h('div', { class: `pc2 ${cls}` }, h('span', {}, medal), h('span', { class: 'av' }, r.avatar), h('span', { class: 'nm' }, r.pseudo), h('span', {}, `${r.pts} pts`));\n    return h('div', { class: 'podium' }, top[1] ? cell(top[1], 'p2', '🥈') : h('div'), cell(top[0], 'p1', '🥇'), top[2] ? cell(top[2], 'p3', '🥉') : h('div'));\n  }\n  function renderRank() {\n    const body = $('#comps-body');\n    const pick = h('div', { class: 'pickrow', style: 'margin-bottom:.8rem' }, GAME_IDS.map((g) => h('button', { class: state.comps.rankGame === g ? 'on' : '', on: { click: () => { state.comps.rankGame = g; renderComps(); loadRank(); } } }, `${GAMES[g].icon} ${GAMES[g].name}`)));\n    const rows = state.comps.rank || [];\n    body.replaceChildren(pick, h('div', { class: 'card' }, h('h2', {}, `Classement · ${GAMES[state.comps.rankGame].name}`),\n      rows.length ? [podium(rows), standingsTable(rows)] : h('div', { class: 'empty-box' }, 'Personne n\\'a encore joué de duel à ce jeu.'),\n      h('p', { class: 'muted small' }, 'Calculé sur tous les duels entre joueurs (contre l\\'ordinateur, ça ne compte pas).')));\n  }\n  async function openComp(id, quiet) {\n    const res = await emit('comp:get', { id });\n    if (!res.ok) { state.comps.view = 'list'; state.comps.id = null; return renderComps(); }\n    state.comps.view = 'detail'; state.comps.id = id; state.comps.detail = res;\n    if (state.tab === 'comps' && !state.game) renderCompDetail(res);\n    if (!quiet) window.scrollTo(0, 0);\n  }\n  function renderCompDetail(d) {\n    const c = d.comp, info = GAMES[c.game];\n    const admin = d.admin;\n    const act = (label, cls, fn) => h('button', { class: `btn small ${cls || ''}`, on: { click: fn } }, label);\n    const call = (ev, extra, msg) => async () => { const r = await emit(ev, { id: c.id, ...(extra || {}) }); if (r.ok && msg) toast(msg); };\n    const buttons = [];\n    if (c.status === 'open') {\n      buttons.push(c.joined ? act('Se retirer', '', call('comp:leave')) : act('✋ Participer', 'primary', call('comp:join', null, 'Tu es inscrit !')));\n      if (admin) { buttons.push(act('🚀 Démarrer', 'good', call('comp:start'))); buttons.push(act('＋ Ajouter un joueur', '', () => addPlayerModal(c))); }\n    }\n    if (admin && c.status === 'running') buttons.push(act('🏁 Terminer', 'good', () => confirmModal('Terminer le championnat ?', 'Le classement actuel sera figé et le premier sera déclaré champion.', 'Terminer', call('comp:finish'))));\n    if (admin) buttons.push(act('🗑️ Supprimer', 'danger', () => confirmModal('Supprimer ce championnat ?', 'Le classement et les résultats seront perdus.', 'Supprimer', async () => { const r = await emit('comp:delete', { id: c.id }); if (r.ok) { state.comps.view = 'list'; renderAll(); loadComps(); } })));\n    const rem = d.remaining;\n    const memberRows = c.status === 'open' ? d.members : null;\n    $('#comps').replaceChildren(\n      h('div', { class: 'page-title' }, h('button', { class: 'btn small', on: { click: () => { state.comps.view = 'list'; renderComps(); } } }, '← Retour'), h('span', { class: `pill2 ${c.status}` }, cstat[c.status])),\n      h('div', { class: `hero2 th-${c.game}` }, h('h1', {}, `${info.icon} ${c.name}`), h('p', {}, `${info.name} · ${c.legs === 2 ? 'aller-retour' : 'une rencontre par paire'} · ${c.members} participant${c.members > 1 ? 's' : ''}`),\n        c.status === 'finished' && c.champion ? h('div', { class: 'chips' }, h('span', { class: 'chip2' }, `🥇 Champion : ${c.champion.pseudo}`)) : c.status === 'running' ? h('div', { class: 'chips' }, h('span', { class: 'chip2' }, `${c.played}/${c.total} matchs joués`)) : null),\n      h('div', { class: 'rule-pill' }, '🏅 Victoire : 3 pts · Match nul : 1 pt chacun · Défaite : 0 pt'),\n      buttons.length ? h('div', { class: 'row', style: 'flex-wrap:wrap;margin-bottom:.8rem' }, buttons) : null,\n      c.status === 'running' && c.joined ? h('div', { class: 'card' }, h('h2', {}, '⚔️ Tes prochains matchs'),\n        rem.length ? rem.map((p) => h('div', { class: 'prow' }, h('span', { class: 'av' }, p.avatar, h('i', { class: `pd ${p.status}` })),\n          h('div', { class: 'mid' }, h('div', { class: 'nm' }, p.pseudo), h('div', { class: 'st' }, `${STATUS_TXT[p.status]} · ${p.left} match${p.left > 1 ? 's' : ''} à jouer`)),\n          h('div', { class: 'acts' }, p.status === 'free' ? h('button', { class: 'btn small primary', on: { click: () => chooseGameFor(p, c.game) } }, 'Défier') : null, h('button', { class: 'btn small icon', 'aria-label': 'Écrire', on: { click: () => openDm(p) } }, '💬'))))\n          : h('div', { class: 'empty-box' }, 'Tu as joué tous tes matchs ! 🎉')) : null,\n      c.status === 'open' ? h('div', { class: 'card' }, h('h2', {}, `Participants (${d.members.length})`),\n        memberRows.length ? memberRows.map((p) => h('div', { class: 'prow' }, h('span', { class: 'av' }, p.avatar), h('div', { class: 'mid' }, h('div', { class: 'nm' }, p.pseudo)),\n          admin ? h('div', { class: 'acts' }, h('button', { class: 'btn small danger', on: { click: call('comp:kick', { target: p.id }) } }, 'Retirer')) : null))\n          : h('div', { class: 'empty-box' }, 'Personne n\\'est inscrit pour le moment.')) : null,\n      c.status !== 'open' ? h('div', { class: 'card' }, h('h2', {}, 'Classement'), podium(d.standings), standingsTable(d.standings)) : null,\n      d.results.length ? h('div', { class: 'card' }, h('h2', {}, 'Derniers résultats'), d.results.map((r) => {\n        const t = r.winner === 'draw' ? `🤝 ${r.p0.pseudo} = ${r.p1.pseudo}` : r.winner === 0 ? `🏆 ${r.p0.pseudo} bat ${r.p1.pseudo}` : `🏆 ${r.p1.pseudo} bat ${r.p0.pseudo}`;\n        return h('div', { class: 'prow' }, h('div', { class: 'mid' }, h('div', { class: 'nm' }, t), h('div', { class: 'st' }, new Date(r.ts).toLocaleDateString('fr-FR', { day: 'numeric', month: 'short' }))), h('span', { class: 'pillbtn' }, r.winner === 'draw' ? '+1 / +1' : '+3 / 0'));\n      })) : null);\n  }\n  function confirmModal(title, text, label, fn) {\n    openModal(h('h2', {}, title), h('p', { class: 'muted' }, text), h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Annuler'), h('button', { class: 'btn danger', on: { click: () => { closeModal(); fn(); } } }, label)));\n  }\n  function createCompModal() {\n    let game = 'p4', legs = 1;\n    const gbox = h('div', { class: 'pickrow' });\n    const lbox = h('div', { class: 'pickrow' });\n    const paint = () => {\n      gbox.replaceChildren(...GAME_IDS.map((g) => h('button', { class: game === g ? 'on' : '', on: { click: () => { game = g; paint(); } } }, `${GAMES[g].icon} ${GAMES[g].name}`)));\n      lbox.replaceChildren(...[[1, 'Une rencontre par paire'], [2, 'Aller-retour']].map(([v, l]) => h('button', { class: legs === v ? 'on' : '', on: { click: () => { legs = v; paint(); } } }, l)));\n    };\n    paint();\n    const name = h('input', { type: 'text', maxLength: 40, placeholder: 'Ex. : Ligue Puissance 4' });\n    openModal(h('h2', {}, '🏆 Nouveau championnat'),\n      h('label', { class: 'field' }, 'Nom', name), h('div', { class: 'field' }, 'Jeu', gbox), h('div', { class: 'field' }, 'Format', lbox),\n      h('p', { class: 'muted small' }, 'Les joueurs s\\'inscrivent, puis tu démarres le championnat. Chaque duel gagné rapporte 3 pts, un nul 1 pt chacun.'),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Annuler'),\n        h('button', { class: 'btn primary', on: { click: async () => { const r = await emit('comp:create', { name: name.value, game, legs }); if (r.ok) { closeModal(); state.comps.view = 'detail'; state.comps.id = r.id; openComp(r.id); } } } }, 'Créer')));\n    setTimeout(() => name.focus(), 50);\n  }\n  async function addPlayerModal(c) {\n    const res = await emit('chat:users', { q: '' });\n    if (!res.ok) return;\n    const taken = new Set((state.comps.detail ? state.comps.detail.members : []).map((m) => m.id));\n    const list = res.users.filter((u) => !taken.has(u.id));\n    openModal(h('h2', {}, 'Ajouter un joueur'),\n      list.length ? list.map((u) => h('div', { class: 'prow' }, h('span', { class: 'av' }, u.avatar), h('div', { class: 'mid' }, h('div', { class: 'nm' }, u.pseudo)),\n        h('div', { class: 'acts' }, h('button', { class: 'btn small primary', on: { click: async (e) => { e.target.disabled = true; const r = await emit('comp:add', { id: c.id, target: u.id }); if (r.ok) e.target.textContent = 'Ajouté ✓'; else e.target.disabled = false; } } }, 'Ajouter'))))\n        : h('div', { class: 'empty-box' }, 'Tous les joueurs inscrits participent déjà.'),\n      h('div', { class: 'actions' }, h('button', { class: 'btn primary', on: { click: closeModal } }, 'Terminé')));\n  }\n\n  /* ---------------- Partie : en-tête et fin ---------------- */\n\n  const fmt = (ms) => { const s = Math.ceil(ms / 1000); return s >= 60 ? `${Math.floor(s / 60)} min ${String(s % 60).padStart(2, '0')} s` : `${s} s`; };\n  const isChessWhite = (g) => g.you === g.starter;\n\n  function tokenFor(g, idx) {\n    if (g.type === 'p4') return h('span', { class: `token t${idx}` });\n    if (g.type === 'ludo') return h('span', { class: `token t${idx}` });\n    if (g.type === 'dames' || g.type === 'echecs') return h('span', { class: `token ${idx === g.starter ? 'white' : 'black'}` });\n    if (g.type === 'othello' || g.type === 'go' || g.type === 'gomoku') return h('span', { class: `token ${idx === g.starter ? 'black' : 'white'}` });\n    return null;\n  }\n  function isTurnGame(g) { return g.type !== 'rps' && g.type !== 'quiz' && !(g.type === 'navale' && g.phase === 'place'); }\n  function playerBox(g, idx, right) {\n    const p = g.players[idx];\n    const active = !g.over && isTurnGame(g) && g.turn === idx;\n    let sub = idx === g.you ? 'Toi' : g.vsCpu ? `Niveau ${g.level}` : '';\n    if (idx !== g.you && !g.vsCpu) {\n      if (g.opponentLeft) sub = 'A quitté';\n      else if (!g.opponentConnected) sub = 'Déconnecté…';\n    }\n    const tk = tokenFor(g, idx);\n    return h('div', { class: `gp ${right ? 'right' : ''} ${active ? 'active' : ''}` }, h('span', { class: 'av' }, p.avatar),\n      h('div', { class: 'info' }, h('div', { class: 'nm' }, p.pseudo), h('div', { class: 'sub' }, tk ? [tk, ' ', sub] : sub)));\n  }\n  function statusText(g) {\n    if (g.over) return '';\n    if (g.type === 'rps') {\n      if (g.youChose) return g.vsCpu ? '…' : `En attente de ${g.players[1 - g.you].pseudo}…`;\n      return `Manche ${g.round} : fais ton choix !`;\n    }\n    const mine = g.turn === g.you;\n    const wait = g.vsCpu ? \"L'ordinateur réfléchit…\" : `Tour de ${g.players[g.turn].pseudo}`;\n    const oppName = g.players[1 - g.you].pseudo;\n    if (g.type === 'quiz') return g.youChose != null ? (g.opponentAnswered ? '' : (g.vsCpu ? '…' : `En attente de ${oppName}…`)) : 'Réponds vite : le plus rapide gagne un point de plus !';\n    if (g.type === 'navale') {\n      if (g.phase === 'place') return g.youPlaced ? (g.vsCpu ? '…' : `${oppName} place sa flotte…`) : 'Place ta flotte, puis valide';\n      return mine ? 'Feu ! Choisis une case sur la grille ennemie' : wait;\n    }\n    if (g.type === 'memoire') return mine ? (g.flipped.length === 1 ? 'Retourne une deuxième carte' : 'Retourne une carte') : wait;\n    if (g.type === 'awale') return mine ? 'Choisis un de tes trous (en bas)' : wait;\n    if (g.type === 'othello') return mine ? (g.passed === 1 - g.you ? `${oppName} n'a aucun coup : il passe. Rejoue !` : 'À toi de jouer !') : wait;\n    if (g.type === 'go') return mine ? (g.passes ? `${oppName} a passé : joue ou passe pour finir la partie` : 'À toi de jouer !') : wait;\n    if (g.type === 'ludo') {\n      if (mine) return g.dice === null ? 'À toi : lance le dé !' : g.movable.length > 1 ? 'Choisis un pion à déplacer' : 'Déplace ton pion';\n      return g.vsCpu ? \"L'ordinateur joue…\" : wait;\n    }\n    if (g.type === 'echecs' && mine && g.check >= 0) return 'Échec ! À toi de jouer';\n    if (g.type === 'dames' && mine && g.mustCapture) return 'Prise obligatoire !';\n    return mine ? 'À toi de jouer !' : wait;\n  }\n\n  function renderGame() {\n    const g = state.game;\n    const opp = 1 - g.you;\n    const info = GAMES[g.type];\n    const board = { p4: renderP4, rps: renderRps, dames: renderDames, echecs: renderChess, ludo: renderLudo, awale: renderAwale, othello: renderOthello, gomoku: renderGomoku, go: renderGo, navale: renderNavale, memoire: renderMemoire, quiz: renderQuiz }[g.type](g);\n    const parts = [\n      h('div', { class: 'game-title' }, h('h2', {}, `${info.icon} ${info.name}`), h('button', { class: 'linkbtn', on: { click: () => showRules(g.type) } }, 'Règles')),\n      h('div', { class: 'game-head' }, playerBox(g, 0, false), h('div', { class: 'vs' }, 'VS'), playerBox(g, 1, true)),\n      g.comps && g.comps.length ? h('div', { class: 'gbanner' }, `🏆 Match de championnat : ${g.comps.map((c) => c.name).join(', ')}`) : null,\n      h('div', { class: 'status', id: 'status' }, statusText(g), h('span', { class: 'timer', id: 'timer' })),\n      board,\n    ];\n    if (g.over) {\n      const won = g.winner === g.you, draw = g.winner === 'draw';\n      let text = draw ? 'Match nul !' : won ? 'Victoire ! 🎉' : `${g.players[opp].pseudo} a gagné`;\n      if (g.reason === 'forfeit') text = won ? `${g.players[opp].pseudo} a abandonné. Victoire !` : 'Tu as abandonné la partie.';\n      const extra = REASONS[g.reason] && g.reason !== 'forfeit' ? ` — ${REASONS[g.reason]}` : '';\n      parts.push(h('div', { class: `banner ${draw ? '' : won ? 'win' : 'lose'}` }, text + (draw ? extra : extra && g.reason === 'checkmate' ? extra : '')));\n      const ex = endExtra(g);\n      if (ex) parts.push(h('div', { class: 'notice' }, ex));\n      for (const r of g.compResults || []) parts.push(h('div', { class: 'gbanner' }, `🏆 ${r.name} : ${r.pts[0] > 0 ? '+' : ''}${r.pts[0]} pt${r.pts[0] > 1 ? 's' : ''} pour toi`));\n      const actions = [];\n      if (g.vsCpu) {\n        actions.push(h('button', { class: 'btn primary', on: { click: () => emit('game:replay', {}) } }, 'Rejouer'));\n        if (g.level < 3) actions.push(h('button', { class: 'btn', on: { click: () => emit('game:replay', { level: g.level + 1 }) } }, `Niveau ${g.level + 1}`));\n      } else if (!g.opponentLeft) {\n        actions.push(h('button', { class: 'btn primary', disabled: g.rematch.you, on: { click: () => emit('game:rematch', { gameId: g.id }) } }, g.rematch.you ? 'Revanche demandée…' : 'Revanche'));\n      }\n      actions.push(h('button', { class: 'btn', on: { click: () => leave(true) } }, 'Retour au salon'));\n      parts.push(h('div', { class: 'game-actions' }, actions));\n      if (g.rematch.opponent && !g.rematch.you) parts.push(h('div', { class: 'notice' }, `${g.players[opp].pseudo} propose une revanche !`));\n    } else {\n      parts.push(h('div', { class: 'game-actions' }, h('button', { class: 'btn small danger', on: { click: () => leave(false) } }, g.vsCpu ? 'Quitter' : 'Abandonner')));\n      if (!g.vsCpu && !g.opponentConnected && !g.opponentLeft) parts.push(h('div', { class: 'notice' }, 'Ton adversaire est déconnecté. Il a quelques secondes pour revenir.'));\n    }\n    $('#game').replaceChildren(...parts);\n    tickTimer();\n  }\n\n  /** `quiet` : quitter sans demander (partie finie, contre l'ordinateur, ou déjà confirmé). */\n  async function leave(quiet) {\n    const g = state.game;\n    if (g && !quiet && !g.over && !g.vsCpu) return askLeave();\n    state.game = null; state.sel = null;\n    await emit('game:leave', {});\n    renderAll();\n    if (state.tab === 'comps') loadComps();\n  }\n\n  const move = (payload) => emit('game:move', { gameId: state.game.id, ...payload });\n\n  /* ---------------- Puissance 4 ---------------- */\n  function renderP4(g) {\n    const winCells = new Set((g.winLine || []).map(([r, c]) => `${r},${c}`));\n    const myTurn = !g.over && g.turn === g.you;\n    const cols = [];\n    for (let c = 0; c < 7; c++) {\n      const cells = [];\n      for (let r = 0; r < 6; r++) {\n        const v = g.board[r][c];\n        const cls = ['cell'];\n        if (v) cls.push(`p${v}`);\n        if (g.lastMove && g.lastMove.r === r && g.lastMove.c === c) cls.push('last');\n        if (winCells.has(`${r},${c}`)) cls.push('win');\n        cells.push(h('div', { class: cls.join(' ') }));\n      }\n      const can = myTurn && g.board[0][c] === 0;\n      cols.push(h('button', { class: `colbtn ${can ? 'can' : ''}`, disabled: !can, 'aria-label': `Colonne ${c + 1}`, on: { click: () => move({ col: c }) } }, cells));\n    }\n    return h('div', { class: 'board4' }, cols);\n  }\n\n  /* ---------------- Pierre-Feuille-Ciseaux ---------------- */\n  function renderRps(g) {\n    const last = g.lastRound;\n    const nodes = [h('div', { class: 'rps-scores' }, h('span', {}, String(g.scores[0])), h('small', {}, `premier à ${g.target}`), h('span', {}, String(g.scores[1])))];\n    if (last) {\n      const [a, b] = last.choices; const res = last.result;\n      nodes.push(h('div', { class: 'rps-reveal', 'aria-live': 'polite' },\n        h('div', { class: 'who2' }, h('span', { class: res === 0 ? 'win' : '' }, EMOJI[a]), g.players[0].pseudo),\n        h('div', { class: 'vs' }, res === 'tie' ? 'Égalité' : res === g.you ? '✓' : '✗'),\n        h('div', { class: 'who2' }, h('span', { class: res === 1 ? 'win' : '' }, EMOJI[b]), g.players[1].pseudo)));\n    } else nodes.push(h('div', { class: 'rps-reveal' }, '❔'));\n    if (!g.over) {\n      nodes.push(h('div', { class: 'rps-choices' }, ['pierre', 'feuille', 'ciseaux'].map((m) =>\n        h('button', { class: `rps-btn ${g.youChose === m ? 'chosen' : ''}`, disabled: !!g.youChose, on: { click: () => move({ choice: m }) } },\n          h('span', { class: 'em' }, EMOJI[m]), LABEL[m]))));\n    }\n    return h('div', {}, nodes);\n  }\n\n  /* ---------------- Échecs ---------------- */\n  function renderChess(g) {\n    const white = isChessWhite(g);\n    const myTurn = !g.over && g.turn === g.you;\n    const from = new Set(), targets = new Map();\n    if (myTurn) for (const [f, t, pr] of g.legal) { from.add(f); if (f === state.sel) targets.set(t, pr); }\n    const sqs = [];\n    for (let vr = 0; vr < 8; vr++) {\n      for (let vc = 0; vc < 8; vc++) {\n        const r = white ? vr : 7 - vr, c = white ? vc : 7 - vc, sq = r * 8 + c, v = g.board[sq];\n        const cls = ['sq', (r + c) % 2 ? 'dark' : ''];\n        if (state.sel === sq) cls.push('sel');\n        else if (g.last && (g.last.from === sq || g.last.to === sq)) cls.push('last');\n        if (g.check === sq) cls.push('check');\n        if (targets.has(sq)) cls.push('tgt', v ? 'cap' : '');\n        const clickable = myTurn && (from.has(sq) || targets.has(sq));\n        if (clickable) cls.push('clickable');\n        sqs.push(h('button', { class: cls.join(' '), 'aria-label': `Case ${'abcdefgh'[c]}${8 - r}`, tabIndex: clickable ? 0 : -1, on: { click: () => chessClick(g, sq, targets, from) } },\n          v ? h('span', { class: `pc ${v > 0 ? 'w' : 'b'}` }, CHESS[Math.abs(v)] + VS) : null));\n      }\n    }\n    return h('div', { class: 'chess' }, sqs);\n  }\n  function chessClick(g, sq, targets, from) {\n    if (g.over || g.turn !== g.you) return;\n    const rc = (i) => [i >> 3, i & 7];\n    if (targets.has(sq)) {\n      const f = state.sel;\n      if (targets.get(sq)) { // promotion : on demande la pièce\n        const mk = (code, glyph) => h('button', { 'aria-label': code, on: { click: () => { closeModal(); move({ from: rc(f), to: rc(sq), promo: code }); } } }, glyph + VS);\n        openModal(h('h2', {}, 'Promotion'), h('p', { class: 'muted' }, 'Choisis la nouvelle pièce :'),\n          h('div', { class: 'promo' }, [mk('q', '♛'), mk('r', '♜'), mk('b', '♝'), mk('n', '♞')]));\n        return;\n      }\n      state.sel = null;\n      return move({ from: rc(f), to: rc(sq) });\n    }\n    state.sel = from.has(sq) && state.sel !== sq ? sq : null;\n    renderGame();\n  }\n\n  /* ---------------- Dames (10 × 10) ---------------- */\n  function renderDames(g) {\n    const white = g.you === g.starter;\n    const myTurn = !g.over && g.turn === g.you;\n    const from = new Set(), targets = new Set();\n    if (myTurn) for (const [f, t] of g.legal) { from.add(f); if (f === state.sel) targets.add(t); }\n    const sqs = [];\n    for (let vr = 0; vr < 10; vr++) {\n      for (let vc = 0; vc < 10; vc++) {\n        const r = white ? vr : 9 - vr, c = white ? vc : 9 - vc, i = r * 10 + c, v = g.board[i];\n        const dark = (r + c) % 2 === 1;\n        const cls = ['sq', dark ? 'dark' : ''];\n        if (state.sel === i) cls.push('sel');\n        else if (g.last && (g.last.from === i || g.last.to === i)) cls.push('last');\n        if (targets.has(i)) cls.push('tgt');\n        const clickable = myTurn && (from.has(i) || targets.has(i));\n        if (clickable) cls.push('clickable');\n        sqs.push(h('button', { class: cls.join(' '), 'aria-label': `Case ${r + 1},${c + 1}`, tabIndex: clickable ? 0 : -1, on: { click: () => damesClick(g, i, targets, from) } },\n          v ? h('span', { class: `dm ${v > 0 ? 'w' : 'b'}` }, Math.abs(v) === 2 ? '♛' + VS : '') : null));\n      }\n    }\n    return h('div', { class: 'draughts' }, sqs);\n  }\n  function damesClick(g, i, targets, from) {\n    if (g.over || g.turn !== g.you) return;\n    const rc = (k) => [Math.floor(k / 10), k % 10];\n    if (targets.has(i)) { const f = state.sel; state.sel = null; return move({ from: rc(f), to: rc(i) }); }\n    state.sel = from.has(i) && state.sel !== i ? i : null;\n    renderGame();\n  }\n\n\n  /* ---------------- Nouveaux jeux ---------------- */\n  function endExtra(g) {\n    const me = g.you, op = 1 - g.you;\n    if (g.type === 'go' && g.score) return `Score final : noirs ${g.score[0]} · blancs ${g.score[1]} + ${g.komi} (komi)`;\n    if (g.type === 'othello' && g.discs) return `Pions : ⚫ ${g.discs[0]} · ⚪ ${g.discs[1]}`;\n    if (g.type === 'awale') return `Graines capturées : toi ${g.store[me]} · ${g.players[op].pseudo} ${g.store[op]}`;\n    if (g.type === 'memoire') return `Paires trouvées : toi ${g.pairs[me]} · ${g.players[op].pseudo} ${g.pairs[op]}`;\n    if (g.type === 'quiz') return `Score final : toi ${g.scores[me]} pts (${g.rights[me]}/${g.rounds} bonnes) · ${g.players[op].pseudo} ${g.scores[op]} pts (${g.rights[op]}/${g.rounds})`;\n    return null;\n  }\n\n  /* Go et Gomoku : plateau d'intersections */\n  function stoneBoard(g, o) {\n    const n = g.size, mineCol = g.you === g.starter ? 1 : 2;\n    const win = new Set((g.winLine || []).map(([r, c]) => r * n + c));\n    const cells = [];\n    for (let i = 0; i < n * n; i++) {\n      const r = Math.floor(i / n), c = i % n, v = g.board[i];\n      const can = o.myTurn && !v;\n      const cls = ['pt'];\n      if (c === 0) cls.push('el'); if (c === n - 1) cls.push('er'); if (r === 0) cls.push('et'); if (r === n - 1) cls.push('eb');\n      if (can) cls.push('can');\n      const lastI = Array.isArray(g.last) ? g.last[0] * n + g.last[1] : g.last;\n      cells.push(h('button', { class: cls.join(' '), tabIndex: can ? 0 : -1, 'aria-label': `Ligne ${r + 1}, colonne ${c + 1}${v ? (v === 1 ? ', noir' : ', blanc') : ''}`, on: { click: () => can && move({ r, c }) } },\n        o.stars.has(i) ? h('span', { class: 'star' }) : null,\n        v ? h('span', { class: `stn s${v}${lastI === i ? ' last' : ''}${win.has(i) ? ' win' : ''}` }) : (can ? h('span', { class: `gh s${mineCol}` }) : null)));\n    }\n    return h('div', { class: 'stoneb', style: `grid-template-columns:repeat(${n},minmax(0,1fr));grid-template-rows:repeat(${n},minmax(0,1fr))` }, cells);\n  }\n  function renderGomoku(g) {\n    return stoneBoard(g, { myTurn: !g.over && g.turn === g.you, stars: new Set([3 * 15 + 3, 3 * 15 + 11, 7 * 15 + 7, 11 * 15 + 3, 11 * 15 + 11]) });\n  }\n  function renderGo(g) {\n    const myTurn = !g.over && g.turn === g.you;\n    const stars = new Set([2 * 9 + 2, 2 * 9 + 6, 4 * 9 + 4, 6 * 9 + 2, 6 * 9 + 6]);\n    const black = g.starter, white = 1 - g.starter;\n    return [\n      stoneBoard(g, { myTurn, stars }),\n      h('div', { class: 'gobar' },\n        h('span', { class: 'sc' }, `⚫ ${g.area[0]}`), h('span', { class: 'sc' }, `⚪ ${g.area[1]} + ${g.komi}`),\n        h('span', { class: 'muted small' }, `Prises : ⚫ ${g.caps[black]} · ⚪ ${g.caps[white]}`)),\n      g.over ? null : h('div', { class: 'navbtns', style: 'margin-top:.6rem' },\n        h('button', { class: 'btn', disabled: !myTurn, on: { click: () => move({ pass: true }) } }, g.passes ? '⏭️ Passer (finir la partie)' : '⏭️ Passer')),\n    ];\n  }\n\n  /* Othello */\n  function renderOthello(g) {\n    const myTurn = !g.over && g.turn === g.you;\n    const legal = new Set(myTurn ? g.legal : []);\n    const flipped = new Set(g.flipped || []);\n    const cells = [];\n    for (let i = 0; i < 64; i++) {\n      const v = g.board[i], can = legal.has(i);\n      const cls = ['oc'];\n      if (can) cls.push('can'); if (g.last === i) cls.push('last'); if (flipped.has(i)) cls.push('flip');\n      cells.push(h('button', { class: cls.join(' '), tabIndex: can ? 0 : -1, 'aria-label': `Ligne ${Math.floor(i / 8) + 1}, colonne ${(i % 8) + 1}`, on: { click: () => can && move({ r: Math.floor(i / 8), c: i % 8 }) } }, v ? h('span', { class: `od s${v}` }) : null));\n    }\n    return [h('div', { class: 'othb' }, cells), h('div', { class: 'gobar' }, h('span', { class: 'sc' }, `⚫ ${g.counts[0]}`), h('span', { class: 'sc' }, `⚪ ${g.counts[1]}`))];\n  }\n\n  /* Awalé */\n  function renderAwale(g) {\n    const me = g.you, myTurn = !g.over && g.turn === me;\n    const legal = new Set(myTurn ? g.legal : []);\n    const cap = new Set(g.captured || []);\n    const pit = (i) => {\n      const n = g.pits[i], can = legal.has(i);\n      const cls = ['pit'];\n      if (can) cls.push('can'); if (g.last === i) cls.push('last'); if (cap.has(i)) cls.push('cap');\n      const seeds = [];\n      for (let k = 0; k < Math.min(n, 18); k++) seeds.push(h('i', { class: 'seed' }));\n      return h('button', { class: cls.join(' '), tabIndex: can ? 0 : -1, 'aria-label': `Trou de ${n} graine${n > 1 ? 's' : ''}`, on: { click: () => can && move({ pit: i - me * 6 }) } },\n        h('span', { class: 'seeds' }, seeds), h('span', { class: 'n' }, String(n)));\n    };\n    const top = [], bottom = [];\n    for (let k = 0; k < 6; k++) { top.push(pit((1 - me) * 6 + (5 - k))); bottom.push(pit(me * 6 + k)); }\n    return h('div', { class: 'awale' },\n      h('div', { class: 'awstore' }, h('div', {}, String(g.store[1 - me]), h('small', {}, 'adv.'))),\n      h('div', { class: 'awrows' }, h('div', { class: 'awrow' }, top), h('div', { class: 'awrow' }, bottom)),\n      h('div', { class: 'awstore me' }, h('div', {}, String(g.store[me]), h('small', {}, 'toi'))));\n  }\n\n  /* Bataille navale */\n  const NAV_FLEET = [5, 4, 3, 3, 2];\n  const navCells = (sh) => { const o = []; for (let k = 0; k < sh.len; k++) o.push((sh.dir === 'h' ? sh.r : sh.r + k) * 10 + (sh.dir === 'h' ? sh.c + k : sh.c)); return o; };\n  function navRandom() {\n    for (;;) {\n      const used = new Set(), f = [];\n      let ok = true;\n      for (const len of NAV_FLEET) {\n        let placed = false;\n        for (let t = 0; t < 200 && !placed; t++) {\n          const dir = Math.random() < 0.5 ? 'h' : 'v';\n          const r = Math.floor(Math.random() * (dir === 'v' ? 11 - len : 10)), c = Math.floor(Math.random() * (dir === 'h' ? 11 - len : 10));\n          const sh = { r, c, len, dir }, cs = navCells(sh);\n          if (cs.some((x) => used.has(x))) continue;\n          cs.forEach((x) => used.add(x)); f.push(sh); placed = true;\n        }\n        if (!placed) { ok = false; break; }\n      }\n      if (ok) return f;\n    }\n  }\n  const fleetChips = (lens, all) => h('div', { class: 'fleetrow' }, all.map((len) => {\n    const alive = lens.includes(len);\n    if (alive) lens = lens.slice(0, lens.indexOf(len)).concat(lens.slice(lens.indexOf(len) + 1));\n    return h('span', { class: `ship-chip ${alive ? '' : 'dead'}` }, Array.from({ length: len }, () => h('i')));\n  }));\n  function renderNavale(g) {\n    const sunkEnemy = new Set([].concat(...(g.sunk || [])));\n    const mySunk = new Set([].concat(...(g.mySunk || [])));\n    const reveal = new Set([].concat(...(g.reveal || [])));\n    const myTurn = !g.over && g.turn === g.you && g.phase === 'war';\n    const myBoard = (cells, small) => h('div', { class: `navb ${small ? 'small' : ''}` }, cells.map((v, i) => {\n      const inc = g.incoming ? g.incoming[i] : 0;\n      const cls = ['nc'];\n      if (v) cls.push('ship');\n      if (inc === 1) cls.push('miss'); if (inc === 2) cls.push(mySunk.has(i) ? 'sunk' : 'hit');\n      return h('div', { class: cls.join(' ') });\n    }));\n    if (g.phase === 'place') {\n      if (!state.fleet || state.fleetGame !== g.id) { state.fleet = navRandom(); state.fleetGame = g.id; }\n      const cells = new Array(100).fill(0);\n      for (const sh of state.fleet) for (const x of navCells(sh)) cells[x] = 1;\n      const board = h('div', { class: 'navb' }, cells.map((v) => h('div', { class: `nc ${v ? 'ship' : ''}` })));\n      if (g.youPlaced) return [h('div', { class: 'navtitle' }, 'Ta flotte est en position ⚓'), myBoard(g.mine, false)];\n      return [h('div', { class: 'navtitle' }, 'Ta flotte'), board,\n        h('div', { class: 'navbtns', style: 'margin-top:.7rem' },\n          h('button', { class: 'btn', on: { click: () => { state.fleet = navRandom(); renderGame(); } } }, '🔀 Mélanger'),\n          h('button', { class: 'btn primary', on: { click: () => move({ fleet: state.fleet }) } }, '✅ Valider la flotte'))];\n    }\n    const shots = h('div', { class: 'navb' }, g.outgoing.map((v, i) => {\n      const cls = ['nc'];\n      if (reveal.has(i) && !v) cls.push('ship');\n      if (v === 1) cls.push('miss'); if (v === 2) cls.push(sunkEnemy.has(i) ? 'sunk' : 'hit');\n      const can = myTurn && !v;\n      if (can) cls.push('can');\n      if (g.last && g.last.by === g.you && g.last.i === i) cls.push('lastshot');\n      return h('button', { class: cls.join(' '), tabIndex: can ? 0 : -1, 'aria-label': `Tirer ligne ${Math.floor(i / 10) + 1}, colonne ${(i % 10) + 1}`, on: { click: () => can && move({ r: Math.floor(i / 10), c: i % 10 }) } });\n    }));\n    const msg = g.last ? `${g.last.by === g.you ? 'Ton tir' : `Tir de ${g.players[g.last.by].pseudo}`} : ${g.last.res === 'miss' ? 'à l\\'eau 💧' : g.last.res === 'hit' ? 'touché ! 💥' : 'COULÉ ! 🔥'}` : null;\n    return h('div', { class: 'navwrap' },\n      msg ? h('div', { class: 'notice', style: 'text-align:center;margin:0' }, msg) : null,\n      h('div', {}, h('div', { class: 'navtitle' }, '🎯 Flotte ennemie'), shots, fleetChips(g.enemyLeft.slice(), NAV_FLEET)),\n      h('div', {}, h('div', { class: 'navtitle' }, '⚓ Ta flotte'), myBoard(g.mine, true), fleetChips(g.myLeft.slice(), NAV_FLEET)));\n  }\n\n  /* Mémoire */\n  function renderMemoire(g) {\n    const myTurn = !g.over && g.turn === g.you;\n    const fl = new Set(g.flipped);\n    const cards = g.cards.map((v, i) => {\n      const owned = g.owner[i] !== -1;\n      const up = v !== -1;\n      const can = myTurn && !owned && !(fl.size === 1 && fl.has(i));\n      const cls = ['mc'];\n      cls.push(up ? 'up' : 'back');\n      if (owned) cls.push(g.owner[i] === g.you ? 'm-me' : 'm-opp');\n      if (can) cls.push('can');\n      return h('button', { class: cls.join(' '), tabIndex: can ? 0 : -1, 'aria-label': up ? `Carte ${g.symbols[v]}` : 'Carte face cachée', on: { click: () => can && move({ i }) } }, up ? g.symbols[v] : null);\n    });\n    return [h('div', { class: 'memb' }, cards),\n      h('div', { class: 'gobar' }, h('span', { class: 'sc' }, `Toi : ${g.pairs[g.you]} paire${g.pairs[g.you] > 1 ? 's' : ''}`), h('span', { class: 'sc' }, `${g.players[1 - g.you].pseudo} : ${g.pairs[1 - g.you]}`))];\n  }\n\n  /* Quiz duel */\n  function renderQuiz(g) {\n    const me = g.you, op = 1 - g.you;\n    const parts = [];\n    parts.push(h('div', { class: 'qtop' }, h('span', {}, g.over ? 'Quiz terminé' : `Question ${g.round} / ${g.rounds}`),\n      h('span', { class: 'gobar', style: 'margin:0' }, h('span', { class: 'sc' }, `Toi ${g.scores[me]} pts`), h('span', { class: 'sc' }, `${g.players[op].pseudo} ${g.scores[op]} pts`))));\n    if (g.q) {\n      parts.push(h('div', { class: 'qq' }, h('div', { class: 'qcat' }, g.q.cat), h('div', {}, g.q.text)));\n      parts.push(h('div', { class: 'qopts' }, g.q.opts.map((t, k) => h('button', { class: `qopt ${g.youChose === k ? 'chosen' : ''}`, disabled: g.youChose != null || g.over, on: { click: () => move({ choice: k }) } }, h('b', {}, 'ABCD'[k]), h('span', {}, t)))));\n    }\n    if (g.last) {\n      const L = g.last, ok = (p) => L.choices[p] === L.correct;\n      parts.push(h('div', { class: 'qlast' },\n        h('div', { class: 'muted small' }, 'Question précédente'), h('div', {}, L.q),\n        h('div', {}, 'Bonne réponse : ', h('b', {}, L.opts[L.correct])),\n        h('div', {}, h('span', { class: ok(me) ? 'ok' : 'ko' }, `Toi ${ok(me) ? '✔' : '✘'} +${L.gain[me]}`), ' · ', h('span', { class: ok(op) ? 'ok' : 'ko' }, `${g.players[op].pseudo} ${ok(op) ? '✔' : '✘'} +${L.gain[op]}`),\n          L.faster >= 0 ? ` · ⚡ ${L.faster === me ? 'tu étais plus rapide' : 'plus rapide que toi'}` : '')));\n    }\n    return h('div', { class: 'quiz' }, parts);\n  }\n\n  /* ---------------- Ludo ---------------- */\n  const PATH = [[6,1],[6,2],[6,3],[6,4],[6,5],[5,6],[4,6],[3,6],[2,6],[1,6],[0,6],[0,7],[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,9],[6,10],[6,11],[6,12],[6,13],[6,14],[7,14],[8,14],[8,13],[8,12],[8,11],[8,10],[8,9],[9,8],[10,8],[11,8],[12,8],[13,8],[14,8],[14,7],[14,6],[13,6],[12,6],[11,6],[10,6],[9,6],[8,5],[8,4],[8,3],[8,2],[8,1],[8,0],[7,0],[6,0]];\n  const LSTART = [0, 26];\n  const LSAFE = new Set([0, 8, 13, 21, 26, 34, 39, 47]);\n  const HOMECOL = [[[7,1],[7,2],[7,3],[7,4],[7,5]], [[7,13],[7,12],[7,11],[7,10],[7,9]]];\n  const FINISH = [[7, 6], [7, 8]];\n  const YARD = [[[1,1],[1,4],[4,1],[4,4]], [[10,10],[10,13],[13,10],[13,13]]];\n  function ludoCell(idx, p, k) {\n    if (p === -1) return YARD[idx][k];\n    if (p <= 50) return PATH[(LSTART[idx] + p) % 52];\n    if (p <= 55) return HOMECOL[idx][p - 51];\n    return FINISH[idx];\n  }\n  function renderLudo(g) {\n    const myTurn = !g.over && g.turn === g.you;\n    const cells = [];\n    const g1 = (r, c) => [r + 1, c + 1];\n    cells.push(h('div', { class: 'yard y0', grid: ['1 / span 6', '1 / span 6'] }), h('div', { class: 'yard yx', grid: ['1 / span 6', '10 / span 6'] }),\n      h('div', { class: 'yard yx', grid: ['10 / span 6', '1 / span 6'] }), h('div', { class: 'yard y1', grid: ['10 / span 6', '10 / span 6'] }));\n    for (const idx of [0, 1]) for (const [r, c] of YARD[idx]) cells.push(h('div', { class: 'slot', grid: g1(r, c) }));\n    PATH.forEach(([r, c], i) => {\n      const cls = ['tk']; if (i === LSTART[0]) cls.push('s0'); if (i === LSTART[1]) cls.push('s1');\n      cells.push(h('div', { class: cls.join(' '), grid: g1(r, c) }, LSAFE.has(i) ? '★' : ''));\n    });\n    HOMECOL[0].forEach(([r, c]) => cells.push(h('div', { class: 'hc0', grid: g1(r, c) })));\n    HOMECOL[1].forEach(([r, c]) => cells.push(h('div', { class: 'hc1', grid: g1(r, c) })));\n    cells.push(h('div', { class: 'centerbox', grid: ['7 / span 3', '7 / span 3'] }, '🏠'));\n\n    // Pions : regroupés par case pour décaler ceux qui se chevauchent\n    const groups = new Map();\n    const pawns = [];\n    for (const idx of [0, 1]) g.pawns[idx].forEach((p, k) => {\n      const [r, c] = ludoCell(idx, p, k);\n      const key = `${r},${c}`;\n      if (!groups.has(key)) groups.set(key, []);\n      const rec = { idx, k, p, r, c };\n      groups.get(key).push(rec); pawns.push(rec);\n    });\n    for (const rec of pawns) {\n      const can = myTurn && rec.idx === g.you && g.dice !== null && g.movable.includes(rec.k);\n      const grp = groups.get(`${rec.r},${rec.c}`);\n      const el = h('button', {\n        class: `pawn p${rec.idx} ${can ? 'can' : ''}`, disabled: !can, 'aria-label': `Pion ${rec.k + 1} de ${g.players[rec.idx].pseudo}`,\n        grid: g1(rec.r, rec.c), on: { click: () => move({ pawn: rec.k }) },\n      }, String(rec.k + 1));\n      if (grp.length > 1) {\n        const n = grp.indexOf(rec);\n        el.style.transform = `translate(${((n % 3) - 1) * 28}%, ${(Math.floor(n / 3) - 0.5) * 36}%) scale(.72)`;\n      }\n      cells.push(el);\n    }\n    const boardEl = h('div', { class: 'ludo' }, cells);\n\n    // Dé et choix de pion\n    const dieVal = g.dice !== null ? g.dice : g.lastRoll ? g.lastRoll.v : 0;\n    const dieEl = h('div', { class: `die ${state.rolling ? 'rolling' : ''}`, 'aria-label': dieVal ? `Dé : ${dieVal}` : 'Dé' }, dieVal ? DIE[dieVal] + VS : '🎲');\n    const rollBtn = myTurn && g.dice === null\n      ? h('button', { class: 'btn primary', on: { click: () => move({ action: 'roll' }) } }, '🎲 Lancer le dé')\n      : null;\n    let msg = '';\n    const lm = g.lastMove, lr = g.lastRoll;\n    if (lr && lr.note === 'none') msg = `${g.players[lr.by].pseudo} a fait ${lr.v} : aucun pion ne peut bouger.`;\n    else if (lm && g.dice === null) {\n      const who = g.players[lm.by].pseudo;\n      msg = lm.captured ? `${who} capture ${lm.captured} pion${lm.captured > 1 ? 's' : ''} !` : lm.to === 56 ? `${who} met un pion à la maison !` : '';\n    }\n    const picks = myTurn && g.dice !== null && g.movable.length > 1\n      ? h('div', { class: 'pawnpick' }, g.movable.map((k) => h('button', { class: 'btn small', on: { click: () => move({ pawn: k }) } }, `Pion ${k + 1}`))) : null;\n    const home = (i) => g.pawns[i].filter((p) => p === 56).length;\n    return h('div', {}, boardEl,\n      h('div', { class: 'dice-zone' }, dieEl, rollBtn),\n      msg ? h('div', { class: 'notice' }, msg) : null, picks,\n      h('div', { class: 'legend' }, h('span', {}, `${g.players[0].pseudo} : ${home(0)}/4 à la maison`), h('span', {}, `${g.players[1].pseudo} : ${home(1)}/4 à la maison`), h('span', {}, '★ case protégée')));\n  }\n\n  /* ---------------- Messagerie (salon général, messages privés, photos, vidéos) ---------------- */\n\n  const chat = state.chat;\n  const MAX_IMG = 3 * 1024 * 1024, MAX_VID = 10 * 1024 * 1024;\n  const hhmm = (ts) => new Date(ts).toLocaleTimeString('fr-FR', { hour: '2-digit', minute: '2-digit' });\n  const mediaUrl = (id) => `/media/${id}?t=${encodeURIComponent(state.token || '')}`;\n  const convParams = () => (chat.key === 'g' ? {} : chat.key && chat.key.startsWith('grp:') ? { grp: chat.key.slice(4) } : { with: chat.key });\n  const isGroupKey = (k) => typeof k === 'string' && k.startsWith('grp:');\n  const convName = (key) => { const c = chat.convs.find((x) => x.key === key); return c ? (c.group ? c.group.name : c.with ? c.with.pseudo : 'Salon général') : 'Groupe'; };\n  const isBlockedId = (id) => chat.blocked.some((b) => b.id === id);\n  const previewOf = (m) => (m ? (m.media ? (m.media.kind === 'video' ? '🎞️ Vidéo' : '🖼️ Photo') + (m.text ? ` · ${m.text}` : '') : m.text) : '');\n\n  function setUnread(n) {\n    chat.unread = Math.max(0, n | 0);\n    const b = $('#chat-badge');\n    b.hidden = chat.unread === 0;\n    b.textContent = chat.unread > 99 ? '99+' : String(chat.unread);\n  }\n  async function loadList() {\n    const res = await emit('chat:list');\n    if (!res.ok) return;\n    chat.convs = res.convs; chat.blocked = res.blocked; setUnread(res.unread);\n    if (chatVisible() && chat.view === 'list') renderChatList();\n    return res;\n  }\n\n  function renderChatList() {\n    const box = $('#chat');\n    const convRow = (c) => {\n      const isG = c.key === 'g';\n      const grp = c.group;\n      const who = isG ? { avatar: '🏟️', pseudo: 'Salon général' } : grp ? { avatar: '👥', pseudo: grp.name } : c.with;\n      return h('button', { class: 'conv', on: { click: () => openConv(c.key, c.with, grp) } },\n        h('span', { class: 'av' }, who.avatar),\n        h('span', { class: 'mid' },\n          h('span', { class: 'nm' }, who.pseudo, grp ? h('span', { class: 'muted small' }, `· ${grp.members.length}`) : null, !isG && !grp ? h('span', { class: `dot ${c.online ? 'on' : ''}`, title: c.online ? 'En ligne' : 'Hors ligne' }) : null),\n          h('span', { class: 'pv', style: 'display:block' }, c.last ? `${c.last.sys ? '' : c.last.from && c.last.from.id === state.me.id ? 'Toi : ' : (isG || grp) && c.last.from ? c.last.from.pseudo + ' : ' : ''}${previewOf(c.last)}` : isG ? 'Discute avec tous les joueurs' : '')),\n        c.unread ? h('span', { class: 'un' }, String(c.unread)) : null);\n    };\n    const results = h('div', { id: 'user-results' });\n    const search = h('input', { type: 'search', placeholder: 'Chercher un joueur pour lui écrire…', 'aria-label': 'Chercher un joueur', on: { input: (e) => { clearTimeout(chat.qTimer); chat.qTimer = setTimeout(() => loadUsers(e.target.value), 250); } } });\n    const blockedBox = chat.blocked.length ? h('div', {}, h('div', { class: 'sec-title' }, `Joueurs bloqués (${chat.blocked.length})`),\n      chat.blocked.map((b) => h('div', { class: 'player' }, h('span', { class: 'av' }, b.avatar), h('span', { class: 'nm' }, b.pseudo),\n        h('button', { class: 'btn small', on: { click: async () => { const r = await emit('chat:block', { target: b.id, on: false }); if (r.ok) { chat.blocked = r.blocked; renderChatList(); loadUsers(search.value); } } } }, 'Débloquer')))) : null;\n    box.replaceChildren(\n      h('div', { class: 'chat-head' }, h('h2', {}, '💬 Messages'), h('button', { class: 'btn small primary', on: { click: newGroupModal } }, '👥 Nouveau groupe')),\n      h('div', { class: 'chat-body' },\n        chat.convs.map(convRow),\n        h('div', { class: 'sec-title' }, 'Écrire à un joueur'), search, results,\n        blockedBox,\n        h('p', { class: 'rule-note' }, 'Les groupes se créent avec tes amis (onglet En ligne). Les photos et vidéos sont supprimées au bout de 7 jours ; les vidéos (10 Mo maximum) sont réservées aux messages privés et aux groupes.')));\n    loadUsers('');\n  }\n  async function loadUsers(q) {\n    const res = await emit('chat:users', { q });\n    const box = $('#user-results');\n    if (!res.ok || !box) return;\n    box.replaceChildren(...(res.users.length ? res.users.map((u) =>\n      h('div', { class: 'player', style: 'margin-top:.45rem' }, h('span', { class: 'av' }, u.avatar),\n        h('span', { class: 'nm' }, u.pseudo, ' ', h('span', { class: `dot ${u.online ? 'on' : ''}` })),\n        h('button', { class: 'btn small primary', on: { click: () => openConv(u.id, u) } }, 'Écrire'))) : [h('p', { class: 'muted small' }, q ? 'Aucun joueur trouvé.' : \"Personne d'autre n'est inscrit pour l'instant.\")]));\n  }\n\n  async function openConv(key, peer, group) {\n    chat.view = 'conv'; chat.key = key; chat.peer = peer || null; chat.group = group || null; chat.msgs = []; chat.more = false; chat.pending = null;\n    buildConv();\n    const res = await emit('chat:history', convParams());\n    if (!res.ok || chat.key !== key) return;\n    chat.msgs = res.messages; chat.more = res.more;\n    fillMsgs(true);\n    state.socket.emit('chat:read', convParams());\n    loadList();\n  }\n\n  function buildConv() {\n    const isG = chat.key === 'g';\n    const peer = chat.peer;\n    const grp = isGroupKey(chat.key);\n    const head = h('div', { class: 'chat-head' },\n      h('button', { class: 'btn small', on: { click: () => { chat.view = 'list'; chat.key = null; renderChatList(); loadList(); } } }, '←'),\n      h('h2', { id: 'conv-title' }, isG ? '🏟️ Salon général' : grp ? `👥 ${chat.group ? chat.group.name : 'Groupe'}` : `${peer.avatar} ${peer.pseudo}`),\n      !isG ? h('button', { class: 'btn small', on: { click: () => (grp ? groupMenu() : userMenu(peer)) } }, 'Options') : null);\n    const input = h('input', { type: 'text', id: 'chat-input', maxLength: 1000, placeholder: 'Écris un message…', autocomplete: 'off', enterKeyHint: 'send', 'aria-label': 'Message',\n      on: { keydown: (e) => { if (e.key === 'Enter') { e.preventDefault(); sendChat(); } } } });\n    const file = h('input', { type: 'file', id: 'chat-file', accept: isG ? 'image/*' : 'image/*,video/*', hidden: true,\n      on: { change: (e) => { const f = e.target.files[0]; e.target.value = ''; if (f) attachFile(f); } } });\n    const msgs = h('div', { class: 'msgs', id: 'chat-msgs', 'aria-live': 'polite' });\n    $('#chat').replaceChildren(head, msgs,\n      h('div', { class: 'composer' }, h('div', { id: 'chat-pending' }),\n        h('div', { class: 'crow' },\n          h('button', { class: 'sq-btn', title: isG ? 'Envoyer une photo' : 'Envoyer une photo ou une vidéo', 'aria-label': 'Joindre un fichier', on: { click: () => file.click() } }, '📎'),\n          file, input,\n          h('button', { class: 'sq-btn send', 'aria-label': 'Envoyer', on: { click: sendChat } }, '➤'))));\n    fillMsgs(true);\n  }\n\n  function mediaNode(m) {\n    if (!m) return null;\n    if (m.gone) return h('div', { class: 'gone' }, m.kind === 'video' ? '🎞️ Vidéo expirée' : '🖼️ Photo expirée');\n    if (m.kind === 'video') return h('video', { src: mediaUrl(m.id), controls: true, preload: 'metadata', playsinline: true });\n    return h('img', { src: mediaUrl(m.id), alt: 'Photo envoyée', loading: 'lazy', on: { click: () => openLightbox(mediaUrl(m.id)) } });\n  }\n  function msgNode(m) {\n    if (m.sys) return h('div', { class: 'sysmsg', 'data-id': m.id }, m.text);\n    const mine = m.from && m.from.id === state.me.id;\n    return h('div', { class: `msg ${mine ? 'mine' : ''}`, 'data-id': m.id },\n      !mine && (chat.key === 'g' || isGroupKey(chat.key)) && m.from ? h('button', { class: 'msg-from', on: { click: () => userMenu(m.from) } }, `${m.from.avatar} ${m.from.pseudo}`) : null,\n      h('div', { class: 'bubble' }, mediaNode(m.media), m.text ? h('div', { class: 'txt' }, m.text) : null,\n        h('div', { class: 'meta' }, hhmm(m.ts), mine ? h('button', { class: 'del', title: 'Supprimer', 'aria-label': 'Supprimer ce message', on: { click: () => deleteMsg(m) } }, '🗑') : null)));\n  }\n  function fillMsgs(scroll) {\n    const box = $('#chat-msgs');\n    if (!box) return;\n    const nodes = [];\n    if (chat.more) nodes.push(h('button', { class: 'btn small', style: 'align-self:center', on: { click: loadOlder } }, 'Messages plus anciens'));\n    if (!chat.msgs.length) nodes.push(h('div', { class: 'empty-chat' }, chat.key === 'g' ? 'Personne n’a encore écrit ici. Lance la discussion !' : 'Aucun message. Dis bonjour 👋'));\n    for (const m of chat.msgs) nodes.push(msgNode(m));\n    box.replaceChildren(...nodes);\n    if (scroll) box.scrollTop = box.scrollHeight;\n  }\n  async function loadOlder() {\n    const first = chat.msgs[0];\n    if (!first) return;\n    const res = await emit('chat:history', { ...convParams(), before: first.ts });\n    if (!res.ok) return;\n    chat.msgs = res.messages.concat(chat.msgs); chat.more = res.more;\n    fillMsgs(false);\n  }\n  function appendMsg(m) {\n    if (chat.msgs.some((x) => x.id === m.id)) return;\n    chat.msgs.push(m);\n    const box = $('#chat-msgs');\n    if (!box) return;\n    const stick = box.scrollHeight - box.scrollTop - box.clientHeight < 80 || (m.from && m.from.id === state.me.id);\n    const empty = $('.empty-chat', box);\n    if (empty) empty.remove();\n    box.append(msgNode(m));\n    if (stick) box.scrollTop = box.scrollHeight;\n  }\n  async function deleteMsg(m) {\n    const r = await emit('chat:delete', { ...convParams(), id: m.id });\n    if (!r.ok) return;\n    chat.msgs = chat.msgs.filter((x) => x.id !== m.id);\n    fillMsgs(false);\n  }\n  function openLightbox(url) {\n    openModal(h('img', { src: url, alt: 'Photo' }), h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n    $('#modal').className = 'modal wide';\n  }\n  function userMenu(u) {\n    if (!u || u.id === state.me.id) return;\n    const blocked = isBlockedId(u.id);\n    openModal(h('div', { class: 'big', style: 'text-align:center' }, u.avatar), h('h2', { style: 'text-align:center' }, u.pseudo),\n      h('div', { class: 'picklist' },\n        chat.key !== u.id ? h('button', { class: 'btn', on: { click: () => { closeModal(); openConv(u.id, u); } } }, '💬 Écrire en privé') : null,\n        h('button', { class: `btn ${blocked ? '' : 'danger'}`, on: { click: async () => {\n          closeModal();\n          const r = await emit('chat:block', { target: u.id, on: !blocked });\n          if (r.ok) { chat.blocked = r.blocked; toast(blocked ? `${u.pseudo} est débloqué.` : `${u.pseudo} est bloqué : tu ne reçois plus ses messages.`); if (chat.view === 'conv' && chat.key === 'g') { const h2 = await emit('chat:history', { with: null }); if (h2.ok) { chat.msgs = h2.messages; fillMsgs(false); } } }\n        } } }, blocked ? '✅ Débloquer' : '🚫 Bloquer ce joueur')),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n\n\n  /* --- Groupes (réservés aux amis) --- */\n  async function newGroupModal() {\n    await loadFriends();\n    const friends = state.friends.friends;\n    if (!friends.length) {\n      return openModal(h('h2', {}, '👥 Nouveau groupe'), h('div', { class: 'empty-box' }, h('div', { class: 'big' }, '🤝'), 'Tu ne peux ajouter à un groupe que des personnes de ta liste d\\'amis. Ajoute d\\'abord des amis !'),\n        h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer'), h('button', { class: 'btn primary', on: { click: () => { closeModal(); setTab('online'); } } }, 'Trouver des amis')));\n    }\n    const chosen = new Set();\n    const name = h('input', { type: 'text', maxLength: 30, placeholder: 'Nom du groupe' });\n    openModal(h('h2', {}, '👥 Nouveau groupe'), h('label', { class: 'field' }, 'Nom', name),\n      h('div', { class: 'sec-title' }, 'Choisis tes amis'),\n      friends.map((f) => h('label', { class: 'chk' }, h('input', { type: 'checkbox', on: { change: (e) => (e.target.checked ? chosen.add(f.id) : chosen.delete(f.id)) } }), `${f.avatar} ${f.pseudo}`)),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Annuler'),\n        h('button', { class: 'btn primary', on: { click: async () => {\n          const r = await emit('group:create', { name: name.value, members: [...chosen] });\n          if (!r.ok) return;\n          closeModal();\n          await loadList();\n          const conv = chat.convs.find((c) => c.key === r.key);\n          openConv(r.key, null, conv ? conv.group : null);\n        } } }, 'Créer le groupe')));\n  }\n  function refreshGroupHeader() {\n    const conv = chat.convs.find((c) => c.key === chat.key);\n    if (!conv) { chat.view = 'list'; chat.key = null; renderChatList(); toast('Tu ne fais plus partie de ce groupe.'); return; }\n    chat.group = conv.group;\n    const t = $('#conv-title');\n    if (t) t.textContent = `👥 ${conv.group.name}`;\n  }\n  async function groupMenu() {\n    await loadFriends();\n    const g = chat.group;\n    if (!g) return;\n    const iOwn = g.owner === state.me.id;\n    const inIds = new Set(g.members.map((m) => m.id));\n    const addable = state.friends.friends.filter((f) => !inIds.has(f.id));\n    openModal(h('h2', {}, `👥 ${g.name}`),\n      h('div', { class: 'sec-title', style: 'margin-top:0' }, `Membres (${g.members.length})`),\n      g.members.map((m) => h('div', { class: 'prow' }, h('span', { class: 'av' }, m.avatar, h('i', { class: `pd ${m.online ? 'free' : ''}` })),\n        h('div', { class: 'mid' }, h('div', { class: 'nm' }, m.pseudo), h('div', { class: 'st' }, m.id === g.owner ? 'Créateur' : m.id === state.me.id ? 'Toi' : '')),\n        iOwn && m.id !== state.me.id ? h('div', { class: 'acts' }, h('button', { class: 'btn small danger', on: { click: async () => { const r = await emit('group:remove', { gid: g.id, target: m.id }); if (r.ok) { closeModal(); await loadList(); refreshGroupHeader(); } } } }, 'Retirer')) : null)),\n      h('div', { class: 'sec-title' }, 'Ajouter un ami'),\n      addable.length ? addable.map((f) => h('div', { class: 'prow' }, h('span', { class: 'av' }, f.avatar), h('div', { class: 'mid' }, h('div', { class: 'nm' }, f.pseudo)),\n        h('div', { class: 'acts' }, h('button', { class: 'btn small primary', on: { click: async () => { const r = await emit('group:add', { gid: g.id, target: f.id }); if (r.ok) { closeModal(); await loadList(); refreshGroupHeader(); toast(`${f.pseudo} a été ajouté.`); } } } }, 'Ajouter'))))\n        : h('p', { class: 'muted small' }, 'Tous tes amis sont déjà dans le groupe (ou tu n\\'as pas encore d\\'ami). Seuls tes amis peuvent être ajoutés.'),\n      h('div', { class: 'actions' }, h('button', { class: 'btn danger', on: { click: () => confirmModal('Quitter le groupe ?', 'Tu ne recevras plus ses messages.', 'Quitter', async () => { const r = await emit('group:leave', { gid: g.id }); if (r.ok) { chat.view = 'list'; chat.key = null; renderChatList(); loadList(); } }) } }, 'Quitter le groupe'), h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n\n  /* --- Photos et vidéos --- */\n  function shrinkImage(file) {\n    const url = URL.createObjectURL(file);\n    return new Promise((resolve, reject) => {\n      const img = new Image();\n      img.onload = () => {\n        const k = Math.min(1, 1280 / Math.max(img.naturalWidth, img.naturalHeight));\n        const c = document.createElement('canvas');\n        c.width = Math.max(1, Math.round(img.naturalWidth * k)); c.height = Math.max(1, Math.round(img.naturalHeight * k));\n        const ctx = c.getContext('2d');\n        ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, c.width, c.height); ctx.drawImage(img, 0, 0, c.width, c.height);\n        c.toBlob((b) => (b ? resolve(b) : reject(new Error('Image illisible.'))), 'image/jpeg', 0.82);\n      };\n      img.onerror = () => reject(new Error('Image illisible (format non pris en charge).'));\n      img.src = url;\n    }).finally(() => URL.revokeObjectURL(url));\n  }\n  async function attachFile(file) {\n    const dest = convParams();\n    const key = chat.key;\n    try {\n      let blob = file, kind = 'image';\n      if (file.type.startsWith('video/')) {\n        kind = 'video';\n        if (key === 'g') throw new Error('Les vidéos sont réservées aux messages privés et aux groupes.');\n        if (file.size > MAX_VID) throw new Error('Vidéo trop lourde (10 Mo au maximum). Choisis une vidéo plus courte.');\n      } else if (file.type.startsWith('image/')) {\n        if (file.type !== 'image/gif') blob = await shrinkImage(file);\n        if (blob.size > MAX_IMG) throw new Error('Photo trop lourde (3 Mo au maximum).');\n      } else throw new Error('Choisis une photo ou une vidéo.');\n      showPending({ uploading: true, name: file.name });\n      const r = await fetch(`/api/media${dest.with ? `?to=${encodeURIComponent(dest.with)}` : dest.grp ? `?grp=${encodeURIComponent(dest.grp)}` : ''}`, { method: 'POST', headers: { Authorization: `Bearer ${state.token}`, 'Content-Type': 'application/octet-stream' }, body: blob });\n      let data = {}; try { data = await r.json(); } catch { /* vide */ }\n      if (!r.ok) throw new Error(data.error || 'Envoi impossible.');\n      if (chat.key !== key) return;\n      chat.pending = { id: data.id, kind, name: file.name, preview: kind === 'image' ? URL.createObjectURL(blob) : null };\n      showPending(chat.pending);\n    } catch (e) {\n      showPending(null);\n      toast(e.message || 'Envoi impossible.', 'error');\n    }\n  }\n  function showPending(p) {\n    const box = $('#chat-pending');\n    if (!box) return;\n    if (!p) { box.replaceChildren(); return; }\n    box.replaceChildren(h('div', { class: 'chip' },\n      p.preview ? h('img', { src: p.preview, alt: '' }) : h('span', {}, p.kind === 'video' ? '🎞️' : '⏳'),\n      h('span', { class: 'nm' }, p.uploading ? `Envoi de ${p.name}…` : p.name),\n      !p.uploading ? h('button', { class: 'linkbtn', on: { click: () => { chat.pending = null; showPending(null); } } }, 'Retirer') : null));\n  }\n  async function sendChat() {\n    const input = $('#chat-input');\n    if (!input || chat.sending) return;\n    const text = input.value.trim();\n    const pend = chat.pending;\n    if (!text && !pend) return;\n    chat.sending = true;\n    const res = await emit('chat:send', { ...convParams(), text, media: pend ? pend.id : undefined });\n    chat.sending = false;\n    if (res.ok) { input.value = ''; chat.pending = null; showPending(null); appendMsg(res.msg); }\n    else if (pend && /Fichier/.test(res.error || '')) { chat.pending = null; showPending(null); }\n  }\n\n  function onChatNew({ key, msg, from }) {\n    const viewing = chatVisible() && chat.view === 'conv' && chat.key === key;\n    if (viewing) { appendMsg(msg); if (!msg.sys) state.socket.emit('chat:read', convParams()); return; }\n    if (msg.sys) { if (chatVisible() && chat.view === 'list') loadList(); return; }\n    setUnread(chat.unread + 1);\n    if (key !== 'g') toast(isGroupKey(key) ? `👥 ${convName(key)} · ${from ? from.pseudo : ''} : ${previewOf(msg)}`.slice(0, 90) : `💬 ${from.pseudo} : ${previewOf(msg)}`.slice(0, 90));\n    if (chatVisible() && chat.view === 'list') loadList();\n  }\n  function onChatDeleted({ key, id }) {\n    if (chatVisible() && chat.view === 'conv' && chat.key === key) { chat.msgs = chat.msgs.filter((m) => m.id !== id); fillMsgs(false); }\n  }\n\n  /* ---------------- Discussion pendant la partie (texte + message vocal) ---------------- */\n\n  const gc = state.gc;\n  function audioMime(buf) {\n    const b = new Uint8Array(buf, 0, 8);\n    if (b[0] === 0x1a && b[1] === 0x45) return 'audio/webm';\n    if (b[0] === 0x4f && b[1] === 0x67) return 'audio/ogg';\n    return 'audio/mp4';\n  }\n  function resetGameChat() {\n    if (gc.rec) stopRec(false);\n    for (const u of gc.urls) URL.revokeObjectURL(u);\n    Object.assign(gc, { opp: null, urls: [], unread: 0, muted: false, open: true, dom: null });\n    $('#gamechat').replaceChildren();\n  }\n  function syncGameChat() {\n    const box = $('#gamechat'), g = state.game;\n    if (!g || g.vsCpu) { if (gc.opp !== null) resetGameChat(); box.hidden = true; return; }\n    const opp = g.players[1 - g.you];\n    if (gc.opp !== opp.id) { resetGameChat(); gc.opp = opp.id; buildGameChat(opp); }\n    box.hidden = false;\n  }\n  function buildGameChat(opp) {\n    const msgs = h('div', { class: 'msgs', id: 'gc-msgs', 'aria-live': 'polite' }, h('div', { class: 'empty-chat' }, 'Dis un mot à ton adversaire 👋'));\n    const input = h('input', { type: 'text', maxLength: 300, placeholder: 'Message…', autocomplete: 'off', enterKeyHint: 'send', 'aria-label': 'Message pour ton adversaire',\n      on: { keydown: (e) => { if (e.key === 'Enter') { e.preventDefault(); sendGameText(); } } } });\n    const mic = h('button', { class: 'sq-btn', title: 'Message vocal (appuie pour enregistrer, ré-appuie pour envoyer)', 'aria-label': 'Message vocal', on: { click: toggleRec } }, '🎤');\n    const cancel = h('button', { class: 'sq-btn', hidden: true, title: 'Annuler', 'aria-label': 'Annuler l\\'enregistrement', on: { click: () => stopRec(false) } }, '✕');\n    const timer = h('span', { class: 'muted small', style: 'min-width:3rem' });\n    const body = h('div', {}, msgs, h('div', { class: 'composer' }, h('div', { class: 'crow' }, input, cancel, timer, mic, h('button', { class: 'sq-btn send', 'aria-label': 'Envoyer', on: { click: sendGameText } }, '➤'))));\n    const muteBtn = h('button', { class: 'btn small', on: { click: () => { gc.muted = !gc.muted; muteBtn.textContent = gc.muted ? '🔇 Réactiver' : '🔔 Couper'; toast(gc.muted ? 'Chat coupé : tu ne vois plus ses messages.' : 'Chat réactivé.'); } } }, '🔔 Couper');\n    const toggle = h('button', { class: 'btn small', on: { click: () => { gc.open = !gc.open; body.hidden = !gc.open; toggle.textContent = gc.open ? 'Réduire' : 'Ouvrir'; } } }, 'Réduire');\n    $('#gamechat').replaceChildren(h('div', { class: 'chat-head' }, h('h2', {}, `💬 ${opp.pseudo}`), muteBtn, toggle), body);\n    gc.dom = { msgs, input, mic, cancel, timer };\n  }\n  function gcAppend(m) {\n    const d = gc.dom;\n    if (!d) return;\n    const mine = m.from === state.me.id;\n    const empty = $('.empty-chat', d.msgs); if (empty) empty.remove();\n    let content;\n    if (m.audio) {\n      const buf = m.audio instanceof ArrayBuffer ? m.audio : m.audio.buffer ? m.audio.buffer.slice(m.audio.byteOffset, m.audio.byteOffset + m.audio.byteLength) : null;\n      if (!buf) return;\n      const url = URL.createObjectURL(new Blob([buf], { type: audioMime(buf) }));\n      gc.urls.push(url);\n      content = h('audio', { src: url, controls: true, preload: 'auto' });\n    } else content = h('div', { class: 'txt' }, m.text);\n    d.msgs.append(h('div', { class: `msg ${mine ? 'mine' : ''}` }, h('div', { class: 'bubble' }, content, h('div', { class: 'meta' }, hhmm(m.ts)))));\n    d.msgs.scrollTop = d.msgs.scrollHeight;\n  }\n  function onGameChat(m) {\n    const g = state.game;\n    if (!g || g.id !== m.gameId) return;\n    const mine = m.from === state.me.id;\n    if (!mine && gc.muted) return;\n    gcAppend(m);\n    if (!mine) {\n      const name = g.players[1 - g.you].pseudo;\n      toast(m.audio ? `🎤 ${name} t'a envoyé un message vocal` : `💬 ${name} : ${m.text}`.slice(0, 90));\n    }\n  }\n  async function sendGameText() {\n    const d = gc.dom;\n    if (!d) return;\n    const text = d.input.value.trim();\n    if (!text) return;\n    d.input.value = '';\n    const r = await emit('gamechat:send', { text });\n    if (!r.ok) d.input.value = text;\n  }\n  function recUI(on) {\n    const d = gc.dom;\n    if (!d) return;\n    d.mic.classList.toggle('rec', on);\n    d.mic.textContent = on ? '⏹' : '🎤';\n    d.cancel.hidden = !on;\n    if (!on) d.timer.textContent = '';\n  }\n  async function toggleRec() {\n    if (gc.rec) return stopRec(true);\n    if (!navigator.mediaDevices || !window.MediaRecorder) return toast(\"Ton navigateur ne permet pas d'enregistrer un message vocal.\", 'error');\n    let stream;\n    try { stream = await navigator.mediaDevices.getUserMedia({ audio: true }); }\n    catch { return toast('Autorise le micro dans ton navigateur pour envoyer un message vocal.', 'error'); }\n    const mime = ['audio/webm;codecs=opus', 'audio/webm', 'audio/mp4', 'audio/ogg;codecs=opus'].find((t) => MediaRecorder.isTypeSupported(t));\n    let rec;\n    try { rec = new MediaRecorder(stream, { ...(mime ? { mimeType: mime } : {}), audioBitsPerSecond: 24000 }); }\n    catch { stream.getTracks().forEach((t) => t.stop()); return toast(\"L'enregistrement vocal n'est pas disponible ici.\", 'error'); }\n    const chunks = [], t0 = Date.now();\n    const r = { rec, send: true };\n    gc.rec = r;\n    rec.ondataavailable = (e) => { if (e.data && e.data.size) chunks.push(e.data); };\n    r.tick = setInterval(() => { if (gc.dom) gc.dom.timer.textContent = `${Math.floor((Date.now() - t0) / 1000)} s`; }, 250);\n    r.auto = setTimeout(() => stopRec(true), 20000);\n    rec.onstop = async () => {\n      stream.getTracks().forEach((t) => t.stop());\n      clearInterval(r.tick); clearTimeout(r.auto);\n      if (gc.rec === r) gc.rec = null;\n      recUI(false);\n      if (!r.send) return;\n      const dur = (Date.now() - t0) / 1000;\n      if (dur < 0.6) return toast('Message trop court.');\n      const blob = new Blob(chunks, { type: rec.mimeType || mime || 'audio/webm' });\n      if (blob.size > 300 * 1024) return toast('Message vocal trop long.', 'error');\n      emit('gamechat:voice', { audio: await blob.arrayBuffer(), dur: Math.round(dur * 10) / 10 });\n    };\n    rec.start();\n    recUI(true);\n  }\n  function stopRec(send) {\n    const r = gc.rec;\n    if (!r) return;\n    r.send = send;\n    try { r.rec.stop(); } catch { gc.rec = null; recUI(false); }\n  }\n\n  /* ---------------- Compteurs et affichage ---------------- */\n  function tickTimer() {\n    const g = state.game, t = $('#timer');\n    if (g && t && !g.over && state.gameDeadline) {\n      const left = Math.max(0, state.gameDeadline - Date.now());\n      t.textContent = `(${fmt(left)})`;\n      t.classList.toggle('low', left <= 5000);\n    } else if (t) t.textContent = '';\n    const bar = $('#invite-bar');\n    if (bar && state.invite) bar.style.transform = `scaleX(${Math.max(0, (state.inviteDeadline - Date.now()) / Math.max(1, state.invite.timeLeft))})`;\n  }\n  function renderChatTab() {\n    if (chat.view === 'conv' && chat.key) return buildConv();\n    renderChatList();\n  }\n  function renderAll() {\n    if (!state.me) return showScreen('auth');\n    updateTop();\n    if (state.game && state.inWorld) { state.inWorld = false; WS.on = false; document.body.classList.remove('ingame'); }\n    if (state.inWorld) return;\n    if (state.game) {\n      renderGame(); syncGameChat(); showScreen('game');\n      window.scrollTo(0, 0);\n      return;\n    }\n    syncGameChat();\n    ({ home: renderHome, online: renderOnline, chat: renderChatTab, comps: renderComps, profile: renderProfile }[state.tab] || renderHome)();\n    showScreen(state.tab);\n    updateTabs();\n    window.scrollTo(0, 0);\n  }\n\n  async function start() {\n    initHistory();\n    await initAuthScreen();\n    for (const b of $$('.tabbtn')) b.addEventListener('click', () => setTab(b.dataset.tab));\n    $('#top-me').addEventListener('click', () => setTab('profile'));\n    window.addEventListener('beforeinstallprompt', (e) => { e.preventDefault(); state.installEvent = e; $('#install').hidden = false; });\n    $('#install').addEventListener('click', installApp);\n    window.addEventListener('appinstalled', () => { $('#install').hidden = true; state.installEvent = null; });\n    setInterval(tickTimer, 250);\n    $('#overlay').addEventListener('click', (e) => { if (e.target === $('#overlay') && !state.invite && !$('#overlay').dataset.lock) closeModal(); });\n    if (state.token) {\n      state.me = { id: '', pseudo: '', avatar: '', stats: emptyStats() };\n      connect();\n    } else showScreen('auth');\n  }\n  /* ================= Art d'Ayito : tout est dessiné par code ================= */\n  const ART = (() => {\n    const INK = '#2a2140';\n    const mk = (w, h) => { const c = document.createElement('canvas'); c.width = w; c.height = h; return c; };\n    const hex = (s) => s[0] === 'r' ? s.match(/\\d+/g).slice(0, 3).map(Number) : [parseInt(s.slice(1, 3), 16), parseInt(s.slice(3, 5), 16), parseInt(s.slice(5, 7), 16)];\n    const shade = (s, a) => { const [r, g, b] = hex(s); const f = (v) => Math.max(0, Math.min(255, Math.round(a >= 0 ? v + (255 - v) * a : v * (1 + a)))); return `rgb(${f(r)},${f(g)},${f(b)})`; };\n    const hash = (x, y) => { let n = (x * 374761393 + y * 668265263) | 0; n = (n ^ (n >>> 13)) * 1274126177; return ((n ^ (n >>> 16)) >>> 0) / 4294967296; };\n\n    /* ---------- outils de dessin ---------- */\n    function blob(c, x, y, rx, ry, col, o = {}) {\n      c.save(); c.translate(x, y); if (o.rot) c.rotate(o.rot);\n      const g = c.createRadialGradient(-rx * 0.35, -ry * 0.45, Math.min(rx, ry) * 0.1, 0, 0, Math.max(rx, ry) * 1.05);\n      g.addColorStop(0, shade(col, 0.38)); g.addColorStop(0.55, col); g.addColorStop(1, shade(col, -0.22));\n      c.fillStyle = o.flat ? col : g; c.beginPath(); c.ellipse(0, 0, rx, ry, 0, 0, 6.2832); c.fill();\n      if (o.ink !== false) { c.lineWidth = o.lw || 3; c.strokeStyle = INK; c.stroke(); }\n      c.restore();\n    }\n    function poly(c, pts, col, o = {}) {\n      c.beginPath(); c.moveTo(pts[0][0], pts[0][1]); for (const p of pts.slice(1)) c.lineTo(p[0], p[1]); c.closePath();\n      c.fillStyle = col; c.fill(); if (o.ink !== false) { c.lineWidth = o.lw || 3; c.lineJoin = 'round'; c.strokeStyle = INK; c.stroke(); }\n    }\n    function eye(c, x, y, r, o = {}) {\n      c.fillStyle = '#fff'; c.beginPath(); c.ellipse(x, y, r, r * 1.12, 0, 0, 6.2832); c.fill(); c.lineWidth = 2.4; c.strokeStyle = INK; c.stroke();\n      c.fillStyle = o.iris || INK; c.beginPath(); c.ellipse(x + (o.dx || 0), y + r * 0.1, r * 0.62, r * 0.78, 0, 0, 6.2832); c.fill();\n      c.fillStyle = '#fff'; c.beginPath(); c.arc(x + (o.dx || 0) - r * 0.2, y - r * 0.22, r * 0.25, 0, 6.2832); c.fill();\n    }\n    function smile(c, x, y, w, open) {\n      c.lineWidth = 2.6; c.strokeStyle = INK; c.lineCap = 'round'; c.beginPath();\n      if (open) { c.fillStyle = '#7a1f3d'; c.arc(x, y, w * 0.55, 0, 3.1416); c.closePath(); c.fill(); c.stroke(); } else { c.arc(x, y - w * 0.2, w * 0.5, 0.15 * 3.14, 0.85 * 3.14); c.stroke(); }\n    }\n    const cheek = (c, x, y) => { c.fillStyle = 'rgba(255,90,110,.42)'; c.beginPath(); c.ellipse(x, y, 7, 5, 0, 0, 6.2832); c.fill(); };\n    const star = (c, x, y, r, col) => { c.fillStyle = col; c.beginPath(); for (let i = 0; i < 8; i++) { const a = (i * Math.PI) / 4, rr = i % 2 ? r * 0.4 : r; c.lineTo(x + Math.cos(a) * rr, y + Math.sin(a) * rr); } c.closePath(); c.fill(); };\n\n    /* ---------- créatures (160×160, de face) ---------- */\n    const CRE = {\n      sogo(c) {\n        blob(c, 60, 130, 14, 9, '#5aa84a'); blob(c, 100, 130, 14, 9, '#5aa84a');\n        blob(c, 80, 96, 46, 36, '#a8552f'); // carapace en termitière\n        for (const [x, y, r] of [[62, 80, 6], [86, 70, 7], [104, 88, 6], [74, 100, 6], [96, 106, 5], [58, 100, 5]]) blob(c, x, y, r, r * 0.8, '#d98e5a', { lw: 2 });\n        blob(c, 80, 118, 30, 14, '#7bc96b'); blob(c, 80, 124, 26, 8, '#b9e6a0', { ink: false });\n        blob(c, 80, 78, 22, 20, '#7bc96b'); eye(c, 71, 78, 7); eye(c, 89, 78, 7); cheek(c, 63, 88); cheek(c, 97, 88); smile(c, 80, 90, 10, false);\n      },\n      sogoroc(c) {\n        for (const x of [46, 114]) blob(c, x, 134, 17, 11, '#8a7a6c');\n        blob(c, 80, 94, 56, 44, '#7c4a38');\n        for (const [x, y, w, h] of [[50, 72, 10, 22], [72, 60, 12, 30], [96, 66, 11, 26], [114, 82, 9, 18]]) { poly(c, [[x - w, y + h], [x - w * 0.6, y], [x + w * 0.6, y], [x + w, y + h]], '#c27a52'); c.fillStyle = '#3a1f18'; c.fillRect(x - 2, y + 6, 4, 8); }\n        blob(c, 80, 118, 38, 20, '#9a8a7c'); blob(c, 80, 96, 26, 22, '#9a8a7c');\n        poly(c, [[80, 74], [74, 90], [86, 90]], '#efe6d4'); eye(c, 66, 100, 6); eye(c, 94, 100, 6); smile(c, 80, 112, 12, false);\n      },\n      kela(c) {\n        blob(c, 118, 82, 26, 46, '#c07a3a', { rot: 0.4 }); blob(c, 121, 74, 14, 30, '#e3a468', { rot: 0.4, ink: false });\n        blob(c, 80, 112, 30, 28, '#d9893f'); blob(c, 80, 120, 18, 18, '#ffe0b0', { ink: false });\n        poly(c, [[52, 54], [56, 24], [72, 48]], '#d9893f'); poly(c, [[108, 54], [104, 24], [88, 48]], '#d9893f');\n        blob(c, 80, 72, 31, 27, '#e8994a'); eye(c, 68, 70, 7.5); eye(c, 92, 70, 7.5); cheek(c, 56, 82); cheek(c, 104, 82);\n        poly(c, [[80, 76], [75, 81], [85, 81]], '#4a2418'); smile(c, 80, 86, 9, false);\n        poly(c, [[78, 44], [66, 24], [80, 30], [94, 22], [84, 44]], '#47b35a'); // feuille\n        blob(c, 58, 120, 8, 12, '#a85d20'); blob(c, 62, 128, 6, 5, '#7a3f14', { lw: 2 });\n      },\n      kelaba(c) {\n        blob(c, 42, 100, 17, 34, '#4f7a3c', { rot: 0.25 }); blob(c, 118, 100, 17, 34, '#4f7a3c', { rot: -0.25 });\n        blob(c, 80, 106, 40, 38, '#5f8f45'); blob(c, 80, 112, 24, 24, '#d9c48a', { ink: false });\n        blob(c, 80, 60, 30, 28, '#5f8f45'); blob(c, 80, 66, 20, 17, '#e6cf99');\n        eye(c, 71, 60, 6); eye(c, 89, 60, 6); smile(c, 80, 74, 10, true);\n        for (const [x, y, r] of [[58, 36, 10], [80, 28, 12], [102, 36, 10]]) { poly(c, [[x - r, y + 6], [x, y - r * 1.6], [x + r, y + 6]], '#2f9e44'); }\n        c.strokeStyle = '#2b6a2f'; c.lineWidth = 5; c.beginPath(); c.moveTo(48, 86); c.quadraticCurveTo(80, 130, 112, 86); c.stroke();\n        blob(c, 62, 144, 14, 8, '#4f7a3c'); blob(c, 98, 144, 14, 8, '#4f7a3c');\n      },\n      kpon(c) {\n        c.strokeStyle = INK; c.lineWidth = 14; c.lineCap = 'round'; c.beginPath(); c.moveTo(100, 120); c.quadraticCurveTo(150, 130, 128, 86); c.stroke();\n        c.strokeStyle = '#2bb3b8'; c.lineWidth = 9; c.stroke();\n        star(c, 128, 84, 9, '#ffb43a');\n        for (const [x, y] of [[54, 130], [106, 130], [48, 100], [112, 100]]) blob(c, x, y, 11, 8, '#2bb3b8');\n        blob(c, 80, 106, 36, 30, '#2bb3b8'); blob(c, 80, 116, 22, 16, '#a8ece6', { ink: false });\n        blob(c, 80, 62, 29, 25, '#f2602f'); poly(c, [[68, 40], [80, 26], [92, 40]], '#ffb43a');\n        eye(c, 69, 60, 7, { iris: '#7a2a10' }); eye(c, 91, 60, 7, { iris: '#7a2a10' }); cheek(c, 58, 72); cheek(c, 102, 72); smile(c, 80, 74, 11, false);\n      },\n      kponflam(c) {\n        poly(c, [[34, 98], [6, 40], [50, 70]], '#e8590c'); poly(c, [[126, 98], [154, 40], [110, 70]], '#e8590c');\n        c.strokeStyle = INK; c.lineWidth = 16; c.lineCap = 'round'; c.beginPath(); c.moveTo(100, 126); c.quadraticCurveTo(156, 140, 138, 90); c.stroke(); c.strokeStyle = '#d6381f'; c.lineWidth = 10; c.stroke();\n        star(c, 138, 86, 12, '#ffd43b');\n        for (const x of [52, 108]) blob(c, x, 138, 13, 8, '#d6381f');\n        blob(c, 80, 104, 38, 36, '#e8590c'); blob(c, 80, 114, 24, 22, '#ffd8a8', { ink: false });\n        poly(c, [[80, 20], [70, 44], [90, 44]], '#ffd43b'); poly(c, [[62, 30], [60, 50], [74, 46]], '#ffa94d'); poly(c, [[98, 30], [100, 50], [86, 46]], '#ffa94d');\n        blob(c, 80, 56, 28, 24, '#d6381f'); eye(c, 70, 54, 6.5, { iris: '#7a2a10' }); eye(c, 90, 54, 6.5, { iris: '#7a2a10' }); smile(c, 80, 68, 11, true);\n      },\n      lagui(c) {\n        poly(c, [[118, 104], [150, 80], [150, 128]], '#4dabf7'); poly(c, [[80, 58], [92, 34], [100, 62]], '#4dabf7');\n        blob(c, 80, 100, 44, 36, '#3b8fe0'); blob(c, 80, 112, 30, 20, '#bfe6ff', { ink: false });\n        blob(c, 52, 108, 12, 7, '#74c0fc', { rot: -0.5 }); blob(c, 108, 108, 12, 7, '#74c0fc', { rot: 0.5 });\n        eye(c, 64, 90, 10); eye(c, 96, 90, 10); cheek(c, 50, 106); cheek(c, 110, 106); smile(c, 80, 108, 10, false);\n        for (const [x, y, r] of [[34, 56, 6], [26, 40, 4], [46, 34, 5]]) { c.strokeStyle = 'rgba(255,255,255,.9)'; c.lineWidth = 2; c.beginPath(); c.arc(x, y, r, 0, 6.3); c.stroke(); }\n      },\n      lagunor(c) {\n        poly(c, [[70, 40], [84, 4], [100, 44]], '#516b8c'); poly(c, [[134, 104], [156, 70], [156, 134]], '#516b8c');\n        blob(c, 80, 96, 56, 40, '#4f86c6'); blob(c, 80, 112, 40, 22, '#e3f0ff', { ink: false });\n        blob(c, 36, 112, 14, 8, '#35608f', { rot: -0.6 }); blob(c, 124, 112, 14, 8, '#35608f', { rot: 0.6 });\n        eye(c, 60, 86, 8, { iris: '#1b2b44' }); eye(c, 100, 86, 8, { iris: '#1b2b44' });\n        c.fillStyle = '#7a1f3d'; c.beginPath(); c.ellipse(80, 112, 26, 10, 0, 0, 3.15); c.fill(); c.strokeStyle = INK; c.lineWidth = 3; c.stroke();\n        c.fillStyle = '#fff'; for (let i = 0; i < 6; i++) poly(c, [[60 + i * 8, 112], [64 + i * 8, 120], [68 + i * 8, 112]], '#fff', { lw: 1.5 });\n      },\n      harmi(c) {\n        poly(c, [[78, 34], [72, 12], [84, 28]], '#f4c06a'); poly(c, [[84, 34], [92, 14], [92, 32]], '#f4c06a');\n        blob(c, 80, 96, 40, 38, '#9fd6f5'); blob(c, 80, 108, 26, 22, '#fff4d8', { ink: false });\n        blob(c, 42, 98, 14, 24, '#6bb6e8', { rot: 0.4 }); blob(c, 118, 98, 14, 24, '#6bb6e8', { rot: -0.4 });\n        blob(c, 80, 66, 30, 28, '#b6e2fa');\n        eye(c, 68, 64, 8); eye(c, 92, 64, 8); cheek(c, 56, 78); cheek(c, 104, 78);\n        poly(c, [[74, 74], [86, 74], [80, 86]], '#ffa94d'); blob(c, 66, 138, 5, 8, '#e8a13a', { lw: 2 }); blob(c, 94, 138, 5, 8, '#e8a13a', { lw: 2 });\n      },\n      harmadji(c) {\n        poly(c, [[44, 90], [2, 46], [8, 112], [34, 110]], '#6a9fd8'); poly(c, [[116, 90], [158, 46], [152, 112], [126, 110]], '#6a9fd8');\n        poly(c, [[44, 90], [10, 64], [14, 100]], '#b8d8f4', { ink: false });\n        poly(c, [[70, 124], [60, 154], [80, 140], [100, 154], [90, 124]], '#8a5a2b');\n        blob(c, 80, 98, 36, 40, '#b07a3c'); blob(c, 80, 110, 24, 24, '#fff0cf', { ink: false });\n        blob(c, 80, 54, 27, 25, '#fff0cf'); poly(c, [[66, 34], [80, 16], [94, 34]], '#6a9fd8');\n        eye(c, 70, 52, 6.5, { iris: '#7a4a10' }); eye(c, 90, 52, 6.5, { iris: '#7a4a10' }); poly(c, [[74, 62], [86, 62], [80, 80]], '#ffb43a');\n      },\n      sekpo(c) {\n        poly(c, [[44, 84], [4, 60], [16, 100], [30, 92], [38, 112]], '#7a4ab8'); poly(c, [[116, 84], [156, 60], [144, 100], [130, 92], [122, 112]], '#7a4ab8');\n        poly(c, [[56, 50], [48, 12], [74, 40]], '#8b5cc8'); poly(c, [[104, 50], [112, 12], [86, 40]], '#8b5cc8');\n        poly(c, [[56, 46], [53, 24], [68, 40]], '#f3a6d8', { ink: false }); poly(c, [[104, 46], [107, 24], [92, 40]], '#f3a6d8', { ink: false });\n        blob(c, 80, 100, 32, 36, '#8b5cc8'); blob(c, 80, 108, 20, 22, '#d2b8f2', { ink: false });\n        blob(c, 80, 66, 30, 26, '#9b6ad8'); eye(c, 68, 64, 8, { iris: '#ffd43b' }); eye(c, 92, 64, 8, { iris: '#ffd43b' });\n        c.fillStyle = '#fff'; poly(c, [[72, 78], [76, 86], [80, 78]], '#fff', { lw: 1.5 }); poly(c, [[80, 78], [84, 86], [88, 78]], '#fff', { lw: 1.5 });\n        blob(c, 64, 140, 6, 6, '#6a3ea8', { lw: 2 }); blob(c, 96, 140, 6, 6, '#6a3ea8', { lw: 2 });\n      },\n      sekpoli(c) { // gardien de raphia\n        c.save(); c.translate(0, 4);\n        for (let i = 0; i < 15; i++) { const x = 38 + i * 6; c.strokeStyle = i % 2 ? '#c9a24c' : '#e6c46a'; c.lineWidth = 5; c.lineCap = 'round'; c.beginPath(); c.moveTo(x, 88); c.quadraticCurveTo(x + Math.sin(i) * 5, 120, x + (i - 7) * 1.2, 146); c.stroke(); }\n        blob(c, 80, 84, 42, 44, '#b79ae6', { flat: false }); c.restore();\n        poly(c, [[52, 54], [80, 6], [108, 54]], '#8a62d0'); blob(c, 80, 60, 32, 26, '#d8c6f6');\n        eye(c, 68, 62, 8, { iris: '#5f3dc4' }); eye(c, 92, 62, 8, { iris: '#5f3dc4' });\n        for (const x of [44, 116]) { c.fillStyle = 'rgba(190,150,255,.55)'; c.beginPath(); c.ellipse(x, 100, 8, 20, 0, 0, 6.3); c.fill(); }\n        star(c, 80, 30, 7, '#ffd43b'); smile(c, 80, 78, 9, false);\n      },\n      soleya(c) {\n        for (let i = 0; i < 12; i++) { const a = (i / 12) * 6.2832; poly(c, [[80 + Math.cos(a - 0.2) * 40, 74 + Math.sin(a - 0.2) * 38], [80 + Math.cos(a) * 66, 74 + Math.sin(a) * 62], [80 + Math.cos(a + 0.2) * 40, 74 + Math.sin(a + 0.2) * 38]], i % 2 ? '#ff922b' : '#ffd43b'); }\n        blob(c, 80, 118, 32, 28, '#f2b441'); blob(c, 60, 142, 11, 7, '#d9922a'); blob(c, 100, 142, 11, 7, '#d9922a');\n        blob(c, 80, 74, 34, 31, '#f7c65a'); blob(c, 80, 88, 18, 13, '#fff0c4', { ink: false });\n        eye(c, 68, 70, 7.5, { iris: '#7a3a10' }); eye(c, 92, 70, 7.5, { iris: '#7a3a10' }); poly(c, [[74, 82], [86, 82], [80, 90]], '#6b2a2a'); smile(c, 80, 94, 9, false);\n        blob(c, 52, 48, 9, 9, '#f7c65a', { lw: 2.5 }); blob(c, 108, 48, 9, 9, '#f7c65a', { lw: 2.5 });\n      },\n      ouro(c) {\n        c.lineCap = 'round'; c.lineJoin = 'round';\n        c.strokeStyle = INK; c.lineWidth = 30; c.beginPath(); c.moveTo(32, 140); c.bezierCurveTo(30, 108, 124, 130, 124, 100); c.bezierCurveTo(124, 72, 54, 92, 70, 54); c.stroke();\n        c.strokeStyle = '#4c6ef5'; c.lineWidth = 24; c.stroke();\n        c.strokeStyle = '#a5b4fc'; c.lineWidth = 8; c.setLineDash([2, 18]); c.stroke(); c.setLineDash([]);\n        blob(c, 76, 42, 26, 22, '#4c6ef5'); poly(c, [[60, 28], [52, 8], [70, 22]], '#9775fa'); poly(c, [[92, 28], [100, 8], [84, 22]], '#9775fa');\n        eye(c, 67, 40, 7, { iris: '#c2255c' }); eye(c, 87, 40, 7, { iris: '#c2255c' });\n        c.strokeStyle = '#e03131'; c.lineWidth = 3; c.beginPath(); c.moveTo(77, 56); c.lineTo(77, 66); c.moveTo(77, 66); c.lineTo(72, 72); c.moveTo(77, 66); c.lineTo(82, 72); c.stroke();\n        star(c, 76, 22, 6, '#ffd43b');\n      },\n    };\n    const cache = {};\n    function creature(id, px) {\n      const k = `${id}:${px || 160}`;\n      if (cache[k]) return cache[k];\n      const cv = mk(160, 160), c = cv.getContext('2d');\n      c.save(); c.fillStyle = 'rgba(0,0,0,.18)'; c.beginPath(); c.ellipse(80, 148, 48, 8, 0, 0, 6.3); c.fill(); c.restore();\n      (CRE[id] || CRE.sogo)(c);\n      return (cache[k] = cv.toDataURL('image/png'));\n    }\n    function ball() {\n      if (cache.ball) return cache.ball;\n      const cv = mk(80, 80), c = cv.getContext('2d');\n      blob(c, 40, 46, 24, 28, '#e8a13a'); c.strokeStyle = 'rgba(122,66,16,.6)'; c.lineWidth = 3;\n      for (const x of [-12, 0, 12]) { c.beginPath(); c.ellipse(40, 46, Math.abs(x) + 6, 27, 0, -1.5, 1.5); c.stroke(); }\n      blob(c, 40, 18, 9, 8, '#c27a22'); poly(c, [[38, 12], [34, 2], [44, 8]], '#4f9e45');\n      return (cache.ball = cv.toDataURL('image/png'));\n    }\n\n    /* ---------- tuiles (64×64) ---------- */\n    const T = 64, tiles = {};\n    const G1 = '#8fdc6a', G2 = '#80d15d';\n    const tile = (fn) => { const cv = mk(T, T); fn(cv.getContext('2d'), cv); return cv; };\n    function grassBase(c, par) {\n      const g = c.createLinearGradient(0, 0, 0, T); g.addColorStop(0, par ? G1 : G2); g.addColorStop(1, par ? G2 : G1);\n      c.fillStyle = g; c.fillRect(0, 0, T, T);\n      c.fillStyle = 'rgba(255,255,255,.07)'; c.fillRect(0, 0, T, 3);\n    }\n    const blade = (c, x, y, h, col) => { c.strokeStyle = col; c.lineWidth = 3; c.lineCap = 'round'; c.beginPath(); c.moveTo(x, y); c.quadraticCurveTo(x - 1, y - h * 0.6, x + 2, y - h); c.stroke(); };\n    function flower(c, x, y, col) {\n      c.fillStyle = col; for (let i = 0; i < 5; i++) { const a = (i / 5) * 6.2832; c.beginPath(); c.arc(x + Math.cos(a) * 4, y + Math.sin(a) * 4, 3.2, 0, 6.3); c.fill(); }\n      c.fillStyle = '#ffd43b'; c.beginPath(); c.arc(x, y, 2.6, 0, 6.3); c.fill();\n    }\n    function build() {\n      const decos = [null, 'tuft', 'fy', 'fr', 'fw', 'clover'];\n      for (let par = 0; par < 2; par++) for (let d = 0; d < decos.length; d++) {\n        tiles[`g${par}${d}`] = tile((c) => {\n          grassBase(c, par); const k = decos[d];\n          if (k === 'tuft') { blade(c, 20, 44, 12, '#5dbb4a'); blade(c, 25, 44, 15, '#6fcf55'); blade(c, 30, 44, 11, '#5dbb4a'); }\n          if (k === 'fy') { flower(c, 40, 30, '#ffe066'); flower(c, 22, 46, '#ffe066'); }\n          if (k === 'fr') { flower(c, 24, 28, '#ff6b81'); flower(c, 44, 44, '#ff6b81'); }\n          if (k === 'fw') { flower(c, 44, 26, '#ffffff'); flower(c, 20, 42, '#ffd6e7'); }\n          if (k === 'clover') { c.fillStyle = '#4fae3f'; for (const [x, y] of [[0, -4], [-4, 2], [4, 2]]) { c.beginPath(); c.arc(34 + x, 36 + y, 4, 0, 6.3); c.fill(); } }\n        });\n      }\n      for (let f = 0; f < 2; f++) for (let par = 0; par < 2; par++) tiles[`t${f}${par}`] = tile((c) => {\n        grassBase(c, par); c.fillStyle = 'rgba(30,110,40,.35)'; c.fillRect(0, 36, T, 28);\n        for (let r = 0; r < 3; r++) for (let i = 0; i < 6; i++) {\n          const x = 6 + i * 10 + (r % 2) * 5, y = 30 + r * 12, sw = f ? 2 : -2;\n          c.strokeStyle = r === 1 ? '#2f9e44' : '#3fae4f'; c.lineWidth = 4.5; c.lineCap = 'round';\n          c.beginPath(); c.moveTo(x, y + 12); c.quadraticCurveTo(x + sw, y + 2, x + sw * 2, y - 8); c.stroke();\n          c.strokeStyle = '#7ee08a'; c.lineWidth = 1.6; c.beginPath(); c.moveTo(x + 1, y + 10); c.quadraticCurveTo(x + sw + 1, y + 2, x + sw * 2 + 1, y - 6); c.stroke();\n        }\n      });\n      for (let v = 0; v < 3; v++) tiles[`tree${v}`] = tile((c) => {\n        grassBase(c, v % 2); c.fillStyle = 'rgba(20,70,30,.28)'; c.beginPath(); c.ellipse(32, 56, 24, 7, 0, 0, 6.3); c.fill();\n        c.fillStyle = '#7a4a2a'; c.fillRect(27, 42, 10, 16); c.fillStyle = '#9a6238'; c.fillRect(27, 42, 4, 16);\n        const cols = ['#2f9e44', '#37b24d', '#2b8a3e'];\n        blob(c, 32, 30, 28, 26, cols[v], { lw: 3 });\n        blob(c, 18, 34, 14, 13, '#2b8a3e', { ink: false, flat: true }); blob(c, 46, 22, 12, 10, '#69db7c', { ink: false, flat: true }); blob(c, 24, 18, 10, 8, '#8ce99a', { ink: false, flat: true });\n        if (v === 1) { c.fillStyle = '#e03131'; for (const [x, y] of [[20, 34], [44, 38], [36, 20]]) { c.beginPath(); c.arc(x, y, 3.5, 0, 6.3); c.fill(); } }\n        c.strokeStyle = INK; c.lineWidth = 3; c.beginPath(); c.ellipse(32, 30, 28, 26, 0, 0, 6.3); c.stroke();\n      });\n      for (let f = 0; f < 3; f++) tiles[`w${f}`] = tile((c) => {\n        const g = c.createLinearGradient(0, 0, 0, T); g.addColorStop(0, '#5ab8f5'); g.addColorStop(1, '#2f8be0'); c.fillStyle = g; c.fillRect(0, 0, T, T);\n        c.strokeStyle = 'rgba(255,255,255,.55)'; c.lineWidth = 2.5; c.lineCap = 'round';\n        for (const [x, y] of [[10, 18], [36, 40], [22, 54]]) { const o = f * 8; c.beginPath(); c.moveTo(x + o % 24, y); c.quadraticCurveTo(x + 8 + o % 24, y - 4, x + 16 + o % 24, y); c.stroke(); }\n      });\n      for (let v = 0; v < 2; v++) tiles[`p${v}`] = tile((c) => {\n        const g = c.createLinearGradient(0, 0, 0, T); g.addColorStop(0, '#f0d9a8'); g.addColorStop(1, '#e5c78e'); c.fillStyle = g; c.fillRect(0, 0, T, T);\n        c.fillStyle = 'rgba(160,110,50,.18)'; for (const [x, y, r] of v ? [[12, 14, 3], [44, 30, 2.5], [28, 52, 3]] : [[40, 12, 3], [14, 40, 2.5], [52, 54, 3]]) { c.beginPath(); c.arc(x, y, r, 0, 6.3); c.fill(); }\n      });\n      for (let v = 0; v < 3; v++) tiles[`s${v}`] = tile((c) => {\n        c.fillStyle = '#f7e2a2'; c.fillRect(0, 0, T, T); c.fillStyle = '#ecd085'; for (let i = 0; i < 9; i++) { c.beginPath(); c.arc(((i * 23 + v * 11) % 60) + 2, ((i * 37 + v * 17) % 60) + 2, 1.8, 0, 6.3); c.fill(); }\n        c.strokeStyle = 'rgba(205,160,70,.45)'; c.lineWidth = 2; c.beginPath(); c.moveTo(6, 22 + v * 8); c.quadraticCurveTo(30, 14 + v * 8, 58, 24 + v * 8); c.stroke();\n        if (v === 2) { c.fillStyle = '#2f9e44'; blob(c, 32, 34, 7, 20, '#3fae4f', { lw: 2.5 }); blob(c, 20, 32, 5, 10, '#3fae4f', { lw: 2.5 }); blob(c, 44, 28, 5, 10, '#3fae4f', { lw: 2.5 }); flower(c, 32, 12, '#ff6b81'); }\n      });\n      for (let v = 0; v < 3; v++) tiles[`r${v}`] = tile((c) => {\n        grassBase(c, v % 2); c.fillStyle = 'rgba(80,200,190,.22)'; c.fillRect(0, 0, T, T);\n        if (v === 0) { blob(c, 30, 40, 16, 8, '#4cc38a', { lw: 2.5 }); flower(c, 34, 36, '#ff9ecf'); }\n        if (v === 1) { for (const x of [20, 30, 40]) { c.strokeStyle = '#2f9e6e'; c.lineWidth = 3.5; c.lineCap = 'round'; c.beginPath(); c.moveTo(x, 54); c.lineTo(x + (x - 30) / 4, 18 + Math.abs(x - 30)); c.stroke(); c.fillStyle = '#8a5a2b'; c.beginPath(); c.ellipse(x + (x - 30) / 4, 18 + Math.abs(x - 30), 3.4, 7, 0, 0, 6.3); c.fill(); } }\n      });\n      tiles.heal = tile((c) => {\n        grassBase(c, 0); c.fillStyle = 'rgba(0,0,0,.2)'; c.beginPath(); c.ellipse(32, 58, 26, 5, 0, 0, 6.3); c.fill();\n        c.fillStyle = '#fff'; c.strokeStyle = INK; c.lineWidth = 3; c.beginPath(); c.roundRect(7, 26, 50, 32, 5); c.fill(); c.stroke();\n        poly(c, [[3, 28], [10, 8], [54, 8], [61, 28]], '#20c997'); c.fillStyle = 'rgba(255,255,255,.35)'; c.fillRect(12, 11, 40, 4);\n        c.fillStyle = '#e03131'; c.fillRect(28, 34, 8, 20); c.fillRect(22, 40, 20, 8);\n      });\n      tiles.shop = tile((c) => {\n        grassBase(c, 1); c.fillStyle = 'rgba(0,0,0,.2)'; c.beginPath(); c.ellipse(32, 58, 26, 5, 0, 0, 6.3); c.fill();\n        c.fillStyle = '#ffe8a8'; c.strokeStyle = INK; c.lineWidth = 3; c.beginPath(); c.roundRect(7, 28, 50, 30, 5); c.fill(); c.stroke();\n        for (let i = 0; i < 5; i++) { c.fillStyle = i % 2 ? '#fff' : '#f76707'; c.beginPath(); c.moveTo(4 + i * 11.2, 10); c.lineTo(15.2 + i * 11.2, 10); c.lineTo(17 + i * 11.2, 28); c.lineTo(2 + i * 11.2, 28); c.fill(); }\n        c.strokeStyle = INK; c.lineWidth = 3; c.strokeRect(4, 10, 56, 18);\n        blob(c, 22, 44, 8, 9, '#e8a13a', { lw: 2 }); blob(c, 40, 44, 8, 9, '#4dabf7', { lw: 2 });\n      });\n      tiles.shadowTree = tiles.tree0;\n    }\n    build();\n\n    /* ---------- personnage (48×64), 4 directions × 2 foulées ---------- */\n    const chars = {};\n    function trainer(dir, frame, look) {\n      const key = `${dir}${frame}${look.hair}${look.coat}`;\n      if (chars[key]) return chars[key];\n      const cv = mk(64, 80), c = cv.getContext('2d'); c.translate(8, 6);\n      const step = frame ? 4 : 0;\n      c.fillStyle = 'rgba(0,0,0,.22)'; c.beginPath(); c.ellipse(24, 66, 15, 5, 0, 0, 6.3); c.fill();\n      const leg = (x, dy) => blob(c, x, 58 + dy, 6, 7, '#3b4a7a', { lw: 2.5 });\n      leg(17, dir === 'left' || dir === 'right' ? -step * 0.5 : -step); leg(31, dir === 'left' || dir === 'right' ? step * 0.5 : step);\n      if (dir === 'up') blob(c, 24, 38, 14, 15, '#c06a2b', { lw: 2.5 }); // sac à dos\n      blob(c, 24, 44, 15, 16, look.coat);\n      blob(c, 24, 46, 4, 8, shade(look.coat, 0.35), { ink: false, flat: true });\n      if (dir !== 'up') { c.fillStyle = look.coat; blob(c, 8, 46 + (frame ? -3 : 1), 5, 8, shade(look.coat, 0.1), { lw: 2.5 }); blob(c, 40, 46 + (frame ? 1 : -3), 5, 8, shade(look.coat, 0.1), { lw: 2.5 }); }\n      blob(c, 24, 24, 17, 16, '#f5c9a0');\n      if (dir === 'down') { eye(c, 17, 25, 4.2); eye(c, 31, 25, 4.2); cheek(c, 12, 32); cheek(c, 36, 32); c.strokeStyle = INK; c.lineWidth = 2; c.lineCap = 'round'; c.beginPath(); c.arc(24, 31, 3, 0.2, 2.9); c.stroke(); }\n      if (dir === 'left' || dir === 'right') { const s = dir === 'left' ? -1 : 1; eye(c, 24 + s * 8, 25, 4.2, { dx: s * 1.2 }); cheek(c, 24 + s * 12, 32); }\n      // cheveux + bandeau\n      c.fillStyle = look.hair; c.beginPath(); if (dir === 'up') c.ellipse(24, 24, 18, 17, 0, 0, 6.3); else c.ellipse(24, 17, 18, 12, 0, Math.PI, 0);\n      c.fill(); c.strokeStyle = INK; c.lineWidth = 3; c.stroke();\n      c.fillStyle = look.band; c.fillRect(7, 16, 34, 5); c.strokeStyle = INK; c.lineWidth = 2; c.strokeRect(7, 16, 34, 5);\n      if (dir === 'left') blob(c, 40, 26, 6, 9, look.hair, { lw: 2.5 }); if (dir === 'right') blob(c, 8, 26, 6, 9, look.hair, { lw: 2.5 });\n      return (chars[key] = cv);\n    }\n    const looks = [\n      { hair: '#3a2a22', coat: '#e8590c', band: '#ffd43b' }, { hair: '#d9480f', coat: '#1c7ed6', band: '#fff' }, { hair: '#212529', coat: '#2f9e44', band: '#ff6b81' },\n      { hair: '#7048e8', coat: '#f59f00', band: '#fff' }, { hair: '#5c3d2e', coat: '#e03131', band: '#ffe066' }, { hair: '#1b1b1b', coat: '#7048e8', band: '#74c0fc' },\n    ];\n    const lookFor = (name) => { let n = 0; for (const ch of String(name || 'x')) n = (n * 31 + ch.charCodeAt(0)) >>> 0; return looks[n % looks.length]; };\n\n    return { tiles, creature, ball, trainer, lookFor, hash, shade, INK };\n  })();\n\n  /* ================= Monde d'Ayito ================= */\n  const WT = { 0: '#7ccf5f', 1: '#3f9b3a', 2: '#2f7d3c', 3: '#3b8fe0', 4: '#d9b98a', 5: '#f0d58c', 6: '#b8553a', 7: '#e8f5ff', 8: '#fff2cf', 9: '#9fd8c2' };\n  const TYPE_COL = { Terre: '#b07a3b', Forêt: '#2f9e44', Feu: '#e8590c', Eau: '#1c7ed6', Vent: '#74c0fc', Esprit: '#9c36b5', Normal: '#868e96' };\n  const WS = { map: null, species: {}, walk: 0, me: null, battle: null, busy: false, held: null, px: 0, py: 0, dx: 0, dy: 0, canvas: null, raf: 0, face: 'down', on: false, tick: 0 };\n\n  function wq(event, payload) { // émission silencieuse (les pas ne doivent pas afficher d'erreurs)\n    return new Promise((resolve) => {\n      if (!state.socket) return resolve({ ok: false });\n      state.socket.timeout(8000).emit(event, payload || {}, (err, res) => resolve(err ? { ok: false } : res || { ok: false }));\n    });\n  }\n  const hpBar = (hp, max) => h('div', { class: 'wbar' }, h('i', { style: `width:${Math.max(0, Math.round((100 * hp) / max))}%;background:${hp / max > 0.5 ? '#40c057' : hp / max > 0.2 ? '#fab005' : '#fa5252'}` }));\n  const typeTag = (t) => h('span', { class: 'wtype', style: `background:${TYPE_COL[t] || '#868e96'}` }, t);\n  const sprite = (id, px) => h('img', { class: 'cimg', src: ART.creature(id), alt: '', style: `width:${px || 64}px;height:${px || 64}px` });\n\n  async function openWorld() {\n    if (state.game) return;\n    const r = await wq('world:enter');\n    if (!r.ok) return toast(\"Impossible d'entrer dans le monde.\", 'error');\n    state.inWorld = true;\n    Object.assign(WS, { map: r.map, species: r.species, starters: r.starters, prices: r.prices, me: r.me, battle: r.battle, held: null, busy: false, on: true });\n    WS.px = WS.me.x; WS.py = WS.me.y; WS.dx = WS.dy = 0;\n    buildWorldScreen();\n    showScreen('world');\n    document.body.classList.add('ingame');\n    $('#tabbar').hidden = true;\n    startWorldLoop();\n    if (!WS.me.team.length) chooseStarter(); else if (WS.battle) renderBattle();\n    else toast('Bienvenue à Ayito ! Marche dans les hautes herbes pour croiser des créatures.');\n  }\n  function leaveWorld() {\n    WS.on = false; state.inWorld = false; cancelAnimationFrame(WS.raf);\n    document.body.classList.remove('ingame');\n    wq('world:leave'); closeModal();\n    renderAll();\n  }\n  function chooseStarter() {\n    openModal(h('h2', {}, 'Choisis ton premier compagnon'),\n      h('p', { class: 'muted small' }, \"Il t'accompagnera dans le monde d'Ayito. Terre, Forêt ou Feu ?\"),\n      h('div', { class: 'starters' }, WS.starters.map((id) => {\n        const s = WS.species[id];\n        return h('button', { class: 'starter', on: { click: async () => {\n          const r = await wq('world:starter', { sp: id });\n          if (r.ok) { WS.me = r.me; closeModal(); updateHud(); toast(`${s.n} rejoint ton équipe !`); } else toast('Choix impossible.', 'error');\n        } } }, sprite(id, 76), h('strong', {}, s.n), typeTag(s.t), h('small', {}, s.desc));\n      })));\n    $('#overlay').dataset.lock = '1';\n  }\n\n  function buildWorldScreen() {\n    const cv = h('canvas', { id: 'wcanvas', 'aria-label': 'Carte du monde' });\n    WS.canvas = cv;\n    const pad = (dir, label) => h('button', { class: `wpad wp-${dir}`, 'aria-label': dir, on: {\n      pointerdown: (e) => { e.preventDefault(); WS.held = dir; pump(); },\n      pointerup: () => { WS.held = null; }, pointerleave: () => { WS.held = null; }, pointercancel: () => { WS.held = null; },\n      contextmenu: (e) => e.preventDefault(),\n    } }, label);\n    $('#world').replaceChildren(\n      h('div', { class: 'whud' },\n        h('button', { class: 'wbtn', on: { click: leaveWorld } }, '← Sortir'),\n        h('div', { class: 'wstats', id: 'wstats' }),\n        h('div', { class: 'wmenu' },\n          h('button', { class: 'wbtn', on: { click: openTeam } }, '👥'),\n          h('button', { class: 'wbtn', on: { click: openDex } }, '📖'))),\n      h('div', { class: 'wview' }, cv),\n      h('div', { class: 'wctl' },\n        h('div', { class: 'wdpad' }, pad('up', '▲'), pad('left', '◀'), pad('right', '▶'), pad('down', '▼')),\n        h('button', { class: 'wact', on: { click: doInteract } }, 'A', h('small', {}, 'Parler'))));\n    updateHud(); sizeCanvas();\n  }\n  function updateHud() {\n    const m = WS.me, el = $('#wstats'); if (!el || !m) return;\n    el.replaceChildren(h('span', {}, `🪙 ${m.coins}`), h('span', {}, `🎯 ${m.balls}`), h('span', {}, `🧪 ${m.potions}`), h('span', {}, `📍 ${m.x},${m.y}`));\n  }\n  function sizeCanvas() {\n    const cv = WS.canvas; if (!cv) return;\n    const box = cv.parentElement; const w = Math.min(box.clientWidth || 360, 520);\n    const cols = 9, ts = Math.floor(w / cols), rows = 11, dpr = window.devicePixelRatio || 1;\n    WS.ts = ts; WS.cols = cols; WS.rows = rows;\n    cv.style.width = `${ts * cols}px`; cv.style.height = `${ts * rows}px`;\n    cv.width = ts * cols * dpr; cv.height = ts * rows * dpr; WS.dpr = dpr;\n  }\n  window.addEventListener('resize', () => { if (WS.on) sizeCanvas(); });\n\n  const SOLIDP = new Set([4, 6, 7, 8]);\n  function drawWorld() {\n    const cv = WS.canvas; if (!cv || !WS.map) return;\n    const c = cv.getContext('2d'), ts = WS.ts, dpr = WS.dpr, T = ART.tiles, rows = WS.map.rows, t = WS.tick;\n    c.setTransform(dpr, 0, 0, dpr, 0, 0); c.imageSmoothingEnabled = true; c.imageSmoothingQuality = 'high';\n    c.fillStyle = '#5fbf4a'; c.fillRect(0, 0, ts * WS.cols, ts * WS.rows);\n    const cx = WS.px + WS.dx, cy = WS.py + WS.dy, ox = cx - (WS.cols - 1) / 2, oy = cy - (WS.rows - 1) / 2;\n    const at = (x, y) => (rows[y] && rows[y][x] !== undefined ? +rows[y][x] : 2);\n    const fr = Math.floor(t / 22) % 2, wf = Math.floor(t / 14) % 3;\n    const draw = (img, px, py, sc) => { const s = sc || 1; c.drawImage(img, Math.floor(px - (s - 1) * ts / 2), Math.floor(py - (s - 1) * ts), Math.ceil(ts * s) + 1, Math.ceil(ts * s) + 1); };\n    const list = [];\n    for (let ry = -1; ry <= WS.rows; ry++) for (let rx = -1; rx <= WS.cols; rx++) {\n      const mx = Math.floor(ox) + rx, my = Math.floor(oy) + ry, px = (mx - ox) * ts, py = (my - oy) * ty(ts);\n      const tile = at(mx, my), par = (mx + my) & 1, hs = ART.hash(mx, my);\n      let img;\n      if (tile === 0) { const d = hs < 0.55 ? 0 : hs < 0.7 ? 1 : hs < 0.78 ? 2 : hs < 0.84 ? 3 : hs < 0.9 ? 4 : 5; img = T[`g${par}${d}`]; }\n      else if (tile === 1) img = T[`t${(fr + mx + my) & 1}${par}`];\n      else if (tile === 2) { img = T[`g${par}0`]; list.push([T[`tree${Math.floor(hs * 3)}`], px, py, 1.12]); }\n      else if (tile === 3) img = T[`w${(wf + mx) % 3}`];\n      else if (tile === 4) img = T[`p${(mx + my) & 1}`];\n      else if (tile === 5) img = T[`s${hs < 0.9 ? Math.floor(hs * 3.3) % 2 : 2}`];\n      else if (tile === 9) img = T[`r${Math.floor(hs * 3)}`];\n      else if (tile === 6) img = T.g00;\n      else img = T.g00;\n      draw(img, px, py);\n      // bords : chemin/eau contre l'herbe\n      if (tile === 4 || tile === 3) {\n        for (const [dx, dy, x0, y0, w, h] of [[0, -1, 0, 0, ts, 3], [0, 1, 0, ts - 3, ts, 3], [-1, 0, 0, 0, 3, ts], [1, 0, ts - 3, 0, 3, ts]]) {\n          const n = at(mx + dx, my + dy), same = tile === 4 ? SOLIDP.has(n) : n === 3;\n          if (!same) { c.fillStyle = tile === 4 ? 'rgba(170,120,60,.55)' : 'rgba(255,255,255,.75)'; c.fillRect(px + x0, py + y0, w, h); }\n        }\n      }\n      if (tile === 6) {\n        const up = at(mx, my - 1) === 6, left = at(mx - 1, my) === 6, right = at(mx + 1, my) === 6;\n        let col = 0; if (!left) col = 0; else if (!right) col = 2; else col = 1;\n        list.push(['house', px, py, up, col]);\n      }\n      if (tile === 7) list.push([T.heal, px, py, 1.15]); if (tile === 8) list.push([T.shop, px, py, 1.15]);\n    }\n    // objets debout, dessinés de haut en bas pour la profondeur\n    list.sort((a, b) => a[2] - b[2]);\n    for (const o of list) {\n      if (o[0] === 'house') drawHouse(c, o[1], o[2], ts, o[3], o[4]);\n      else if (o[0] === T.tree0 || o[0] === T.tree1 || o[0] === T.tree2) { draw(o[0], o[1], o[2], o[3]); }\n      else draw(o[0], o[1], o[2], o[3]);\n    }\n    // joueur au centre\n    const moving = Math.abs(WS.dx) + Math.abs(WS.dy) > 0.05; if (moving) WS.walk++;\n    const look = ART.lookFor(state.me && state.me.pseudo), spr = ART.trainer(WS.face, moving ? (Math.floor(WS.walk / 4) & 1) : 0, look);\n    const bob = moving ? Math.abs(Math.sin(WS.walk / 2)) * 2 : Math.sin(t / 18) * 0.8, pw = ts * 1.0, phh = ts * 1.25;\n    const ppx = (WS.cols / 2) * ts - pw / 2, ppy = ((WS.rows - 1) / 2) * ts + ts - phh + ts * 0.12;\n    c.drawImage(spr, ppx, ppy - bob, pw, phh);\n    // herbes hautes devant les pieds\n    if (at(WS.px, WS.py) === 1) { c.save(); c.beginPath(); c.rect(ppx, ((WS.rows - 1) / 2) * ts + ts * 0.55, pw, ts * 0.5); c.clip(); c.drawImage(T[`t${fr}${(WS.px + WS.py) & 1}`], ((WS.cols - 1) / 2) * ts, ((WS.rows - 1) / 2) * ts, ts, ts); c.restore(); }\n    // vignette douce\n    const g = c.createRadialGradient(ts * WS.cols / 2, ts * WS.rows / 2, ts * 3, ts * WS.cols / 2, ts * WS.rows / 2, ts * 7);\n    g.addColorStop(0, 'rgba(0,30,10,0)'); g.addColorStop(1, 'rgba(0,30,10,.28)'); c.fillStyle = g; c.fillRect(0, 0, ts * WS.cols, ts * WS.rows);\n  }\n  const ty = (ts) => ts;\n  function drawHouse(c, px, py, ts, hasUp, col) {\n    // toit (rangée haute) ou mur (rangée basse) d'une case de 3×2\n    const rr = (x, y, w, h, r, f) => { c.fillStyle = f; c.beginPath(); c.roundRect(x, y, w, h, r); c.fill(); };\n    if (!hasUp) {\n      rr(px - (col === 0 ? 2 : 0), py + ts * 0.12, ts + (col === 1 ? 1 : 2), ts * 0.95, col === 0 ? [10, 0, 0, 0] : col === 2 ? [0, 10, 0, 0] : 0, '#e8590c');\n      c.fillStyle = 'rgba(255,255,255,.28)'; c.fillRect(px, py + ts * 0.18, ts + 1, ts * 0.12);\n      c.fillStyle = 'rgba(120,30,0,.25)'; for (let i = 0; i < 3; i++) c.fillRect(px, py + ts * (0.45 + i * 0.2), ts + 1, 2);\n      c.fillStyle = '#c2410c'; c.fillRect(px, py + ts * 0.98, ts + 1, ts * 0.08);\n    } else {\n      rr(px, py - 1, ts + 1, ts * 0.95, 0, '#f6e3b4'); c.fillStyle = 'rgba(0,0,0,.08)'; c.fillRect(px, py, ts + 1, 4);\n      if (col === 1) { rr(px + ts * 0.22, py + ts * 0.18, ts * 0.56, ts * 0.77, [ts * 0.28, ts * 0.28, 0, 0], '#8a5a2b'); c.fillStyle = '#ffd43b'; c.beginPath(); c.arc(px + ts * 0.66, py + ts * 0.58, ts * 0.05, 0, 6.3); c.fill(); }\n      else { rr(px + ts * 0.3, py + ts * 0.25, ts * 0.4, ts * 0.32, 4, '#74c0fc'); c.strokeStyle = '#8a5a2b'; c.lineWidth = 2; c.strokeRect(px + ts * 0.3, py + ts * 0.25, ts * 0.4, ts * 0.32); }\n      c.fillStyle = 'rgba(0,0,0,.2)'; c.fillRect(px, py + ts * 0.93, ts + 1, ts * 0.07);\n    }\n  }\n  function startWorldLoop() {\n    cancelAnimationFrame(WS.raf);\n    const loop = () => {\n      if (!WS.on) return;\n      WS.tick++;\n      // glissement fluide vers la case courante\n      WS.dx *= 0.7; WS.dy *= 0.7; if (Math.abs(WS.dx) < 0.01) WS.dx = 0; if (Math.abs(WS.dy) < 0.01) WS.dy = 0;\n      drawWorld(); WS.raf = requestAnimationFrame(loop);\n    };\n    loop();\n  }\n  const DIRV = { up: [0, -1], down: [0, 1], left: [-1, 0], right: [1, 0] };\n  async function pump() {\n    if (WS.busy || !WS.held || !WS.on || WS.battle || $('#overlay').hidden === false) return;\n    const dir = WS.held, [dx, dy] = DIRV[dir]; WS.busy = true; WS.face = dir;\n    const nx = WS.px + dx, ny = WS.py + dy, tile = WS.map.rows[ny] && +WS.map.rows[ny][nx];\n    const walk = [0, 1, 4, 5, 9].includes(tile);\n    if (walk) { WS.px = nx; WS.py = ny; WS.dx = -dx; WS.dy = -dy; }\n    const r = await wq('world:step', { dir });\n    if (r.ok) {\n      if (r.x !== WS.px || r.y !== WS.py) { WS.px = r.x; WS.py = r.y; WS.dx = WS.dy = 0; }\n      WS.me.x = r.x; WS.me.y = r.y; updateHud();\n      if (r.me) WS.me = r.me;\n      if (r.battle) { WS.battle = r.battle; WS.held = null; renderBattle(); }\n    } else { WS.px = WS.me.x; WS.py = WS.me.y; WS.dx = WS.dy = 0; if (r.error && !r.slow) toast(r.error, 'error'); }\n    WS.busy = false;\n    if (WS.held) setTimeout(pump, 40);\n  }\n  window.addEventListener('keydown', (e) => {\n    if (!WS.on) return;\n    const k = { ArrowUp: 'up', ArrowDown: 'down', ArrowLeft: 'left', ArrowRight: 'right', w: 'up', s: 'down', a: 'left', d: 'right' }[e.key];\n    if (k) { e.preventDefault(); WS.held = k; pump(); } else if (e.key === 'Enter' || e.key === ' ') doInteract();\n  });\n  window.addEventListener('keyup', () => { WS.held = null; });\n\n  async function doInteract() {\n    if (WS.battle) return;\n    const r = await wq('world:interact');\n    if (!r.ok) return toast(r.error || 'Impossible.', 'error');\n    WS.me = r.me; updateHud();\n    if (r.shop) openShop(); else toast(r.msg);\n  }\n  function openShop() {\n    const row = (item, label, price, emoji) => h('div', { class: 'shoprow' }, h('span', { class: 'se' }, emoji), h('div', { class: 'grow' }, h('strong', {}, label), h('div', { class: 'muted small' }, `${price} 🪙 pièce`)),\n      h('button', { class: 'btn small', on: { click: () => buy(item, 1) } }, '×1'), h('button', { class: 'btn small primary', on: { click: () => buy(item, 5) } }, '×5'));\n    const buy = async (item, qty) => { const r = await wq('world:buy', { item, qty }); if (r.ok) { WS.me = r.me; updateHud(); toast(r.msg); openShop(); } else toast(r.error || 'Achat impossible.', 'error'); };\n    openModal(h('h2', {}, '🛒 Boutique du village'), h('p', { class: 'muted small' }, `Tu as 🪙 ${WS.me.coins} pièces.`),\n      row('ball', 'Calebasse', WS.prices.ball, '🎯'), row('potion', 'Potion', WS.prices.potion, '🧪'),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n  function monCard(m, extra) {\n    return h('div', { class: 'moncard' }, sprite(m.sp, 56), h('div', { class: 'grow' },\n      h('div', {}, h('strong', {}, m.n), ` · niv ${m.lvl} `, typeTag(m.t)), hpBar(m.hp, m.max), h('small', { class: 'muted' }, `${m.hp}/${m.max} PV`)), extra);\n  }\n  function openTeam() {\n    if (WS.battle) return;\n    const items = WS.me.team.map((m, i) => monCard(m, i > 0 ? h('button', { class: 'btn small', on: { click: async () => { const r = await wq('world:first', { i }); if (r.ok) { WS.me = r.me; openTeam(); } } } }, '⭐ 1er') : h('span', { class: 'chip2' }, '1er')));\n    openModal(h('h2', {}, '👥 Mon équipe'), ...items,\n      WS.me.box.length ? h('p', { class: 'muted small' }, `📦 ${WS.me.box.length} créature${WS.me.box.length > 1 ? 's' : ''} dans la case (équipe pleine).`) : null,\n      h('p', { class: 'muted small' }, \"Soigne-toi gratuitement à l'infirmière 🏥 du village (bouton A).\"),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n  function openDex() {\n    const m = WS.me;\n    openModal(h('h2', {}, `📖 Bestiaire d'Ayito (${m.caught.length}/${m.total})`),\n      h('div', { class: 'dexgrid' }, Object.entries(WS.species).map(([id, s]) => {\n        const seen = m.seen.includes(id), got = m.caught.includes(id);\n        return h('div', { class: `dexc ${got ? 'got' : ''}` }, h('span', { class: 'de', style: seen ? '' : 'filter:brightness(0);opacity:.55' }, sprite(id, 60)), h('small', {}, seen ? s.n : '???'), seen ? typeTag(s.t) : null);\n      })),\n      h('div', { class: 'actions' }, h('button', { class: 'btn', on: { click: closeModal } }, 'Fermer')));\n  }\n\n  /* ---------- Combat ---------- */\n  function hpBox(m, mine) {\n    const pct = Math.max(0, Math.round((100 * m.hp) / m.max)), col = pct > 50 ? '#3ccf5a' : pct > 20 ? '#ffc107' : '#ff4d4d';\n    return h('div', { class: `hpbox ${mine ? 'mine' : ''}` },\n      h('div', { class: 'hpn' }, h('strong', {}, m.n), h('span', { class: 'hpl' }, `Nv ${m.lvl}`)),\n      h('div', { class: 'hprow' }, typeTag(m.t), h('span', { class: 'hplab' }, 'PV'), h('div', { class: 'hpbar' }, h('i', { style: `width:${pct}%;background:${col}` }))),\n      mine ? h('div', { class: 'hpnum' }, `${m.hp} / ${m.max}`) : null,\n      mine ? h('div', { class: 'xpbar' }, h('i', { style: `width:${Math.min(100, Math.round((100 * m.xp) / m.need))}%` })) : null);\n  }\n  function renderBattle() {\n    const b = WS.battle; if (!b) return;\n    let ov = $('#wbattle');\n    const fresh = !ov;\n    if (!ov) { ov = h('div', { id: 'wbattle', class: 'wbattle' }); $('#world').append(ov); WS.prev = null; }\n    const f = b.foe, y = b.you, pv = WS.prev || {};\n    const foeHit = pv.foe != null && f.hp < pv.foe, youHit = pv.you != null && pv.act === b.act && y.hp < pv.you;\n    WS.prev = { foe: f.hp, you: y.hp, act: b.act };\n    const logEl = h('div', { class: 'blog' }, b.log.map((l) => h('div', {}, l)));\n    let ctl;\n    if (b.over) {\n      const msg = { win: '🏆 Victoire !', lose: '💤 Défaite…', caught: '🎉 Capture réussie !', ran: '🏃 Tu as pris la fuite' }[b.over];\n      ctl = h('div', { class: 'bctl' }, h('div', { class: 'bover' }, msg), h('button', { class: 'btn primary', on: { click: () => { WS.battle = null; WS.prev = null; ov.remove(); if (b.over === 'lose') { WS.px = WS.me.x; WS.py = WS.me.y; } updateHud(); } } }, 'Continuer'));\n    } else if (b.menu === 'swap') {\n      ctl = h('div', { class: 'bctl' }, ...b.team.map((m, i) => h('button', { class: 'bmove swp', disabled: m.hp <= 0 || i === b.act, on: { click: () => bact('swap', i) } }, sprite(m.sp, 36), h('span', {}, `${m.n} · Nv ${m.lvl}`), h('small', {}, `${m.hp}/${m.max}`))),\n        h('button', { class: 'btn small', on: { click: () => { b.menu = null; renderBattle(); } } }, '← Retour'));\n    } else {\n      ctl = h('div', { class: 'bctl' },\n        h('div', { class: 'bmoves' }, y.moves.map((mv, i) => h('button', { class: 'bmove', style: `--tc:${TYPE_COL[mv.t]}`, on: { click: () => bact('fight', i) } }, h('strong', {}, mv.n), h('small', {}, `${mv.t} · ${mv.p}`)))),\n        h('div', { class: 'bitems' },\n          h('button', { class: 'btn small', disabled: b.balls < 1, on: { click: () => bact('ball') } }, h('img', { class: 'bico', src: ART.ball(), alt: '' }), ` Calebasse ×${b.balls}`),\n          h('button', { class: 'btn small', disabled: b.potions < 1, on: { click: () => bact('potion') } }, `🧪 Potion ×${b.potions}`),\n          h('button', { class: 'btn small', on: { click: () => { b.menu = 'swap'; renderBattle(); } } }, '🔁 Équipe'),\n          h('button', { class: 'btn small', on: { click: () => bact('run') } }, '🏃 Fuir')));\n    }\n    const foeCls = `bsp foe ${fresh ? 'enter-r' : ''} ${foeHit ? 'hit' : ''} ${f.hp <= 0 ? 'faint' : ''} ${b.over === 'caught' ? 'caught' : ''}`;\n    const youCls = `bsp you ${fresh ? 'enter-l' : ''} ${youHit ? 'hit' : ''} ${y.hp <= 0 ? 'faint' : ''}`;\n    ov.replaceChildren(\n      h('div', { class: 'bscene' },\n        h('div', { class: 'bsky' }), h('div', { class: 'bhill h1' }), h('div', { class: 'bhill h2' }), h('div', { class: 'bfield' }),\n        h('div', { class: 'bplat pf' }), h('div', { class: 'bplat pm' }),\n        hpBox(f, false), hpBox(y, true),\n        h('div', { class: foeCls }, b.over === 'caught' ? h('img', { class: 'cball', src: ART.ball(), alt: '' }) : sprite(f.sp, 150)),\n        h('div', { class: youCls }, sprite(y.sp, 150))),\n      logEl, ctl);\n  }\n  async function bact(a, i) {\n    const r = await wq('world:act', { a, i });\n    if (!r.ok) { toast(r.error || 'Action impossible.', 'error'); return; }\n    WS.me = r.me; WS.battle = r.battle; updateHud(); renderBattle();\n  }\n\n  start();\n})();\n\nif ('serviceWorker' in navigator) {\n  window.addEventListener('load', () => navigator.serviceWorker.register('/sw.js').catch(() => {}));\n}\n</script>\n</body>\n</html>\n";

/* ================================================================== */
/* Serveur HTTP + temps réel                                           */
/* ================================================================== */

const LEVELS = [1, 2, 3];
const TURN_GAMES = { dames: Dames, echecs: Chess, ludo: Ludo, awale: Awale, othello: Othello, gomoku: Gomoku, go: Go, navale: Navale, memoire: Memoire, quiz: Quiz }; // jeux au tour par tour gérés de façon générique
const GAME_LABEL = { p4: 'Puissance 4', rps: 'Pierre-Feuille-Ciseaux', dames: 'Dames', echecs: 'Échecs', ludo: 'Ludo', awale: 'Awalé', othello: 'Othello', gomoku: 'Gomoku', go: 'Go', navale: 'Bataille navale', memoire: 'Mémoire', quiz: 'Quiz duel' };

const num = (...vals) => {
  for (const v of vals) if (v != null && v !== '' && Number.isFinite(Number(v))) return Number(v);
  return undefined;
};
const rid = () => crypto.randomBytes(6).toString('hex');
const isObj = (x) => x !== null && typeof x === 'object' && !Array.isArray(x);

function createApp(opts = {}) {
  // Les dépendances sont chargées ici (et non en haut du fichier) pour pouvoir tester les règles sans les installer.
  const express = require('express');
  const { Server } = require('socket.io');

  const cfg = {
    dataFile: opts.dataFile || process.env.DATA_FILE || path.join(__dirname, 'data', 'db.json'),
    databaseUrl: opts.databaseUrl !== undefined ? opts.databaseUrl : process.env.DATABASE_URL || null,
    inviteMs: num(opts.inviteMs, process.env.INVITE_MS, 30000), // durée de validité d'une invitation
    p4TurnMs: num(opts.p4TurnMs, process.env.P4_TURN_MS, 30000), // temps par coup (Puissance 4 entre humains)
    rpsRoundMs: num(opts.rpsRoundMs, process.env.RPS_ROUND_MS, 15000), // temps par manche (PFC entre humains)
    turnMs: Object.assign({ dames: 60000, echecs: 120000, ludo: 40000, awale: 45000, othello: 45000, gomoku: 45000, go: 90000, navale: 45000, memoire: 30000, quiz: 20000 }, opts.turnMs), // temps par action (autres jeux)
    graceMs: num(opts.graceMs, process.env.GRACE_MS, 30000), // délai de reconnexion en pleine partie
    cpuDelayMs: num(opts.cpuDelayMs, process.env.CPU_DELAY_MS, 700), // "temps de réflexion" de l'ordinateur
    authLimit: num(opts.authLimit, process.env.AUTH_LIMIT, 30), // tentatives d'inscription/connexion / 10 min / IP
    mediaTtlDays: num(opts.mediaTtlDays, process.env.MEDIA_TTL_DAYS, 7), // les photos/vidéos sont supprimées après N jours
    mediaMaxMb: num(opts.mediaMaxMb, process.env.MEDIA_MAX_MB, 200), // espace total pour les photos/vidéos (les plus anciennes partent d'abord)
    uploadLimit: num(opts.uploadLimit, process.env.UPLOAD_LIMIT, 20), // envois de médias / 10 min / joueur
    adminEmail: String(opts.adminEmail !== undefined ? opts.adminEmail : process.env.ADMIN_EMAIL || ''), // e-mail(s) de l'administrateur (séparés par des virgules)
  };

  const store = new Store(cfg.dataFile, { databaseUrl: cfg.databaseUrl });
  const adminEmails = cfg.adminEmail.split(',').map((x) => x.trim().toLowerCase()).filter(Boolean);
  /** L'administrateur crée et gère les championnats : ADMIN_EMAIL s'il est défini, sinon le tout premier compte créé. */
  function isAdmin(uid) {
    const u = store.getUser(uid);
    if (!u) return false;
    if (adminEmails.length) return adminEmails.includes(u.email);
    let first = null;
    for (const x of Object.values(store.users)) if (!first || x.createdAt < first.createdAt) first = x;
    return !!first && first.id === uid;
  }
  /** Membres masqués par l'administrateur : ils n'apparaissent plus à personne (sauf à l'admin) et ne voient plus personne (sauf l'admin). */
  const hiddenList = () => (store.social.hidden || (store.social.hidden = []));
  const isHidden = (uid) => hiddenList().includes(uid);
  /** `viewer` a-t-il le droit de voir `target` ? */
  const seen = (viewer, target) => {
    if (viewer === target || !hiddenList().length) return true;
    if (isHidden(target)) return isAdmin(viewer);
    if (isHidden(viewer)) return isAdmin(target);
    return true;
  };
  // Ce qui est invisible est aussi traité comme « bloqué » : messages, salon général, groupes et demandes d'amis sont ignorés sans bruit.
  const baseIsBlocked = store.isBlocked.bind(store);
  store.isBlocked = (by, uid) => baseIsBlocked(by, uid) || !seen(by, uid);
  const app = express();
  const server = http.createServer(app);
  const io = new Server(server, { pingInterval: 10000, pingTimeout: 8000 });

  /* ================================================================ */
  /* HTTP : page, application installable, API de comptes              */
  /* ================================================================ */

  // La page web est intégrée à ce fichier (EMBEDDED_HTML, ajouté à l'assemblage) : aucun autre fichier n'est nécessaire.
  const htmlPath = opts.htmlPath || [path.join(__dirname, 'index.html'), path.join(__dirname, 'public', 'index.html')].find((f) => fs.existsSync(f));
  const indexHtml = typeof EMBEDDED_HTML === 'string' ? EMBEDDED_HTML : htmlPath ? fs.readFileSync(htmlPath, 'utf8') : '<!doctype html><meta charset="utf-8"><p>Page introuvable.</p>';

  // La page contient son CSS et son JavaScript : on les autorise par empreinte (hash), tout le reste reste bloqué.
  const inlineHashes = (tag) => {
    const re = new RegExp(`<${tag}(?![^>]*\\bsrc=)[^>]*>([\\s\\S]*?)</${tag}>`, 'gi');
    const out = [];
    let m;
    while ((m = re.exec(indexHtml))) out.push(`'sha256-${crypto.createHash('sha256').update(m[1]).digest('base64')}'`);
    return out;
  };
  const csp = [
    "default-src 'self'",
    "connect-src 'self' ws: wss:",
    "img-src 'self' data: blob:",
    "media-src 'self' blob:",
    `style-src 'self' ${inlineHashes('style').join(' ')}`.trim(),
    `script-src 'self' ${inlineHashes('script').join(' ')}`.trim(),
    "manifest-src 'self'",
    "worker-src 'self'",
    "base-uri 'none'",
    "form-action 'self'",
    "frame-ancestors 'none'",
  ].join('; ');

  app.set('trust proxy', 1);
  app.disable('x-powered-by');
  app.use((req, res, next) => {
    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('X-Frame-Options', 'DENY');
    res.setHeader('Referrer-Policy', 'same-origin');
    res.setHeader('Content-Security-Policy', csp);
    next();
  });
  app.use(express.json({ limit: '10kb' }));

  const sendIndex = (req, res) => {
    res.setHeader('Cache-Control', 'no-cache');
    res.type('html').send(indexHtml);
  };
  app.get('/', sendIndex);
  app.get('/index.html', sendIndex);
  app.get('/manifest.webmanifest', (req, res) => res.type('application/manifest+json').send(JSON.stringify(MANIFEST)));
  app.get('/sw.js', (req, res) => {
    res.setHeader('Cache-Control', 'no-cache');
    res.type('application/javascript').send(SERVICE_WORKER);
  });
  const sendIcon = (name) => (req, res, next) => {
    const icon = ICONS[name || req.params.name];
    if (!icon) return next();
    res.setHeader('Cache-Control', 'public, max-age=86400');
    res.type('image/png').send(icon);
  };
  app.get('/icons/:name', sendIcon());
  app.get('/apple-touch-icon.png', sendIcon('apple-touch-icon.png'));

  const hits = new Map();
  const rateOk = (key, max, windowMs) => {
    const now = Date.now();
    let e = hits.get(key);
    if (!e || e.reset < now) {
      e = { n: 0, reset: now + windowMs };
      hits.set(key, e);
    }
    e.n++;
    return e.n <= max;
  };
  const hitsTimer = setInterval(() => {
    const now = Date.now();
    for (const [k, e] of hits) if (e.reset < now) hits.delete(k);
  }, 60000);
  hitsTimer.unref();

  const bearer = (req) => {
    const m = /^Bearer ([a-f0-9]{64})$/.exec(req.headers.authorization || '');
    return m ? m[1] : null;
  };
  const selfView = (u) => ({ id: u.id, pseudo: u.pseudo, avatar: u.avatar, stats: u.stats, admin: isAdmin(u.id) });
  const tooMany = (res) => res.status(429).json({ error: 'Trop de tentatives. Réessaie dans quelques minutes.' });

  app.get('/healthz', (req, res) => res.type('text').send(`ok · stockage : ${store.mode} · ${Object.keys(store.users).length} compte(s)`));
  app.get('/api/config', (req, res) => res.json({ avatars: AVATARS, persistent: store.mode === 'postgres' }));

  app.post('/api/register', async (req, res) => {
    try {
      if (!rateOk(`auth:${req.ip}`, cfg.authLimit, 10 * 60 * 1000)) return tooMany(res);
      const v = validateRegistration(req.body);
      if (v.error) return res.status(400).json({ error: v.error, field: v.field });
      if (store.emailTaken(v.email)) return res.status(409).json({ error: 'Cette adresse e-mail est déjà utilisée.', field: 'email' });
      if (store.pseudoTaken(v.pseudo)) return res.status(409).json({ error: 'Ce pseudo est déjà pris.', field: 'pseudo' });
      const user = await store.createUser(v);
      res.json({ token: store.createSession(user.id), me: selfView(user) });
    } catch (e) {
      if (e.code === 'EMAIL_TAKEN') return res.status(409).json({ error: 'Cette adresse e-mail est déjà utilisée.', field: 'email' });
      if (e.code === 'PSEUDO_TAKEN') return res.status(409).json({ error: 'Ce pseudo est déjà pris.', field: 'pseudo' });
      console.error('[register]', e);
      res.status(500).json({ error: 'Erreur serveur.' });
    }
  });

  app.post('/api/login', async (req, res) => {
    try {
      if (!rateOk(`auth:${req.ip}`, cfg.authLimit, 10 * 60 * 1000)) return tooMany(res);
      const b = isObj(req.body) ? req.body : {};
      const email = typeof b.email === 'string' ? b.email.trim().toLowerCase() : '';
      const password = typeof b.password === 'string' ? b.password.slice(0, 128) : '';
      const user = store.findByEmail(email);
      const ok = await store.verifyPassword(user, password);
      if (!ok) return res.status(401).json({ error: 'E-mail ou mot de passe incorrect.' });
      res.json({ token: store.createSession(user.id), me: selfView(user) });
    } catch (e) {
      console.error('[login]', e);
      res.status(500).json({ error: 'Erreur serveur.' });
    }
  });

  app.post('/api/logout', (req, res) => {
    const token = bearer(req);
    const user = token && store.getSession(token);
    if (token) store.deleteSession(token);
    if (user) {
      const rec = online.get(user.id);
      if (rec) {
        const sock = io.sockets.sockets.get(rec.socketId);
        if (sock) sock.disconnect(true);
        dropUser(user.id);
      }
    }
    res.json({ ok: true });
  });

  /* ---------------- Photos et vidéos de la messagerie ---------------- */

  const MAX_IMAGE = 3 * 1024 * 1024;
  const MAX_VIDEO = 10 * 1024 * 1024;
  const ID_RE = /^[a-f0-9]{24}$/;

  /** Le type est déterminé d'après le contenu du fichier, jamais d'après ce qu'annonce le navigateur. */
  function sniffMedia(b) {
    if (b.length < 12) return null;
    if (b[0] === 0xff && b[1] === 0xd8 && b[2] === 0xff) return { mime: 'image/jpeg', kind: 'image' };
    if (b.slice(0, 8).equals(Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]))) return { mime: 'image/png', kind: 'image' };
    if (b.toString('latin1', 0, 4) === 'GIF8') return { mime: 'image/gif', kind: 'image' };
    if (b.toString('latin1', 0, 4) === 'RIFF' && b.toString('latin1', 8, 12) === 'WEBP') return { mime: 'image/webp', kind: 'image' };
    if (b.toString('latin1', 4, 8) === 'ftyp') return { mime: 'video/mp4', kind: 'video' };
    if (b[0] === 0x1a && b[1] === 0x45 && b[2] === 0xdf && b[3] === 0xa3) return { mime: 'video/webm', kind: 'video' };
    return null;
  }
  const sniffAudio = (b) => {
    if (!Buffer.isBuffer(b) || b.length < 12) return false;
    return (b[0] === 0x1a && b[1] === 0x45 && b[2] === 0xdf && b[3] === 0xa3) || b.toString('latin1', 0, 4) === 'OggS' || b.toString('latin1', 4, 8) === 'ftyp';
  };

  app.post('/api/media', express.raw({ type: () => true, limit: MAX_VIDEO }), async (req, res) => {
    try {
      const user = store.getSession(bearer(req));
      if (!user) return res.status(401).json({ error: 'Session expirée.' });
      if (!rateOk(`up:${user.id}`, cfg.uploadLimit, 10 * 60 * 1000)) return res.status(429).json({ error: 'Trop d\'envois. Réessaie dans quelques minutes.' });
      const to = typeof req.query.to === 'string' && req.query.to ? req.query.to : null;
      const grp = typeof req.query.grp === 'string' && req.query.grp ? req.query.grp : null;
      if (to && (!store.getUser(to) || to === user.id)) return res.status(400).json({ error: 'Destinataire inconnu.' });
      if (grp && !canSee(user.id, `grp:${grp}`)) return res.status(400).json({ error: 'Groupe inconnu.' });
      const buf = Buffer.isBuffer(req.body) ? req.body : Buffer.alloc(0);
      const info = sniffMedia(buf);
      if (!info) return res.status(415).json({ error: 'Format non pris en charge (photos JPEG, PNG, WebP, GIF ; vidéos MP4 ou WebM).' });
      if (info.kind === 'video' && !to && !grp) return res.status(400).json({ error: 'Les vidéos ne sont acceptées que dans les messages privés et les groupes.' });
      if (info.kind === 'image' && buf.length > MAX_IMAGE) return res.status(413).json({ error: 'Photo trop lourde (3 Mo au maximum).' });
      if (to && store.isBlocked(to, user.id)) return res.status(403).json({ error: "Ce joueur n'est pas joignable." });
      const id = crypto.randomBytes(12).toString('hex');
      await store.putMedia({ id, uid: user.id, conv: grp ? `grp:${grp}` : convOf(user.id, to), mime: info.mime, ts: Date.now() }, buf);
      res.json({ id, kind: info.kind, mime: info.mime, size: buf.length });
      enforceMediaQuota();
    } catch (e) {
      console.error('[upload]', e);
      res.status(500).json({ error: 'Envoi impossible.' });
    }
  });

  app.get('/media/:id', async (req, res) => {
    try {
      const token = typeof req.query.t === 'string' ? req.query.t : bearer(req);
      const user = store.getSession(token);
      if (!user || !ID_RE.test(req.params.id)) return res.status(404).end();
      const m = store.media.get(req.params.id);
      if (!m || !canSee(user.id, m.conv)) return res.status(404).end();
      const file = await store.readMedia(m.id);
      if (!file) return res.status(404).end();
      const total = file.buf.length;
      res.setHeader('Content-Type', m.mime);
      res.setHeader('Accept-Ranges', 'bytes');
      res.setHeader('Cache-Control', 'private, max-age=86400');
      res.setHeader('Content-Security-Policy', "default-src 'none'; sandbox");
      const range = /^bytes=(\d*)-(\d*)$/.exec(req.headers.range || '');
      if (range && (range[1] || range[2])) {
        let start = range[1] ? Number(range[1]) : Math.max(0, total - Number(range[2]));
        let end = range[1] && range[2] ? Number(range[2]) : total - 1;
        end = Math.min(end, total - 1);
        if (start > end || start >= total) {
          res.setHeader('Content-Range', `bytes */${total}`);
          return res.status(416).end();
        }
        res.status(206);
        res.setHeader('Content-Range', `bytes ${start}-${end}/${total}`);
        res.setHeader('Content-Length', end - start + 1);
        return res.end(file.buf.subarray(start, end + 1));
      }
      res.setHeader('Content-Length', total);
      res.end(file.buf);
    } catch (e) {
      console.error('[media]', e);
      res.status(500).end();
    }
  });

  // Une erreur d'envoi (fichier trop gros, etc.) renvoie un message lisible plutôt qu'une page d'erreur.
  app.use((err, req, res, next) => {
    if (err && err.type === 'entity.too.large') return res.status(413).json({ error: 'Fichier trop lourd (10 Mo au maximum pour une vidéo).' });
    if (err && err.status) return res.status(err.status).json({ error: 'Requête invalide.' });
    next(err);
  });

  /* ================================================================ */
  /* État en mémoire                                                    */
  /* ================================================================ */

  // uid -> { uid, socketId, status: 'free' | 'reserved' | 'playing', gameId, inviteId, disconnected, graceTimer }
  const online = new Map();
  const invites = new Map(); // id -> { id, from, to, game, expires, timer }
  const games = new Map(); // id -> game
  const cpuMemory = new Map(); // uid -> historique des manches PFC contre l'ordinateur (pour qu'il "apprenne")

  const pub = (uid) => {
    const u = store.getUser(uid);
    return u ? { id: u.id, pseudo: u.pseudo, avatar: u.avatar } : null;
  };

  function emitTo(uid, event, payload) {
    const rec = online.get(uid);
    if (rec && !rec.disconnected) io.to(rec.socketId).emit(event, payload);
  }

  /* ---------------- Salon ---------------- */

  function lobbySnapshot(viewer) {
    const players = [];
    let count = 0;
    const viewerIsAdmin = isAdmin(viewer);
    for (const rec of online.values()) {
      if (rec.disconnected || !seen(viewer, rec.uid)) continue;
      count++;
      const row = { ...pub(rec.uid), status: rec.status === 'free' ? 'free' : rec.status === 'playing' ? 'playing' : 'invite' };
      if (viewerIsAdmin && isHidden(rec.uid)) row.hidden = true;
      players.push(row);
    }
    players.sort((a, b) => a.pseudo.localeCompare(b.pseudo, 'fr', { sensitivity: 'base' }));
    return { players, online: count };
  }

  let lobbyTimer = null;
  function broadcastLobby() {
    if (lobbyTimer) return;
    lobbyTimer = setTimeout(() => {
      lobbyTimer = null;
      for (const rec of online.values()) if (!rec.disconnected) emitTo(rec.uid, 'lobby:update', lobbySnapshot(rec.uid));
    }, 50);
  }

  /* ---------------- Invitations ---------------- */

  const inviteView = (inv) => ({
    id: inv.id,
    game: inv.game,
    from: pub(inv.from),
    to: pub(inv.to),
    timeLeft: Math.max(0, inv.expires - Date.now()),
    comps: Social.eligible(store.social, inv.from, inv.to, inv.game).map((c) => ({ id: c.id, name: c.name })),
  });

  function endInvite(id, reason) {
    const inv = invites.get(id);
    if (!inv) return;
    clearTimeout(inv.timer);
    invites.delete(id);
    for (const uid of [inv.from, inv.to]) {
      const rec = online.get(uid);
      if (rec && rec.inviteId === id) {
        rec.inviteId = null;
        if (rec.status === 'reserved') rec.status = 'free';
      }
      emitTo(uid, 'invite:ended', { id, reason });
    }
    broadcastLobby();
  }

  function acceptInvite(inv) {
    clearTimeout(inv.timer);
    invites.delete(inv.id);
    for (const uid of [inv.from, inv.to]) {
      const rec = online.get(uid);
      if (rec) rec.inviteId = null;
      emitTo(uid, 'invite:ended', { id: inv.id, reason: 'accepted' });
    }
    const game = createGame({ type: inv.game, p0: inv.from, p1: inv.to, starter: randInt(2) });
    pushGame(game);
    broadcastLobby();
  }

  /* ---------------- Parties ---------------- */

  function newState(type, starter) {
    if (type === 'p4') return { board: C4.newBoard(), turn: starter, winLine: null, lastMove: null };
    if (type === 'rps') return { scores: [0, 0], round: 1, choices: [null, null], lastRound: null };
    return TURN_GAMES[type].init(starter);
  }

  function createGame({ type, p0, p1, level = null, starter = 0 }) {
    const vsCpu = p1 === null;
    const game = {
      id: rid(),
      type,
      vsCpu,
      level: vsCpu ? level : null,
      starter,
      players: [pub(p0), vsCpu ? { id: null, pseudo: 'Ordinateur', avatar: '🤖' } : pub(p1)],
      state: newState(type, starter),
      over: false,
      winner: null, // 0 | 1 | 'draw'
      reason: null, // 'win' | 'full' | 'forfeit' | 'checkmate' | 'stalemate' | …
      deadline: null,
      timer: null,
      cpuTimer: null,
      rematch: [false, false],
      left: [false, false],
      compIds: vsCpu ? [] : Social.eligible(store.social, p0, p1, type).map((c) => c.id), // championnats où ce duel compte
      compResults: [],
    };
    games.set(game.id, game);
    for (const p of game.players) {
      const rec = p.id && online.get(p.id);
      if (rec) {
        rec.gameId = game.id;
        rec.status = 'playing';
      }
    }
    armGame(game);
    return game;
  }

  function clearTimers(game) {
    clearTimeout(game.timer);
    clearTimeout(game.cpuTimer);
    game.timer = game.cpuTimer = null;
    game.deadline = null;
  }

  function destroyGame(game) {
    clearTimers(game);
    games.delete(game.id);
  }

  function setDeadline(game, ms, fn) {
    game.deadline = Date.now() + ms;
    game.timer = setTimeout(() => {
      if (games.has(game.id) && !game.over) fn();
    }, ms);
  }

  /** Met en place ce que le jeu attend ensuite : coup de l'ordinateur ou compte à rebours d'un joueur. */
  function armGame(game) {
    clearTimers(game);
    if (game.over) return;
    if (game.type === 'p4') {
      if (game.vsCpu) {
        if (game.state.turn === 1) {
          game.cpuTimer = setTimeout(() => cpuPlay(game), cfg.cpuDelayMs + Math.random() * 400);
        }
      } else {
        setDeadline(game, cfg.p4TurnMs, () => p4Timeout(game));
      }
    } else if (game.type === 'rps') {
      if (!game.vsCpu) setDeadline(game, cfg.rpsRoundMs, () => rpsTimeout(game));
    } else if (game.vsCpu) {
      if (game.state.turn === 1) game.cpuTimer = setTimeout(() => turnCpu(game), cfg.cpuDelayMs + Math.random() * 400);
    } else {
      setDeadline(game, cfg.turnMs[game.type], () => turnTimeout(game));
    }
  }

  function gameView(game, uid) {
    const idx = game.players.findIndex((p) => p.id === uid);
    const other = game.players[1 - idx];
    const orec = other.id ? online.get(other.id) : null;
    const s = game.state;
    const view = {
      id: game.id,
      type: game.type,
      vsCpu: game.vsCpu,
      level: game.level,
      you: idx,
      players: game.players,
      starter: game.starter,
      over: game.over,
      winner: game.winner,
      reason: game.reason,
      timeLeft: game.deadline ? Math.max(0, game.deadline - Date.now()) : null,
      opponentConnected: game.vsCpu ? true : !!(orec && !orec.disconnected && orec.gameId === game.id),
      opponentLeft: game.left[1 - idx],
      rematch: { you: game.rematch[idx], opponent: game.rematch[1 - idx] },
      comps: game.compIds.map((id) => ({ id, name: (store.social.comps[id] || {}).name || '' })).filter((c) => c.name),
      compResults: game.compResults.map((r) => ({ id: r.id, name: r.name, pts: idx === 0 ? r.pts : [r.pts[1], r.pts[0]] })),
    };
    if (game.type === 'p4') {
      Object.assign(view, { board: s.board, turn: s.turn, winLine: s.winLine, lastMove: s.lastMove });
    } else if (game.type === 'rps') {
      Object.assign(view, {
        scores: s.scores,
        round: s.round,
        target: RPS.TARGET,
        youChose: s.choices[idx],
        opponentChose: s.choices[1 - idx] !== null,
        lastRound: s.lastRound,
      });
    } else {
      Object.assign(view, TURN_GAMES[game.type].view(s, idx));
    }
    return view;
  }

  function pushGame(game) {
    game.players.forEach((p, i) => {
      if (!p.id || game.left[i]) return;
      const rec = online.get(p.id);
      if (!rec || rec.gameId !== game.id) return;
      emitTo(p.id, 'game:state', gameView(game, p.id));
    });
  }

  function recordResult(game) {
    const bucket = game.vsCpu ? 'cpu' : 'human';
    game.players.forEach((p, i) => {
      const u = p.id && store.getUser(p.id);
      if (!u) return;
      const key = game.winner === 'draw' ? 'd' : game.winner === i ? 'w' : 'l';
      if (!u.stats[game.type]) u.stats[game.type] = emptyGameStats();
      u.stats[game.type][bucket][key]++;
    });
    store.save();
    for (const p of game.players) {
      const u = p.id && store.getUser(p.id);
      if (u) emitTo(p.id, 'me:update', { stats: u.stats });
    }
  }

  function finishGame(game, winner, reason) {
    clearTimers(game);
    game.over = true;
    game.winner = winner;
    game.reason = reason;
    recordResult(game);
    recordCompetitions(game);
    pushGame(game);
  }

  /** Un duel terminé compte pour les championnats concernés : 3 pts au vainqueur, 1 pt chacun en cas de nul. */
  function recordCompetitions(game) {
    if (game.vsCpu || !game.compIds.length) return;
    const [a, b] = game.players.map((p) => p.id);
    let changed = false;
    for (const cid of game.compIds) {
      const c = store.social.comps[cid];
      if (!c) continue;
      const r = Social.record(store.social, cid, a, b, game.winner, game.reason, rid(), Date.now());
      if (r.ok) {
        game.compResults.push({ id: cid, name: c.name, pts: r.pts });
        changed = true;
      }
    }
    if (changed) {
      store.save();
      io.emit('comp:update', {});
    }
  }

  /** Un joueur quitte la partie (bouton, déconnexion prolongée, déconnexion du compte). */
  function leaveGame(uid) {
    const rec = online.get(uid);
    if (!rec || !rec.gameId) return;
    const game = games.get(rec.gameId);
    rec.gameId = null;
    if (rec.status === 'playing') rec.status = 'free';
    if (!game) return;
    if (game.vsCpu) return destroyGame(game);
    const idx = game.players.findIndex((p) => p.id === uid);
    game.left[idx] = true;
    if (!game.over) finishGame(game, 1 - idx, 'forfeit'); // abandonner = perdre
    if (game.left[0] && game.left[1]) destroyGame(game);
    else pushGame(game);
  }

  /* ---- Puissance 4 ---- */

  function p4Play(game, idx, col) {
    const s = game.state;
    if (s.turn !== idx) return "Ce n'est pas ton tour.";
    if (!Number.isInteger(col) || col < 0 || col >= C4.COLS) return 'Colonne invalide.';
    if (s.board[0][col] !== 0) return 'Cette colonne est pleine.';
    p4Apply(game, idx, col);
    return null;
  }

  function p4Apply(game, idx, col) {
    const s = game.state;
    const row = C4.drop(s.board, col, idx + 1);
    s.lastMove = { r: row, c: col, p: idx };
    const line = C4.lineAt(s.board, row, col);
    if (line) {
      s.winLine = line;
      return finishGame(game, idx, 'win');
    }
    if (C4.isFull(s.board)) return finishGame(game, 'draw', 'full');
    s.turn = 1 - idx;
    armGame(game);
    pushGame(game);
  }

  function p4Timeout(game) {
    // Temps écoulé : un coup au hasard est joué à la place du joueur.
    const moves = C4.validMoves(game.state.board);
    p4Apply(game, game.state.turn, moves[randInt(moves.length)]);
  }

  function cpuPlay(game) {
    if (!games.has(game.id) || game.over || game.type !== 'p4') return;
    const col = C4.cpuMove(game.state.board, game.level, 2);
    if (col >= 0) p4Apply(game, 1, col);
  }

  /* ---- Pierre-Feuille-Ciseaux ---- */

  function rpsChoose(game, idx, choice) {
    const s = game.state;
    if (!RPS.MOVES.includes(choice)) return 'Choix invalide.';
    if (s.choices[idx] !== null) return 'Tu as déjà choisi pour cette manche.';
    s.choices[idx] = choice;
    if (game.vsCpu) {
      // L'ordinateur décide d'après les manches PRÉcédentes uniquement.
      s.choices[1] = RPS.cpuChoice(game.level, cpuMemory.get(game.players[0].id) || []);
    }
    if (s.choices[0] !== null && s.choices[1] !== null) rpsResolve(game);
    else pushGame(game);
    return null;
  }

  function rpsResolve(game) {
    const s = game.state;
    const [a, b] = s.choices;
    const result = RPS.outcome(a, b);
    s.lastRound = { n: s.round, choices: [a, b], result };
    s.round++;
    s.choices = [null, null];
    if (result !== 'tie') s.scores[result]++;
    if (game.vsCpu) {
      const uid = game.players[0].id;
      const mem = cpuMemory.get(uid) || [];
      mem.push({ h: a, c: b, r: result === 'tie' ? 't' : result === 0 ? 'w' : 'l' });
      if (mem.length > 300) mem.shift();
      cpuMemory.set(uid, mem);
    }
    if (result !== 'tie' && s.scores[result] >= RPS.TARGET) return finishGame(game, result, 'win');
    armGame(game);
    pushGame(game);
  }

  function rpsTimeout(game) {
    // Temps écoulé : un choix au hasard est fait pour ceux qui n'ont pas joué.
    const s = game.state;
    for (let i = 0; i < 2; i++) if (s.choices[i] === null) s.choices[i] = RPS.MOVES[randInt(3)];
    rpsResolve(game);
  }

  /* ---- Dames, Échecs, Ludo (jeux au tour par tour) ---- */

  function afterTurnAction(game) {
    const r = game.state.result;
    if (r) return finishGame(game, r.winner, r.reason);
    armGame(game);
    pushGame(game);
  }

  function turnCpu(game) {
    if (!games.has(game.id) || game.over || !TURN_GAMES[game.type]) return;
    const mod = TURN_GAMES[game.type];
    const s = game.state;
    if (s.turn !== 1) return;
    let payload;
    try {
      payload = mod.cpu(s, game.level);
    } catch (e) {
      console.error(`[cpu ${game.type}]`, e);
      payload = mod.randomPayload(s);
    }
    let err = mod.play(s, 1, payload);
    if (err) {
      console.error(`[cpu ${game.type}] coup refusé :`, err, JSON.stringify(payload));
      err = mod.play(s, 1, mod.randomPayload(s));
    }
    afterTurnAction(game);
  }

  function turnTimeout(game) {
    // Temps écoulé : une action au hasard est jouée à la place du joueur.
    const mod = TURN_GAMES[game.type];
    const s = game.state;
    if (mod.timeout) mod.timeout(s);
    else mod.play(s, s.turn, mod.randomPayload(s));
    afterTurnAction(game);
  }

  /* ================================================================ */
  /* Messagerie : salon général, messages privés, photos et vidéos       */
  /* ================================================================ */

  const CHAT_TEXT_MAX = 1000;
  const GAMECHAT_TEXT_MAX = 300;
  const AUDIO_MAX_BYTES = 300 * 1024;
  const dmId = (a, b) => `dm:${[a, b].sort().join(':')}`;
  const convOf = (uid, to) => (to ? dmId(uid, to) : 'g'); // 'g' = salon général
  const groupById = (gid) => store.social.groups[gid] || null;
  const canSee = (uid, cid) => {
    if (cid === 'g') return true;
    if (typeof cid !== 'string') return false;
    if (cid.startsWith('dm:')) return cid.slice(3).split(':').includes(uid);
    if (cid.startsWith('grp:')) {
      const g = groupById(cid.slice(4));
      return !!g && g.members.includes(uid);
    }
    return false;
  };
  const otherIn = (uid, cid) => cid.slice(3).split(':').find((x) => x !== uid) || null;
  const isOnline = (uid) => {
    const r = online.get(uid);
    return !!(r && !r.disconnected);
  };
  const msgView = (m) => ({
    id: m.id,
    ts: m.ts,
    from: m.from ? pub(m.from) : null,
    sys: !!m.sys,
    text: m.text || '',
    media: m.media ? { id: m.media.id, kind: m.media.kind, mime: m.media.mime, gone: !store.media.has(m.media.id) } : null,
  });
  const dmConvsOf = (uid) => Object.keys(store.chat.convs).filter((c) => c.startsWith('dm:') && canSee(uid, c) && seen(uid, otherIn(uid, c)) && store.convMessages(c).length);
  const grpConvsOf = (uid) => Social.groupsOf(store.social, uid).map((g) => `grp:${g.id}`);
  const unreadTotal = (uid) => dmConvsOf(uid).concat(grpConvsOf(uid)).reduce((n, c) => n + store.unreadIn(uid, c), store.unreadIn(uid, 'g'));
  const statusOf = (uid) => {
    const r = online.get(uid);
    if (!r || r.disconnected) return 'offline';
    return r.status === 'free' ? 'free' : r.status === 'playing' ? 'playing' : 'invite';
  };
  const groupView = (g, viewer) => ({ id: g.id, name: g.name, owner: g.owner, members: g.members.filter((m) => !viewer || seen(viewer, m)).map((m) => ({ ...pub(m), online: isOnline(m) })).filter((m) => m.id) });
  const personView = (uid) => ({ ...pub(uid), online: isOnline(uid), status: statusOf(uid) });

  /** Envoie un nouveau message à ceux qui doivent le voir (sauf l'auteur, qui le reçoit en réponse à son envoi). */
  function deliverChat(cid, from, event, build) {
    if (cid === 'g') {
      for (const rec of online.values()) if (rec.uid !== from && !store.isBlocked(rec.uid, from)) emitTo(rec.uid, event, build('g'));
    } else if (cid.startsWith('grp:')) {
      const g = groupById(cid.slice(4));
      if (g) for (const m of g.members) if (m !== from && !store.isBlocked(m, from)) emitTo(m, event, build(cid));
    } else {
      const to = otherIn(from, cid);
      if (to) emitTo(to, event, build(from));
    }
  }
  /** Message système d'un groupe (création, arrivée, départ…) : remis à tous les membres. */
  function groupNote(g, text) {
    const msg = { id: rid(), from: null, sys: true, ts: Date.now(), text, media: null };
    const cid = `grp:${g.id}`;
    store.addMessage(cid, msg);
    for (const m of g.members) emitTo(m, 'chat:new', { key: cid, msg: msgView(msg), from: null });
  }
  const notifyGroup = (g, extra) => { for (const m of g.members.concat(extra || [])) emitTo(m, 'group:update', { gid: g.id }); };

  /** Supprime les photos/vidéos trop anciennes, jamais envoyées, ou au-delà de l'espace alloué (les plus anciennes d'abord). */
  let purging = false;
  async function purgeMedia() {
    if (purging) return 0;
    purging = true;
    try {
      const now = Date.now();
      const ttl = cfg.mediaTtlDays * 86400000;
      const cap = cfg.mediaMaxMb * 1048576;
      let total = store.mediaBytes();
      const doomed = [];
      for (const m of [...store.media.values()].sort((a, b) => a.ts - b.ts)) {
        if (now - m.ts > ttl || (!m.att && now - m.ts > 3600000) || total > cap) {
          doomed.push(m.id);
          total -= m.size;
        }
      }
      for (const id of doomed) await store.deleteMedia(id);
      return doomed.length;
    } finally {
      purging = false;
    }
  }
  const enforceMediaQuota = () => { purgeMedia().catch((e) => console.error('[purge]', e.message)); };
  let purgeTimer = null;

  /** Messages écrits pendant une partie (non conservés) : relayés aux deux joueurs. */
  function relayGameChat(game, from, payload) {
    for (const p of game.players) {
      if (!p.id) continue;
      if (p.id !== from && store.isBlocked(p.id, from)) continue; // le joueur bloqué ne voit pas qu'il est ignoré
      emitTo(p.id, 'gamechat:msg', { gameId: game.id, from, ...payload });
    }
  }

  /* ================================================================ */
  /* Connexions temps réel                                              */
  /* ================================================================ */

  io.use((socket, next) => {
    const token = socket.handshake.auth && socket.handshake.auth.token;
    const user = store.getSession(token);
    if (!user) return next(new Error('unauthorized'));
    socket.data.uid = user.id;
    next();
  });

  function dropUser(uid) {
    const rec = online.get(uid);
    if (!rec) return;
    clearTimeout(rec.graceTimer);
    if (rec.inviteId) endInvite(rec.inviteId, 'unavailable');
    if (rec.gameId) leaveGame(uid);
    online.delete(uid);
    broadcastLobby();
  }

  function buildInit(uid) {
    const rec = online.get(uid);
    const game = rec.gameId ? games.get(rec.gameId) : null;
    const inv = rec.inviteId ? invites.get(rec.inviteId) : null;
    return {
      me: selfView(store.getUser(uid)),
      game: game ? gameView(game, uid) : null,
      invite: inv ? inviteView(inv) : null,
      lobby: lobbySnapshot(uid),
      unread: unreadTotal(uid),
      pendingFriends: Social.incoming(store.social, uid).filter((r) => seen(uid, r.from)).length,
    };
  }

  io.on('connection', (socket) => {
    const uid = socket.data.uid;

    // Un seul appareil/onglet par compte : le plus récent remplace l'ancien.
    let rec = online.get(uid);
    if (rec) {
      if (!rec.disconnected && rec.socketId !== socket.id) {
        const old = io.sockets.sockets.get(rec.socketId);
        if (old) {
          old.emit('session:replaced');
          old.disconnect(true);
        }
      }
      clearTimeout(rec.graceTimer);
      rec.graceTimer = null;
      rec.disconnected = false;
      rec.socketId = socket.id;
    } else {
      rec = { uid, socketId: socket.id, status: 'free', gameId: null, inviteId: null, disconnected: false, graceTimer: null };
      online.set(uid, rec);
    }

    socket.emit('init', buildInit(uid));
    const game = rec.gameId && games.get(rec.gameId);
    if (game && !game.vsCpu) pushGame(game); // l'adversaire voit que tu es revenu
    broadcastLobby();

    // Garde-fou : pas plus de ~40 messages par seconde et par connexion.
    let windowStart = Date.now();
    let count = 0;
    socket.use((packet, next) => {
      const now = Date.now();
      if (now - windowStart > 1000) {
        windowStart = now;
        count = 0;
      }
      if (++count > 40) return next(new Error('Trop de requêtes.'));
      next();
    });

    const on = (event, handler) =>
      socket.on(event, (payload, ack) => {
        const reply = typeof ack === 'function' ? ack : () => {};
        try {
          handler(isObj(payload) ? payload : {}, reply);
        } catch (e) {
          console.error(`[${event}]`, e);
          reply({ ok: false, error: 'Erreur serveur.' });
        }
      });
    const fail = (reply, error) => reply({ ok: false, error });

    on('lobby:challenge', (p, reply) => {
      if (!GAME_TYPES.includes(p.game)) return fail(reply, 'Jeu inconnu.');
      const targetId = String(p.targetId || '');
      const me = online.get(uid);
      const target = online.get(targetId);
      if (!me || me.status !== 'free') return fail(reply, "Tu n'es pas disponible pour un défi.");
      if (targetId === uid) return fail(reply, 'Tu ne peux pas te défier toi-même.');
      if (!target || target.disconnected || target.status !== 'free' || !seen(uid, targetId)) return fail(reply, "Ce joueur n'est plus disponible.");

      const inv = { id: rid(), from: uid, to: targetId, game: p.game, expires: Date.now() + cfg.inviteMs, timer: null };
      inv.timer = setTimeout(() => endInvite(inv.id, 'expired'), cfg.inviteMs);
      invites.set(inv.id, inv);
      // Pendant l'invitation, les deux joueurs sont "réservés" : ils disparaissent de la liste des libres.
      me.status = target.status = 'reserved';
      me.inviteId = target.inviteId = inv.id;
      const view = inviteView(inv);
      emitTo(uid, 'invite:new', view);
      emitTo(targetId, 'invite:new', view);
      broadcastLobby();
      reply({ ok: true });
    });

    on('invite:cancel', (p, reply) => {
      const inv = invites.get(String(p.id || ''));
      if (!inv || inv.from !== uid) return fail(reply, "Cette invitation n'est plus valide.");
      endInvite(inv.id, 'cancelled');
      reply({ ok: true });
    });

    on('invite:respond', (p, reply) => {
      const inv = invites.get(String(p.id || ''));
      if (!inv || inv.to !== uid) return fail(reply, "Cette invitation n'est plus valide.");
      if (p.accept === true) acceptInvite(inv);
      else endInvite(inv.id, 'declined');
      reply({ ok: true });
    });

    /* ---- Monde : exploration, combats, capture ---- */
    const wUser = () => store.users[uid];
    const wMe = () => World.pubWorld(World.ensure(wUser()));
    let lastStep = 0;
    on('world:enter', (p, reply) => {
      const w = World.ensure(wUser());
      const b = World.battles.get(uid);
      reply({ ok: true, map: { w: World.W, h: World.H, rows: World.MAP_ROWS }, species: World.SP, starters: World.STARTERS, prices: World.PRICES, me: World.pubWorld(w), battle: b ? World.bview(b, w) : null, types: World.TYPES });
    });
    on('world:starter', (p, reply) => {
      const w = World.ensure(wUser());
      if (!World.pickStarter(w, String(p.sp || ''))) return fail(reply, 'Choix impossible.');
      store.save(); reply({ ok: true, me: World.pubWorld(w) });
    });
    on('world:step', (p, reply) => {
      const now = Date.now();
      if (now - lastStep < 70) return reply({ ok: false, error: 'Doucement !', slow: true });
      lastStep = now;
      const w = World.ensure(wUser());
      const r = World.step(uid, w, String(p.dir || ''));
      if (r.err) return fail(reply, r.err);
      if (!r.blocked) store.save();
      reply({ ok: true, blocked: !!r.blocked, x: w.x, y: w.y, battle: r.view || null, me: r.view ? World.pubWorld(w) : undefined });
    });
    on('world:act', (p, reply) => {
      const w = World.ensure(wUser());
      const r = World.act(uid, w, String(p.a || ''), Number.isInteger(p.i) ? p.i : 0);
      if (r.err) return fail(reply, r.err);
      store.save(); reply({ ok: true, battle: r.view, me: World.pubWorld(w) });
    });
    on('world:interact', (p, reply) => {
      const w = World.ensure(wUser());
      if (World.battles.has(uid)) return fail(reply, 'Tu es en plein combat.');
      const r = World.interact(w); store.save(); reply({ ok: true, ...r, me: World.pubWorld(w) });
    });
    on('world:buy', (p, reply) => {
      const w = World.ensure(wUser());
      const r = World.buy(w, String(p.item || ''), Number(p.qty) || 1);
      if (r.err) return fail(reply, r.err);
      store.save(); reply({ ok: true, msg: r.msg, me: World.pubWorld(w) });
    });
    on('world:first', (p, reply) => {
      const w = World.ensure(wUser());
      if (World.battles.has(uid)) return fail(reply, 'Pas pendant un combat.');
      if (!Number.isInteger(p.i) || !World.setFirst(w, p.i)) return fail(reply, 'Choix impossible.');
      store.save(); reply({ ok: true, me: World.pubWorld(w) });
    });
    on('world:leave', (p, reply) => { World.drop(uid); reply({ ok: true }); });

    on('cpu:start', (p, reply) => {
      const me = online.get(uid);
      if (!me || me.status !== 'free') return fail(reply, "Tu n'es pas disponible.");
      if (!GAME_TYPES.includes(p.game) || !LEVELS.includes(p.level)) return fail(reply, 'Paramètres invalides.');
      const g = createGame({ type: p.game, p0: uid, p1: null, level: p.level, starter: 0 });
      pushGame(g);
      broadcastLobby();
      reply({ ok: true });
    });

    on('game:move', (p, reply) => {
      const me = online.get(uid);
      const g = games.get(String(p.gameId || ''));
      if (!me || !g || me.gameId !== g.id) return fail(reply, 'Partie introuvable.');
      if (g.over) return fail(reply, 'La partie est terminée.');
      const idx = g.players.findIndex((x) => x.id === uid);
      if (g.type === 'p4') {
        const err = p4Play(g, idx, p.col);
        return err ? fail(reply, err) : reply({ ok: true });
      }
      if (g.type === 'rps') {
        const err = rpsChoose(g, idx, p.choice);
        return err ? fail(reply, err) : reply({ ok: true });
      }
      const err = TURN_GAMES[g.type].play(g.state, idx, p);
      if (err) return fail(reply, err);
      afterTurnAction(g);
      reply({ ok: true });
    });

    on('game:leave', (p, reply) => {
      leaveGame(uid);
      broadcastLobby();
      reply({ ok: true });
    });

    on('game:rematch', (p, reply) => {
      const me = online.get(uid);
      const g = games.get(String(p.gameId || ''));
      if (!me || !g || me.gameId !== g.id || !g.over || g.vsCpu) return fail(reply, 'Revanche impossible.');
      if (g.left[0] || g.left[1]) return fail(reply, 'Ton adversaire a quitté la partie.');
      const idx = g.players.findIndex((x) => x.id === uid);
      g.rematch[idx] = true;
      if (g.rematch[0] && g.rematch[1]) {
        destroyGame(g);
        const ng = createGame({ type: g.type, p0: g.players[0].id, p1: g.players[1].id, starter: 1 - g.starter });
        pushGame(ng);
      } else {
        pushGame(g);
      }
      reply({ ok: true });
    });

    on('game:replay', (p, reply) => {
      const me = online.get(uid);
      const g = me && me.gameId && games.get(me.gameId);
      if (!g || !g.vsCpu || !g.over) return fail(reply, 'Impossible de rejouer maintenant.');
      const level = LEVELS.includes(p.level) ? p.level : g.level;
      destroyGame(g);
      const ng = createGame({ type: g.type, p0: uid, p1: null, level, starter: 1 - g.starter });
      pushGame(ng);
      reply({ ok: true });
    });

    on('profile:avatar', (p, reply) => {
      if (!AVATARS.includes(p.avatar)) return fail(reply, 'Avatar invalide.');
      const u = store.getUser(uid);
      u.avatar = p.avatar;
      store.save();
      socket.emit('me:update', { avatar: u.avatar });
      broadcastLobby();
      reply({ ok: true });
    });

    /* ---- Messagerie ---- */

    const peer = (p) => {
      if (typeof p.grp === 'string' && p.grp) {
        const cid = `grp:${p.grp}`;
        return canSee(uid, cid) ? { to: null, cid, grp: p.grp } : null;
      }
      const to = typeof p.with === 'string' && p.with ? p.with : null;
      if (to && (to === uid || !store.getUser(to))) return null;
      return { to, cid: convOf(uid, to) };
    };

    on('chat:list', (p, reply) => {
      const visible = store.convMessages('g').filter((m) => !store.isBlocked(uid, m.from));
      const convs = [{ key: 'g', with: null, last: visible.length ? msgView(visible[visible.length - 1]) : null, unread: store.unreadIn(uid, 'g') }];
      const dms = [];
      for (const cid of dmConvsOf(uid)) {
        const other = otherIn(uid, cid);
        const list = store.convMessages(cid);
        if (!pub(other)) continue;
        dms.push({ key: other, with: pub(other), online: isOnline(other), last: msgView(list[list.length - 1]), unread: store.unreadIn(uid, cid) });
      }
      for (const g of Social.groupsOf(store.social, uid)) {
        const cid = `grp:${g.id}`;
        const list = store.convMessages(cid).filter((m) => m.sys || !store.isBlocked(uid, m.from));
        dms.push({ key: cid, group: groupView(g, uid), last: list.length ? msgView(list[list.length - 1]) : null, unread: store.unreadIn(uid, cid) });
      }
      dms.sort((a, b) => ((b.last && b.last.ts) || 0) - ((a.last && a.last.ts) || 0));
      reply({ ok: true, convs: convs.concat(dms), blocked: (store.chat.blocks[uid] || []).map(pub).filter(Boolean), unread: unreadTotal(uid) });
    });

    on('chat:users', (p, reply) => {
      const q = typeof p.q === 'string' ? p.q.trim().toLowerCase().slice(0, 16) : '';
      const out = [];
      for (const u of Object.values(store.users)) {
        if (u.id === uid || !seen(uid, u.id) || (q && !u.pseudo.toLowerCase().includes(q))) continue;
        out.push({ ...pub(u.id), online: isOnline(u.id), status: statusOf(u.id), friend: Social.areFriends(store.social, uid, u.id), ...(isAdmin(uid) && isHidden(u.id) ? { hidden: true } : {}) });
      }
      out.sort((a, b) => Number(b.online) - Number(a.online) || a.pseudo.localeCompare(b.pseudo, 'fr', { sensitivity: 'base' }));
      reply({ ok: true, users: out.slice(0, 25) });
    });

    on('chat:history', (p, reply) => {
      const c = peer(p);
      if (!c) return fail(reply, 'Conversation introuvable.');
      const before = Number.isFinite(p.before) ? p.before : Infinity;
      let list = store.convMessages(c.cid).filter((m) => m.ts < before);
      if (c.cid === 'g' || c.grp) list = list.filter((m) => m.sys || !store.isBlocked(uid, m.from));
      const page = list.slice(-60);
      reply({ ok: true, messages: page.map(msgView), more: list.length > page.length });
    });

    on('chat:send', (p, reply) => {
      const c = peer(p);
      if (!c) return fail(reply, 'Destinataire inconnu.');
      const text = typeof p.text === 'string' ? p.text.replace(/\r\n?/g, '\n').trim().slice(0, CHAT_TEXT_MAX) : '';
      let media = null;
      if (p.media) {
        const mm = store.media.get(String(p.media));
        if (!mm || mm.uid !== uid || mm.conv !== c.cid || mm.att) return fail(reply, 'Fichier introuvable : renvoie-le.');
        media = { id: mm.id, kind: mm.mime.startsWith('video/') ? 'video' : 'image', mime: mm.mime };
      }
      if (!text && !media) return fail(reply, 'Message vide.');
      if (!rateOk(`chat:${uid}`, 20, 30000)) return fail(reply, 'Doucement ! Tu écris trop vite.');
      if (c.to && store.isBlocked(uid, c.to)) return fail(reply, 'Tu as bloqué ce joueur : débloque-le pour lui écrire.');
      const msg = { id: rid(), from: uid, ts: Date.now(), text, media };
      if (c.to && store.isBlocked(c.to, uid)) {
        // Le destinataire t'a bloqué : le message n'est pas remis, sans que tu le saches.
        if (media) store.deleteMedia(media.id);
        return reply({ ok: true, msg: msgView(msg) });
      }
      if (media) store.attachMedia(media.id);
      for (const old of store.addMessage(c.cid, msg)) if (old.media) store.deleteMedia(old.media.id);
      store.markRead(uid, c.cid, msg.ts);
      const view = msgView(msg);
      deliverChat(c.cid, uid, 'chat:new', (key) => ({ key, msg: view, from: pub(uid) }));
      reply({ ok: true, msg: view });
    });

    on('chat:read', (p, reply) => {
      const c = peer(p);
      if (!c) return fail(reply, 'Conversation introuvable.');
      store.markRead(uid, c.cid, Date.now());
      reply({ ok: true, unread: unreadTotal(uid) });
    });

    on('chat:delete', (p, reply) => {
      const c = peer(p);
      if (!c) return fail(reply, 'Conversation introuvable.');
      const m = store.convMessages(c.cid).find((x) => x.id === String(p.id || ''));
      if (!m || m.from !== uid) return fail(reply, 'Tu ne peux supprimer que tes propres messages.');
      store.removeMessage(c.cid, m.id);
      if (m.media) store.deleteMedia(m.media.id);
      deliverChat(c.cid, uid, 'chat:deleted', (key) => ({ key, id: m.id }));
      reply({ ok: true });
    });

    on('chat:block', (p, reply) => {
      const target = String(p.target || '');
      if (target === uid || !store.getUser(target)) return fail(reply, 'Joueur inconnu.');
      store.setBlocked(uid, target, p.on !== false);
      reply({ ok: true, blocked: (store.chat.blocks[uid] || []).map(pub).filter(Boolean) });
    });

    /* ---- Amis ---- */

    const friendsPayload = () => ({
      ok: true,
      friends: Social.friendsOf(store.social, uid).filter((f) => seen(uid, f)).map(personView).filter((f) => f.id),
      incoming: Social.incoming(store.social, uid).filter((r) => seen(uid, r.from)).map((r) => ({ id: r.id, from: personView(r.from), ts: r.ts })),
      outgoing: Social.outgoing(store.social, uid).filter((r) => seen(uid, r.to)).map((r) => ({ id: r.id, to: personView(r.to), ts: r.ts })),
    });
    const pokeFriends = (other, note) => emitTo(other, 'friends:update', { pending: Social.incoming(store.social, other).filter((r) => seen(other, r.from)).length, note: note || null });

    on('friends:list', (p, reply) => reply(friendsPayload()));

    on('friends:request', (p, reply) => {
      const target = String(p.target || '');
      if (!store.getUser(target) || !seen(uid, target)) return fail(reply, 'Joueur inconnu.');
      if (baseIsBlocked(uid, target)) return fail(reply, 'Tu as bloqué ce joueur : débloque-le pour l\'ajouter.');
      if (!rateOk(`fr:${uid}`, 20, 10 * 60 * 1000)) return fail(reply, 'Trop de demandes. Réessaie dans quelques minutes.');
      if (store.isBlocked(target, uid)) return reply(friendsPayload()); // demande ignorée sans avertir
      const r = Social.request(store.social, uid, target, rid(), Date.now());
      if (r.error) return fail(reply, r.error);
      store.save();
      const me = store.getUser(uid);
      pokeFriends(target, r.friends ? `${me.pseudo} a accepté ta demande : vous êtes amis !` : `${me.pseudo} veut devenir ton ami.`);
      reply({ ...friendsPayload(), becameFriends: r.friends });
    });

    on('friends:respond', (p, reply) => {
      const r = Social.respond(store.social, uid, String(p.id || ''), p.accept === true);
      if (r.error) return fail(reply, r.error);
      store.save();
      if (r.accepted) pokeFriends(r.from, `${store.getUser(uid).pseudo} a accepté ta demande d'ami.`);
      reply(friendsPayload());
    });

    on('friends:cancel', (p, reply) => {
      const r = Social.cancel(store.social, uid, String(p.id || ''));
      if (r.error) return fail(reply, r.error);
      store.save();
      pokeFriends(r.to);
      reply(friendsPayload());
    });

    on('friends:remove', (p, reply) => {
      const target = String(p.target || '');
      const r = Social.unfriend(store.social, uid, target);
      if (r.error) return fail(reply, r.error);
      store.save();
      pokeFriends(target);
      reply(friendsPayload());
    });

    /* ---- Groupes de discussion (réservés aux amis) ---- */

    on('group:create', (p, reply) => {
      if (Array.isArray(p.members)) p = { ...p, members: p.members.filter((m) => seen(uid, String(m))) };
      const r = Social.groupCreate(store.social, uid, p.name, p.members, rid(), Date.now());
      if (r.error) return fail(reply, r.error);
      store.save();
      const me = store.getUser(uid);
      groupNote(r.group, `${me.pseudo} a créé le groupe « ${r.group.name} ».`);
      notifyGroup(r.group);
      reply({ ok: true, key: `grp:${r.group.id}` });
    });

    on('group:add', (p, reply) => {
      const target = String(p.target || '');
      if (!seen(uid, target)) return fail(reply, 'Joueur inconnu.');
      const r = Social.groupAdd(store.social, String(p.gid || ''), uid, target);
      if (r.error) return fail(reply, r.error);
      store.save();
      groupNote(r.group, `${store.getUser(uid).pseudo} a ajouté ${store.getUser(target).pseudo}.`);
      notifyGroup(r.group);
      reply({ ok: true });
    });

    on('group:remove', (p, reply) => {
      const target = String(p.target || '');
      const r = Social.groupRemove(store.social, String(p.gid || ''), uid, target);
      if (r.error) return fail(reply, r.error);
      store.save();
      groupNote(r.group, `${store.getUser(target).pseudo} a été retiré du groupe.`);
      notifyGroup(r.group, [target]);
      reply({ ok: true });
    });

    on('group:leave', (p, reply) => {
      const gid = String(p.gid || '');
      const r = Social.groupLeave(store.social, gid, uid);
      if (r.error) return fail(reply, r.error);
      store.save();
      const cid = `grp:${gid}`;
      if (r.deleted) {
        for (const m of store.convMessages(cid)) if (m.media) store.deleteMedia(m.media.id);
        delete store.chat.convs[cid];
        store.saveChat();
      } else {
        groupNote(r.group, `${store.getUser(uid).pseudo} a quitté le groupe.`);
        notifyGroup(r.group);
      }
      emitTo(uid, 'group:update', { gid });
      reply({ ok: true });
    });

    /* ---- Championnats (créés et gérés par l'administrateur) ---- */

    const compView = (c) => {
      const rows = Social.standings(c);
      const mine = rows.findIndex((r) => r.uid === uid);
      return {
        id: c.id, name: c.name, game: c.game, legs: c.legs, status: c.status, ts: c.ts,
        members: c.members.length, joined: c.members.includes(uid),
        played: c.results.length, total: Social.fixturesTotal(c),
        champion: c.champion ? pub(c.champion) : null,
        rank: mine >= 0 && c.status !== 'open' ? mine + 1 : null, pts: mine >= 0 ? rows[mine].pts : null,
      };
    };
    const needAdmin = (reply) => (isAdmin(uid) ? false : (fail(reply, "Seul l'administrateur peut faire cela."), true));
    const compChanged = (c, text) => {
      store.save();
      io.emit('comp:update', { id: c.id });
      if (text) for (const m of c.members) emitTo(m, 'comp:notify', { id: c.id, text });
    };

    on('comp:list', (p, reply) => {
      const order = { running: 0, open: 1, finished: 2 };
      const list = Object.values(store.social.comps).sort((a, b) => order[a.status] - order[b.status] || b.ts - a.ts);
      reply({ ok: true, comps: list.map(compView), admin: isAdmin(uid) });
    });

    on('comp:get', (p, reply) => {
      const c = Social.getComp(store.social, String(p.id || ''));
      if (!c) return fail(reply, 'Championnat introuvable.');
      const rows = Social.standings(c).filter((r) => seen(uid, r.uid)).map((r, i) => ({ ...personView(r.uid), rank: i + 1, p: r.p, w: r.w, d: r.d, l: r.l, pts: r.pts }));
      const results = c.results.filter((r) => seen(uid, r.p0) && seen(uid, r.p1)).slice(-12).reverse().map((r) => ({ ts: r.ts, p0: pub(r.p0), p1: pub(r.p1), winner: r.winner }));
      reply({
        ok: true, comp: compView(c), standings: rows, results, admin: isAdmin(uid),
        remaining: Social.remaining(c, uid).filter((x) => seen(uid, x.uid)).map((x) => ({ ...personView(x.uid), left: x.left })),
        members: c.members.filter((m) => seen(uid, m)).map(personView),
      });
    });

    on('comp:create', (p, reply) => {
      if (needAdmin(reply)) return;
      const r = Social.compCreate(store.social, uid, p, rid(), Date.now(), GAME_TYPES);
      if (r.error) return fail(reply, r.error);
      compChanged(r.comp);
      reply({ ok: true, id: r.comp.id });
    });
    on('comp:join', (p, reply) => {
      const r = Social.compJoin(store.social, String(p.id || ''), uid);
      if (r.error) return fail(reply, r.error);
      compChanged(r.comp);
      reply({ ok: true });
    });
    on('comp:leave', (p, reply) => {
      const r = Social.compLeave(store.social, String(p.id || ''), uid);
      if (r.error) return fail(reply, r.error);
      compChanged(r.comp);
      reply({ ok: true });
    });
    on('comp:start', (p, reply) => {
      if (needAdmin(reply)) return;
      const r = Social.compStart(store.social, String(p.id || ''));
      if (r.error) return fail(reply, r.error);
      compChanged(r.comp, `🏆 Le championnat « ${r.comp.name} » commence ! Défie tes adversaires.`);
      reply({ ok: true });
    });
    on('comp:finish', (p, reply) => {
      if (needAdmin(reply)) return;
      const r = Social.compFinish(store.social, String(p.id || ''));
      if (r.error) return fail(reply, r.error);
      const champ = r.comp.champion ? store.getUser(r.comp.champion) : null;
      compChanged(r.comp, champ ? `🏆 « ${r.comp.name} » est terminé : bravo à ${champ.pseudo} !` : `« ${r.comp.name} » est terminé.`);
      reply({ ok: true });
    });
    on('comp:delete', (p, reply) => {
      if (needAdmin(reply)) return;
      const r = Social.compDelete(store.social, String(p.id || ''));
      if (r.error) return fail(reply, r.error);
      store.save();
      io.emit('comp:update', { id: String(p.id) });
      reply({ ok: true });
    });
    on('comp:add', (p, reply) => {
      if (needAdmin(reply)) return;
      if (!store.getUser(String(p.target || ''))) return fail(reply, 'Joueur inconnu.');
      const r = Social.compAdd(store.social, String(p.id || ''), String(p.target));
      if (r.error) return fail(reply, r.error);
      compChanged(r.comp);
      reply({ ok: true });
    });
    on('comp:kick', (p, reply) => {
      if (needAdmin(reply)) return;
      const r = Social.compKick(store.social, String(p.id || ''), String(p.target || ''));
      if (r.error) return fail(reply, r.error);
      compChanged(r.comp);
      reply({ ok: true });
    });

    on('rank:get', (p, reply) => {
      const game = GAME_TYPES.includes(p.game) ? p.game : GAME_TYPES[0];
      const rows = Social.rank(store.users, game).filter((r) => seen(uid, r.uid)).slice(0, 50).map((r, i) => ({ ...personView(r.uid), rank: i + 1, p: r.p, w: r.w, d: r.d, l: r.l, pts: r.pts }));
      reply({ ok: true, game, rows });
    });

    /* ---- Administrateur : masquer / réafficher un membre ---- */

    on('admin:hide', (p, reply) => {
      if (!isAdmin(uid)) return fail(reply, "Seul l'administrateur peut faire cela.");
      const target = String(p.target || '');
      const t = store.getUser(target);
      if (!t) return fail(reply, 'Joueur inconnu.');
      if (target === uid || isAdmin(target)) return fail(reply, "Tu ne peux pas te masquer toi-même.");
      const list = hiddenList();
      const i = list.indexOf(target);
      const on = p.on !== false;
      if (on && i < 0) list.push(target);
      if (!on && i >= 0) list.splice(i, 1);
      store.save();
      broadcastLobby();
      // Tout le monde rafraîchit ses listes (amis, groupes, championnats, messages).
      for (const rec of online.values()) {
        if (rec.disconnected) continue;
        emitTo(rec.uid, 'friends:update', { pending: Social.incoming(store.social, rec.uid).filter((r) => seen(rec.uid, r.from)).length, note: null });
        emitTo(rec.uid, 'comp:update', {});
      }
      for (const g of Object.values(store.social.groups)) notifyGroup(g);
      reply({ ok: true, hidden: on, target, pseudo: t.pseudo });
    });

    on('admin:hidden', (p, reply) => {
      if (!isAdmin(uid)) return fail(reply, "Seul l'administrateur peut faire cela.");
      reply({ ok: true, users: hiddenList().map(personView).filter((u) => u.id) });
    });

    /* ---- Discussion pendant une partie (texte et message vocal) ---- */

    const humanGame = () => {
      const r = online.get(uid);
      const g = r && r.gameId && games.get(r.gameId);
      return g && !g.vsCpu ? g : null;
    };

    on('gamechat:send', (p, reply) => {
      const g = humanGame();
      if (!g) return fail(reply, 'Pas de partie contre un joueur en cours.');
      const text = typeof p.text === 'string' ? p.text.replace(/\s+/g, ' ').trim().slice(0, GAMECHAT_TEXT_MAX) : '';
      if (!text) return fail(reply, 'Message vide.');
      if (!rateOk(`gc:${uid}`, 30, 60000)) return fail(reply, 'Doucement ! Tu écris trop vite.');
      relayGameChat(g, uid, { id: rid(), ts: Date.now(), text });
      reply({ ok: true });
    });

    on('gamechat:voice', (p, reply) => {
      const g = humanGame();
      if (!g) return fail(reply, 'Pas de partie contre un joueur en cours.');
      const audio = Buffer.isBuffer(p.audio) ? p.audio : p.audio instanceof ArrayBuffer ? Buffer.from(p.audio) : null;
      if (!audio || audio.length > AUDIO_MAX_BYTES || !sniffAudio(audio)) return fail(reply, 'Message vocal invalide ou trop long.');
      if (!rateOk(`gv:${uid}`, 8, 60000)) return fail(reply, 'Doucement ! Trop de messages vocaux.');
      const dur = Number.isFinite(p.dur) ? Math.max(0, Math.min(30, p.dur)) : 0;
      relayGameChat(g, uid, { id: rid(), ts: Date.now(), audio, dur });
      reply({ ok: true });
    });

    socket.on('disconnect', () => {
      World.drop(uid);
      const r = online.get(uid);
      if (!r || r.socketId !== socket.id) return; // remplacé par une connexion plus récente
      if (r.status === 'playing') {
        // En pleine partie : on laisse un délai pour revenir (perte de réseau, changement d'appli…).
        r.disconnected = true;
        const g = r.gameId && games.get(r.gameId);
        if (g && !g.vsCpu) pushGame(g);
        r.graceTimer = setTimeout(() => dropUser(uid), cfg.graceMs);
      } else {
        dropUser(uid);
      }
    });
  });

  /* ================================================================ */
  /* Cycle de vie                                                       */
  /* ================================================================ */

  async function listen(port) {
    try {
      const mode = await store.init();
      console.log(`Stockage des comptes : ${mode === 'postgres' ? 'PostgreSQL (durable)' : 'fichier JSON'}`);
    } catch (e) {
      console.error('⚠️  PostgreSQL injoignable :', e.message);
      console.error('⚠️  Repli sur un fichier : les comptes seront PERDUS au prochain redéploiement. Vérifie DATABASE_URL.');
      store.fallbackToFile();
    }
    if (store.mode === 'fichier' && process.env.RENDER) {
      console.warn('⚠️  Aucune base PostgreSQL configurée (DATABASE_URL) : sur Render gratuit, les comptes sont effacés à chaque redéploiement.');
    }
    await purgeMedia().catch((e) => console.error('[purge]', e.message));
    purgeTimer = setInterval(enforceMediaQuota, 3600 * 1000);
    purgeTimer.unref();
    return new Promise((resolve, reject) => {
      server.once('error', reject);
      server.listen(port, () => resolve(server.address().port));
    });
  }

  async function close() {
    clearInterval(hitsTimer);
    clearInterval(purgeTimer);
    clearTimeout(lobbyTimer);
    for (const g of games.values()) clearTimers(g);
    for (const inv of invites.values()) clearTimeout(inv.timer);
    for (const r of online.values()) clearTimeout(r.graceTimer);
    try {
      await store.close();
    } catch (e) {
      console.error('Écriture finale impossible :', e.message);
    }
    return new Promise((resolve) => {
      io.close(() => resolve());
    });
  }

  return { app, server, io, store, listen, close };
}

module.exports = { World, createApp, Store, validateRegistration, C4, RPS, Chess, Dames, Ludo, Awale, Othello, Gomoku, Go, Navale, Memoire, Quiz, Social, AVATARS };

if (require.main === module) {
  const instance = createApp();
  const port = Number(process.env.PORT) || 3000;
  instance.listen(port).then((p) => console.log(`Arène des jeux prête sur http://localhost:${p}`));
  for (const sig of ['SIGINT', 'SIGTERM']) {
    process.on(sig, async () => {
      await instance.close();
      process.exit(0);
    });
  }
}
