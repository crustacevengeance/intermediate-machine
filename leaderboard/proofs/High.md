# `High`: a program whose halting set is high and incomplete

The term [`High.blc`](../programs/High.blc) has 2,807 bits. Its input is a finite list of bits (cons = `\g. g b t`, nil = `\x y. y`, bits `\x y. x` = 1 and `\x y. y` = 0).
The list is read as a pair (e, y): e is the number of leading 1s, y the number of bits after the first 0 (0 if there is none). Every list is a pair, every pair has lists.
The term runs the construction below and stops as soon as the pair is in the set B.

**High** means that B' has the degree of 0''. By a theorem of Martin, this is the case if and only if B computes a function that dominates every computable function.
The other programs of the leaderboard whose jump we know are low. Here the longest halting time (counted in stages of the construction) over the pairs with e + y <= N eventually exceeds every computable function of N, and it still does not compute the halting problem.

**Status.**

| Claim | Level |
|---|---|
| B is c.e., high, and not Turing complete | proof on paper below, read twice by AI models, not read by a human expert |
| facts (F1), (F2), true stages, (I2), (I3), the combinatorial part of (I1) | also checked in Lean 4; these files are not in this repository yet |
| the term stops exactly on B | **tested, not proved** |
| representation of functionals by SK terms (C1)-(C3), Martin's theorem | cited |

**Tests.** The term was compared with a separate Python program written from the definition. On the standard enumeration it stops on the 32 pairs that enter within 30 stages, and it does not stop, within 10^7 machine steps,
on the 63 lists of length < 6 whose pair is not in B after 60 stages. With hand-made programs in the rows, 554 lists gave the same answer. Twelve deliberately wrong variants of the construction were all detected.
On the standard enumeration no computation is destroyed by a later stage up to stage 3363: running the term says nothing about the infinite-injury part of the proof.

The construction is the classical infinite-injury thickness lemma (Shoenfield, Sacks), with the true stages of Dekker. Only the program is ours, and its size is surely not a minimum.

## 1. Definition of B

### 1.1 Object language and its machine
Terms: `S`, `K`, application `(f x)`, cells `P h t` (a data constructor; cells may be nested infinitely deep), and two atoms `a`, `b`.
A *program* is a term built from `S`, `K` and application only.
Machine state: a head term and a stack of terms. Rules:
- `(f x ; st) -> (f ; x st)`
- `(K ; x y st) -> (x ; st)`
- `(S ; x y z st) -> (x ; z (y z) st)`, one **tick**
- `(P h t ; g st) -> (g ; h t st)`, one **tick**
- head `a`: stop with answer 1; head `b`: stop with answer 0
- `K`, `S` or a cell without enough arguments: stop without answer.
`Run(t, F)` (F a number, the fuel) is `(v, T)` if the machine started on `(t ; empty)` stops with answer v after T <= F ticks, and *undefined* otherwise
(no answer, or more than F ticks needed). Between two ticks the machine makes finitely many moves, so `Run` is computable. If `Run(t,F) = (v,T)` then `Run(t,F') = (v,T)` for all F' >= T.

Data: false = nil = `S K`; true = `K`; numeral `0 = S K`, `y+1 = P y y` (a list of length y);
for a set X of pairs, the oracle term `[X] = P row_0 (P row_1 (...))`, `row_e = P x_e0 (P x_e1 (...))`, `x_ey = K` if (e,y) is in X, `S K` otherwise (both lists are infinite).
A run of program p on input y with oracle X is `Run(p y [X] a b, F)`.
**Weight** of the cell (e,y): e + y.

Programs are numbered: write e in binary, least significant digit first, followed by zeros for ever, and read: digit 1 = application (two subterms follow), digits 0 0 = `S`, digits 0 1 = `K`.
`p_e` is the term read. Every program has infinitely many numbers. `p_0 = S`, `p_1 = S S`, `p_2 = K`, `p_3 = S S S`.

### 1.2 The construction
State after n stages: numbers a_e(n) (length of row e of A0 so far), a finite set B_n of cells, a number beta_n. Start: all a_e(0) = 0, B_0 empty, beta_0 = 0.
Stage n (n = 0, 1, ...) uses only the state at its beginning:
- delta := 0. For e = 0, 1, ..., n-1 in this order:
  1. **scan** of program e: for y = 0, 1, ..., n-1: r := `Run(p_e y [B_n] a b, beta_n)`. If r is undefined, stop the scan. Otherwise add its ticks to delta;
     if its answer differs from C_n(y) := [a_y(n) >= 1], stop the scan; otherwise go on.
  2. **row** e: every cell (e,y) with y < a_e(n), not in B_n and with y >= delta enters B_{n+1}.
     If `Run(p_e a [empty] a b, n)`, with a = a_e(n) as input, has answer 1: a_e(n+1) = a + 1, and the new cell (e,a) enters B_{n+1} if a >= delta. Otherwise a_e(n+1) = a.
  3. delta := max(delta - 1, 0).
- beta_{n+1} := the least of n + 1 and of the weights of the cells that entered at this stage.

A0 = {(e,y) : y < a_e}, a_e = lim a_e(n) = the number of y such that program e answers 1 (plain run, empty oracle) on every input <= y.
C = {y : a_y >= 1} = {y : program y answers 1 on input 0}. **B = the union of the B_n.**
In words: row e of A0 is copied into B, except that a cell has to wait while its column is below delta, a running sum of the ticks spent by the programs i <= e
in computations that agree with C (plus the first that disagrees). beta_n (the "hat" bound) is the fuel of these computations: the stage number, cut down to the lightest cell that has just entered.

## 2. Three facts about the machine
Notation. "Below u" means: on all cells of weight < u. `U^X(e,y) = (v,T)` means `Run(p_e y [X] a b, F) = (v,T)` for all large F; `U^0` is the case where X is empty.

**(F1) Fuel.** If Run(t,F) = (v,T) then Run(t,F') = (v,T) for all F' >= T, and Run(t,F') is undefined for F' < T. (The machine is deterministic and the fuel is only compared with the tick count.)

**(F2) Use = ticks.** If Run(p y [X] a b, F) = (v,T) and X' agrees with X below T, then Run(p y [X'] a b, F) = (v,T).
Proof. Call *depth* of a bit x_ey of the oracle term the number of cells that contain it: e + y + 2 (its own cell, the y cells before it in its row, the cell of the list of rows that holds the row, and the e cells before that one).
Run the machine on both terms in parallel. Claim: after j ticks the two states are equal except at bits of X and X' that differ, and each of these is inside at least D - j cells, where D > T + 1 is the least depth of a differing bit.
Unwinding an application, the K rule and the S rule move, drop or copy whole subterms and do not change the number of cells around a bit; the P rule opens one cell. As long as j < D the head is not a differing bit (it would be inside 0 cells),
so both machines apply the same rule. After T ticks the same atom is at the head. QED
Tested as well on 5704 random runs.

**(F3) Totality of a stage.** Every stage is a finite computation (finitely many runs, each with finite fuel). So n -> (a(n), B_n, beta_n) is computable, and A0, B, C are c.e.

## 3. Rows, restraints
(A1) a_e(n) is nondecreasing in n with limit a_e <= omega; row e of A0 is an initial segment of N; C_n(y) is nondecreasing in n with limit C(y). (At a stage n > e with n >= the ticks of U^0(e, a_e(n)), if that run answers 1, the row grows.)
(A2) B is a subset of A0 (a cell enters only when y < a_e(n+1)).
Let t(i,n) = the sum of the ticks of the runs counted in the scan of program i at stage n (those that were defined; the last one may disagree with C_n), and delta_e(n) = the value of delta after the scan of e.
**(D)** sum_{i<=e} t(i,n) - e <= delta_e(n) <= sum_{i<=e} t(i,n). (Induction on e from delta_e = max(delta_{e-1} - 1, 0) + t(e,n).)
**(Pr) Protection.** A cell (e,y) that enters at stage n has y >= delta_e(n), so its weight is e + y >= sum_{i<=e} t(i,n): at least the ticks of every run counted at stage n in the scan of a program i <= e.
**(beta)** beta_n <= n; every cell that enters at stage n - 1 has weight >= beta_n; and for every N only finitely many n have beta_n < N (then n < N, or a cell of weight < N entered at stage n - 1, and there are finitely many such cells).

## 4. True stages
n is *true* if no cell of weight < beta_n enters at a stage >= n.
**(T1)** There are infinitely many true stages. If B is finite, every large n is true. Otherwise, given n0, among the stages n > n0 at which some cell entered at stage n - 1, take one for which the least weight w of these cells is smallest.
A cell entering at a stage m >= n is among the cells that "entered at stage (m+1) - 1", so its weight is >= w >= beta_n. So n is true.
**(T2)** beta_n tends to infinity along the true stages (by (beta)).
**(T3)** If n is true and the run of the scan Run(p_i y [B_n] a b, beta_n) = (v,T), then U^B(i,y) = (v,T). (T <= beta_n, and B agrees with B_n below beta_n; (F2).)
**(T4)** If U^B(i,y) = (v,T), then Run(p_i y [B_n] a b, beta_n) = (v,T) for all large n with beta_n >= T, in particular at all large true stages. (B_n agrees with B below T for large n; (F2), (F1).)

## 5. The induction
For every e:
- (I1) it is not the case that U^B(e,y) is defined with answer C(y) for all y;
- (I2) there is R_e with t(e,n) <= R_e for all large true stages n;
- (I3) every cell (e,y) of A0 with y >= R_0 + ... + R_e is in B.

**(I2) from (I1), for e.** Let q be least such that U^B(e,q) is not (defined with answer C(q)). For y < q let T_y be the ticks of U^B(e,y). Let n be a true stage, n > q, n > e, so large that C_n = C up to q and, by (T4), the scan runs for y < q are these computations.
They agree with C_n, so the scan reaches y = q. If the run for q is undefined the scan stops: t(e,n) = sum_{y<q} T_y. If it is defined, by (T3) it is U^B(e,q), whose answer is not C(q) = C_n(q): it is counted and the scan stops. So t(e,n) <= R_e := the sum of the ticks of the U^B(e,y), y <= q, that are defined.

**(I3) from (I2) for all i <= e.** Let (e,y) be in A0, y >= R_0 + ... + R_e. Take a true stage n > e with y < a_e(n) and t(i,n) <= R_i for all i <= e. By (D), delta_e(n) <= y, so (e,y) is in B_{n+1}.

**(I1) for e, from (I3) for all i < e.** Suppose U^B(e,y) has answer C(y) for all y. The part B' of B in the rows < e is computable: by (I3) and (A2) each of these rows differs by finitely many cells from a row of A0, which is an initial segment.
Algorithm for C(q): search for a stage n > max(q, e) such that
 (i) for all y <= q the scan run Run(p_e y [B_n] a b, beta_n) = (v_y, T_y) is defined and v_y = C_n(y);
 (ii) B_n and B' have the same cells of weight < u in the rows < e, where u = max_{y<=q} T_y;
and answer v_q.
*The search ends*: at a large true stage (i) holds by (T4) and (A1), and (ii) holds at all large stages.
*The answer is right.* First a remark (P): let m >= n and w <= u; if no cell of weight < w entered at the stages n, ..., m - 1, then for every y <= q with T_y <= w the scan run of stage m for (e,y) is again (v_y, T_y).
(B_m agrees with B_n below w, so by (F2) the run is the same if the fuel allows it; and beta_m >= T_y: for m = n by (i); for m > n, beta_m is the least of m >= n >= beta_n >= T_y and of the weights of the cells that entered at stage m - 1, which are >= w >= T_y.)
Case A: C(y) = C_n(y) for all y <= q. Then no cell of weight < u enters at any stage m >= n. Induction on m: if none entered before m, by (P) with w = u all runs y <= q of stage m are (v_y,T_y), and v_y = C_n(y) = C_m(y);
as q < m, the scan of e at stage m counts all of them: t(e,m) >= u. A cell entering at stage m in a row >= e has weight >= t(e,m) >= u by (Pr); one in a row < e has weight >= u by (ii). So B agrees with B_n below u, and by (F2) U^B(e,q) has answer v_q. By assumption this is C(q).
Case B: some y <= q has C(y) different from C_n(y); let y1 be the least. Then C_n(y1) = 0 = v_y1 and C(y1) = 1. Let w = max_{y<=y1} T_y <= u. No cell of weight < w enters at any stage m >= n:
if none entered before m, by (P) the runs y <= y1 of stage m are (v_y,T_y); for y < y1, v_y = C_n(y) = C(y) = C_m(y), so the scan reaches y1, and the run for y1, being defined, is counted (whether it agrees or not): t(e,m) >= w.
As in Case A no cell of weight < w enters at stage m. So U^B(e,y1) has answer 0, not C(y1) = 1: against the assumption. Case B does not occur.
So C is computable, which contradicts (C3) of section 6. QED

## 6. Theorem, and what is cited
Cited as classical facts, not proved here:
- **(C1)** For every Turing functional Psi with values in {0,1} there is a program p with: U^X(p,y) has answer Psi^X(y) when this is defined, and is undefined otherwise, for all X and y. (Representation of partial computable functionals in combinatory logic under head reduction;
  the oracle as a lazy list. For lambda terms: Barendregt, The Lambda Calculus, 8.4.13, with undefined = unsolvable; a term that reduces to `a M..` does so by weak head steps, which bracket abstraction preserves. Not checked against the book.)
  *Sketch of the reduction to the textbook statement (not written in full).* (1) For a lambda term M with the atoms a, b free, let M* be its translation by bracket abstraction ([x]x = S K K, [x]M = K M if x is not free in M, [x](P Q) = S [x]P [x]Q).
  The machine on `([x]M)* N st` reaches `(M[N/x])* st` in finitely many moves, so every weak head step of a lambda term is followed by the machine; and machine moves are beta conversions, so if the machine reaches an atom at the head, the lambda term has a head normal form with that atom at the head;
  a term that is not an abstraction and reduces to `a M1 .. Mk` does so by weak head steps only (a term that becomes an abstraction stays one). So "the machine answers v" iff "the lambda term head-reduces to the atom of v".
  (2) A cell `P h t` behaves under the machine exactly as the lambda term `\g. g h t` under weak head reduction, so numerals and the oracle are the usual lazy lists. (3) For a Turing functional given by a register machine with an oracle instruction,
  the usual lambda program (configurations as tuples of list-numerals, a fixed point combinator for the loop, an oracle question answered by walking to row e and cell y and applying the bit to two continuations, the halting branch applied to a or b) has the required behaviour; it never puts an atom at the head unless the simulated machine halts.
- **(C2)** For every computable f there is a program p with U^0(p,y) = (1, T_y) and T_y >= f(y) for all y. (Compute a list of length f(y), walk it: each cell costs a tick. From (C1)-style programming.)
- **(C3)** C is not computable. (From (C1): there is a program u with `u n a ..` reaching `a` iff n is in the halting set, n as a numeral built from S and K; the program `K (K (u n))`, that is "ignore input and oracle, run u n", answers 1 on input 0 iff n halts,
  and its number is computable from n because the numbering is computable and onto.)
- **(M)** Martin: a set that computes a function dominating every computable function is high. (The direction used.)

**Theorem.** (a) B is c.e., B is a subset of A0, and every row of B differs from the same row of A0 by finitely many cells. (b) C is not computable from B; so B is not Turing complete.
(c) g(y) = max{ticks of U^0(e,y) : e <= y, (e,y) in B} is computable from B and dominates every computable function; so B is high, and not computable.
Proof. (a): (F3), (A2), (I3). (b): if C were computable from B, by (C1) some program would compute it with oracle B, against (I1). (c): for (e,y) in B the plain run answers 1 (A2), so g is computable from B.
Given a computable f, take p_e as in (C2) for f + 1: row e of A0 is everything, by (a) (e,y) is in B for almost all y, and then g(y) > f(y) for y >= e. (M) gives high. QED

**Strong sense, for times.** Let St(e,y) be the stage clock and BB(N) = max{St(e,y) : e + y <= N, (e,y) in B}.
(i) BB is computable from B (ask B about the finitely many cells, run the construction until they have entered), and B is computable from BB; so BB does not compute the halting problem.
(ii) BB dominates every computable function: a cell (e,y) enters at a stage n with y < a_e(n+1), and the cell y of row e was created at a stage m <= n by a plain run with fuel m, so St(e,y) >= ticks of U^0(e,y).
For a nondecreasing computable f take e as in (C2) for y -> f(2y + 1); for N >= 2e and y = N - e: 2y + 1 > N, (e,y) is in B for almost all N, and BB(N) >= f(N).
The same holds for the number of leftmost beta steps of the term (each stage costs at least one step), if the term stops exactly on B (tested only).
This is the strong sense (above every computable function), for TIMES (not answers), of the halting-time function of the object itself.
