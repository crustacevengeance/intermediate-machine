# Challenge: a small machine of intermediate degree

**Find a Turing machine, as small as possible, whose halting problem is undecidable but strictly easier than the halting problem
of Turing machines.**

This challenge is not new. Harvey Friedman posed it on the FOM mailing list on 24 May 2003: "CHALLENGE. Write down the smallest sized
TM you can whose acceptance set is an r.e. set of intermediate degree." He also conjectured that no machine with at most 10 symbols
and 10 states has this property. In 1999, on the same list, J. Shipman had guessed that "it can be done with a few hundred
quadruples". Friedman counts quadruples and fixed starts; the definition below uses the busy beaver format and all configurations.
We found no earlier written-out machine, but our search was limited: please tell us if you know one.

**The method is not new either.** All the machines on this page use essentially the same process: Kučera's priority-free solution of
Post's problem (A. Kučera, 1986), turned into a small program. What we add is the explicit tables, their sizes, and the Lean proofs.
See "What it does" below.

Two related sources:

- S. Wolfram, [*A New Kind of Science*](https://www.wolframscience.com/nks/notes-12-4--intermediate-degrees/) (2002, notes to
  page 1130), shows pictures of an analogue of the Friedberg-Muchnik construction, which uses register machines. The note describes its
  rules in words and calls them "quite complicated". It gives no table and no size.
- On [7 May 2020](https://fomarchive.ugent.be/2020-May/022146.html), Friedman asked for bounds on the least number of states of a
  2-symbol Turing machine whose set of halting *input strings* has a degree strictly between 0 and 0'. The start state is then fixed and
  the inputs are words. Our machines for this variant have 189 or 172 states, depending on how the question is read: see
  [Fixed start state](#fixed-start-state-friedmans-question-of-2020) below.

**To take part:** [submit a program](https://github.com/crustacevengeance/intermediate-machine/issues/new?template=submission.yml), with a heuristic argument, a paper proof or a Lean proof.

## Definition: the halting set

A model of computation fixes a set `C` of *configurations*, coded by natural numbers in a standard way, and says when a machine halts.
For a machine `M` of the model,

> `H(M)` = the set of all `c` in `C` such that `M`, started from `c`, halts.

**`C` is fixed by the model, not by the author of the machine.** Badly formed configurations count too.

### Category 1: all configurations

| Model | Configurations `C` | Halting |
|---|---|---|
| Turing machine, `n` states, `k` symbols | any state, any head position, any tape with finitely many non-blank cells | undefined table entry |
| `m`-tag system on an alphabet `A` | all words on `A` | the word has fewer than `m` letters |
| register machine with `k` registers | any instruction, any `k` natural numbers | HALT instruction |
| Fractran | all integers `>= 1` | no fraction gives an integer |
| Collatz-like map | all integers `>= 1` | the value 1 is reached |

For another model, say what `C` and halting are before giving the machine. The 22 × 18 machine is in this category.

### Category 2: programs that read a number

For lambda calculus and programming languages, `H(P)` is the set of the natural numbers `n` such that the program `P` halts on `n`.
The encoding of numbers is a standard one, fixed in advance: for example Church numerals, with "halts" meaning "has a normal form".

This category is separate because it is easier: the author does not have to control badly formed configurations.

*Why not all lambda terms as inputs?* Because no degree would be intermediate. Let `H` be the set of the terms `N` such that `P N` has
a normal form. By the genericity lemma, if `P N` has a normal form for one unsolvable `N`, then it has one for every `N`. Otherwise
`H` is empty, or it computes the halting problem: take `N` in `H`, and replace it by a term that first runs a program `x`, and then
becomes `N` if `x` halts.

### Category 3: Turing machines on a periodic background

As for "weakly universal" machines, the tape far away may be filled with a periodic pattern instead of blanks. The author gives the machine
together with two fixed finite words `u` and `v`. Then

> `C` = all the configurations whose tape is `... u u u | v v v ...` changed on finitely many cells, with any state and any head position.

The inputs are again *all* these configurations, so the author does not choose an encoding. Blanks on both sides give category 1 back, so a record
in this category can only be smaller. The lengths of `u` and `v` must be given with the size, because the background can hide information.

A small weakly universal machine does not solve the problem by itself. Its background may contain a program of intermediate degree, but one
must then control every finite change of the tape, and most of these machines never halt.

## Rules

1. The machine is written out. For Turing machines: `n` states, `k` symbols, one two-way tape, moves L/R.
2. To prove: `H(M)` is not computable, and `H(M)` does not compute the halting problem.
3. The three categories have separate records.
4. Smaller means, for Turing machines, fewer states or fewer symbols. The records form a frontier in `(n, k)`, as for busy beavers.
   For the other models, see "how to compare sizes" below.

The definition of `C` is what makes category 1 hard: a machine must do no extra computation on badly formed tapes. With an encoding of
the inputs chosen by the author, any universal machine contains sets of every c.e. degree.

A weaker target is also interesting: undecidable but not many-one complete. P. Michel asked in 1993 (section 7.4 of his paper)
whether this happens for 2 symbols and `k` states with `4 <= k <= 23`, for inputs written as finite words.

## Current machines

| Machine | States × symbols | Defined entries | Status |
|---|---|---|---|
| [`machine_22x18.txt`](machine_22x18.txt) | 22 × 18 | 152 of 396 | **proved in Lean** (`machine22x18_intermediate`); the statement has had no outside review yet |
| [`machine_20x18_periodic.txt`](machine_20x18_periodic.txt), **category 3** | 20 × 18, background `_ i` on the left, blank on the right | 150 of 360 | **proved in Lean** (`machine20x18_periodic_intermediate`); the statement has had no outside review yet |
| [`machine_323x2.txt`](machine_323x2.txt) | 323 × 2 | 531 of 646 | the same machine, each symbol coded by 5 binary cells; candidate: proof on paper only, **not in Lean, no outside review** |
| [`machine_187x2.txt`](../leaderboard/programs/machine_187x2.txt) | 187 × 2 | 346 of 374 | simulates the 16 × 12 machine of the leaderboard; **proved in Lean** (`machine187x2_intermediate`); the statement has had no outside review yet |
| [`machine_134x3.txt`](../leaderboard/programs/machine_134x3.txt) | 134 × 3 | 360 of 402 | the same (`machine134x3_intermediate`) |
| [`machine_77x4.txt`](../leaderboard/programs/machine_77x4.txt) | 77 × 4 | 256 of 308 | the same (`machine77x4_intermediate`) |

The 22 × 18 machine was built for this purpose; it is not a "natural" machine, and it is certainly not optimal.

**What it does.** The tape codes two numbers `(n, m)`. The binary numeral of `n` is read as a program of a small language close
to cyclic tag systems. At stage `t = 1, 2, 3, ...`:

1. it runs, for `t` rounds, all programs `x` with `n < x < 2^n`. Let `P` be the longest halting time seen, and `S` a number
   computed from the programs that have halted (the total number of cells they deleted);
2. it runs program `n` on the input `S`, for `t` rounds;
3. if program `n` halts, the machine halts if `P < m`, and enters a loop if not. Otherwise it goes to stage `t + 1`.

The idea is Kučera's priority-free solution of Post's problem (1986). `P` is a price that must be paid to act late.

**For the 22 × 18 table, only halting on finite tapes is intermediate.** With another halting condition, or other inputs, the same table can have
degree `0'`.

- *Cycles* (proved in Lean, `machine22x18_cycles`). Take `n = 2^j - 1`: this program never halts, so the machine enters a cycle on
  `(n, m)` if and only if some program `x` with `n < x < 2^n` halts after at least `m` rounds. The first `m` without a cycle therefore
  bounds the halting times of all these programs, and such bounds decide the halting problem.
- *A tape that is periodic on the left* (proved in Lean,
  [`machine22x18_periodic_left`](../IntermediateMachine/M22x18/PeriodicLeft.lean), with the head on the `i` next to `#`). On
  `...iiii # 0^n` there is no `m`: every price is small enough. The machine
  reaches all stages, and it halts if and only if program `n` halts at some stage. For every c.e. set, one can compute from `y` a
  program `n` that halts, on whatever input, if and only if `y` is in the set. So this halting problem is complete.

Sutner (2009) makes a similar remark about priority constructions: the set is intermediate, the whole computation is not.

**Try it** (a few seconds):

    python3 simulate.py

For `n = 4` the 22 × 18 machine loops for `m = 2, 3`, and halts for `m = 4` after 875,752 steps. The 2-symbol version does the
same, with 4,755,575 steps.

## Fixed start state: Friedman's question of 2020

Here the machine always starts in the same state, with its head on the first letter of a finite input word, and all other cells are
blank. This is not category 1, and it is easier: the machine never sees most of the badly formed configurations.

Friedman asks about Turing machines with "only two symbols" and the "set of input strings that lead to halting", and refers to the
formal definition of Wikipedia. There the blank is a tape symbol but not an input symbol. We are not sure how he counts the blank, so here are
three readings. All three bounds are **proved in Lean**; the statements have had no outside review yet.

| Reading | Inputs | States | Table | Theorem |
|---|---|---|---|---|
| two tape symbols, one of them the blank | the words `1^N` | **189** | [`fixed_start_189x2.txt`](fixed_start_189x2.txt) | `machine189x2_unary_intermediate` |
| two tape symbols, where the blank is also the letter `0` | all words over `{0, 1}` | **172** | [`fixed_start_172x2.txt`](fixed_start_172x2.txt) | `machine172x2_words_intermediate` |
| two input symbols `0`, `1` and a separate blank, which is never written | all words over `{0, 1}` | **172** | the same table: the blank is read as `0` | `machine172_separate_blank_intermediate` |

- The process is again essentially Kučera's.
- Both machines simulate the 16 × 12 machine with blocks of 4 cells, like the 187 × 2 machine. They have fewer states than a direct
  construction because entries that are never read are free, which allows more merging of states.
- On `1^N`, the 189-state machine first reads `N` as the number of a pair `(m, n)`, in the order (0,1), (1,0), (0,2), (1,1), (2,0), ...
  (for `N >= 12`), and writes the start of the 16 × 12 machine for this pair.
- These numbers are upper bounds found by a short search. They are certainly not optimal.
- *Lower bounds.* Halting is decidable for 3 × 2 (Pavlotskaya 1978) and 2 × 3, so at least 4 states are needed in the first two
  readings, and at least 3 in the third. We know nothing better.

We have not found an earlier explicit bound, but our search was limited: please tell us if you know one.

## Other models, and how to compare sizes

**Use your favourite model of computation**: tag systems, Fractran, register machines, lambda calculus, cellular automata... Make the
smallest program you can, with the halting set defined above.

**We are still looking for a good way to compare sizes between models.** A first proposal, with a ranking, is in
[`leaderboard/`](../leaderboard/README.md). The numbers below are older rough notes.

- *Idea.* Fix one universal model `U`. For each model `M`, write in `U` a compiler `C_M` that reads a compressed binary string `P`,
  turns it into a program of `M`, and runs it. The size of a program is `|C_M| + |P|`. Inside one model only `|P|` matters. A
  language invented to make the program tiny pays for it in `|C_M|`. The choice of `U` is open; suggestions are welcome.
- *Rule for now.* A machine beats a record from another model if it is smaller than the best known explicit translation of that
  record. For example, our 187 × 2 clearly beats our 323 × 2.
- *Rough size in bits* of the table, counting machines that differ only by the names of states and symbols once:

| Machine | Bits, approximately |
|---|---|
| 22 × 18, 152 entries | 1,700 |
| 323 × 2, 531 entries | 3,700 |

A 2-symbol table of 1,700 bits has about 140 to 160 states. This is a count, not a construction: it only suggests that 323 can be
improved a lot.

## What is known about small Turing machines

Halting from every finite configuration is decidable for one state, for one symbol, and for 2 × 2, 3 × 2 and 2 × 3 (states ×
symbols). So a record must lie outside these classes. References: Herman 1968; Pavlotskaya 1973 and 1978; for 2 × 3, the Lean
project [utmost](https://github.com/a9lim/utmost).
