# A 22-state, 18-symbol Turing machine whose halting problem has intermediate degree, in Lean 4

This repository contains an explicit Turing machine `M` with **22 states, 18 symbols and 152 instructions**
([its table](challenge/machine_22x18.txt)), and a complete Lean 4 proof (with Mathlib) of the following theorem.

> The set of all finite configurations (any state, any finite tape, any head position) from which `M` halts is computably
> enumerable, undecidable, and does not compute the halting problem.

So the halting problem of `M` is strictly between "decidable" and "as hard as the halting problem".

**The existence of such machines is classical.** Intermediate degrees are due to Friedberg (1957) and Muchnik (1956). Shepherdson (1965)
showed that every c.e. degree is the degree of the halting problem of some Turing machine on all its configurations.
What this repository adds is a machine that is small and written out, with a formal proof.

**The challenge: how small can such a machine be?** H. Friedman asked this in 2003. To our knowledge, no explicit machine had been
proposed in answer; our search was limited. We invite you to find smaller ones: see [`challenge/`](challenge/README.md).

### Leaderboard, all models together

Programs whose halting set is strictly between decidable and complete, or that we believe to be so. **Smaller is better.**
A model of computation is given by three things: the programs `P`, the inputs `I` (fixed by the model, never by the author of a program),
and the event `R` ("the program stops on this input").

**[Open the full leaderboard](https://crustacevengeance.github.io/intermediate-machine/)** (inputs, stopping conditions, authors, details)
or **[submit a program](https://github.com/crustacevengeance/intermediate-machine/issues/new?template=submission.yml)**, with a heuristic argument, a paper proof or a Lean proof. In short:

| # | Program | Model | Bits, U1 | Bits, U2 | Status |
|---|---|---|---|---|---|
| 1 | [`A4`](leaderboard/programs/A4.blc), by gamer6969795 | lambda term | 870 | 1,566 | **[Lean](IntermediateMachine/A4/Term/Halting.lean)** |
| 2 | [`A3`](leaderboard/programs/A3.blc) | lambda term | 1,230 | 1,926 | **Lean** |
| 3 | [16 × 12](leaderboard/programs/machine_16x12.txt) | Turing machine | 2,013 | 1,738 | **Lean** |
| 4 | [`H0`](leaderboard/programs/H0.blc) | lambda term | 1,333 | 2,029 | **[Lean](IntermediateMachine/H0/Term/Halting.lean)** |
| 5 | [20 × 12](leaderboard/programs/machine_20x12.txt) | Turing machine | 2,064 | 1,789 | not proved, 75 % |
| 6 | [`A`](leaderboard/programs/A.blc) | lambda term | 1,595 | 2,291 | Lean for the set and the term, on well-formed inputs, 95 % |
| 7 | [22 × 18](challenge/machine_22x18.txt) | Turing machine | 2,384 | 2,109 | **Lean** |
| 8 | [20 × 18](challenge/machine_20x18_periodic.txt), periodic background | Turing machine | 2,423 | 2,385 | **Lean** |
| 9 | [27 × 19](leaderboard/programs/machine_27x19.txt) | Turing machine | 2,548 | 2,273 | paper, 90 % |
| 10 | [`High`](leaderboard/programs/High.blc), a **high** set | lambda term | 3,027 | 3,723 | set on [paper](leaderboard/proofs/High.md), term tested, 80 % |
| 11 | [77 × 4](leaderboard/programs/machine_77x4.txt) | Turing machine | ≈ 4,190 | ≈ 3,910 | **Lean** |
| 12 | [187 × 2](leaderboard/programs/machine_187x2.txt) | Turing machine | ≈ 5,540 | ≈ 5,260 | **Lean** |
| 13 | [134 × 3](leaderboard/programs/machine_134x3.txt) | Turing machine | ≈ 5,770 | ≈ 5,500 | **Lean** |
| 14 | [323 × 2](challenge/machine_323x2.txt) | Turing machine | ≈ 8,580 | ≈ 8,300 | paper, 85 % |

**Bits** = size of an interpreter of the model, written in a universal language `U`, + size of the program as this interpreter reads it. `U1` is binary
lambda calculus, `U2` a small imperative language. The order is by the larger total. **We say that a program beats another only if it does so
in both columns.** The totals are upper bounds (the lines marked ≈ are approximate; an earlier version
counted a compressed size that no interpreter reads, and was too low), the percentages are personal estimates, and [the method](leaderboard/README.md) is a proposal.

### The same table, three questions

The degree does not belong to the table alone. It depends on the table, the set of inputs, and the halting condition.

| Inputs | Condition | Degree | Proof |
|---|---|---|---|
| all finite tapes | the machine halts | strictly between `0` and `0'` | Lean, `machine22x18_intermediate` |
| all finite tapes | the machine enters a cycle | `0'` | Lean, `machine22x18_cycles` |
| tapes `...iiii # 0^n`: infinite and periodic on the left | the machine halts | `0'` | Lean, `machine22x18_periodic_left` (see [`challenge/`](challenge/README.md)) |

So the complete behaviour of the machine is as hard as the halting problem. Only its halting on finite tapes is easier.

### Two theorems about machines

Compare two statements about prime numbers: "there is a prime number with more than 100 digits", and "this number, written here,
is prime". The first can be proved without writing any such number. It says nothing about the second.

- **`machine22x18_intermediate`** is of the second kind. It is about the 22 × 18 table, which you can read and run.
- **`intermediate_machine`** is of the first kind. It says that some Turing machine of intermediate degree exists. It was proved
  first, by a general construction whose table would be huge and is not written down.

### A smaller machine on a periodic background

"Weakly universal" machines are allowed a tape that is not blank far away, but filled with a fixed periodic pattern. The same relaxation makes
sense here. [This machine](challenge/machine_20x18_periodic.txt) has **20 states, 18 symbols and 150 instructions**. Its tape is
`... _ i _ i _ i` on the left and blank on the right, and the inputs are *all* the changes of this background on finitely many cells.

> The set of all these configurations from which the 20 × 18 machine halts is c.e., undecidable, and does not compute the halting problem
> (Lean, `machine20x18_periodic_intermediate`).

It is the 22 × 18 machine without two states: they only served to extend a ruler on the left, and the background now does this work.
A periodic background can also raise the degree: see the third line of the table above.

### The 16 × 12 machine

[This machine](leaderboard/programs/machine_16x12.txt) has **16 states and 12 symbols**. The set of all finite configurations from which it
halts is c.e., undecidable, and does not compute the halting problem (Lean, `machine16x12_intermediate`). It decides the same set `A` as
the 22 × 18 machine, so the degree of `A` is not proved again. What is new in the proof is that the table follows the definition of `A`, and
that every other configuration is sorted. The second part uses large finite sets of abstract configurations, generated by programs and
checked by the Lean kernel. The statement is in [`IntermediateMachine/M16x12/Table.lean`](IntermediateMachine/M16x12/Table.lean).

## What we would like to have reviewed

**Does [`IntermediateMachine/Statement.lean`](IntermediateMachine/Statement.lean) say what the sentence above says?**
Lean checks the proofs, not the definitions. That file is short, depends only on Mathlib, and contains every definition
used by the general theorems. For the 22 × 18 machine, add [`IntermediateMachine/M22x18/Table.lean`](IntermediateMachine/M22x18/Table.lean):
the table, and the statement `Intermediate (HaltSet M)`.
For the 20 × 18 machine, add [`IntermediateMachine/M20x18/Table.lean`](IntermediateMachine/M20x18/Table.lean): periodic backgrounds, the table,
and the statement `Intermediate (HaltSetP [0, 6] [] F)`.
For the set `A₃`, add [`IntermediateMachine/A3/Rows.lean`](IntermediateMachine/A3/Rows.lean) and the first 55 lines of
[`IntermediateMachine/A3/Machine.lean`](IntermediateMachine/A3/Machine.lean). For the 1,010-bit term, add
[`IntermediateMachine/A3/Term/Definitions.lean`](IntermediateMachine/A3/Term/Definitions.lean). No outside expert has read them yet.

## Theorems

| Name | Statement |
|---|---|
| `IntermediateMachine.machine22x18_intermediate` | the 22 × 18 machine has a halting set of intermediate degree |
| `IntermediateMachine.machine16x12_intermediate` | the 16 × 12 machine has a halting set of intermediate degree |
| `IntermediateMachine.machine187x2_intermediate` | the 187-state, **2-symbol** machine has a halting set of intermediate degree |
| `IntermediateMachine.machine134x3_intermediate` | the same for the 134-state, 3-symbol machine |
| `IntermediateMachine.machine77x4_intermediate` | the same for the 77-state, 4-symbol machine |
| `IntermediateMachine.machine189x2_unary_intermediate` | a 189-state, 2-symbol machine with a fixed start state: the set of the `N` such that it halts on `1^N` has intermediate degree |
| `IntermediateMachine.machine172x2_words_intermediate` | a 172-state, 2-symbol machine with a fixed start state: the set of the words over `{0, 1}` on which it halts has intermediate degree |
| `IntermediateMachine.machine172_separate_blank_intermediate` | the same 172 states with a separate blank symbol, which is never written |
| `IntermediateMachine.Blocks.intermediate_transfer` | if a machine passes the finite checks of a block code of `M`, and `M` has a halting set of intermediate degree, so does this machine |
| `IntermediateMachine.machine20x18_periodic_intermediate` | the 20 × 18 machine, on its periodic background, has a halting set of intermediate degree |
| `IntermediateMachine.machine22x18_cycles` | the set of the finite configurations from which the 22 × 18 machine enters a cycle has degree `0'` |
| `IntermediateMachine.intermediate_machine` | some Turing machine has a halting set of intermediate degree |
| `IntermediateMachine.machine_of_ce` | every c.e. set, neither empty nor full, is many-one equivalent to the halting problem of some Turing machine on all its configurations |
| `ExplicitSet.A_intermediate` | an explicit set `A`, defined in a few lines, is c.e. and of intermediate degree |
| `M22x18.Term.term_computes_A` | the 1,375-bit lambda term `A` computes the set `A` of the 22 × 18 machine on every input `0^n 1 0^k` |
| `A3.A₃_intermediate` | the set `A₃`, defined with programs in `S` and `K`, has intermediate degree |
| `A3.Term.term_computes_A₃` | the 1,010-bit lambda term `A3` computes `A₃` on every well-formed input |
| `A3.Term.term_halting_intermediate` | the halting set of the 1,010-bit term, on all finite bit strings, has intermediate degree |

They contain no `sorry` and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## What this is not

- **For the 22 × 18 table, only halting on finite tapes is intermediate**: see "The same table, three questions" above.
- **Not a proof about the other programs of the leaderboard**: each line gives its own status.
- **Not "natural" machines**: they were built for this purpose. They are not claimed to be the smallest.
- **Not a proof about the 323 × 2 machine** in `challenge/`, which is still on paper only. The 187 × 2 machine is a different one, and is proved.
- **Not a statement about the blank tape.** The input is an arbitrary configuration.
- **Not the first formal proof of the existence of intermediate degrees.** See for instance
  [friedberg-muchnik-lean](https://github.com/aaslyan/friedberg-muchnik-lean) and
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti) in Lean.

## Idea of the proof for the 22 × 18 machine

**What the machine computes.** The set `A` of the pairs `(n, m)` described in [`challenge/`](challenge/README.md): the numbers `n`
are read as programs of a small queue language, and program `n` may act only at a price smaller than `m`. The proof has three lemmas.

1. *The table follows the definition* (`Lemma1`): from every canonical start, the machine halts if and only if `(n, m)` is in `A`.
2. *Every configuration is sorted* (`Lemma2`): from any configuration at all, the machine halts, or loops, or walks for ever in one
   direction, or reaches a canonical start. A quantity that decreases at each step (`Rank`) forces the machine to a special
   moment, whatever the tape. Rubbish left far away on the tape is touched sooner or later, and then the machine halts (`Dirt`).
3. *Degrees* (`Degree`, `Universality`): `A` is c.e., undecidable, and does not compute the halting problem. The argument is the one
   below, but the price now only looks at programs of the queue language. So one must show that short texts of this language can
   halt exactly on any given c.e. set (`Universality`).

Lemmas 1 and 2 give the two reductions between `A` and the halting set (`Frame`).

**The 20 × 18 machine.** Away from the moments when the ruler is extended ("cuts"), it does exactly the same steps as the 22 × 18 machine, and
after a cut at the edge of the background the two tapes agree again. On a badly formed tape, a cut may happen inside the written part.
Each such cut uses up a cell for ever, so there are finitely many of them. After that the ruler is clean, and the arguments of
`Lemma1` and `Lemma2` apply.

**The machines with 2, 3 and 4 symbols.** They simulate the 16 × 12 machine: each of its symbols is coded by a block of 4, 3 or 2 cells. Unused entries and
similar states were then merged by a program. `Blocks` proves once and for all that two finite checks are enough: (1) started on the right side of any block, the small
machine does what one step of the 16 × 12 machine does; (2) started in any state, on any cell, it soon halts or reaches the start of such a step. Every block
stands for some symbol, so no tape is badly formed. The checks are done by the kernel of Lean. These machines use the mechanism of the 16 × 12 machine, not a new one.

## Idea of the proof for the general theorem

**The set `A`.** Programs are run with a time budget. The *price* of row `n` at time `t` is the last time, up to `t`, at which
some program `c < n` newly halted on some input `y < n^4`. The pair `(n, m)` is in `A` if at some time program `n` has halted
on its current price, and this price is at most `m`.

- `A` is undecidable: a program that knows its own number would halt on its own final price exactly when it should not.
- `A` does not compute the halting problem: `A` is computable from the high half of the digits of a random number similar to
  Chaitin's Omega, and one half does not compute the other. This follows Kučera's solution of Post's problem without the
  priority method (1986); the price plays the role of a cost function (Nies and others).

**The machine.** Each tape cell carries a set of marks: an origin, and one mark per register. The value of a register is the
distance from the origin to the first mark of that register on its right.

- The machine works in rounds. A round only contains bounded loops, so it ends whatever the registers contain.
- From any configuration at all, the machine halts, or searches for ever for a mark that is not there, or reaches the start of
  a round with all registers present. In the last case it halts if and only if the number in its input register is in the set.
- Which of the three happens first is found by a computable search. This gives the reduction from the halting set to the set.

The difficulty is that a badly formed tape must not allow any extra computation. A universal machine recognises `A` too, but
its full halting set is complete.

## Files

| File | Content |
|---|---|
| `challenge/` | the 22 × 18 and 20 × 18 tables, a 2-symbol version, a simulator, the rules (outside Lean) |
| `docs/` | the web page of the leaderboard |
| `leaderboard/` | the ranking of all models: programs, interpreters, script (outside Lean) |
| `Statement` | all definitions and the two statements about machines |
| `Main` | the final theorems |
| `Degree/SetA`, `ExplicitSet` | the set `A`: definition, c.e., undecidable |
| `Degree/Omega`, `OmegaCe`, `Halves` | the random number, and its two halves |
| `Degree/Price`, `Tail`, `Incomplete` | the price argument; `A` does not compute the halting problem |
| `Degree/Counting`, `ManyOne` | tools |
| `Machine/Programs`, `RegisterMachine` | register programs with bounded loops; rounds started from anything |
| `Machine/TapeTable` | the Turing machine table simulates the registers, also on badly formed tapes |
| `Machine/Rounds`, `FiniteTapes`, `Assembly` | halting from the start of a round; finite tapes; the two reductions |
| `H0/` | the 1,113-bit term `H0`: the set, the term, and the final theorem in `Term/Halting` |
| `A4/` | the 650-bit term `A4`: set, term, and the final theorem in `Term/Halting`; by gamer6969795 |
| `M22x18/Table`, `Main` | the 22 × 18 table and its statement; the final theorem |
| `M22x18/PeriodicLeft` | the tapes `...iiii # 0^n`: their halting problem is complete |
| `M22x18/CyclesStatement`, `Cycles` | the cycles of the 22 × 18 machine: statement and proof |
| `M16x12/Table`, `Main` | the 16 × 12 table and its statement; the final theorem |
| `M16x12/` (other files) | the proof for the 16 × 12 machine |
| `Blocks/` | block codes: the finite checks and the general transfer theorem (`Transfer`) |
| `FewSymbols/` | the 187 × 2, 134 × 3 and 77 × 4 tables, their checks, and the final theorems (`Main`) |
| `FixedStart/` | the machines with a fixed start state (189 and 172 states): tables, preamble, final theorems |
| `M20x18/Table`, `Main` | periodic backgrounds, the 20 × 18 table and its statement; the final theorem |
| `M20x18/Correspondence`, `Contact`, `Sorting`, `Reductions` | the proof for the 20 × 18 machine |
| `M22x18/SetA`, `QueueLanguage`, `PrimrecLanguage` | the queue language and the set `A` |
| `M22x18/HalfTapes`, `Ruler`, `Round`, `Run`, `Stage`, `Lemma1` | the table follows the definition, from the smallest parts to the whole |
| `M22x18/Rank`, `Dirt`, `Lemma2` | arbitrary configurations |
| `M22x18/Frame` | the two reductions, given the three lemmas |
| `M22x18/Stability`, `Undecidable`, `Watchers`, `Exceptional`, `Degree` | the degree of `A`, given universality |
| `M22x18/PhaseSystem`, `CyclicTag`, `Texts` | a text of the queue language simulates a "phase system" |
| `M22x18/Copies`, `Instructions`, `Loop`, `Numbering`, `Universality` | phase systems simulate register programs; universality |

Some names of lemmas and variables in `M22x18/` and `M20x18/` are French words.

## Build

    lake exe cache get
    lake build
    lake env lean Check.lean

    python3 challenge/check_table.py

The third command runs the 2-, 3- and 4-state busy beavers in the machine model (6, 21 and 107 steps) and the 22 × 18 machine on one
input (875,752 steps), then the 20 × 18 machine (875,297 steps), and prints the axioms. The last one checks that the 22 × 18, 20 × 18,
187 × 2, 134 × 3 and 77 × 4 tables in Lean, and the two tables with a fixed start state, are the published ones.

## Credits

- The files in [`IntermediateMachine/H0/KTrivial/Upstream/`](IntermediateMachine/H0/KTrivial/Upstream) (prefix-free complexity and the
  Kraft–Chaitin theorem) are copied from [formal-papers](https://github.com/google-deepmind/formal-papers) by Google DeepMind,
  Apache License 2.0; only their import lines are changed.
- The oracle computability layer comes from [friedberg-muchnik-lean](https://github.com/aaslyan/friedberg-muchnik-lean)
  (Apache-2.0), used as a dependency, unchanged.
- The Lean code and this text were written by an AI assistant (Claude), directed by the author of this repository,
  except the term `A4`, its Lean proof (`IntermediateMachine/A4/`) and its paper proof, which were submitted by gamer6969795.

## References

- R. M. Friedberg, *Two recursively enumerable sets of incomparable degrees of unsolvability*, PNAS 43 (1957).
- A. A. Muchnik, *On the unsolvability of the problem of reducibility in the theory of algorithms*, Dokl. Akad. Nauk SSSR 108 (1956).
- J. C. Shepherdson, *Machine configuration and word problems of given degree of unsolvability*, Z. Math. Logik Grundlagen Math. 11 (1965).
- A. Kučera, *An alternative, priority-free, solution to Post's problem*, MFCS 1986, LNCS 233.
- R. Downey, D. Hirschfeldt, A. Nies, F. Stephan, *Trivial reals*, Proc. 7th and 8th Asian Logic Conferences (2003).

## License

Apache License 2.0, see [LICENSE](LICENSE).
