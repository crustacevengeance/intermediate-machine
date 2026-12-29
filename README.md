# A Turing machine whose halting problem has intermediate degree, in Lean 4

This repository contains a Lean 4 proof (with Mathlib) of the following theorem.

> There is a Turing machine `M` such that the set of all finite configurations (any state, any finite tape, any head
> position) from which `M` halts is computably enumerable, undecidable, and does not compute the halting problem.

So the halting problem of `M` is strictly between "decidable" and "as hard as the halting problem".

**The result is classical.** Intermediate degrees are due to Friedberg (1957) and Muchnik (1956). Shepherdson (1965)
showed that every c.e. degree is the degree of the halting problem of some Turing machine on all its configurations.
No mathematical novelty is claimed.

**The challenge: how small can such a machine be?** H. Friedman asked this in 2003. The theorem above gives a machine that exists but is huge. We also propose
an explicit candidate with **22 states and 18 symbols**, and we invite you to find smaller ones: see [`challenge/`](challenge/README.md).

| | Machine of the theorem | 22 × 18 candidate |
|---|---|---|
| Transition table | not written, huge | written: [`challenge/machine_22x18.txt`](challenge/machine_22x18.txt) |
| Proof | complete, in Lean | **on paper only, not in Lean, not reviewed by an outside expert** |

### Two different machines

Compare two statements about prime numbers: "there is a prime number with more than 100 digits", and "this number, written here,
is prime". The first can be proved without writing any such number. It says nothing about the second.

- **The machine of the Lean theorem** is of the first kind. Lean proves that a Turing machine of intermediate degree exists. The
  proof describes how to build one, but its table would be huge and we have not written it down.
- **The 22 × 18 machine** is of the second kind. It is small and explicit, and you can run it. We believe that its halting problem
  is also intermediate, but the proof is only on paper and no outside expert has checked it. **The Lean theorem does not cover it.**

## What we would like to have reviewed

**Does [`IntermediateMachine/Statement.lean`](IntermediateMachine/Statement.lean) say what the sentence above says?**
Lean checks the proofs, not the definitions. That file is short, depends only on Mathlib, and contains every definition
used by the theorems. No outside expert has read it yet.

## Theorems

| Name | Statement |
|---|---|
| `IntermediateMachine.intermediate_machine` | some Turing machine has a halting set of intermediate degree |
| `IntermediateMachine.machine_of_ce` | every c.e. set, neither empty nor full, is many-one equivalent to the halting problem of some Turing machine on all its configurations |
| `ExplicitSet.A_intermediate` | an explicit set `A`, defined in a few lines, is c.e. and of intermediate degree |

They contain no `sorry` and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## What this is not

- **Not a proof about the 22 × 18 machine**: see "Two different machines" above.
- **Not a statement about the blank tape.** The input is an arbitrary configuration.
- **Not the first formal proof of the existence of intermediate degrees.** See for instance
  [friedberg-muchnik-lean](https://github.com/aaslyan/friedberg-muchnik-lean) and
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti) in Lean.

## Idea of the proof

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
| `challenge/` | the 22 × 18 candidate, a 2-symbol version, a simulator, the rules (outside Lean) |
| `Statement` | all definitions and the two statements about machines |
| `Main` | the final theorems |
| `Degree/SetA`, `ExplicitSet` | the set `A`: definition, c.e., undecidable |
| `Degree/Omega`, `OmegaCe`, `Halves` | the random number, and its two halves |
| `Degree/Price`, `Tail`, `Incomplete` | the price argument; `A` does not compute the halting problem |
| `Degree/Counting`, `ManyOne` | tools |
| `Machine/Programs`, `RegisterMachine` | register programs with bounded loops; rounds started from anything |
| `Machine/TapeTable` | the Turing machine table simulates the registers, also on badly formed tapes |
| `Machine/Rounds`, `FiniteTapes`, `Assembly` | halting from the start of a round; finite tapes; the two reductions |

## Build

    lake exe cache get
    lake build
    lake env lean Check.lean

The last command runs the 2-, 3- and 4-state busy beavers in the machine model (6, 21 and 107 steps) and prints the axioms.

## Credits

- The oracle computability layer comes from [friedberg-muchnik-lean](https://github.com/aaslyan/friedberg-muchnik-lean)
  (Apache-2.0), used as a dependency, unchanged.
- The Lean code and this text were written by an AI assistant (Claude), directed by the author of this repository.

## References

- R. M. Friedberg, *Two recursively enumerable sets of incomparable degrees of unsolvability*, PNAS 43 (1957).
- A. A. Muchnik, *On the unsolvability of the problem of reducibility in the theory of algorithms*, Dokl. Akad. Nauk SSSR 108 (1956).
- J. C. Shepherdson, *Machine configuration and word problems of given degree of unsolvability*, Z. Math. Logik Grundlagen Math. 11 (1965).
- A. Kučera, *An alternative, priority-free, solution to Post's problem*, MFCS 1986, LNCS 233.

## License

Apache License 2.0, see [LICENSE](LICENSE).
