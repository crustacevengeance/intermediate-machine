# Leaderboard: how the sizes are measured

    python3 leaderboard/score.py

recomputes the totals of [the leaderboard](https://crustacevengeance.github.io/intermediate-machine/). This is a proposal, not a standard. Comments are welcome.

## The score

A **model of computation** is a set of programs `P`, a set of inputs `I`, and an event `R(p, x)` that can be recognised when it happens.
The set studied is `H(p) = { x in I : R(p, x) }`. The model fixes `I`. Everything chosen by the author belongs to `p`: for instance, the periodic
background of a tape is part of the program.

> total(p) = |C| + |p|

- `C` is an **interpreter** of the model, written in a universal language `U`. Every model pays for its interpreter, `U` included.
- `|p|` is the length of `p` **as the interpreter reads it**: for a Turing machine, the table with 5-bit names; for a lambda term, the term itself.
  `score.py` also prints `D(p)`, the size after compression by a code fixed in advance (adaptive arithmetic coding, KT rule). `D(p)` is **not**
  counted: no interpreter reads that code. An earlier version of this table counted it, so its totals did not correspond to existing programs.

`U` must be optimal in the sense of Kolmogorov, and read its data as raw bits. Many languages satisfy this, and their scores differ
by constants of several hundred bits. So we use two:

| | `U1`: binary lambda calculus | `U2`: small imperative language |
|---|---|---|
| interpreter of Turing machines | 947 bits | 672 bits |
| interpreter of Turing machines on a periodic background | 1002 bits | 980 bits |
| interpreter of binary lambda calculus | 220 bits | 916 bits |

Binary lambda calculus and the idea of its short self-interpreter are due to J. Tromp.

## Weak points

1. **The encoding of a table is not compressed.** A shorter total is possible with a decoder for a compressed code, but the decoders tried so far
   are longer than what they save.
2. The interpreters are tested, not proved, and surely not the shortest. They read names of 5 bits, so the lines 77 × 4, 134 × 3, 187 × 2 and 323 × 2 are approximate: they count names of 7, 8, 8 and 9 bits.
3. `U2` was invented for this table. A language that already exists would be more neutral.
4. These totals are not the Kolmogorov complexity of the set, which cannot be computed.
5. The models are not equally hard. For Turing machines, the author must control all badly formed tapes. For lambda terms, almost every bit
   string is a well-formed input. The lambda terms do not receive arbitrary lambda terms: with these inputs no degree would be intermediate
   (see [`challenge/`](../challenge/README.md)).

## The programs

**`A`** (1,375 bits, input `0^n 1 0^k`). The set `A` of the 22 × 18 machine, for the pair `(n, k+1)`. Its degree is proved in Lean. That the
term computes the set is also [proved in Lean](../IntermediateMachine/M22x18/Term/Main.lean), on every input of the form `0^n 1 0^k`.
The theorem does not cover the other bit strings.

**`A4`** (650 bits, [file](programs/A4.blc), by gamer6969795). The mechanism is that of `A3` (Kučera 1986); the program language, the watched set and the term
are new. Programs are binary trees over one combinator `X`: `0` is `X`, `1 t u` is `(t u)`, and `X x = (x K') S'`, evaluated by value; each reduction of `S'` is
one tick. The input is the text of a tree `n`, then `m` bits. Row `n` watches all the trees of depth at most `|n|`, each started on `X`. Each time one of them
stops, at tick `c`, `n` is restarted on the numeral `c`, where `0` is `X` and `c + 1` is `\x. x c`. The pair `(n, m)` is accepted if `n` stops and its last restart
was before tick `m`. That the halting set over **all** finite bit strings
has intermediate degree is [proved in Lean](../IntermediateMachine/A4/Term/Halting.lean) by the author, with the same definitions as for `A3`; there is also a
[proof on paper](proofs/A4.md). Our check: the Lean files compile, with the axioms `propext`, `Classical.choice` and `Quot.sound` only, `leanchecker` accepts
them, and the string in the theorem is the file `A4.blc`. We also compared the term with a separate simulator, on all inputs of at most 8 bits with `|n| <= 5`,
and variants whose watched depth is fixed at 2, 3 or 4 on 10,700 longer random inputs. No disagreement. The test script `run_tests.sh` that the paper proof
mentions is not in this repository.

**`A3`** (1,010 bits). Programs are terms in `S` and `K`: `00` is `S`, `01` is `K`, `1 t u` is an application, and a word is continued by zeros for ever.
They are run by a machine that counts the reductions of `S`. A program stops when a combinator lacks arguments. The input codes a word `n` (each bit
`b` written `1b`, in reverse order), then `0`, then `m` bits. Row `n` watches all the programs of length `2^|n|`, started without argument. Each time one
of them stops, `n` is restarted on the next numeral: `s_0 x = x`, `s_{j+1} x = x s_j`, and applying a numeral costs no step. The pair `(n, m)` is accepted
if `n` stops at a moment when no watched program has stopped after time `m`. The proof follows Kučera (1986), like the proof for `A`.
That this set has intermediate degree is [proved in Lean](../IntermediateMachine/A3/Main.lean), without hypothesis. That this term computes the set is
also [proved in Lean](../IntermediateMachine/A3/Term/Main.lean), for every input of the form described above. Finally, the halting set of the term over **all** finite bit strings
[has intermediate degree](../IntermediateMachine/A3/Term/Halting.lean): on the strings without the separating `0` the term always stops.

**`A2`** (1,031 bits, [file](programs/A2.blc)). The same set with lambda terms as programs. `A3` replaced it in the leaderboard; its totals would be 1,251 and 1,947.

**`H0`** (1,113 bits, same input). Programs are terms in `S`, `K` and a symbol that reads bits. A program `p` may choose a number only if the measure of the
programs that stop after this number is smaller than `4^-|p|`. The set is K-trivial and not computable, so its degree is intermediate
(Downey, Hirschfeldt, Nies, Stephan 2003). That the halting set of the term over all finite bit strings has intermediate degree is
[proved in Lean](../IntermediateMachine/H0/Term/Halting.lean), by a direct argument on an uneven split of Omega. The set computed by the term is also
[proved K-trivial in Lean](../IntermediateMachine/H0/KTrivial/Main.lean); the halting set of the term has the same Turing degree.
An earlier version tested the cost too early, and its set was complete.

**`High`** (2,807 bits, [file](programs/High.blc)). Another kind of intermediate set: it is *high*, so its longest halting time eventually exceeds every computable function,
and it still does not compute the halting problem. The construction is an infinite-injury thickness lemma (Shoenfield, Sacks) run on `S`, `K` programs. That the set is high and incomplete is
[proved on paper](proofs/High.md). That the term computes the set on all finite bit strings is tested, not proved.

**16 × 12** and **20 × 12**. They compute a set of the same kind as the 22 × 18 machine, with fewer precautions on badly formed tapes. For the
16 × 12 machine the halting set on all finite configurations is [proved in Lean](../IntermediateMachine/M16x12/Main.lean) to have intermediate
degree. The 20 × 12 machine is not proved.

**187 × 2**, **134 × 3** and **77 × 4**. They simulate the 16 × 12 machine with blocks of 4, 3 and 2 cells. For each of them the halting set on all finite configurations is
[proved in Lean](../IntermediateMachine/FewSymbols/Main.lean) to have intermediate degree. They are larger than the 16 × 12 machine in bits; their interest is the small number of symbols.

**27 × 19**. The first version of the 22 × 18 machine, before some states and symbols were merged.

## Adding a program

Use [the submission form](https://github.com/crustacevengeance/intermediate-machine/issues/new?template=submission.yml).

Give the model (`P`, `I`, `R`), the program in full, the authors (mechanism, program, proof, AI models: all in one cell), and an honest status: proved in Lean, proved on paper, not proved but probable, or
candidate with a percentage, even a small one. For a new model, also give an interpreter, or ask for help to write one.
