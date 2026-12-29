# Challenge: a small Turing machine of intermediate degree

**Find a Turing machine, as small as possible, whose halting problem is undecidable but strictly easier than the halting problem
of Turing machines.**

This challenge is not new. Harvey Friedman posed it on the FOM mailing list on 24 May 2003: "CHALLENGE. Write down the smallest sized
TM you can whose acceptance set is an r.e. set of intermediate degree." He also conjectured that no machine with at most 10 symbols
and 10 states has this property. In 1999, on the same list, J. Shipman had guessed that "it can be done with a few hundred
quadruples". Friedman counts quadruples and fixed starts; the rules below use the busy beaver format and all configurations.
We found no earlier written-out machine, but our search was limited: please tell us if you know one.

## Rules

1. The machine is written out: `n` states, `k` symbols, one two-way tape, moves L/R. An undefined entry means halt.
2. The input is *any* configuration: any state, any head position, any tape with finitely many non-blank cells. Let `H(M)` be
   the set of the configurations from which `M` halts. The author of a machine does not choose which inputs count.
3. To prove: `H(M)` is not computable, and `H(M)` does not compute the halting problem.
4. Smaller means fewer states or fewer symbols. The records form a frontier in `(n, k)`, as for busy beavers.

Rule 2 is what makes it hard. With a chosen encoding of the inputs, any universal machine contains sets of every c.e. degree.

A weaker target is also interesting: undecidable but not many-one complete. P. Michel asked in 1993 (section 7.4 of his paper)
whether this happens for 2 symbols and `k` states with `4 <= k <= 23`, for inputs written as finite words.

## Current candidate

| Machine | States × symbols | Defined entries | Status |
|---|---|---|---|
| [`machine_22x18.txt`](machine_22x18.txt) | 22 × 18 | 152 of 396 | proof on paper, checked in part by our own programs; **not in Lean, no outside review** |
| [`machine_323x2.txt`](machine_323x2.txt) | 323 × 2 | 531 of 646 | the same machine, each symbol coded by 5 binary cells; same status |

Until someone has reviewed the proof, please call it a candidate. It was built for this purpose; it is not a "natural" machine, and
it is certainly not optimal.

**What it does.** The tape codes two numbers `(n, m)`. The binary numeral of `n` is read as a program of a small language close
to cyclic tag systems. At stage `t = 1, 2, 3, ...`:

1. it runs, for `t` rounds, all programs `x` with `n < x < 2^n`. Let `P` be the longest halting time seen, and `S` a number
   computed from the programs that have halted (the total number of cells they deleted);
2. it runs program `n` on the input `S`, for `t` rounds;
3. if program `n` halts, the machine halts if `P < m`, and enters a loop if not. Otherwise it goes to stage `t + 1`.

The idea is Kučera's priority-free solution of Post's problem (1986). `P` is a price that must be paid to act late.

**Only halting is claimed to be intermediate.** Knowing whether this machine ends in a *loop* is as hard as the halting problem.
Sutner (2009) makes a similar remark about priority constructions: the set is intermediate, the whole computation is not.

**Try it** (a few seconds):

    python3 simulate.py

For `n = 4` the 22 × 18 machine loops for `m = 2, 3`, and halts for `m = 4` after 875,752 steps. The 2-symbol version does the
same, with 4,755,575 steps.

## Comparing sizes across models

There is no exact exchange rate between models. Two numbers help.

- **An explicit translation** gives an upper bound in the other model: 22 × 18 becomes 323 × 2 here.
- **Description length** counts bits. A table with `n` states, `k` symbols and `d` defined entries is one of
  `C(nk, d) * (2nk)^d` tables, so it takes `log2 C(nk, d) + d log2(2nk)` bits (states and symbols are not renamed).

| Machine | Bits |
|---|---|
| 22 × 18, 152 entries | about 1,840 |
| 323 × 2, 531 entries | about 5,920 |

A 2-symbol machine with about 106 states already has 1,840 bits of room. This is a count, not a theorem: it suggests that 323 can be
improved a lot, but it does not produce a machine. In binary lambda calculus the size of a program is directly its number of bits.

## What is known about small machines

Halting from every finite configuration is decidable for one state, for one symbol, and for 2 × 2, 3 × 2 and 2 × 3 (states ×
symbols). So a record must lie outside these classes. References: Herman 1968; Pavlotskaya 1973 and 1978; for 2 × 3, the Lean
project [utmost](https://github.com/a9lim/utmost).
