# Forced lattice stages in Lean

Lean 4 proofs for [Which canonical lattice stages are forced by coordinate observations?](publication/forced-lattice-stages.pdf)

[Publication package](publication/README.md) · [PDF](publication/forced-lattice-stages.pdf) · [TeX](publication/forced-lattice-stages.tex) · [BibTeX](publication/forced-lattice-stages.bib) · [Lean verification ZIP](publication/forced-lattice-stages-verification.zip)

**The two worst sides can be incompatible.** In dimension 252 there is a labeled table for which every compatible lattice passes the strict slope test. Choosing the left and right sides from different compatible lattices can make the same test fail. The proof quantifies over the entire family of lattices and all positive ranks.

Start with [the statement in Lean](ForcedLatticeStages/Counterexample.lean), [the exact gap values](ForcedLatticeStages/NumericalGaps.lean) or [the verification map](CLAIMS.md). This is a partial formalization targeting [certXiv TCB-0](https://certxiv.org/submit). Local kernel replay covers the Lean declarations. The paper includes additional mathematical arguments, and no certXiv certification is claimed here.

## What is observed

A full-rank integer lattice is an additive subgroup of the integer grid with finitely many cosets. Its **index** is the number of those cosets. For each labeled set of coordinates the observer knows the index of the lattice restricted to those coordinates inside the corresponding grid. The labels matter.

Split the coordinates into two sets. The **section** consists of lattice vectors zero on the right, with those zeros removed. The **projection** keeps the right entries of all lattice vectors. For independent rows the **slope** is the base-two logarithm of their Euclidean volume divided by their number. The first slope is the minimum over all nonempty independent families. We compute the last slope by negating the first slope of the dual lattice.

For a proposed stage the paper compares the last slope of the section with the first slope of the projection. Strict inequality in that order is the test. The ordinary geometric theorem identifying this test with a corner of the primal canonical polygon remains a separate proof obligation here.

## What Lean proves

* [Gluing](ForcedLatticeStages/Forcing.lean) identifies precisely which pairs of actual subgroups can occur together. One isomorphism of the two common subgroups must respect every mixed reading simultaneously.
* [The extremum theorem](ForcedLatticeStages/Extrema.lean) computes the least gap over compatible records. If every shared group is cyclic, the two sides can be taken from any two realizations. Squarefree observed order suffices.
* [The counterexample](ForcedLatticeStages/Counterexample.lean) uses four lines over a prime field. The readings tie their labels together across the cut, while the two sides prefer different pairings. Each preference can occur on its own.

For the four-line table, each side has $9q$ coordinates. For every prime $p\ge5$ and integer $q\ge1$ the following statements hold.

| Which pairs must pass? | Exact condition |
| --- | --- |
| The section and projection of each single compatible lattice | $p^4 < 1260q^4$ |
| Every section paired with every projection independently | $p^4 < 1225q^4$ |

At $p=83$ and $q=14$, the fourth power $83^4$ lies strictly between the two bounds. When $24q\le p^2$ the difference between the two minimum gaps is exactly $\tfrac14\log_2(36/35)$ bits. [The proof map](CLAIMS.md) explains how actual integer matrices enter these calculations.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and run these commands from the repository root in a Bash shell.

```sh
lake exe cache get
./replay.sh
```

The cache command is optional and downloads prebuilt Mathlib dependencies. The [toolchain](lean-toolchain), [direct dependency](lakefile.toml) and [resolved revisions](lake-manifest.json) are pinned. The root target also builds with `lake build` alone.

[The replay script](replay.sh) builds the library, runs [an axiom audit](checks/Audit.lean) and invokes `lake env leanchecker -v ForcedLatticeStages`. It compares both module lists with the Lean source files on disk. An unimported proof file fails the check. The audit includes private and generated theorem declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The project requires no remote prover or external proof certificate.

See [the local replay report](checks/RESULTS.md) for what was run and [the original paper source](paper/Forced-stages.tex) for the informal arguments. The files in `paper/` reproduce the [reference manuscript](https://github.com/kummahiih/python-lattice-filtration-equations/tree/47b4e1263645c4952069a193ac42fea584c720fb/paper/forced-stages) byte for byte. The verification map records subsequent proof work.

## License

[MIT](LICENSE).
