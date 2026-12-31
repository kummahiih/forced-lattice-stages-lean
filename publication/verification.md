# Which canonical lattice stages are forced by coordinate observations?

## Lean verification supplement

This archive accompanies the research paper of 31 December 2026. The proof inputs are unchanged from [kummahiih/forced-lattice-stages-lean at 9e969aee7217](https://github.com/kummahiih/forced-lattice-stages-lean/tree/9e969aee7217c99bfa7f1e91e88b7c9c2969326e). The package replaces the repository overview with these instructions. Its [claim map](CLAIMS.md) points to the archived reference manuscript online. The publication PDF, TeX and bibliography are separate deposit files.

### Check the archive

Extract the ZIP and open a terminal in the directory containing this file. To verify the extracted files on Linux run

```sh
sha256sum -c SHA256SUMS
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The checksum list covers all other files in this directory and its subdirectories.

### Reproduce the proofs

Use Bash, Git and [elan](https://github.com/leanprover/elan). The first run needs network access to the pinned Lean and Mathlib dependencies unless already cached. The archive includes the proof sources, build configuration, dependency lock, audit, replay script and report. It excludes compilers, downloaded dependencies, compiled files and caches.

```sh
lake exe cache get
bash replay.sh
```

The first command is optional. It retrieves compiled Mathlib dependencies to shorten the build. The second runs the Lean build, audits the axioms of every project theorem and replays all project modules with Lean's kernel checker. It also checks that the set of imported and replayed modules agrees with the source tree. The expected result is 37 modules and 618 theorem declarations, counting private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Scope

Read [the verification map](CLAIMS.md) and [the local replay report](checks/RESULTS.md). The main example is [Example.noncyclic_counterexample](ForcedLatticeStages/Counterexample.lean). It gives a strict failure of independent optimization in dimension 252. [NumericalGaps.lean](ForcedLatticeStages/NumericalGaps.lean) gives the attained gaps for the stated parameter range. These results use the dual convention for the last slope. The comparison with the primal canonical polygon, parts of the general compression theorem and other steps listed in the map remain informal. This is a local verification supplement and carries no certXiv certification.

The Lean project is distributed under the [MIT license](LICENSE).
