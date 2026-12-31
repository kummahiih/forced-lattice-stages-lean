# Which canonical lattice stages are forced by coordinate observations?

**Publication package · 31 December 2026**

## Files for deposit

| File | Purpose |
| --- | --- |
| [forced-lattice-stages.pdf](forced-lattice-stages.pdf) | The 24-page paper, including the scope of the Lean proofs on page 23 |
| [forced-lattice-stages.tex](forced-lattice-stages.tex) | LaTeX source with both illustrations drawn in TeX |
| [forced-lattice-stages.bib](forced-lattice-stages.bib) | BibTeX database for all 16 cited works |
| [forced-lattice-stages-verification.zip](forced-lattice-stages-verification.zip) | Extractable Lean project, proof sources, dependency pins, claim map, local replay report and internal checksums |
| [LICENSE-paper.txt](LICENSE-paper.txt) | MIT license and copyright notice for the source manuscript |
| [SHA256SUMS](SHA256SUMS) | Integrity checks for the five files above |

The [reference manuscript](../paper/Forced-stages.pdf) is preserved separately. The publication version adds an abstract, a linked reading guide, the Lean verification record and a BibTeX bibliography. The theorem numbers and mathematical arguments follow the reference manuscript.

## Suggested repository description

This paper characterizes which coordinate subspaces occur as canonical stages of every Euclidean lattice consistent with a given table of labeled coordinate indices. The compatibility criterion matches arrangements of subgroups across a coordinate cut. A cyclic common subgroup permits independent optimization. An explicit family with a two-dimensional common group over a prime field gives different answers to the joint and independent tests. The paper derives sharp thresholds, provides a counterexample in dimension 252 and relates the index data to excess entropy. The supplement supplies a partial Lean formalization, including the counterexample in terms of real slopes.

**Keywords** include Euclidean lattices, Harder–Narasimhan filtrations, identifiability, finite abelian groups, matroid representations and excess entropy.

## Check and rebuild

From this directory, check the deposit files with `sha256sum -c SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`. To rebuild the PDF, copy just the TeX and BibTeX files into a clean directory and run the following there with TeX Live, pdfLaTeX and BibTeX.

```sh
export SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -no-shell-escape -halt-on-error forced-lattice-stages.tex
bibtex forced-lattice-stages
pdflatex -no-shell-escape -halt-on-error forced-lattice-stages.tex
pdflatex -no-shell-escape -halt-on-error forced-lattice-stages.tex
```

The build uses standard LaTeX packages, the Palatino and Helvetica families, Latin Modern typewriter and the standard `abbrv` bibliography style. The supplied PDF has embedded fonts. Other toolchain or font versions can produce a different binary.

The proof source revision is [9e969aee7217c99bfa7f1e91e88b7c9c2969326e](https://github.com/kummahiih/forced-lattice-stages-lean/tree/9e969aee7217c99bfa7f1e91e88b7c9c2969326e). Extract the ZIP and open the directory containing `replay.sh`. The [archive instructions](verification.md) describe dependency installation and replay. Use `bash replay.sh` to build and check the proofs. The ZIP does not include the Lean compiler or Mathlib cache.

To reconstruct the ZIP in this checkout, run `python3 package.py` in the publication directory. The script checks the inputs against the recorded proof snapshot, substitutes the archive instructions for the project overview, and points the claim map to the original paper online. It verifies all ZIP entries after writing. The ZIP includes the Lean project's [MIT license](../LICENSE).

The [claim map](../CLAIMS.md) describes the remaining informal arguments. In particular, the general identification of the dual slope criterion with the primal polygon still requires a proof in Lean. The included replay is local and carries no official certXiv certification.
