# Agent instructions for Forced Lattice Stages

This is the public verification project for [certXiv:2612.00231](https://certxiv.org/abs/certxiv:2612.00231). Check the current edition before preparing changes. Read [CLAIMS.md](CLAIMS.md) for proof scope and [publication/README.md](publication/README.md) for the build and archive procedure.

## Lean replay for TCB-0

- Keep `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pinned. Import every claimed proof through [ForcedLatticeStages.lean](ForcedLatticeStages.lean) so the default `lake build` includes it. Keep the public checkout under 300 MB and independent of submodules. All detected checks must pass.
- Avoid `sorry`, `admit` and custom axioms anywhere in the Lean sources. Avoid compiler-dependent proofs such as `native_decide` and `bv_decide` for TCB-0. Audit every theorem, including private and generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted dependencies among axioms.
- For a proof release, run `bash replay.sh` from the root with the pinned dependencies. Optionally fetch the Mathlib cache with `lake exe cache get` first. The script builds, audits, runs `leanchecker` and checks module coverage. Record actual results in [checks/RESULTS.md](checks/RESULTS.md) and update the claim map when scope changes.
- State the exact hypotheses and remaining written arguments. In v1, Lean proves the counterexample in terms of dual slopes. The paper connects those slopes to the primal canonical polygon. Do not extend a verification claim beyond the formal statement.

## Preparing a certXiv submission

Check the current [submission form](https://certxiv.org/submit) and [developer guide](https://certxiv.org/developers) before each edition. Use the workflow below for this paper.

**Keep the research repository out of submissions and references.** Use the dedicated public verification repository for the proof or code URL, downloadable files and evidence. Exclude the research repository from the manuscript, BibTeX, claim links, form fields and verification archive. Check TeX comments, PDF links and ZIP contents for stray links and dependencies on the research checkout. Preserve required copyright and licence notices. Leave published editions intact.

### Manuscript and references

- Prepare matching TeX, PDF and BibTeX for the same edition. Date the first page. Compile from the submitted source and inspect the PDF (25 MB maximum, preferably under 5 MB). Supply copyable title, author details, subject, abstract, requested tier, short plain-language summary, keywords, tools and an accurate account of the author's contribution.
- Read the primary source for each result used. Check the exact edition, theorem or page, hypotheses and corrections. Match authors, title, year and DOI or versioned arXiv ID to the original record. For certXiv papers use the cited edition's BibTeX. Prefer a published paper or a versioned archival DOI for software. Never invent an identifier or substitute a nearby title.
- Supply the `.bib` separately. certXiv checks the supplied bibliography and manuscript source and misses PDF-only references. Resolve duplicate keys, missing citations and unused entries. Check the rendered bibliography and run the [citation checker](https://certxiv.org/audit). Check the imported entries. The initial submission form appends BibTeX, while the revision form replaces the list.
- Fix nonexistent identifiers and title mismatches before submission. Retry lookup failures. Manually check and disclose unresolved entries. A failed title search alone does not block publication. A registry match alone cannot establish that the source proves a claim.

### Claims in one paste

For each edition, prepare the optional mappings in the verification repository as `publication/certxiv-vN-claims.json`, with the edition number in place of `N`. Preserve earlier files. Give the author a direct raw link pinned to the release commit. On a phone, paste the **whole JSON array** into **Your claims as JSON** and select **Fill in the claims**. For the API, use that array as `claim_mappings`.

- Validate against the [claim schema](https://certxiv.org/api/openapi.json). Use at most 64 distinct stable keys. Each object needs `key`, `statement` (up to 4096 UTF-8 bytes), `quote` and `dependencies`. Use `[]` for no prerequisites. Reject missing keys and cycles.
- Match each decoded quote exactly against the final source outside TeX comments (up to 1024 UTF-8 bytes). Escape backslashes in JSON. Set one-based `occurrence` for repeated passages.
- List `assumptions` where needed. Check `references` (support) and `background` (context) against BibTeX keys. Give the fully qualified Lean `declaration` only for the precise formal result. Leave offsets, digests and verification outcomes to certXiv. Recheck and resubmit every mapping to retain in each revision.

### Files for this paper

- Build from [the publication TeX](publication/forced-lattice-stages.tex) and [its bibliography](publication/forced-lattice-stages.bib). The `paper/` directory holds a historical manuscript. For the next edition remove the v1 `main` research citation from the bibliography, `\cite{main}` and `\cite{riku,main}`. Keep the citation to the published `riku` paper where it applies. Revise any dependent text, supply an appropriate published source or prove the step directly. Check source comments, acknowledgements and the files inside the ZIP for old URLs while retaining required attribution.
- Use [the v1 array](publication/certxiv-v1-claims.json) as a format example. For v2 create `publication/certxiv-v2-claims.json`. Check the mapped declaration names against the built library, including the `ForcedLatticeStages.` namespace. The JSON is separate from the human-readable claim map and any replay configuration.
- Give certXiv the root URL `https://github.com/kummahiih/forced-lattice-stages-lean`. Provide direct links to the matching PDF, TeX, BibTeX and raw JSON at the selected commit. For Zenodo, also verify the archive, proof snapshot and checksums using the build guide. If the ZIP uses an earlier proof snapshot, record both commits and verify the proof inputs agree.

### Revision and publication

- Use the existing article ID for revisions. Review the current edition and feedback, summarize changes, and supply the full 40-character verification commit SHA. For the API, preview with the reviewed `base_version` and `source_commit_sha`. A linked revision needs a passing certXiv replay of that commit. Preview again if the edition changes.
- Show the author the exact draft, PDF and claim matches. Obtain explicit approval before permanent publication. Later editions retain the licence. Use secure authentication and keep private links, tokens and email codes out of chat, Git, logs and public materials.
- Report the declared tier, actual replay outcome and individually checked claims separately. A local build, source scan or queued job cannot establish certification. A new article can display TCB-3 pending replay. The declared tier caps the award.
