# Rainbow subdivided stars at a sharp average-degree threshold

thriller1982 · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)

Let T(r,a) be the tree formed by r length-two legs and a single-edge legs meeting only at their root, where r ≥ 1 and a ≥ 0. Write k = 2r+a. Every proper edge coloring of a nonempty finite simple graph containing neither a triangle nor an ordinary K₂,₃ contains a rainbow T(r,a) if its average degree is strictly greater than k−1.

For every n ≥ 1, the relative rainbow extremal number in Qₙ is min(n,k−1)·2^(n−1); for n = 0 it is zero. The upper bound allows arbitrary proper edge coloring and arbitrary deletion of vertices and edges. The attaining coordinate-matching construction was already known. The upper bound covers an infinite family, notably a = 0 and r ≥ 3. This settles the T(r,a) subfamily of [Crawford–King–Spiro, Conjecture 2](https://arxiv.org/html/2502.00135v1), not the all-trees conjecture.

[English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [Review](REVIEW.md) · [Literature audit](LITERATURE-AUDIT.md) · [Build results](BUILD-RESULTS.md)

## Cite

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24921130.svg)](https://doi.org/10.5281/zenodo.24921130)

thriller1982 (2026), _Rainbow subdivided stars at a sharp average-degree threshold_, version 1.0.0. [GitHub release](https://github.com/thriller1982/cube-rainbow-trees/releases/tag/v1.0.0) · [Zenodo version DOI](https://doi.org/10.5281/zenodo.24921130).

Main Lean declarations: `Spider.rainbow_subdivided_star`, `Spider.Cube.exact_extremal`, `Spider.Cube.exact_zero`.

## Reproduce

This branch pins Lean 4.35.0-rc2 and uses only Lean core. From the repository
root in PowerShell 7 with the pinned toolchain available:

```powershell
./verify.ps1 -Clean
python -B ./independent_check.py
```

The first command compiles sequentially from an empty private cache and checks
the proof and audit source hashes, imports, and 40 declaration axiom reports.
The Python check independently enumerates bounded test cases. The model
allows ordinary non-induced and nonspanning cube subgraphs.

Palomar compares the three declarations above using the self-contained
Challenge.lean, the proofs exported by Solution.lean, and the settings in
comparator.json and formalization.yaml. Keep the model at the start of
Challenge.lean identical to Lean/StatementModel.lean. The verification script
checks this agreement. The Palomar GitHub Actions workflow
runs mechanical preflight against the exact branch commit. BUILD-RESULTS.md
records the original v1.0.0 release audit.

For TeX rebuilds, use `paper/build-offline.ps1` with preinstalled MiKTeX XeLaTeX, xeCJK, SimSun and SimHei. The script disables fetching missing packages and writes to a new run directory. The checked PDFs are included so TeX is not required for the proof checks.

## Scope and license

The novelty claim is bounded by the literature search, not proof of global priority. See the audit for prior coverage, including Halfpap's one-leg case and Crawford–King–Spiro's four-edge path and many-leaf cases. MIT code; CC BY 4.0 manuscripts and documents. The papers disclose AI assistance and distinguish kernel verification from the independent literature and layout reviews.
