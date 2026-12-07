# Build and verification results

Date: 2026-12-07. Host: Windows x86-64, PowerShell 7, Lean 4.14.0 (410fab728470).

| Check | Result |
| --- | --- |
| Frozen Lean sources | 22/22 SHA-256; 13 shared dependencies matched byte-for-byte across the two previously checked source snapshots |
| Clean kernel run | 20 modules compiled, 2 audit files checked, all exit codes 0 using `--trust=0 -j1 -M256` |
| Import and forbidden construct scans | Passed; only Init and project modules |
| Per-declaration axiom reports | 40/40; allowed subset of propext, Classical.choice, Quot.sound |
| Independent bounded enumeration | 928 strict-density embeddings, 48 attaining witnesses with no rainbow tree |
| Independent test coverage | 148 nonspanning hosts, 165 noninduced hosts, 180 recolored hosts, among 270 seeded hosts |
| English PDF | Two fresh XeLaTeX passes; 6/6 pages reviewed |
| Chinese PDF | Two fresh XeLaTeX passes; 5/5 pages reviewed |
| PDF metadata and fonts | Both Author fields are thriller1982, both visible ORCID lines match; all fonts embedded |

The Chinese build reports three package warnings that the 2026/06/01 format release was requested but the installed LaTeX format is 2025-11-01. Both passes returned zero. No missing-glyph, overfull-box, or unresolved-reference warning; formulas, Chinese text, links, citations, margins and page numbers were inspected on the final renders. No claim is made of a second OS build.

The finite search uses independent injective embeddings of the tree and validates properness. It is not part of the proof and does not replace the Lean checks. See `SHA256SUMS.txt` for deliverable integrity; the checksum manifest itself is excluded.
