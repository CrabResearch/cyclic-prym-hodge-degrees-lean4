# cyclic-prym-hodge-degrees-lean4

Lean 4 (`v4.34.1`) formalization for *Integral Hodge classes and minimum degrees on cyclic Prym varieties* (Concept DOI `10.5281/zenodo.25712874`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), `CrabResearch/hodge-cycles-shared-lean4` (`140f7a5df806b6453377e95ed0406ebf7a92ba36`), `CrabResearch/cm-orbit-small-hodge-lean4` (`f2d66377a215e6b622de2a73302532b13c8af992`), `CrabResearch/schoen-cup-weil-ranks-lean4` (`40a4613873b24d9b658a774944c0ab0392253bfb`).
- **Verify root**: `CyclicPryms.VerifyRoot`
- **Audited endpoints** (`CyclicPryms/AxiomAudit.lean`):
  - `Proofs.CyclicPryms.CP_ASM.paperE_theorem_1_1`
  - `Proofs.CyclicPryms.CP_ASM.paperE_prop_5_1_and_lemma_6_1`
  - `Proofs.CyclicPryms.CP_ASM.paperE_theorem_7_1_quadruple_index`
  - `Proofs.CyclicPryms.CP_ASM.paperE_corollary_8_1_effective_cone`
  - `Proofs.CyclicPryms.CP_ASM.paperE_genus_5_eightfold`
  - `Proofs.CyclicPryms.CP_ASM.paperE_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
