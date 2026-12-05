# One-Third–Two-Thirds Conjecture in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24853000.svg)](https://doi.org/10.5281/zenodo.24853000)

A Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization library for the **1/3–2/3 Conjecture** on linear extensions of finite partially ordered sets (Kislitsyn 1968; Fredman 1976; Linial 1984).

> **Scope & Status.** The general 1/3–2/3 Conjecture (as well as major open subcases such as general width 3, general interval orders, and general height 2) remains open. This repository does **not** claim a proof of the open conjecture; instead, it provides a self-contained, zero-`sorry` Lean 4 library formalizing classical solved families, combinatorial balance engines, symmetry corollaries, several structural extensions, and a bundled minimal-counterexample obstruction theorem.

All **26 modules** (~15,400 lines of Lean 4) build with **zero `sorry`** and **zero custom axioms** (`Conj1323/Audit.lean` verifies `#print axioms` on 61 headline theorems, all using only `[propext, Classical.choice, Quot.sound]`).

---

## Conjecture Statement

In `Conj1323/Statement.lean`, the conjecture is stated as a `Prop` matching `FormalConjectures.Wikipedia.conjecture_1_3_to_2_3`:

```lean
def Conjecture_1_3_to_2_3.Statement : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·)) (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1 / 3) (2 / 3)
```

`Conjecture_1_3_to_2_3.statement_iff` proves its equivalence to `∀ P, ¬ Std.Total (· ≤ ·) → Conj1323.HasBalancedPair P`, where `compProb P x y` denotes the fraction of linear extensions placing `x` before `y`. Major class theorems also include direct `upstream_of_*` corollaries in the exact `total_ext` signature above.

---

## Library Overview

### 1. Core Infrastructure & Symmetry

| Module | Headline Theorems | Summary |
|---|---|---|
| `Conj1323/Basic.lean` | `linExtSet_finite`, `linExtSet_nonempty`, `compProb_orderIso`, `compProb_dual`, `hasBalancedPair_iff_upstream` | Linear extension counting, order-isomorphism invariance, duality (`Pᵒᵈ`), and bridge to `Conjecture_1_3_to_2_3.Statement` |
| `Conj1323/Statement.lean` | `Conjecture_1_3_to_2_3.Statement`, `statement_iff` | Conjecture statement as a `Prop` and equivalence with `HasBalancedPair` |
| `Conj1323/MajorityAndSymmetry.lean` | `majLt_trans`, `hasBalancedPair_of_nontrivial_aut`, `upstream_of_nontrivial_aut` | Strict majority tournament and **Ganter–Hafner–Poguntke (1987)** Automorphism Theorem |
| `Conj1323/Modules.lean` | `compProb_of_isModule`, `hasBalancedPair_of_module`, `hasBalancedPair_iff_erase_{bot,top}`, `compProb_eq_half_of_twins` | Autonomous module probability transfer (exterior-template × inner-extension bijection), unique bottom/top erasure, twin `1/2`-balance |
| `Conj1323/StructureReductions.lean` | `hasBalancedPair_of_seriesParallel`, `hasBalancedPair_of_two_minima_half`, `minimal_counterexample_structure` | Series-parallel posets, two-minima lifting, baseline minimal-counterexample reductions |

### 2. Local Balance Engines

| Module | Headline Theorems | Summary |
|---|---|---|
| `Conj1323/DenseMinima.lean` | `hasBalancedPair_of_dense_second_layer`, `hasBalancedPair_of_dense_penultimate_layer` | Prefix-exchangeability criterion: `k < 2d` on the minimal/maximal layer yields a balanced pair |
| `Conj1323/StableSort.lean` | `compProb_ge_inv_choose`, `hasBalancedPair_of_small_principal_sets` | Fiber-reconstruction stable-sorting bound `compProb P x y ≥ 1 / choose (|L| + |R|) |L|` and balance when `|L| + |R| ≤ 3` |
| `Conj1323/GoodPairs.lean` | `compProb_ge_half_of_critical`, `hasBalancedPair_of_goodPair`, `hasBalancedPair_of_veryGoodPair` | **Zaguia (2016)** Critical Pair, Good Pair, and Very Good Pair criteria (primal and dual) |
| `Conj1323/AutonomousBalance.lean` | `hasBalancedPair_of_nestedGoodPair`, `hasBalancedPair_of_autonomous_{one,two_disjoint,two_chain}`, `hasBalancedPair_of_one_deletion_autonomous_1_2_middle` | Nested Good Pairs, **Zaguia (2016) Theorem 3** (all 3 parts), and one-vertex-split autonomous `1 + 2` exact identities (`P(b < y) = P(v < y)/2`, `P(a < y) = (1 + P(v < y))/2`) |

### 3. Classical Solved Poset Families

| Module | Headline Theorems | Summary |
|---|---|---|
| `Conj1323/WidthTwo.lean` | `hasBalancedPair_of_chain_nonUpper`, `hasBalancedPair_of_width_le_two`, `upstream_of_width_le_two` | **Linial (1984)** Width-2 Theorem (Dilworth-free adjacent-transposition proof) and single-chain non-upper-set theorem |
| `Conj1323/Semiorders.lean` | `hasBalancedPair_of_semiorder`, `upstream_of_semiorder` | **Brightwell (1989)** Semiorder Theorem (pigeonhole + `StableSort`) |
| `Conj1323/CoverGraph.lean`, `CoverForest.lean`, `CoverForestLeaves.lean`, `CoverForestMain.lean` | `le_iff_isUpWalk`, `tree_cut_lt_iff`, `hasBalancedPair_of_coverGraph_tree`, `hasBalancedPair_of_coverGraph_forest`, `upstream_of_coverGraph_forest` | **Zaguia (2019)** Forest Cover Graph Theorem (*Order* 36) via tree-theoretic branch-leaf and spine classification |
| `Conj1323/NFree.lean` | `hasBalancedPair_of_diagramNFree`, `upstream_of_diagramNFree`, `isSeriesParallel_iff_orderNFree` | **Zaguia (2012)** Diagram-$N$-Free Theorem (*EJC* 19(2) #P29) and bidirectional **Valdes–Tarjan–Lawler (1982)** characterization (`IsSeriesParallel ↔ IsOrderNFree`) |
| `Conj1323/YoungAndLattices.lean` | `hasBalancedPair_of_gridConvex`, `hasBalancedPair_prod_chains`, `hasBalancedPair_{skew,shifted}YoungDiagram`, `compProb_eq_half_of_antiAut_two_fixed`, `hasHalfBalancedPair_{boolean,lowerSet,setPartition,subspace}Lattice`, `compProb_eq_half_of_dimTwo_avoiding_312_231` | **Olson–Sagan (2018)** (*Order* 35): unified `IsGridConvex` proof for all finite order-convex subsets of `ℕ × ℕ` (covering all standard and skew Young diagrams and two-chain products), shifted Young diagrams, anti-automorphism criteria, classical `1/2`-balanced lattices (Boolean, distributive, set partition, subspace over finite fields), and dimension-2 `312`/`231`-avoidance |
| `Conj1323/CoxeterAndDivisors.lean` | `hasHalfBalancedPair_prod_{of_swap_left,self}`, `hasHalfBalancedPair_chainProd_of_eq`, `hasBalancedPair_divisorLattice_of_two_primes`, `hasHalfBalancedPair_divisorLattice_of_repeated_exp`, `hasHalfBalancedPair_weakBruhat` | Symmetry-based `1/2`-balance corollaries (Olson–Sagan 2018 §3) for Cartesian products, chain products with repeated lengths, divisor lattices `(Nat.divisors n, ∣)` (any `p^a q^b` or repeated prime exponent), and the weak Bruhat order on $S_n$ (`n ≥ 3`) |

### 4. Additional Structural Results & Counterexample Obstructions

| Module | Headline Theorems | Summary |
|---|---|---|
| `Conj1323/ChainPlusAntichain.lean` | `hasBalancedPair_of_chain_union_antichain`, `upstream_of_chain_union_antichain` | Finite non-total posets covered by a chain and an antichain (`P = C ∪ A`, arbitrary width and height, allowing `3 + 1`s, cycles, and cover-`N`s), via adjacent-swap gap monotonicity and pointwise fiber counting |
| `Conj1323/IntervalOrders.lean` | `isIntervalOrder_iff_{down,up}Sets_linear`, `hasBalancedPair_of_intervalOrder_seq_tv`, `hasBalancedPair_of_intervalOrder_semiorderSubset` | **Fishburn (1970)** characterizations plus total-variation and semiorder-subset extensions of Brightwell's semiorder theorem to non-semiorder interval orders |
| `Conj1323/ThinPosets.lean` | `hasBalancedPair_of_threeThin`, `upstream_of_threeThin`, `hasBalancedPair_of_fourThin_{min,max}_ge_three` | All 3-thin posets (arbitrary cardinality) and 4-thin boundary reductions (`|Min| ≥ 3` or `|Max| ≥ 3`) |
| `Conj1323/HeightTwoAndSmall.lean` | `hasBalancedPair_of_heightTwo_{min,max}_le_four`, `hasBalancedPair_of_card_le_six` | Subset-difference pigeonhole for height-2 posets with `|Min| ≤ 4` or `|Max| ≤ 4` (arbitrary cardinality) and all posets of size `≤ 6` without brute force |
| `Conj1323/SmallSevenCases.lean`, `SmallSeven.lean` | `hasBalancedPair_of_card_le_seven`, `upstream_of_card_le_seven` | Purely structural proof (zero brute force) for all finite posets of cardinality `≤ 7` |
| `Conj1323/WidthThreeBoundary.lean` | `hasBalancedPair_of_two_chains_union_point_{bottom,top}`, `hasBalancedPair_of_two_chains_union_minimal` | Boundary `VeryGoodPair` cases for two chains plus one vertex (`P = C₁ ∪ C₂ ∪ {v}`) |
| `Conj1323/MinimalCounterexample.lean` | `minimal_counterexample_obstructions`, `exists_minimal_counterexample_with_obstructions` | Bundles 15 simultaneous structural obstructions satisfied by any minimum-cardinality counterexample (`8 ≤ |P|`, rigid, width `≥ 3`, cyclic cover graph, cover-`N`, non-semiorder, non-3-thin, non-grid-convex, non-chain+antichain, height-2 barrier `5 ≤ |Min|, |Max|`, etc.) |
| `Conj1323/Audit.lean` | `#print axioms` on 61 theorems | Soundness and axiom audit |

---

## Building & Verifying Locally

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from `lean-toolchain`).

```bash
git clone https://github.com/hhmm-umr/one-third-two-thirds-lean.git
cd one-third-two-thirds-lean

# Download prebuilt Mathlib oleans
lake exe cache get

# Build the entire library (26 modules, zero sorry)
lake build

# Run the axiom audit across 61 headline theorems
lake build Conj1323.Audit
```

Every theorem printed by `Conj1323.Audit` uses only Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## References

- G. R. Brightwell (1989), *Semiorders and the 1/3–2/3 conjecture*, Order 5, 369–380.
- P. C. Fishburn (1970), *Intransitive indifference with unequal indifference intervals*, J. Math. Psych. 7, 144–149.
- M. L. Fredman (1976), *How good is the information theory bound in sorting?*, Theoret. Comput. Sci. 1, 355–361.
- B. Ganter, G. Häfner, W. Poguntke (1987), *On linear extensions of ordered sets with a symmetry*, Discrete Math. 63, 153–156.
- S. S. Kislitsyn (1968), *Finite partially ordered sets and their associated sets of permutations*, Mat. Zametki 4, 511–518.
- N. Linial (1984), *The information-theoretic bound is good for merging*, SIAM J. Comput. 13, 795–801.
- E. J. Olson, B. E. Sagan (2018), *On the 1/3–2/3 conjecture*, Order 35, 581–596.
- J. Valdes, R. E. Tarjan, E. L. Lawler (1982), *The recognition of series parallel digraphs*, SIAM J. Comput. 11, 298–313.
- I. Zaguia (2012), *The 1/3–2/3 conjecture for $N$-free ordered sets*, Electron. J. Combin. 19(2), #P29.
- I. Zaguia (2016), *On the 1/3–2/3 conjecture*, Order 33, 25–33.
- I. Zaguia (2019), *The 1/3–2/3 conjecture for ordered sets whose cover graph is a forest*, Order 36, 335–347.

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
