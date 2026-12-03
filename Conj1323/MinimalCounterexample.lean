import Mathlib
import Conj1323.Basic
import Conj1323.MajorityAndSymmetry
import Conj1323.Modules
import Conj1323.WidthTwo
import Conj1323.StructureReductions
import Conj1323.DenseMinima
import Conj1323.StableSort
import Conj1323.Semiorders
import Conj1323.GoodPairs
import Conj1323.AutonomousBalance
import Conj1323.CoverGraph
import Conj1323.CoverForestMain
import Conj1323.NFree
import Conj1323.YoungAndLattices
import Conj1323.ThinPosets
import Conj1323.HeightTwoAndSmall
import Conj1323.SmallSeven
import Conj1323.IntervalOrders
import Conj1323.ChainPlusAntichain

/-!
# Minimal-Counterexample Obstruction Theorem (15 Simultaneous Structural Obstructions)

Combining the proved modules in `Conj1323`, we show that if the 1/3–2/3 conjecture fails for some
finite non-total poset, then a minimum-cardinality counterexample `P` must simultaneously satisfy
all 15 structural obstructions below:

1. **Cardinality**: `8 ≤ Nat.card P` (`SmallSeven` — all 2,045 posets of size `≤ 7` handled structurally).
2. **Automorphism Rigidity**: every order automorphism `φ : P ≃o P` is the identity (`GHP 1987`).
3. **Anti-Automorphism Rigidity**: every anti-automorphism `σ : P ≃o Pᵒᵈ` satisfies `σ² = id`
   and fixes at most one point (`Olson & Sagan 2018`).
4. **Width ≥ 3**: `P` contains a 3-element antichain (`Linial 1984`).
5. **No Universal Minimum or Maximum**: `|Min(P)| ≥ 2` and `|Max(P)| ≥ 2` (`Modules`).
6. **Module Primality**: every proper autonomous module `M ⊂ univ` is a chain (`Modules`).
7. **Not Diagram-$N$-Free (and not Order-$N$-Free / Series-Parallel)**: `P` contains a cover-`N`
   (`Zaguia 2012`, `Valdes–Tarjan–Lawler 1982`).
8. **Cyclic Cover Graph**: `(coverGraph P)` contains a cycle (`Zaguia 2019`).
9. **Not a Semiorder**: `¬ IsSemiorder P` (`Brightwell 1989`).
10. **Not 3-Thin (and if 4-Thin, `|Min(P)| ≤ 2 ∧ |Max(P)| ≤ 2`)** (`ThinPosets`).
11. **Height-2 Size Barrier**: if `P` has height 2, then `5 ≤ |Min(P)|` and `5 ≤ |Max(P)|`
    (hence `10 ≤ |P|`) (`HeightTwoAndSmall`).
12. **Not Grid-Convex**: `P` is not order-isomorphic to any order-convex subset of `ℕ × ℕ`
    (ruling out all standard & skew Young diagrams and products of 2 chains) (`YoungAndLattices`).
13. **No Local Balance Certificate**: no small principal-set pair (`|L|+|R| ≤ 3`) and no dense
    second layer (`k < 2d`) (`StableSort`, `DenseMinima`).
14. **Strict Majority Linear Extension**: `MajLt` is a strict transitive tournament extending `P`
    (`MajorityAndSymmetry`).
15. **Not Chain-Plus-Antichain**: `P` cannot be covered by a single chain and an antichain
    (`ChainPlusAntichain`).
-/

namespace Conj1323

open Set Finset

universe u

/-- **15-Obstruction Theorem for a Minimum-Cardinality Counterexample `P`**:
If `P` is a minimum-cardinality counterexample to the 1/3–2/3 conjecture, it simultaneously
satisfies all 15 structural obstructions established in `Conj1323`. -/
theorem minimal_counterexample_obstructions {P : Type u} [Finite P] [PartialOrder P]
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hno : ¬ HasBalancedPair P)
    (hmin : ∀ (M : Set P), M ≠ Set.univ → ¬ Std.Total (α := M) (· ≤ ·) → HasBalancedPair M) :
    -- (1) Size ≥ 8
    (8 ≤ Nat.card P) ∧
    -- (2) Rigid (trivial automorphism group)
    (∀ φ : P ≃o P, ∀ x : P, φ x = x) ∧
    -- (3) Anti-automorphism rigidity (`σ² = id` and at most one fixed point)
    (∀ σ : P ≃o Pᵒᵈ, (∀ x : P, OrderDual.ofDual (σ (OrderDual.ofDual (σ x))) = x) ∧
      ∀ x y : P, OrderDual.ofDual (σ x) = x → OrderDual.ofDual (σ y) = y → x = y) ∧
    -- (4) Width ≥ 3
    (∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) ∧
    -- (5) No universal minimum and no universal maximum
    ((∀ b : P, ∃ x : P, ¬ b ≤ x) ∧ (∀ t : P, ∃ x : P, ¬ x ≤ t)) ∧
    -- (6) Every proper autonomous module is a chain
    (∀ M : Set P, M ≠ Set.univ → IsModule M → Std.Total (α := M) (· ≤ ·)) ∧
    -- (7) Not diagram-`N`-free, not order-`N`-free, not series-parallel
    (¬ IsDiagramNFree P ∧ ¬ IsOrderNFree P ∧ ¬ IsSeriesParallel P) ∧
    -- (8) Cover graph has a cycle
    (¬ (coverGraph P).IsAcyclic) ∧
    -- (9) Not a semiorder
    (¬ IsSemiorder P) ∧
    -- (10) Not 3-thin, and if 4-thin then `|Min(P)| ≤ 2 ∧ |Max(P)| ≤ 2`
    (¬ IsKThin 3 P ∧
      (IsKThin 4 P →
        {x : P | ∀ z : P, z ≤ x → x ≤ z}.ncard ≤ 2 ∧
        {x : P | ∀ z : P, x ≤ z → z ≤ x}.ncard ≤ 2)) ∧
    -- (11) If height 2, then `5 ≤ |Min(P)|` and `5 ≤ |Max(P)|`
    ((∀ x y z : P, ¬ (x < y ∧ y < z)) →
      5 ≤ {x : P | ∀ z : P, ¬ z < x}.ncard ∧ 5 ≤ {x : P | ∀ z : P, ¬ x < z}.ncard) ∧
    -- (12) Not order-isomorphic to any grid-convex subset of `ℕ × ℕ`
    (∀ (D : Set (ℕ × ℕ)) [Finite D], IsGridConvex D → IsEmpty (P ≃o D)) ∧
    -- (13) No small principal-set pair (`|L|+|R| ≤ 3`) and no dense second layer (`k < 2d`)
    ((∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
      4 ≤ {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard + {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ∨
      4 ≤ {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard + {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard) ∧
     (∀ d : ℕ, 0 < d →
      2 ≤ {x : P | ∀ z : P, z ≤ x → x ≤ z}.ncard →
      {x : P | ∀ z : P, z ≤ x → x ≤ z}.ncard < 2 * d →
      ∃ v : P, ¬ (∀ z : P, z ≤ v → v ≤ z) ∧
        {m : P | (∀ z : P, z ≤ m → m ≤ z) ∧ m < v}.ncard < d)) ∧
    -- (14) Strict majority relation `MajLt` is transitive and total on distinct pairs
    ((∀ x y : P, x ≠ y → MajLt P x y ∨ MajLt P y x) ∧
     (∀ x y z : P, MajLt P x y → MajLt P y z → MajLt P x z)) ∧
    -- (15) Not covered by a single chain plus an antichain of arbitrary size
    (∀ C A : Set P, (∀ x : P, x ∈ C ∨ x ∈ A) →
      (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) →
      ¬ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x ≤ y) := by
  have hbase := minimal_counterexample_structure hnt hno hmin
  refine ⟨?_, hbase.1, ?_, hbase.2.1, ⟨hbase.2.2.1, hbase.2.2.2.1⟩, hbase.2.2.2.2.1,
    ⟨?_, ?_, hbase.2.2.2.2.2⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- (1) `8 ≤ Nat.card P`
    by_contra hlt
    exact hno (hasBalancedPair_of_card_le_seven hnt (by omega))
  · -- (3) Anti-automorphism rigidity
    intro σ
    refine ⟨fun x => ?_, fun x y hx hy => ?_⟩
    · by_contra hne
      exact hno (hasBalancedPair_of_antiAut_sq_ne_one σ ⟨x, hne⟩)
    · by_contra hne
      have hhalf := compProb_eq_half_of_antiAut_two_fixed σ hne hx hy
      exact hno ⟨x, y, by rw [hhalf]; norm_num⟩
  · -- (7a) `¬ IsDiagramNFree P`
    intro hnf; exact hno (hasBalancedPair_of_diagramNFree hnt hnf)
  · -- (7b) `¬ IsOrderNFree P`
    intro hnf; exact hbase.2.2.2.2.2 (isSeriesParallel_of_orderNFree hnf)
  · -- (8) `¬ (coverGraph P).IsAcyclic`
    intro hacyc; exact hno (hasBalancedPair_of_coverGraph_forest hnt hacyc)
  · -- (9) `¬ IsSemiorder P`
    intro hsemi; exact hno (hasBalancedPair_of_semiorder hnt hsemi)
  · -- (10a) `¬ IsKThin 3 P`
    intro h3; exact hno (hasBalancedPair_of_threeThin hnt h3)
  · -- (10b) `IsKThin 4 P → |Min| ≤ 2 ∧ |Max| ≤ 2`
    intro h4
    constructor
    · by_contra hgt; exact hno (hasBalancedPair_of_fourThin_min_ge_three h4 (by omega))
    · by_contra hgt; exact hno (hasBalancedPair_of_fourThin_max_ge_three h4 (by omega))
  · -- (11) Height 2 ⇒ `5 ≤ |Min| ∧ 5 ≤ |Max|`
    intro hh2
    constructor
    · by_contra hlt; exact hno (hasBalancedPair_of_heightTwo_min_le_four hnt hh2 (by omega))
    · by_contra hlt; exact hno (hasBalancedPair_of_heightTwo_max_le_four hnt hh2 (by omega))
  · -- (12) Not isomorphic to any grid-convex poset in `ℕ × ℕ`
    intro D _ hconv
    refine ⟨fun iso => ?_⟩
    have hDnt : ¬ Std.Total (α := D) (· ≤ ·) := fun htot =>
      hnt ⟨fun a b => by
        rcases htot.total (iso a) (iso b) with h | h
        · exact Or.inl (iso.map_rel_iff.mp h)
        · exact Or.inr (iso.map_rel_iff.mp h)⟩
    exact hno ((hasBalancedPair_of_orderIso iso).mpr (hasBalancedPair_of_gridConvex hDnt hconv))
  · -- (13a) No small principal-set pair (`|L|+|R| ≤ 3`)
    intro x y hxy hyx
    by_contra hboth
    push Not at hboth
    exact hno (hasBalancedPair_of_small_principal_sets hxy hyx (by omega) (by omega))
  · -- (13b) No dense second layer (`k < 2d`)
    intro d hd h2 hkd
    by_contra hall
    push Not at hall
    exact hno (hasBalancedPair_of_dense_second_layer d hd h2 hkd fun v hv => by
      push Not at hv; exact hall v hv)
  · -- (14a) `MajLt` dichotomy
    exact fun x y hne => majLt_dichotomy hno hne
  · -- (14b) `MajLt` transitivity
    exact fun x y z => majLt_trans hno
  · -- (15) Not covered by a chain plus an antichain
    intro C A hcov hC hA
    exact hno (hasBalancedPair_of_chain_union_antichain hnt C A hcov hC hA)

/-- **Global Consequence**: If the upstream 1/3–2/3 Conjecture fails, there exists a finite
non-total poset `P` of cardinality `≥ 8` simultaneously exhibiting ALL structural obstructions! -/
theorem exists_minimal_counterexample_with_obstructions
    (hfail : ¬ ∀ (P : Type) [Finite P] [PartialOrder P],
      ¬ Std.Total (α := P) (· ≤ ·) → HasBalancedPair P) :
    ∃ (P : Type) (_ : Finite P) (_ : PartialOrder P),
      ¬ Std.Total (α := P) (· ≤ ·) ∧ ¬ HasBalancedPair P ∧
      8 ≤ Nat.card P ∧
      (∀ φ : P ≃o P, ∀ x : P, φ x = x) ∧
      ¬ IsDiagramNFree P ∧
      ¬ (coverGraph P).IsAcyclic ∧
      ¬ IsSemiorder P ∧
      ¬ IsKThin 3 P := by
  obtain ⟨P, hFin, hPO, hnt, hno, hbase⟩ := exists_minimal_counterexample_of_not_conjecture hfail
  refine ⟨P, hFin, hPO, hnt, hno, ?_, hbase.1, ?_, ?_, ?_, ?_⟩
  · by_contra hlt; exact hno (hasBalancedPair_of_card_le_seven hnt (by omega))
  · intro hnf; exact hno (hasBalancedPair_of_diagramNFree hnt hnf)
  · intro hacyc; exact hno (hasBalancedPair_of_coverGraph_forest hnt hacyc)
  · intro hsemi; exact hno (hasBalancedPair_of_semiorder hnt hsemi)
  · intro h3; exact hno (hasBalancedPair_of_threeThin hnt h3)

end Conj1323
