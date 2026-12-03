import Mathlib
import Conj1323.Basic
import Conj1323.MajorityAndSymmetry
import Conj1323.Modules
import Conj1323.GoodPairs

/-!
# Grid-Convex Posets (All Young / Skew / Shifted Diagrams), Classical Lattices, Anti-Automorphisms, & Dimension-2 Posets

We formalize with ZERO `sorry`:

1. **Unified Grid-Convex Theorem (`hasBalancedPair_of_gridConvex`)** — strictly generalizing
   **Olson & Sagan (2018, *Order* 35, Theorem 4.1)** for all standard, shifted, skew, and
   shifted-skew Young diagrams, as well as products of two chains `Fin m × Fin n`:
   Every finite non-total order-convex subset `D ⊆ ℕ × ℕ` satisfies `HasBalancedPair D`
   (by deleting any unique minimum and finding an explicit `VeryGoodPair` via a 5-line induction
   on the sorted minimal-element chain!).

2. **Anti-Automorphism Balance Theorems (Olson & Sagan 2018, Cor. 2.5 & Prop. 2.6)**:
   - `compProb_eq_half_of_antiAut_two_fixed`: an anti-automorphism fixing two distinct points
     `x ≠ y` yields `compProb P x y = 1/2`.
   - `hasBalancedPair_of_antiAut_sq_ne_one`: an anti-automorphism with `σ² ≠ id` implies
     `HasBalancedPair P`.

3. **Classical Lattices Are `1/2`-Balanced (Olson & Sagan 2018, Section 3)**:
   - `hasHalfBalancedPair_booleanLattice` (`Finset (Fin n)`, `n ≥ 2`).
   - `hasHalfBalancedPair_lowerSet_of_swap` (distributive lattice `LowerSet P` when `P` has a 2-cycle).
   - `hasHalfBalancedPair_setPartitionLattice` (set partition lattice `Setoid (Fin n)`, `n ≥ 3`).
   - `hasHalfBalancedPair_subspaceLattice` (subspace lattice `Submodule K (Fin n → K)`, `n ≥ 2`,
     for ANY finite field/ring `K` with `Finite (Submodule K (Fin n → K))`).

4. **Dimension-2 Posets Avoiding `312` and `231` (Olson & Sagan 2018, Prop. 5.1)**:
   - `compProb_eq_half_of_dimTwo_avoiding_312_231`.
-/

namespace Conj1323

open Set Finset

/-! ### Part 1: Unified Grid-Convex Theorem (Generalizing ALL Young, Skew, and Shifted Diagrams!) -/

/-- A subset `D ⊆ ℕ × ℕ` is *order-convex* (`IsGridConvex D`) if whenever `a, b ∈ D` and
`a ≤ z ≤ b` componentwise, we have `z ∈ D`.
This strictly includes ALL standard Young diagrams, shifted Young diagrams, skew Young diagrams
`λ / μ`, shifted-skew diagrams, and rectangles `Fin m × Fin n`! -/
def IsGridConvex (D : Set (ℕ × ℕ)) : Prop :=
  ∀ ⦃a b z : ℕ × ℕ⦄, a ∈ D → b ∈ D → a ≤ z → z ≤ b → z ∈ D

/-- Helper: Deleting a unique bottom element from a grid-convex set preserves grid-convexity. -/
private lemma isGridConvex_erase_min {D : Set (ℕ × ℕ)} (hconv : IsGridConvex D) {m : ℕ × ℕ}
    (hmin : ∀ z ∈ D, ¬ z < m) : IsGridConvex (D \ {m}) := by
  intro a b z ha hb haz hzb
  refine ⟨hconv ha.1 hb.1 haz hzb, fun hzm => ?_⟩
  subst hzm
  rcases eq_or_lt_of_le haz with rfl | hlt
  · exact ha.2 rfl
  · exact hmin a ha.1 hlt

/-- Core lemma for grid-convex sets with `≥ 2` minimal elements:
`D` ALWAYS contains a `VeryGoodPair`! -/
private theorem hasBalancedPair_of_gridConvex_ge2 {D : Set (ℕ × ℕ)} [Finite D]
    (hconv : IsGridConvex D)
    (h2min : ∃ x y : D, x ≠ y ∧ (∀ z : D, ¬ z < x) ∧ (∀ z : D, ¬ z < y)) :
    HasBalancedPair D := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let isMinD (x : D) : Prop := ∀ z : D, ¬ z < x
  let Mfin : Finset D := Finset.univ.filter isMinD
  -- Every two distinct minimal elements have strictly opposite row and column orders!
  have hmin_strict : ∀ x ∈ Mfin, ∀ y ∈ Mfin, x ≠ y →
      (x.1.1 < y.1.1 ∧ y.1.2 < x.1.2) ∨ (y.1.1 < x.1.1 ∧ x.1.2 < y.1.2) := by
    intro x hx y hy hne
    have hxm : isMinD x := (Finset.mem_filter.mp hx).2
    have hym : isMinD y := (Finset.mem_filter.mp hy).2
    have hxy : ¬ x ≤ y := fun h => hym x (lt_of_le_of_ne h hne)
    have hyx : ¬ y ≤ x := fun h => hxm y (lt_of_le_of_ne h hne.symm)
    change ¬ (x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2) at hxy
    change ¬ (y.1.1 ≤ x.1.1 ∧ y.1.2 ≤ x.1.2) at hyx
    omega
  -- Sort `Mfin` strictly by increasing first coordinate (`r_0 < r_1 < ... < r_{k-1}`),
  -- which simultaneously makes the second coordinate strictly decreasing (`c_0 > c_1 > ... > c_{k-1}`)!
  let k : ℕ := Mfin.card
  have hk2 : 2 ≤ k := by
    obtain ⟨x, y, hxy, hx, hy⟩ := h2min
    have hxM : x ∈ Mfin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hyM : y ∈ Mfin := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    have hsub : ({x, y} : Finset D) ⊆ Mfin := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hxy] at hc
    exact hc
  -- Order `Mfin` by first coordinate `x.1.1 ≤ y.1.1` (injective on `Mfin`!)
  have hex_e : ∃ e : Fin k ≃ Mfin, ∀ i j : Fin k, i ≤ j ↔ (e i).1.1.1 ≤ (e j).1.1.1 := by
    let linM : LinearOrder Mfin :=
      LinearOrder.lift' (fun x : Mfin => x.1.1.1) (by
        intro a b hab
        dsimp only at hab
        apply Subtype.ext
        by_contra hne
        rcases hmin_strict a.1 a.2 b.1 b.2 hne with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    let _ : LinearOrder Mfin := linM
    let iso := @Fintype.orderIsoFinOfCardEq Mfin linM _ k (Fintype.card_coe Mfin)
    exact ⟨iso.toEquiv, fun i j => (iso.map_rel_iff').symm⟩
  obtain ⟨e, he_ord⟩ := hex_e
  let m : Fin k → D := fun i => (e i).1
  have hm_min : ∀ i : Fin k, isMinD (m i) := fun i => (Finset.mem_filter.mp (e i).2).2
  have hm_mem : ∀ i : Fin k, m i ∈ Mfin := fun i => (e i).2
  have hm_surj : ∀ x ∈ Mfin, ∃ i : Fin k, m i = x := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp [m]⟩
  have hm_row_lt : ∀ {i j : Fin k}, i < j → (m i).1.1 < (m j).1.1 := by
    intro i j hij
    have hne : m i ≠ m j := fun h => ne_of_lt hij (e.injective (Subtype.ext h))
    have hle : (m i).1.1 ≤ (m j).1.1 := (he_ord i j).mp (le_of_lt hij)
    rcases hmin_strict (m i) (hm_mem i) (m j) (hm_mem j) hne with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · omega
  have hm_col_gt : ∀ {i j : Fin k}, i < j → (m j).1.2 < (m i).1.2 := by
    intro i j hij
    have hne : m i ≠ m j := fun h => ne_of_lt hij (e.injective (Subtype.ext h))
    have hr := hm_row_lt hij
    rcases hmin_strict (m i) (hm_mem i) (m j) (hm_mem j) hne with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · omega
  -- Every element `z : D` lies above some `m j`!
  have hex_min_below : ∀ z : D, ∃ j : Fin k, m j ≤ z := by
    intro z
    obtain ⟨w, hw, hw_min⟩ := Finset.exists_minimal
      (s := Finset.univ.filter fun u : D => u ≤ z)
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_refl z⟩⟩
    have hwz : w ≤ z := (Finset.mem_filter.mp hw).2
    have hwM : w ∈ Mfin := Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun u huw =>
      not_lt_of_ge (hw_min (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_trans (le_of_lt huw) hwz⟩) (le_of_lt huw)) huw⟩
    obtain ⟨j, rfl⟩ := hm_surj w hwM
    exact ⟨j, hwz⟩
  -- Key helper: If `x = (r_i, c_i + 1) ∈ D`, `y = (r_i + 1, c_i) ∈ D`,
  -- `∀ j < i, c_i + 2 ≤ c_j`, and `∀ j > i, r_i + 2 ≤ r_j`, then `(x, y)` is a Very Good Pair!
  have hvgp_corner : ∀ (i : Fin k)
      (hxD : ((m i).1.1, (m i).1.2 + 1) ∈ D)
      (hyD : ((m i).1.1 + 1, (m i).1.2) ∈ D)
      (hprev : ∀ j : Fin k, j < i → (m i).1.2 + 2 ≤ (m j).1.2)
      (hnext : ∀ j : Fin k, i < j → (m i).1.1 + 2 ≤ (m j).1.1),
      HasBalancedPair D := by
    intro i hxD hyD hprev hnext
    let x : D := ⟨((m i).1.1, (m i).1.2 + 1), hxD⟩
    let y : D := ⟨((m i).1.1 + 1, (m i).1.2), hyD⟩
    have hxy : ¬ x ≤ y := by change ¬ ((m i).1.1 ≤ (m i).1.1 + 1 ∧ (m i).1.2 + 1 ≤ (m i).1.2); omega
    have hyx : ¬ y ≤ x := by change ¬ ((m i).1.1 + 1 ≤ (m i).1.1 ∧ (m i).1.2 ≤ (m i).1.2 + 1); omega
    have hD_x : ∀ z : D, z < x ↔ z = m i := by
      intro z; constructor
      · intro hzx
        obtain ⟨j, hmjz⟩ := hex_min_below z
        have hle_x : (m j).1.1 ≤ (m i).1.1 ∧ (m j).1.2 ≤ (m i).1.2 + 1 :=
          le_trans hmjz (le_of_lt hzx)
        have hji : j = i := by
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · have := hprev j hlt; omega
          · rfl
          · have := hm_row_lt hgt; omega
        subst hji
        have h1 : (m j).1.1 ≤ z.1.1 ∧ (m j).1.2 ≤ z.1.2 := hmjz
        have h2 : z.1.1 ≤ (m j).1.1 ∧ z.1.2 ≤ (m j).1.2 + 1 := le_of_lt hzx
        have hne : z.1 ≠ ((m j).1.1, (m j).1.2 + 1) := fun h => ne_of_lt hzx (Subtype.ext h)
        apply Subtype.ext; apply Prod.ext
        · omega
        · by_contra hc; apply hne; apply Prod.ext <;> omega
      · rintro rfl
        exact lt_of_le_of_ne (show (m i).1.1 ≤ (m i).1.1 ∧ (m i).1.2 ≤ (m i).1.2 + 1 by omega)
          (fun h => by have := congrArg (fun p : D => p.1.2) h; dsimp [x] at this; omega)
    have hD_y : ∀ z : D, z < y ↔ z = m i := by
      intro z; constructor
      · intro hzy
        obtain ⟨j, hmjz⟩ := hex_min_below z
        have hle_y : (m j).1.1 ≤ (m i).1.1 + 1 ∧ (m j).1.2 ≤ (m i).1.2 :=
          le_trans hmjz (le_of_lt hzy)
        have hji : j = i := by
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · have := hm_col_gt hlt; omega
          · rfl
          · have := hnext j hgt; omega
        subst hji
        have h1 : (m j).1.1 ≤ z.1.1 ∧ (m j).1.2 ≤ z.1.2 := hmjz
        have h2 : z.1.1 ≤ (m j).1.1 + 1 ∧ z.1.2 ≤ (m j).1.2 := le_of_lt hzy
        have hne : z.1 ≠ ((m j).1.1 + 1, (m j).1.2) := fun h => ne_of_lt hzy (Subtype.ext h)
        apply Subtype.ext; apply Prod.ext
        · by_contra hr; apply hne; apply Prod.ext <;> omega
        · omega
      · rintro rfl
        exact lt_of_le_of_ne (show (m i).1.1 ≤ (m i).1.1 + 1 ∧ (m i).1.2 ≤ (m i).1.2 by omega)
          (fun h => by have := congrArg (fun p : D => p.1.1) h; dsimp [y] at this; omega)
    refine hasBalancedPair_of_veryGoodPair hxy hyx (fun z => (hD_x z).trans (hD_y z).symm) ?_ ?_
    · -- `U(x) \ U(y)` all have row `= (m i).1.1` ⇒ chain!
      intro u v hxu hnyu hxv hnyv
      have hu1 : (m i).1.1 ≤ u.1.1 ∧ (m i).1.2 + 1 ≤ u.1.2 := le_of_lt hxu
      have hv1 : (m i).1.1 ≤ v.1.1 ∧ (m i).1.2 + 1 ≤ v.1.2 := le_of_lt hxv
      have hur : u.1.1 = (m i).1.1 := by
        by_contra hne
        apply hnyu
        exact lt_of_le_of_ne (show (m i).1.1 + 1 ≤ u.1.1 ∧ (m i).1.2 ≤ u.1.2 by omega)
          (fun h => by have := congrArg (fun p : D => p.1.2) h; dsimp [y] at this; omega)
      have hvr : v.1.1 = (m i).1.1 := by
        by_contra hne
        apply hnyv
        exact lt_of_le_of_ne (show (m i).1.1 + 1 ≤ v.1.1 ∧ (m i).1.2 ≤ v.1.2 by omega)
          (fun h => by have := congrArg (fun p : D => p.1.2) h; dsimp [y] at this; omega)
      rcases le_total u.1.2 v.1.2 with h | h
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr ⟨by omega, h⟩
    · -- `U(y) \ U(x)` all have col `= (m i).1.2` ⇒ chain!
      intro u v hyu hnxu hyv hnxv
      have hu1 : (m i).1.1 + 1 ≤ u.1.1 ∧ (m i).1.2 ≤ u.1.2 := le_of_lt hyu
      have hv1 : (m i).1.1 + 1 ≤ v.1.1 ∧ (m i).1.2 ≤ v.1.2 := le_of_lt hyv
      have huc : u.1.2 = (m i).1.2 := by
        by_contra hne
        apply hnxu
        exact lt_of_le_of_ne (show (m i).1.1 ≤ u.1.1 ∧ (m i).1.2 + 1 ≤ u.1.2 by omega)
          (fun h => by have := congrArg (fun p : D => p.1.1) h; dsimp [x] at this; omega)
      have hvc : v.1.2 = (m i).1.2 := by
        by_contra hne
        apply hnxv
        exact lt_of_le_of_ne (show (m i).1.1 ≤ v.1.1 ∧ (m i).1.2 + 1 ≤ v.1.2 by omega)
          (fun h => by have := congrArg (fun p : D => p.1.1) h; dsimp [x] at this; omega)
      rcases le_total u.1.1 v.1.1 with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩
  -- Define `L(i) := U(m_i) \ U(m_{i+1}) is a chain` and `R(i) := U(m_{i+1}) \ U(m_i) is a chain`!
  let LProp (i : ℕ) (hi : i + 1 < k) : Prop :=
    ∀ u v : D, m ⟨i, by omega⟩ < u → ¬ m ⟨i + 1, hi⟩ < u →
      m ⟨i, by omega⟩ < v → ¬ m ⟨i + 1, hi⟩ < v → u ≤ v ∨ v ≤ u
  let RProp (i : ℕ) (hi : i + 1 < k) : Prop :=
    ∀ u v : D, m ⟨i + 1, hi⟩ < u → ¬ m ⟨i, by omega⟩ < u →
      m ⟨i + 1, hi⟩ < v → ¬ m ⟨i, by omega⟩ < v → u ≤ v ∨ v ≤ u
  -- Helper: `¬ LProp i` implies BOTH corner cells `(r_i, c_i + 1), (r_i + 1, c_i) ∈ D` AND `r_i + 2 ≤ r_{i+1}`!
  have hnotL_info : ∀ (i : ℕ) (hi : i + 1 < k), ¬ LProp i hi →
      ((m ⟨i, by omega⟩).1.1, (m ⟨i, by omega⟩).1.2 + 1) ∈ D ∧
      ((m ⟨i, by omega⟩).1.1 + 1, (m ⟨i, by omega⟩).1.2) ∈ D ∧
      (m ⟨i, by omega⟩).1.1 + 2 ≤ (m ⟨i + 1, hi⟩).1.1 := by
    intro i hi hnotL
    unfold LProp at hnotL
    push Not at hnotL
    obtain ⟨u, v, hmu, hnu, hmv, hnv, huv, hvu⟩ := hnotL
    have hu1 : (m ⟨i, by omega⟩).1.1 ≤ u.1.1 ∧ (m ⟨i, by omega⟩).1.2 ≤ u.1.2 := le_of_lt hmu
    have hv1 : (m ⟨i, by omega⟩).1.1 ≤ v.1.1 ∧ (m ⟨i, by omega⟩).1.2 ≤ v.1.2 := le_of_lt hmv
    have hc_gt : (m ⟨i + 1, hi⟩).1.2 < (m ⟨i, by omega⟩).1.2 := hm_col_gt (show (⟨i, by omega⟩ : Fin k) < ⟨i + 1, hi⟩ by simp)
    -- `¬ m_{i+1} < u` and `c_{i+1} < c_i ≤ u.2` forces `u.1 < r_{i+1}` (and similarly `v.1 < r_{i+1}`)!
    have hu_r : u.1.1 < (m ⟨i + 1, hi⟩).1.1 := by
      by_contra hge
      apply hnu
      exact lt_of_le_of_ne (show (m ⟨i + 1, hi⟩).1.1 ≤ u.1.1 ∧ (m ⟨i + 1, hi⟩).1.2 ≤ u.1.2 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.2) h; omega)
    have hv_r : v.1.1 < (m ⟨i + 1, hi⟩).1.1 := by
      by_contra hge
      apply hnv
      exact lt_of_le_of_ne (show (m ⟨i + 1, hi⟩).1.1 ≤ v.1.1 ∧ (m ⟨i + 1, hi⟩).1.2 ≤ v.1.2 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.2) h; omega)
    change ¬ (u.1.1 ≤ v.1.1 ∧ u.1.2 ≤ v.1.2) at huv
    change ¬ (v.1.1 ≤ u.1.1 ∧ v.1.2 ≤ u.1.2) at hvu
    -- WLOG `u.1 < v.1` and `v.2 < u.2` (or vice versa):
    have hcase : (u.1.1 < v.1.1 ∧ v.1.2 < u.1.2) ∨ (v.1.1 < u.1.1 ∧ u.1.2 < v.1.2) := by omega
    rcases hcase with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · exact ⟨hconv (m ⟨i, by omega⟩).2 u.2 ⟨le_refl _, by omega⟩ ⟨by omega, by omega⟩,
             hconv (m ⟨i, by omega⟩).2 v.2 ⟨by omega, le_refl _⟩ ⟨by omega, by omega⟩, by omega⟩
    · exact ⟨hconv (m ⟨i, by omega⟩).2 v.2 ⟨le_refl _, by omega⟩ ⟨by omega, by omega⟩,
             hconv (m ⟨i, by omega⟩).2 u.2 ⟨by omega, le_refl _⟩ ⟨by omega, by omega⟩, by omega⟩
  -- Helper: `¬ RProp i` implies BOTH corner cells `(r_{i+1}, c_{i+1} + 1), (r_{i+1} + 1, c_{i+1}) ∈ D` AND `c_{i+1} + 2 ≤ c_i`!
  have hnotR_info : ∀ (i : ℕ) (hi : i + 1 < k), ¬ RProp i hi →
      ((m ⟨i + 1, hi⟩).1.1, (m ⟨i + 1, hi⟩).1.2 + 1) ∈ D ∧
      ((m ⟨i + 1, hi⟩).1.1 + 1, (m ⟨i + 1, hi⟩).1.2) ∈ D ∧
      (m ⟨i + 1, hi⟩).1.2 + 2 ≤ (m ⟨i, by omega⟩).1.2 := by
    intro i hi hnotR
    unfold RProp at hnotR
    push Not at hnotR
    obtain ⟨u, v, hmu, hnu, hmv, hnv, huv, hvu⟩ := hnotR
    have hu1 : (m ⟨i + 1, hi⟩).1.1 ≤ u.1.1 ∧ (m ⟨i + 1, hi⟩).1.2 ≤ u.1.2 := le_of_lt hmu
    have hv1 : (m ⟨i + 1, hi⟩).1.1 ≤ v.1.1 ∧ (m ⟨i + 1, hi⟩).1.2 ≤ v.1.2 := le_of_lt hmv
    have hr_lt : (m ⟨i, by omega⟩).1.1 < (m ⟨i + 1, hi⟩).1.1 := hm_row_lt (show (⟨i, by omega⟩ : Fin k) < ⟨i + 1, hi⟩ by simp)
    have hu_c : u.1.2 < (m ⟨i, by omega⟩).1.2 := by
      by_contra hge
      apply hnu
      exact lt_of_le_of_ne (show (m ⟨i, by omega⟩).1.1 ≤ u.1.1 ∧ (m ⟨i, by omega⟩).1.2 ≤ u.1.2 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.1) h; omega)
    have hv_c : v.1.2 < (m ⟨i, by omega⟩).1.2 := by
      by_contra hge
      apply hnv
      exact lt_of_le_of_ne (show (m ⟨i, by omega⟩).1.1 ≤ v.1.1 ∧ (m ⟨i, by omega⟩).1.2 ≤ v.1.2 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.1) h; omega)
    change ¬ (u.1.1 ≤ v.1.1 ∧ u.1.2 ≤ v.1.2) at huv
    change ¬ (v.1.1 ≤ u.1.1 ∧ v.1.2 ≤ u.1.2) at hvu
    have hcase : (u.1.1 < v.1.1 ∧ v.1.2 < u.1.2) ∨ (v.1.1 < u.1.1 ∧ u.1.2 < v.1.2) := by omega
    rcases hcase with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · exact ⟨hconv (m ⟨i + 1, hi⟩).2 u.2 ⟨le_refl _, by omega⟩ ⟨by omega, by omega⟩,
             hconv (m ⟨i + 1, hi⟩).2 v.2 ⟨by omega, le_refl _⟩ ⟨by omega, by omega⟩, by omega⟩
    · exact ⟨hconv (m ⟨i + 1, hi⟩).2 v.2 ⟨le_refl _, by omega⟩ ⟨by omega, by omega⟩,
             hconv (m ⟨i + 1, hi⟩).2 u.2 ⟨by omega, le_refl _⟩ ⟨by omega, by omega⟩, by omega⟩
  -- Now prove `HasBalancedPair D` by contradiction (`by_contra hno`) using the 5-line chain induction!
  by_contra hno
  -- Step A: For every `i` with `i + 1 < k`, `¬ (LProp i ∧ RProp i)`!
  have hno_both : ∀ (i : ℕ) (hi : i + 1 < k), LProp i hi → ¬ RProp i hi := by
    intro i hi hL hR
    apply hno
    have hne : m ⟨i, by omega⟩ ≠ m ⟨i + 1, hi⟩ := fun h => by
      have := e.injective (Subtype.ext h); simp at this
    have h12 : ¬ m ⟨i, by omega⟩ ≤ m ⟨i + 1, hi⟩ := fun h => hm_min ⟨i + 1, hi⟩ _ (lt_of_le_of_ne h hne)
    have h21 : ¬ m ⟨i + 1, hi⟩ ≤ m ⟨i, by omega⟩ := fun h => hm_min ⟨i, by omega⟩ _ (lt_of_le_of_ne h hne.symm)
    exact hasBalancedPair_of_veryGoodPair h12 h21
      (fun z => by simp [hm_min ⟨i, by omega⟩ z, hm_min ⟨i + 1, hi⟩ z]) hL hR
  -- Step B: By induction on `i`, `LProp i hi` holds for ALL `i` with `i + 1 < k`!
  have hL_all : ∀ (i : ℕ) (hi : i + 1 < k), LProp i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      by_contra hnotL0
      obtain ⟨hxD, hyD, hr01⟩ := hnotL_info 0 hi hnotL0
      apply hno
      refine hvgp_corner ⟨0, by omega⟩ hxD hyD (fun j hj => by change j.1 < 0 at hj; omega) (fun j hj => ?_)
      by_cases h1 : j = ⟨0 + 1, hi⟩
      · rw [h1]; exact hr01
      · have hlt : (⟨0 + 1, hi⟩ : Fin k) < j := lt_of_le_of_ne (Nat.succ_le_of_lt hj) (Ne.symm h1)
        have := hm_row_lt hlt; omega
    | succ i ih =>
      intro hi
      have hLi : LProp i (by omega) := ih (by omega)
      have hnotRi : ¬ RProp i (by omega) := hno_both i (by omega) hLi
      obtain ⟨_, _, hci⟩ := hnotR_info i (by omega) hnotRi
      by_contra hnotLs
      obtain ⟨hxD, hyD, hrs⟩ := hnotL_info (i + 1) hi hnotLs
      apply hno
      refine hvgp_corner ⟨i + 1, by omega⟩ hxD hyD (fun j hj => ?_) (fun j hj => ?_)
      · by_cases h1 : j = ⟨i, by omega⟩
        · rw [h1]; exact hci
        · have hlt : j < ⟨i, by omega⟩ := lt_of_le_of_ne (Nat.le_of_lt_succ hj) h1
          have := hm_col_gt hlt; omega
      · by_cases h1 : j = ⟨i + 1 + 1, hi⟩
        · rw [h1]; exact hrs
        · have hlt : (⟨i + 1 + 1, hi⟩ : Fin k) < j := lt_of_le_of_ne (Nat.succ_le_of_lt hj) (Ne.symm h1)
          have := hm_row_lt hlt; omega
  -- Step C: At `i = k - 2`, `LProp (k - 2)` holds, so `¬ RProp (k - 2)` holds ⇒ corner at `m (k - 1)` is a Very Good Pair!
  have hk_sub : (k - 2) + 1 < k := by omega
  have hnotR_last : ¬ RProp (k - 2) hk_sub := hno_both (k - 2) hk_sub (hL_all (k - 2) hk_sub)
  obtain ⟨hxD, hyD, hc_last⟩ := hnotR_info (k - 2) hk_sub hnotR_last
  apply hno
  refine hvgp_corner ⟨(k - 2) + 1, hk_sub⟩ hxD hyD (fun j hj => ?_) (fun j hj => ?_)
  · by_cases h1 : j = ⟨k - 2, by omega⟩
    · rw [h1]; exact hc_last
    · have hlt : j < ⟨k - 2, by omega⟩ := lt_of_le_of_ne (Nat.le_of_lt_succ hj) h1
      have := hm_col_gt hlt; omega
  · exfalso; have := j.2; change (k - 2) + 1 < j.1 at hj; omega

/-- **Unified Grid-Convex Theorem (strictly generalizing Olson & Sagan 2018 Theorem 4.1)**:
Every finite non-total order-convex subset `D ⊆ ℕ × ℕ` satisfies `HasBalancedPair D`! -/
theorem hasBalancedPair_of_gridConvex {D : Set (ℕ × ℕ)} [Finite D]
    (hnt : ¬ Std.Total (α := D) (· ≤ ·)) (hconv : IsGridConvex D) :
    HasBalancedPair D := by
  classical
  suffices h : ∀ n : ℕ, ∀ (S : Set (ℕ × ℕ)) [Finite S],
      Nat.card S = n → ¬ Std.Total (α := S) (· ≤ ·) → IsGridConvex S → HasBalancedPair S from
    h (Nat.card D) D rfl hnt hconv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S _ hcard hSnt hSconv
    let _ : Fintype S := Fintype.ofFinite S
    by_cases h2min : ∃ x y : S, x ≠ y ∧ (∀ z : S, ¬ z < x) ∧ (∀ z : S, ¬ z < y)
    · exact hasBalancedPair_of_gridConvex_ge2 hSconv h2min
    · -- Unique minimal element `b : S`! Delete it via `hasBalancedPair_iff_erase_bot`!
      have hSne : (Finset.univ : Finset S).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hSnt; refine ⟨fun x _ => absurd (Finset.mem_univ x) (by rw [hemp]; simp)⟩
      obtain ⟨b, _, hb_min⟩ := Finset.exists_minimal (s := (Finset.univ : Finset S)) hSne
      have hb_isMin : ∀ z : S, ¬ z < b := fun z hzb =>
        not_lt_of_ge (hb_min (Finset.mem_univ z) (le_of_lt hzb)) hzb
      have hb_bot : ∀ z : S, b ≤ z := by
        intro z
        obtain ⟨m, hm_le, hm_min⟩ := Finset.exists_minimal
          (s := Finset.univ.filter fun u : S => u ≤ z)
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_refl z⟩⟩
        have hmz : m ≤ z := (Finset.mem_filter.mp hm_le).2
        have hm_isMin : ∀ u : S, ¬ u < m := fun u hum =>
          not_lt_of_ge (hm_min (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_trans (le_of_lt hum) hmz⟩) (le_of_lt hum)) hum
        have hmb : m = b := by
          by_contra hne; exact h2min ⟨m, b, hne, hm_isMin, hb_isMin⟩
        exact hmb ▸ hmz
      rw [hasBalancedPair_iff_erase_bot hb_bot]
      let S' : Set (ℕ × ℕ) := S \ {b.1}
      have : Finite S' := ((Set.toFinite S).subset Set.diff_subset).to_subtype
      -- Order isomorphism `{x : S // x ≠ b} ≃o S'`!
      let iso : {x : S // x ≠ b} ≃o S' :=
        { toFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun h => y.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      rw [hasBalancedPair_of_orderIso iso]
      have hS'_nt : ¬ Std.Total (α := S') (· ≤ ·) := by
        intro htot; apply hSnt; refine ⟨fun x y => ?_⟩
        by_cases hx : x = b
        · exact Or.inl (hx ▸ hb_bot y)
        · by_cases hy : y = b
          · exact Or.inr (hy ▸ hb_bot x)
          · exact htot.total (iso ⟨x, hx⟩) (iso ⟨y, hy⟩)
      have hS'_conv : IsGridConvex S' := isGridConvex_erase_min hSconv (fun z hz hlt => hb_isMin ⟨z, hz⟩ hlt)
      have hS'_card : Nat.card S' < n := by
        rw [← hcard, ← Nat.card_congr iso.toEquiv]
        have h1 : Nat.card {x : S // x ≠ b} = Fintype.card {x : S // x ≠ b} := Nat.card_eq_fintype_card
        have h2 : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
        rw [h1, h2]
        have hc := Fintype.card_subtype_compl (fun x : S => x = b)
        rw [Fintype.card_subtype_eq] at hc
        have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨b⟩
        have hsub : Fintype.card {x : S // x ≠ b} = Fintype.card S - 1 := by
          convert hc using 1
        omega
      exact ih _ hS'_card S' rfl hS'_nt hS'_conv

/-- **Product of Two Chains `Fin m × Fin n` (`m ≥ 2, n ≥ 2`)** (Olson & Sagan 2018, Theorem 3.8):
Direct corollary of `hasBalancedPair_of_gridConvex`! -/
theorem hasBalancedPair_prod_chains {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    HasBalancedPair (Fin m × Fin n) := by
  let D : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 < m ∧ p.2 < n}
  have : Finite D := by
    have hsub : D ⊆ ((Finset.range m ×ˢ Finset.range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩; simp [ha, hb]
    exact (Set.Finite.subset (Finset.finite_toSet (Finset.range m ×ˢ Finset.range n)) hsub).to_subtype
  let iso : (Fin m × Fin n) ≃o D :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun q => (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  rw [hasBalancedPair_of_orderIso iso]
  apply hasBalancedPair_of_gridConvex
  · intro htot
    have h := htot.total ⟨(0, 1), by omega, by omega⟩ ⟨(1, 0), by omega, by omega⟩
    rcases h with h1 | h2
    · change 0 ≤ 1 ∧ 1 ≤ 0 at h1; omega
    · change 1 ≤ 0 ∧ 0 ≤ 1 at h2; omega
  · intro a b z ha hb haz hzb
    exact ⟨lt_of_le_of_lt hzb.1 hb.1, lt_of_le_of_lt hzb.2 hb.2⟩

/-- **Skew Young Diagrams `λ / μ`** (Olson & Sagan 2018, Theorem 4.1 — covers standard Young diagrams
when `μ = 0` and all skew diagrams `λ / μ`!): -/
theorem hasBalancedPair_skewYoungDiagram {k : ℕ} (lam mu : ℕ → ℕ)
    (hlam_anti : Antitone lam) (hmu_anti : Antitone mu)
    (hfin : Finite ({p : ℕ × ℕ | p.1 < k ∧ mu p.1 ≤ p.2 ∧ p.2 < lam p.1} : Set (ℕ × ℕ)) := by
      have hsub : ({p : ℕ × ℕ | p.1 < k ∧ mu p.1 ≤ p.2 ∧ p.2 < lam p.1} : Set (ℕ × ℕ)) ⊆
          ((Finset.range k ×ˢ Finset.range (lam 0) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        rintro ⟨a, b⟩ ⟨ha, _, hb⟩
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        exact ⟨ha, lt_of_lt_of_le hb (hlam_anti (Nat.zero_le a))⟩
      exact (Set.Finite.subset (Finset.finite_toSet (Finset.range k ×ˢ Finset.range (lam 0))) hsub).to_subtype)
    (hnt : ¬ Std.Total (α := ({p : ℕ × ℕ | p.1 < k ∧ mu p.1 ≤ p.2 ∧ p.2 < lam p.1} : Set (ℕ × ℕ))) (· ≤ ·)) :
    HasBalancedPair ({p : ℕ × ℕ | p.1 < k ∧ mu p.1 ≤ p.2 ∧ p.2 < lam p.1} : Set (ℕ × ℕ)) := by
  refine hasBalancedPair_of_gridConvex hnt ?_
  intro a b z ha hb haz hzb
  refine ⟨lt_of_le_of_lt hzb.1 hb.1, ?_, ?_⟩
  · exact le_trans (hmu_anti haz.1) (le_trans ha.2.1 haz.2)
  · exact lt_of_le_of_lt hzb.2 (lt_of_lt_of_le hb.2.2 (hlam_anti hzb.1))

/-- **Shifted Young Diagrams** (Olson & Sagan 2018, Theorem 4.1 shifted case!): -/
theorem hasBalancedPair_shiftedYoungDiagram {k : ℕ} (lam : ℕ → ℕ)
    (hstrict : ∀ i : ℕ, i + 1 < k → lam (i + 1) < lam i)
    (hfin : Finite ({p : ℕ × ℕ | p.1 < k ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + lam p.1} : Set (ℕ × ℕ)) := by
      have hmono_right : ∀ {i j : ℕ}, i ≤ j → j < k → j + lam j ≤ i + lam i := by
        intro i j hij hjk
        induction j with
        | zero =>
          have hi0 : i = 0 := by omega
          rw [hi0]
        | succ j ih =>
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_refl _
          · have h1 := hstrict j hjk; have h2 := ih (Nat.le_of_lt_succ hlt) (by omega); omega
      have hsub : ({p : ℕ × ℕ | p.1 < k ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + lam p.1} : Set (ℕ × ℕ)) ⊆
          ((Finset.range k ×ˢ Finset.range (0 + lam 0) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        rintro ⟨a, b⟩ ⟨ha, _, hb⟩
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        exact ⟨ha, lt_of_lt_of_le hb (hmono_right (Nat.zero_le a) ha)⟩
      exact (Set.Finite.subset (Finset.finite_toSet (Finset.range k ×ˢ Finset.range (0 + lam 0))) hsub).to_subtype)
    (hnt : ¬ Std.Total (α := ({p : ℕ × ℕ | p.1 < k ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + lam p.1} : Set (ℕ × ℕ))) (· ≤ ·)) :
    HasBalancedPair ({p : ℕ × ℕ | p.1 < k ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + lam p.1} : Set (ℕ × ℕ)) := by
  let D : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 < k ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + lam p.1}
  have hmono_right : ∀ {i j : ℕ}, i ≤ j → j < k → j + lam j ≤ i + lam i := by
    intro i j hij hjk
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      rw [hi0]
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · have h1 := hstrict j hjk
        have h2 := ih (Nat.le_of_lt_succ hlt) (by omega)
        omega
  -- Since `D` is NOT a chain, we MUST have `2 ≤ k`, `3 ≤ lam 0`, and `1 ≤ lam 1`!
  -- (If `k ≤ 1`, all points have `p.1 = 0` ⇒ chain! If `lam 1 = 0`, all points have `p.1 = 0` ⇒ chain!
  --  If `lam 0 ≤ 2`, then `lam 1 ≤ 1`, so `D ⊆ {(0,0),(0,1),(1,1)}` which is a 3-chain!)
  have hk2 : 2 ≤ k := by
    by_contra hlt; apply hnt; refine ⟨fun x y => ?_⟩
    have hx : x.1.1 = 0 := by have := x.2.1; omega
    have hy : y.1.1 = 0 := by have := y.2.1; omega
    rcases le_total x.1.2 y.1.2 with h | h
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩
  have hlam1 : 1 ≤ lam 1 := by
    by_contra h0
    apply hnt; refine ⟨fun x y => ?_⟩
    have hx : x.1.1 = 0 := by
      by_contra hne
      have h1 : 1 ≤ x.1.1 := by omega
      have h2 := hmono_right h1 x.2.1
      have h3 := x.2.2.1; have h4 := x.2.2.2; omega
    have hy : y.1.1 = 0 := by
      by_contra hne
      have h1 : 1 ≤ y.1.1 := by omega
      have h2 := hmono_right h1 y.2.1
      have h3 := y.2.2.1; have h4 := y.2.2.2; omega
    rcases le_total x.1.2 y.1.2 with h | h
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩
  have hlam0 : 3 ≤ lam 0 := by
    by_contra hle2
    apply hnt; refine ⟨fun x y => ?_⟩
    have h01 := hstrict 0 (by omega)
    -- Every `(i, j) ∈ D` satisfies `i ≤ j < 0 + lam 0 ≤ 2`, so `D ⊆ {(0,0), (0,1), (1,1)}` — a chain!
    have hx_bd : x.1.2 < 2 := lt_of_lt_of_le x.2.2.2 (le_trans (hmono_right (Nat.zero_le _) x.2.1) (by omega))
    have hy_bd : y.1.2 < 2 := lt_of_lt_of_le y.2.2.2 (le_trans (hmono_right (Nat.zero_le _) y.2.1) (by omega))
    have hx1 := x.2.2.1; have hy1 := y.2.2.1
    change (x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2) ∨ (y.1.1 ≤ x.1.1 ∧ y.1.2 ≤ x.1.2)
    omega
  -- Now `x = (0, 2)` and `y = (1, 1)` are BOTH in `D`, and `(x, y)` is a Very Good Pair!
  have hlam0_gt : 2 < 0 + lam 0 := by omega
  have hlam1_gt : 1 < 1 + lam 1 := by omega
  let x : D := ⟨(0, 2), by omega, by omega, hlam0_gt⟩
  let y : D := ⟨(1, 1), by omega, by omega, hlam1_gt⟩
  have hxy : ¬ x ≤ y := by change ¬ (0 ≤ 1 ∧ 2 ≤ 1); omega
  have hyx : ¬ y ≤ x := by change ¬ (1 ≤ 0 ∧ 1 ≤ 2); omega
  have hD_eq : ∀ z : D, z < x ↔ z < y := by
    intro z
    have hz1 := z.2.2.1
    constructor
    · intro hzx
      have h1 : z.1.1 ≤ 0 ∧ z.1.2 ≤ 2 := le_of_lt hzx
      have hne : z.1 ≠ (0, 2) := fun h => ne_of_lt hzx (Subtype.ext h)
      have hz2 : z.1.2 ≤ 1 := by by_contra hc; apply hne; apply Prod.ext <;> omega
      exact lt_of_le_of_ne (show z.1.1 ≤ 1 ∧ z.1.2 ≤ 1 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.1) h; dsimp [y] at this; omega)
    · intro hzy
      have h1 : z.1.1 ≤ 1 ∧ z.1.2 ≤ 1 := le_of_lt hzy
      have hne : z.1 ≠ (1, 1) := fun h => ne_of_lt hzy (Subtype.ext h)
      have hz0 : z.1.1 = 0 := by by_contra hr; apply hne; apply Prod.ext <;> omega
      exact lt_of_le_of_ne (show z.1.1 ≤ 0 ∧ z.1.2 ≤ 2 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.2) h; dsimp [x] at this; omega)
  refine hasBalancedPair_of_veryGoodPair hxy hyx hD_eq ?_ ?_
  · -- `U(x) \ U(y)` all have `row = 0` ⇒ chain!
    intro u v hxu hnyu hxv hnyv
    have hu1 : 0 ≤ u.1.1 ∧ 2 ≤ u.1.2 := le_of_lt hxu
    have hv1 : 0 ≤ v.1.1 ∧ 2 ≤ v.1.2 := le_of_lt hxv
    have hur : u.1.1 = 0 := by
      by_contra hne; apply hnyu
      exact lt_of_le_of_ne (show 1 ≤ u.1.1 ∧ 1 ≤ u.1.2 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.2) h; dsimp [y] at this; omega)
    have hvr : v.1.1 = 0 := by
      by_contra hne; apply hnyv
      exact lt_of_le_of_ne (show 1 ≤ v.1.1 ∧ 1 ≤ v.1.2 by omega)
        (fun h => by have := congrArg (fun p : D => p.1.2) h; dsimp [y] at this; omega)
    rcases le_total u.1.2 v.1.2 with h | h
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩
  · -- `U(y) \ U(x)` is EMPTY (every `(r, c) > (1, 1)` has `c ≥ r ≥ 1` and `(r, c) ≠ (1, 1)`;
    -- if `c = 1` then `r ≤ c = 1` forces `r = 1`, contradiction!) ⇒ vacuously a chain!
    intro u _ hyu hnxu
    exfalso
    have hu1 : 1 ≤ u.1.1 ∧ 1 ≤ u.1.2 := le_of_lt hyu
    have hu_diag := u.2.2.1
    have hne : u.1 ≠ (1, 1) := fun h => ne_of_lt hyu (Subtype.ext h).symm
    have huc2 : 2 ≤ u.1.2 := by by_contra hlt; apply hne; apply Prod.ext <;> omega
    exact hnxu (lt_of_le_of_ne (show 0 ≤ u.1.1 ∧ 2 ≤ u.1.2 by omega)
      (fun h => by have := congrArg (fun p : D => p.1.1) h; dsimp [x] at this; omega))

/-! ### Part 2: Anti-Automorphisms (Olson & Sagan 2018, Cor. 2.5 & Prop. 2.6) -/

section AntiAutAndLattices

variable {P : Type*} [Finite P] [PartialOrder P]

/-- **Olson & Sagan (2018) Proposition 2.6**:
If `σ : P ≃o Pᵒᵈ` is an anti-automorphism fixing two distinct points `x ≠ y`, then
`compProb P x y = 1 / 2` (so `(x, y)` is `1/2`-balanced)! -/
theorem compProb_eq_half_of_antiAut_two_fixed (σ : P ≃o Pᵒᵈ) {x y : P} (hne : x ≠ y)
    (hx : OrderDual.ofDual (σ x) = x) (hy : OrderDual.ofDual (σ y) = y) :
    compProb P x y = 1 / 2 := by
  have h1 : compProb P x y = compProb Pᵒᵈ (σ x) (σ y) := (compProb_orderIso σ x y).symm
  have h2 : compProb Pᵒᵈ (σ x) (σ y) = compProb P y x := by
    have hσx : σ x = OrderDual.toDual x := by simpa using congrArg OrderDual.toDual hx
    have hσy : σ y = OrderDual.toDual y := by simpa using congrArg OrderDual.toDual hy
    rw [hσx, hσy, compProb_dual]
  have hsym : compProb P x y = compProb P y x := h1.trans h2
  have hsum := compProb_add_swap hne
  linarith

/-- **Olson & Sagan (2018) Corollary 2.5**:
If `σ : P ≃o Pᵒᵈ` is an anti-automorphism whose square is not the identity (`∃ x, ofDual (σ (ofDual (σ x))) ≠ x`),
then `P` has a nontrivial automorphism and hence `HasBalancedPair P`! -/
theorem hasBalancedPair_of_antiAut_sq_ne_one (σ : P ≃o Pᵒᵈ)
    (hsq : ∃ x : P, OrderDual.ofDual (σ (OrderDual.ofDual (σ x))) ≠ x) :
    HasBalancedPair P := by
  let τ : P ≃o P :=
    { toFun := fun x => OrderDual.ofDual (σ (OrderDual.ofDual (σ x)))
      invFun := fun x => σ.symm (OrderDual.toDual (σ.symm (OrderDual.toDual x)))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_rel_iff' := fun {a b} => by
        change OrderDual.ofDual (σ (OrderDual.ofDual (σ a))) ≤
            OrderDual.ofDual (σ (OrderDual.ofDual (σ b))) ↔ a ≤ b
        constructor
        · intro h
          have h1 : σ (OrderDual.ofDual (σ b)) ≤ σ (OrderDual.ofDual (σ a)) := h
          have h2 : OrderDual.ofDual (σ b) ≤ OrderDual.ofDual (σ a) := σ.map_rel_iff.mp h1
          have h3 : σ a ≤ σ b := h2
          exact σ.map_rel_iff.mp h3
        · intro h
          have h1 : σ a ≤ σ b := σ.map_rel_iff.mpr h
          have h2 : OrderDual.ofDual (σ b) ≤ OrderDual.ofDual (σ a) := h1
          exact σ.map_rel_iff.mpr h2 }
  obtain ⟨x, hx⟩ := hsq
  exact hasBalancedPair_of_nontrivial_aut τ ⟨x, hx⟩

/-! ### Part 3: Classical Lattices Are `1/2`-Balanced (Olson & Sagan 2018, Section 3) -/

/-- **Distributive Lattice of Lower Sets (Olson & Sagan 2018, Prop. 3.4)**:
If `P` has an automorphism `φ` with a 2-cycle `(x, y)` (`φ x = y`, `φ y = x`, `x ≠ y`), then
the distributive lattice `LowerSet P` of all lower ideals of `P` has a `1/2`-balanced pair! -/
theorem hasHalfBalancedPair_lowerSet_of_swap (φ : P ≃o P) {x y : P} (hne : x ≠ y)
    (hxy : φ x = y) (hyx : φ y = x) :
    ∃ A B : LowerSet P, compProb (LowerSet P) A B = 1 / 2 := by
  let ψ : LowerSet P ≃o LowerSet P :=
    { toFun := fun I => ⟨φ '' (I : Set P), fun a b hba ha => by
        rcases ha with ⟨w, hw, rfl⟩
        refine ⟨φ.symm b, I.lower (by
          have : φ (φ.symm b) ≤ φ w := by simpa using hba
          exact φ.map_rel_iff.mp this) hw, by simp⟩⟩
      invFun := fun I => ⟨φ.symm '' (I : Set P), fun a b hba ha => by
        rcases ha with ⟨w, hw, rfl⟩
        refine ⟨φ b, I.lower (by
          have : φ.symm (φ b) ≤ φ.symm w := by simpa using hba
          exact φ.symm.map_rel_iff.mp this) hw, by simp⟩⟩
      left_inv := fun I => by
        ext z; simp only [LowerSet.mem_mk, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; rw [OrderIso.symm_apply_apply] at h; exact h ▸ hw
        · intro hz; exact ⟨φ z, ⟨z, hz, rfl⟩, by simp⟩
      right_inv := fun I => by
        ext z; simp only [LowerSet.mem_mk, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; rw [OrderIso.apply_symm_apply] at h; exact h ▸ hw
        · intro hz; exact ⟨φ.symm z, ⟨z, hz, rfl⟩, by simp⟩
      map_rel_iff' := fun {I J} => by
        change (φ '' (I : Set P) ⊆ φ '' (J : Set P)) ↔ ((I : Set P) ⊆ (J : Set P))
        exact Set.image_subset_image_iff φ.injective }
  let Ix : LowerSet P := LowerSet.Iic x
  let Iy : LowerSet P := LowerSet.Iic y
  have hI_ne : Ix ≠ Iy := by
    intro heq
    have h1 : x ≤ y := by
      have : x ∈ (Iy : Set P) := heq ▸ (le_refl x : x ∈ (Ix : Set P))
      exact this
    have h2 : y ≤ x := by
      have : y ∈ (Ix : Set P) := heq.symm ▸ (le_refl y : y ∈ (Iy : Set P))
      exact this
    exact hne (le_antisymm h1 h2)
  have hIx : ψ Ix = Iy := by
    ext z; simp only [ψ, Ix, Iy, LowerSet.mem_mk, Set.mem_image, LowerSet.mem_Iic_iff]
    constructor
    · rintro ⟨w, hwx, rfl⟩; exact hxy ▸ φ.monotone hwx
    · intro hzy
      refine ⟨φ.symm z, ?_, by simp⟩
      have : φ (φ.symm z) ≤ φ x := by simpa [hxy] using hzy
      exact φ.map_rel_iff.mp this
  have hIy : ψ Iy = Ix := by
    ext z; simp only [ψ, Ix, Iy, LowerSet.mem_mk, Set.mem_image, LowerSet.mem_Iic_iff]
    constructor
    · rintro ⟨w, hwy, rfl⟩; exact hyx ▸ φ.monotone hwy
    · intro hzx
      refine ⟨φ.symm z, ?_, by simp⟩
      have : φ (φ.symm z) ≤ φ y := by simpa [hyx] using hzx
      exact φ.map_rel_iff.mp this
  exact ⟨Ix, Iy, compProb_eq_half_of_swap ψ hI_ne hIx hIy⟩

/-- **Boolean Lattice `Finset (Fin n)` (`n ≥ 2`) Is `1/2`-Balanced** (Olson & Sagan 2018, Cor. 3.1)! -/
theorem hasHalfBalancedPair_booleanLattice {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Finset (Fin n), compProb (Finset (Fin n)) A B = 1 / 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let φ : Finset (Fin n) ≃o Finset (Fin n) :=
    { toFun := fun s => s.map sw.toEmbedding
      invFun := fun s => s.map sw.symm.toEmbedding
      left_inv := fun s => by ext x; simp [sw]
      right_inv := fun s => by ext x; simp [sw]
      map_rel_iff' := fun {a b} => by
        change a.map sw.toEmbedding ⊆ b.map sw.toEmbedding ↔ a ⊆ b
        exact Finset.map_subset_map }
  have hne : ({i0} : Finset (Fin n)) ≠ {i1} := by
    intro h
    have : i0 ∈ ({i1} : Finset (Fin n)) := h ▸ Finset.mem_singleton_self i0
    rw [Finset.mem_singleton] at this
    have := congrArg Fin.val this; simp [i0, i1] at this
  have h1 : φ {i0} = {i1} := by ext x; simp [φ, sw]
  have h2 : φ {i1} = {i0} := by ext x; simp [φ, sw]
  exact ⟨{i0}, {i1}, compProb_eq_half_of_swap φ hne h1 h2⟩

instance {n : ℕ} : Finite (Setoid (Fin n)) :=
  Finite.of_injective (fun s : Setoid (Fin n) => s.r)
    (fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))

/-- **Set Partition Lattice `Setoid (Fin n)` (`n ≥ 3`) Is `1/2`-Balanced**
(Olson & Sagan 2018, Cor. 3.2)! -/
theorem hasHalfBalancedPair_setPartitionLattice {n : ℕ} (hn : 3 ≤ n) :
    ∃ π₁ π₂ : Setoid (Fin n), compProb (Setoid (Fin n)) π₁ π₂ = 1 / 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let comapSw (s : Setoid (Fin n)) : Setoid (Fin n) := Setoid.comap sw s
  let φ : Setoid (Fin n) ≃o Setoid (Fin n) :=
    { toFun := comapSw
      invFun := comapSw
      left_inv := fun s => by
        ext a b; change s.r (sw (sw a)) (sw (sw b)) ↔ s.r a b
        simp [sw]
      right_inv := fun s => by
        ext a b; change s.r (sw (sw a)) (sw (sw b)) ↔ s.r a b
        simp [sw]
      map_rel_iff' := fun {s t} => by
        change (∀ a b, s.r (sw a) (sw b) → t.r (sw a) (sw b)) ↔ (∀ a b, s.r a b → t.r a b)
        constructor
        · intro h a b hab
          have := h (sw a) (sw b) (by simpa [sw] using hab)
          simpa [sw] using this
        · intro h a b hab; exact h (sw a) (sw b) hab }
  -- `π₁` merges only `{0, 2}`; `π₂` merges only `{1, 2}`!
  let π₁ : Setoid (Fin n) :=
    { r := fun a b => a = b ∨ (a = i0 ∧ b = i2) ∨ (a = i2 ∧ b = i0)
      iseqv := ⟨fun _ => Or.inl rfl,
        fun h => by rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
        fun h1 h2 => by
          rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all [i0, i2]⟩ }
  let π₂ : Setoid (Fin n) := comapSw π₁
  have hne : π₁ ≠ π₂ := by
    intro h
    have h02 : π₁.r i0 i2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [h] at h02
    change π₁.r (sw i0) (sw i2) at h02
    have hsw0 : sw i0 = i1 := Equiv.swap_apply_left i0 i1
    have hsw2 : sw i2 = i2 := Equiv.swap_apply_of_ne_of_ne
      (by intro heq; have := congrArg Fin.val heq; simp [i0, i2] at this)
      (by intro heq; have := congrArg Fin.val heq; simp [i1, i2] at this)
    rw [hsw0, hsw2] at h02
    rcases h02 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      (have := congrArg Fin.val h1; simp [i0, i1, i2] at this)
  have h1 : φ π₁ = π₂ := rfl
  have h2 : φ π₂ = π₁ := φ.left_inv π₁
  exact ⟨π₁, π₂, compProb_eq_half_of_swap φ hne h1 h2⟩

/-- **Subspace Lattice `Submodule K (Fin n → K)` (`n ≥ 2`, finite field `K`) Is `1/2`-Balanced**
(Olson & Sagan 2018, Cor. 3.3)! -/
theorem hasHalfBalancedPair_subspaceLattice (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ U V : Submodule K (Fin n → K), compProb (Submodule K (Fin n → K)) U V = 1 / 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let eLin : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.funCongrLeft K K sw
  let φ : Submodule K (Fin n → K) ≃o Submodule K (Fin n → K) :=
    Submodule.orderIsoMapComap eLin
  let e0 : Fin n → K := Pi.single i0 1
  let e1 : Fin n → K := Pi.single i1 1
  let U : Submodule K (Fin n → K) := Submodule.span K {e0}
  let V : Submodule K (Fin n → K) := Submodule.span K {e1}
  have he0_sw : eLin e0 = e1 := by
    ext j
    change e0 (sw j) = e1 j
    by_cases h0 : j = i0
    · subst h0; simp [e0, e1, sw, Pi.single_apply, show i1 ≠ i0 by intro h; have := congrArg Fin.val h; simp [i0, i1] at this]
    · by_cases h1 : j = i1
      · subst h1; simp [e0, e1, sw, Pi.single_apply]
      · have hswj : sw j = j := Equiv.swap_apply_of_ne_of_ne h0 h1
        simp [e0, e1, hswj, Pi.single_apply, h0, h1]
  have he1_sw : eLin e1 = e0 := by
    ext j
    change e1 (sw j) = e0 j
    by_cases h0 : j = i0
    · subst h0; simp [e0, e1, sw, Pi.single_apply]
    · by_cases h1 : j = i1
      · subst h1; simp [e0, e1, sw, Pi.single_apply, show i0 ≠ i1 by intro h; have := congrArg Fin.val h; simp [i0, i1] at this]
      · have hswj : sw j = j := Equiv.swap_apply_of_ne_of_ne h0 h1
        simp [e0, e1, hswj, Pi.single_apply, h0, h1]
  have hne : U ≠ V := by
    intro heq
    have hmem : e0 ∈ V := heq ▸ Submodule.subset_span (Set.mem_singleton e0)
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 := congrFun hc i0
    simp [e0, e1, Pi.single_apply, show i0 ≠ i1 by intro h; have := congrArg Fin.val h; simp [i0, i1] at this] at h0
  have h1 : φ U = V := by
    change Submodule.map (eLin : (Fin n → K) →ₗ[K] (Fin n → K)) (Submodule.span K {e0}) = Submodule.span K {e1}
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (fun v => Submodule.span K {v}) he0_sw
  have h2 : φ V = U := by
    change Submodule.map (eLin : (Fin n → K) →ₗ[K] (Fin n → K)) (Submodule.span K {e1}) = Submodule.span K {e0}
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (fun v => Submodule.span K {v}) he1_sw
  exact ⟨U, V, compProb_eq_half_of_swap φ hne h1 h2⟩

end AntiAutAndLattices

/-! ### Part 4: Dimension-2 Posets Avoiding `312` and `231` (Olson & Sagan 2018, Prop. 5.1) -/

/-- The dimension-2 poset `DimTwoPoset π` associated to a permutation `π : Equiv.Perm (Fin n)`:
elements are `Fin n` ordered by `a ≤ b ↔ a ≤ b ∧ π a ≤ π b` (intersection of natural order and `π`)! -/
structure DimTwoPoset {n : ℕ} (π : Equiv.Perm (Fin n)) where
  val : Fin n
  deriving DecidableEq

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : Finite (DimTwoPoset π) :=
  Finite.of_equiv (Fin n) ⟨DimTwoPoset.mk, DimTwoPoset.val, fun _ => rfl, fun _ => rfl⟩

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : PartialOrder (DimTwoPoset π) where
  le a b := a.val ≤ b.val ∧ π a.val ≤ π b.val
  le_refl a := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
  le_antisymm a b h1 h2 := by
    cases a; cases b; congr; exact le_antisymm h1.1 h2.1

/-- **Olson & Sagan (2018) Proposition 5.1**:
If `π : Equiv.Perm (Fin n)` has an inversion `i < j`, `π j < π i` avoiding the patterns `312`
and `231` (meaning every element strictly between `i` and `j` has `π`-value strictly between
`π j` and `π i`, and no element outside `[i, j]` has `π`-value between `π j` and `π i`),
then `i` and `j` are twins in `DimTwoPoset π`, so `compProb (DimTwoPoset π) ⟨i⟩ ⟨j⟩ = 1 / 2`! -/
theorem compProb_eq_half_of_dimTwo_avoiding_312_231 {n : ℕ} (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) (hinv : π j < π i)
    -- No `312` or `231` containing `(i, j)`:
    (hno_mid_hi : ∀ k : Fin n, i < k → k < j → π k < π i)
    (hno_mid_lo : ∀ k : Fin n, i < k → k < j → π j < π k)
    (hno_left_mid : ∀ k : Fin n, k < i → ¬ (π j < π k ∧ π k < π i))
    (hno_right_mid : ∀ k : Fin n, j < k → ¬ (π j < π k ∧ π k < π i)) :
    compProb (DimTwoPoset π) ⟨i⟩ ⟨j⟩ = 1 / 2 := by
  have hne : (⟨i⟩ : DimTwoPoset π) ≠ ⟨j⟩ := fun h => ne_of_lt hij (congrArg DimTwoPoset.val h)
  have h12 : ¬ (⟨i⟩ : DimTwoPoset π) ≤ ⟨j⟩ := fun h => not_lt_of_ge h.2 hinv
  have h21 : ¬ (⟨j⟩ : DimTwoPoset π) ≤ ⟨i⟩ := fun h => not_lt_of_ge h.1 hij
  have hD_eq : ∀ z : DimTwoPoset π, z < ⟨i⟩ ↔ z < ⟨j⟩ := by
    intro ⟨k⟩
    constructor
    · intro hki
      have h1 : k ≤ i ∧ π k ≤ π i := le_of_lt hki
      have hkne : k ≠ i := fun h => ne_of_lt hki (by subst h; rfl)
      have hkl : k < i := lt_of_le_of_ne h1.1 hkne
      have hpne : π k ≠ π i := fun h => hkne (π.injective h)
      have hpl : π k < π i := lt_of_le_of_ne h1.2 hpne
      have hpkj : π k < π j := by
        by_contra hge
        have hgt : π j < π k := lt_of_le_of_ne (not_lt.mp hge)
          (fun h => ne_of_lt (lt_trans hkl hij) (π.injective h.symm))
        exact hno_left_mid k hkl ⟨hgt, hpl⟩
      exact lt_of_le_of_ne ⟨le_of_lt (lt_trans hkl hij), le_of_lt hpkj⟩
        (fun h => ne_of_lt (lt_trans hkl hij) (congrArg DimTwoPoset.val h))
    · intro hkj
      have h1 : k ≤ j ∧ π k ≤ π j := le_of_lt hkj
      have hkne : k ≠ j := fun h => ne_of_lt hkj (by subst h; rfl)
      have hkl : k < j := lt_of_le_of_ne h1.1 hkne
      have hki : k < i := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact not_lt_of_ge h1.2 hinv
        · exact not_lt_of_ge h1.2 (hno_mid_lo k hgt hkl)
      exact lt_of_le_of_ne ⟨le_of_lt hki, le_of_lt (lt_of_le_of_lt h1.2 hinv)⟩
        (fun h => ne_of_lt hki (congrArg DimTwoPoset.val h))
  have hU_eq : ∀ z : DimTwoPoset π, ⟨i⟩ < z ↔ ⟨j⟩ < z := by
    intro ⟨k⟩
    constructor
    · intro hik
      have h1 : i ≤ k ∧ π i ≤ π k := le_of_lt hik
      have hkne : i ≠ k := fun h => ne_of_lt hik (by subst h; rfl)
      have hik_lt : i < k := lt_of_le_of_ne h1.1 hkne
      have hjk : j < k := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
        · exact not_lt_of_ge h1.2 hinv
        · exact not_lt_of_ge h1.2 (hno_mid_hi k hik_lt hlt)
      exact lt_of_le_of_ne ⟨le_of_lt hjk, le_of_lt (lt_of_lt_of_le hinv h1.2)⟩
        (fun h => ne_of_lt hjk (congrArg DimTwoPoset.val h))
    · intro hjk
      have h1 : j ≤ k ∧ π j ≤ π k := le_of_lt hjk
      have hkne : j ≠ k := fun h => ne_of_lt hjk (by subst h; rfl)
      have hjk_lt : j < k := lt_of_le_of_ne h1.1 hkne
      have hpne : π j ≠ π k := fun h => hkne (π.injective h)
      have hpl : π j < π k := lt_of_le_of_ne h1.2 hpne
      have hpik : π i < π k := by
        by_contra hle
        have hlt : π k < π i := lt_of_le_of_ne (not_lt.mp hle)
          (fun h => ne_of_lt (lt_trans hij hjk_lt) (π.injective h.symm))
        exact hno_right_mid k hjk_lt ⟨hpl, hlt⟩
      exact lt_of_le_of_ne ⟨le_of_lt (lt_trans hij hjk_lt), le_of_lt hpik⟩
        (fun h => ne_of_lt (lt_trans hij hjk_lt) (congrArg DimTwoPoset.val h))
  exact compProb_eq_half_of_twins hne h12 h21 (fun z _ _ => ⟨hD_eq z, hU_eq z⟩)

end Conj1323
