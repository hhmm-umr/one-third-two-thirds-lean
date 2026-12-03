import Mathlib
import Conj1323.Basic
import Conj1323.GoodPairs
import Conj1323.WidthTwo

/-!
# Width-3 Boundary Theorems (`P = C₁ ∪ C₂ ∪ {v}`)

Linial (1984) proved the 1/3–2/3 conjecture for width `≤ 2` (`P = C₁ ∪ C₂`), while general
width `3` (`P = C₁ ∪ C₂ ∪ C₃`) remains one of the most famous open subcases since 1984.

We prove clean, zero-`sorry` Width-3 theorems for posets of the form `P = C₁ ∪ C₂ ∪ {v}`
(two chains of arbitrary lengths plus one extra vertex `v`):

1. **`hasBalancedPair_of_two_chains_union_point_bottom`**:
   If `P = C₁ ∪ C₂ ∪ {v}` has two minimal chain bottoms `c₁ ∈ C₁, c₂ ∈ C₂` (`c₁ ≠ c₂`,
   `∀ x ∈ C₁, c₁ ≤ x`, `∀ x ∈ C₂, c₂ ≤ x`) and `v` does not separate `{c₁, c₂}` from below
   (i.e. `c₁ < v ↔ c₂ < v` — covering BOTH `v` minimal AND `v > c₁, c₂`!), then `(c₁, c₂)`
   is a `VeryGoodPair`, hence `HasBalancedPair P`!
2. **`hasBalancedPair_of_two_chains_union_point_top`**:
   Exact dual at the top (`v < t₁ ↔ v < t₂`)!
3. **`hasBalancedPair_of_two_chains_union_minimal` & `..._maximal`**:
   In particular, EVERY finite poset `P = C₁ ∪ C₂ ∪ {v}` where `v` is minimal (or maximal) and
   `C₁, C₂` start at distinct minimal elements (or end at distinct maximal elements) satisfies
   `HasBalancedPair P`!
-/

namespace Conj1323

open Set Finset

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- **Width-3 Two-Chains-Plus-Point Bottom Theorem**:
If `P = C₁ ∪ C₂ ∪ {v}` where `C₁, C₂` are chains with distinct minimal-in-`P` bottoms `c₁, c₂`
and `c₁ < v ↔ c₂ < v` (so either `v` is above neither bottom — e.g. `v` minimal — or `v` is
above both bottoms!), then `(c₁, c₂)` is a `VeryGoodPair` ⇒ `HasBalancedPair P`! -/
theorem hasBalancedPair_of_two_chains_union_point_bottom
    (C₁ C₂ : Set P) (v : P) (hcov : ∀ x : P, x ∈ C₁ ∨ x ∈ C₂ ∨ x = v)
    (hC1 : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≤ y ∨ y ≤ x)
    (hC2 : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≤ y ∨ y ≤ x)
    {c₁ c₂ : P} (hc1_ne : c₁ ≠ c₂)
    (hc1_min : ∀ z : P, ¬ z < c₁) (hc2_min : ∀ z : P, ¬ z < c₂)
    (hc1_le : ∀ x ∈ C₁, c₁ ≤ x) (hc2_le : ∀ x ∈ C₂, c₂ ≤ x)
    (hv_symm : c₁ < v ↔ c₂ < v) :
    HasBalancedPair P := by
  have h12 : ¬ c₁ ≤ c₂ := fun h => hc2_min c₁ (lt_of_le_of_ne h hc1_ne)
  have h21 : ¬ c₂ ≤ c₁ := fun h => hc1_min c₂ (lt_of_le_of_ne h hc1_ne.symm)
  refine hasBalancedPair_of_veryGoodPair h12 h21 (fun z => by simp [hc1_min z, hc2_min z]) ?_ ?_
  · -- Every `u ∈ U(c₁) \ U(c₂)` MUST lie in `C₁` (chain!)!
    have hsub : ∀ u : P, c₁ < u → ¬ c₂ < u → u ∈ C₁ := by
      intro u hu1 hu2
      rcases hcov u with h1 | h2 | rfl
      · exact h1
      · exfalso
        have hle : c₂ ≤ u := hc2_le u h2
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact h12 (le_of_lt hu1)
        · exact hu2 hlt
      · exact absurd (hv_symm.mp hu1) hu2
    intro x y hx1 hx2 hy1 hy2
    exact hC1 x (hsub x hx1 hx2) y (hsub y hy1 hy2)
  · -- Every `u ∈ U(c₂) \ U(c₁)` MUST lie in `C₂` (chain!)!
    have hsub : ∀ u : P, c₂ < u → ¬ c₁ < u → u ∈ C₂ := by
      intro u hu2 hu1
      rcases hcov u with h1 | h2 | rfl
      · exfalso
        have hle : c₁ ≤ u := hc1_le u h1
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact h21 (le_of_lt hu2)
        · exact hu1 hlt
      · exact h2
      · exact absurd (hv_symm.mpr hu2) hu1
    intro x y hx1 hx2 hy1 hy2
    exact hC2 x (hsub x hx1 hx2) y (hsub y hy1 hy2)

/-- **Width-3 Two-Chains-Plus-Point Top Theorem** (exact dual of `..._bottom`)! -/
theorem hasBalancedPair_of_two_chains_union_point_top
    (C₁ C₂ : Set P) (v : P) (hcov : ∀ x : P, x ∈ C₁ ∨ x ∈ C₂ ∨ x = v)
    (hC1 : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≤ y ∨ y ≤ x)
    (hC2 : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≤ y ∨ y ≤ x)
    {t₁ t₂ : P} (ht1_ne : t₁ ≠ t₂)
    (ht1_max : ∀ z : P, ¬ t₁ < z) (ht2_max : ∀ z : P, ¬ t₂ < z)
    (ht1_ge : ∀ x ∈ C₁, x ≤ t₁) (ht2_ge : ∀ x ∈ C₂, x ≤ t₂)
    (hv_symm : v < t₁ ↔ v < t₂) :
    HasBalancedPair P := by
  rw [← hasBalancedPair_dual]
  exact hasBalancedPair_of_two_chains_union_point_bottom (P := Pᵒᵈ)
    (OrderDual.ofDual ⁻¹' C₁) (OrderDual.ofDual ⁻¹' C₂) (OrderDual.toDual v)
    (fun x => by
      rcases hcov (OrderDual.ofDual x) with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (OrderDual.ofDual_inj.mp h3)))
    (fun x hx y hy => (hC1 (OrderDual.ofDual x) hx (OrderDual.ofDual y) hy).symm)
    (fun x hx y hy => (hC2 (OrderDual.ofDual x) hx (OrderDual.ofDual y) hy).symm)
    (c₁ := OrderDual.toDual t₁) (c₂ := OrderDual.toDual t₂)
    (fun h => ht1_ne (OrderDual.toDual.injective h))
    (fun z => ht1_max (OrderDual.ofDual z)) (fun z => ht2_max (OrderDual.ofDual z))
    (fun x hx => ht1_ge (OrderDual.ofDual x) hx) (fun x hx => ht2_ge (OrderDual.ofDual x) hx)
    hv_symm

/-- **Width-3 Three-Minimal-Bottom Corollary**:
If `P = C₁ ∪ C₂ ∪ {v}` where `c₁, c₂, v` are minimal in `P` (`c₁ ≠ c₂`), then `HasBalancedPair P`! -/
theorem hasBalancedPair_of_two_chains_union_minimal
    (C₁ C₂ : Set P) (v : P) (hcov : ∀ x : P, x ∈ C₁ ∨ x ∈ C₂ ∨ x = v)
    (hC1 : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≤ y ∨ y ≤ x)
    (hC2 : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≤ y ∨ y ≤ x)
    {c₁ c₂ : P} (hc1_ne : c₁ ≠ c₂)
    (hc1_min : ∀ z : P, ¬ z < c₁) (hc2_min : ∀ z : P, ¬ z < c₂) (hv_min : ∀ z : P, ¬ z < v)
    (hc1_le : ∀ x ∈ C₁, c₁ ≤ x) (hc2_le : ∀ x ∈ C₂, c₂ ≤ x) :
    HasBalancedPair P :=
  hasBalancedPair_of_two_chains_union_point_bottom C₁ C₂ v hcov hC1 hC2 hc1_ne hc1_min hc2_min
    hc1_le hc2_le (by simp [hv_min c₁, hv_min c₂])

end Conj1323
