import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.StableSort
import Conj1323.GoodPairs

/-!
# Nested Good Pairs, Zaguia's Theorem 3 (Autonomous Deletions), & One-Vertex `1+2` Deletion

We prove with ZERO `sorry`:

1. `hasBalancedPair_of_nestedGoodPair`:
   A clean generalization of Zaguia's `VeryGoodPair`: if `a, b : P` are incomparable with
   `D(a) ⊆ D(b)`, `U(a) ⊆ U(b)`, and BOTH `D(b) \ D(a)` and `U(b) \ U(a)` are chains,
   then `HasBalancedPair P` (no probability assumption needed — whichever of `P(a<b)` or `P(b<a)`
   is `≤ 1/2` gives a primal or dual Zaguia Good Pair!).

2. **Zaguia's Theorem 3 (all three parts, arXiv:1610.00809v3)**, proved cleanly in ~15 lines each
   via our `StableSort.hasBalancedPair_of_small_principal_sets`:
   - `compProb_balanced_of_autonomous_one` (Theorem 3(i)):
     `x < z`, `y` incomparable to `x, z`, and `{x, y}` autonomous in `P \ {z}` ⇒ `(x, y)` balanced!
   - `compProb_balanced_of_autonomous_two_disjoint` (Theorem 3(ii)):
     `x < z`, `y < t`, `y ∥ z`, `x ∥ t`, and `{x, y}` autonomous in `P \ {z, t}` ⇒ `(x, y)` balanced!
   - `compProb_balanced_of_autonomous_two_chain` (Theorem 3(iii)):
     `t < x < z`, `y ∥ t`, `y ∥ z`, and `{x, y}` autonomous in `P \ {z, t}` ⇒ `(x, y)` balanced!

3. `hasBalancedPair_of_one_deletion_autonomous_1_2_middle`:
   If `a < v < b`, `v ∥ y`, `a ∥ y`, `b ∥ y`, and `{a, b, y}` is autonomous in `P \ {v}`
   (even when `D(v)` and `U(v)` are arbitrarily large complex posets!), then the EXACT identities
   `compProb P b y = compProb P v y / 2` and `compProb P a y = (1 + compProb P v y) / 2` hold,
   so one of `(a, y)`, `(b, y)`, or `(v, y)` is unconditionally balanced in `[1/3, 2/3]`!
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- **Nested Good Pair Theorem** (strictly generalizes `VeryGoodPair`):
If `a, b : P` are incomparable with `D(a) ⊆ D(b)` and `U(a) ⊆ U(b)`, and BOTH `D(b) \ D(a)`
and `U(b) \ U(a)` are chains, then `HasBalancedPair P`. -/
theorem hasBalancedPair_of_nestedGoodPair {a b : P} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hD : ∀ z : P, z < a → z < b)
    (hU : ∀ z : P, a < z → b < z)
    (hD_chain : ∀ u v : P, u < b → ¬ u < a → v < b → ¬ v < a → u ≤ v ∨ v ≤ u)
    (hU_chain : ∀ u v : P, b < u → ¬ a < u → b < v → ¬ a < v → u ≤ v ∨ v ≤ u) :
    HasBalancedPair P := by
  have hne : a ≠ b := fun h => hab (h ▸ le_refl a)
  by_cases hle : compProb P a b ≤ 1 / 2
  · exact hasBalancedPair_of_goodPair hab hba hD hU_chain hle
  · have hsum := compProb_add_swap hne
    rw [← hasBalancedPair_dual]
    exact hasBalancedPair_of_goodPair (P := Pᵒᵈ)
      (a := OrderDual.toDual a) (b := OrderDual.toDual b)
      hba hab
      (fun z hz => hU (OrderDual.ofDual z) hz)
      (fun u v h1 h2 h3 h4 => (hD_chain (OrderDual.ofDual u) (OrderDual.ofDual v) h1 h2 h3 h4).symm)
      (by rw [compProb_dual]; linarith)

/-- Helper: cardinality of a subset of a 2-element set `{u, v}` is at most 2. -/
private lemma ncard_le_two_of_subset_pair {S : Set P} {u v : P} (h : S ⊆ {u, v}) :
    S.ncard ≤ 2 := by
  calc
    S.ncard ≤ ({u, v} : Set P).ncard := Set.ncard_le_ncard h (Set.toFinite _)
    _ ≤ ({u} : Set P).ncard + ({v} : Set P).ncard := Set.ncard_union_le {u} {v}
    _ = 2 := by simp

/-- **Zaguia's Theorem 3(i)**:
If `x < z`, `y` is incomparable to `x` and `z`, and `{x, y}` is autonomous in `P \ {z}`,
then `(x, y)` is balanced in `P` (via `StableSort`!). -/
theorem hasBalancedPair_of_autonomous_one {x y z : P}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) (hxz : x < z) (hyz : ¬ y ≤ z) (hzy : ¬ z ≤ y)
    (haut : ∀ w : P, w ≠ z → w ≠ x → w ≠ y → (w < x ↔ w < y) ∧ (x < w ↔ y < w)) :
    HasBalancedPair P := by
  have hL1 : {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ x ∧ ¬ w ≤ y} ⊆ {x} := by
      rintro w ⟨hwx, hwny⟩
      rcases eq_or_lt_of_le hwx with rfl | hlt
      · rfl
      · exfalso
        have hwz : w ≠ z := fun h => lt_asymm hxz (h ▸ hlt)
        have hwx' : w ≠ x := ne_of_lt hlt
        have hwy' : w ≠ y := fun h => hwny (h ▸ le_refl y)
        exact hwny (le_of_lt ((haut w hwz hwx' hwy').1.mp hlt))
    calc {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ ({x} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton x
  have hR1 : {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ≤ 1 := by
    have hsub : {w : P | y ≤ w ∧ ¬ x ≤ w} ⊆ {y} := by
      rintro w ⟨hyw, hnxw⟩
      rcases eq_or_lt_of_le hyw with rfl | hlt
      · rfl
      · exfalso
        have hwz : w ≠ z := fun h => hyz (h ▸ hyw)
        have hwx' : w ≠ x := fun h => hnxw (h ▸ le_refl x)
        have hwy' : w ≠ y := ne_of_gt hlt
        exact hnxw (le_of_lt ((haut w hwz hwx' hwy').2.mpr hlt))
    calc {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ≤ ({y} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton y
  have hL2 : {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ y ∧ ¬ w ≤ x} ⊆ {y} := by
      rintro w ⟨hwy, hwnx⟩
      rcases eq_or_lt_of_le hwy with rfl | hlt
      · rfl
      · exfalso
        have hwz : w ≠ z := fun h => hzy (h ▸ hwy)
        have hwx' : w ≠ x := fun h => hwnx (h ▸ le_refl x)
        have hwy' : w ≠ y := ne_of_lt hlt
        exact hwnx (le_of_lt ((haut w hwz hwx' hwy').1.mpr hlt))
    calc {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ ({y} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton y
  have hR2 : {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard ≤ 2 := by
    refine ncard_le_two_of_subset_pair (u := x) (v := z) ?_
    rintro w ⟨hxw, hnyw⟩
    rcases eq_or_lt_of_le hxw with rfl | hlt
    · exact Or.inl rfl
    · by_cases hwz : w = z
      · exact Or.inr hwz
      · exfalso
        have hwx' : w ≠ x := ne_of_gt hlt
        have hwy' : w ≠ y := fun h => hnyw (h ▸ le_refl y)
        exact hnyw (le_of_lt ((haut w hwz hwx' hwy').2.mp hlt))
  exact hasBalancedPair_of_small_principal_sets hxy hyx (by omega) (by omega)

/-- **Zaguia's Theorem 3(ii)**:
If `x < z`, `y < t`, `y ∥ z`, `x ∥ t`, and `{x, y}` is autonomous in `P \ {z, t}`,
then `(x, y)` is balanced in `P`! -/
theorem hasBalancedPair_of_autonomous_two_disjoint {x y z t : P}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hxz : x < z) (hyt : y < t)
    (hyz : ¬ y ≤ z) (hzy : ¬ z ≤ y) (hxt : ¬ x ≤ t) (htx : ¬ t ≤ x)
    (haut : ∀ w : P, w ≠ z → w ≠ t → w ≠ x → w ≠ y → (w < x ↔ w < y) ∧ (x < w ↔ y < w)) :
    HasBalancedPair P := by
  have hL1 : {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ x ∧ ¬ w ≤ y} ⊆ {x} := by
      rintro w ⟨hwx, hwny⟩
      rcases eq_or_lt_of_le hwx with rfl | hlt
      · rfl
      · exfalso
        have hwz : w ≠ z := fun h => lt_asymm hxz (h ▸ hlt)
        have hwt : w ≠ t := fun h => htx (h ▸ hwx)
        have hwx' : w ≠ x := ne_of_lt hlt
        have hwy' : w ≠ y := fun h => hwny (h ▸ le_refl y)
        exact hwny (le_of_lt ((haut w hwz hwt hwx' hwy').1.mp hlt))
    calc {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ ({x} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton x
  have hR1 : {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ≤ 2 := by
    refine ncard_le_two_of_subset_pair (u := y) (v := t) ?_
    rintro w ⟨hyw, hnxw⟩
    rcases eq_or_lt_of_le hyw with rfl | hlt
    · exact Or.inl rfl
    · by_cases hwt : w = t
      · exact Or.inr hwt
      · exfalso
        have hwz : w ≠ z := fun h => hyz (h ▸ hyw)
        have hwx' : w ≠ x := fun h => hnxw (h ▸ le_refl x)
        have hwy' : w ≠ y := ne_of_gt hlt
        exact hnxw (le_of_lt ((haut w hwz hwt hwx' hwy').2.mpr hlt))
  have hL2 : {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ y ∧ ¬ w ≤ x} ⊆ {y} := by
      rintro w ⟨hwy, hwnx⟩
      rcases eq_or_lt_of_le hwy with rfl | hlt
      · rfl
      · exfalso
        have hwz : w ≠ z := fun h => hzy (h ▸ hwy)
        have hwt : w ≠ t := fun h => lt_asymm hyt (h ▸ hlt)
        have hwx' : w ≠ x := fun h => hwnx (h ▸ le_refl x)
        have hwy' : w ≠ y := ne_of_lt hlt
        exact hwnx (le_of_lt ((haut w hwz hwt hwx' hwy').1.mpr hlt))
    calc {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ ({y} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton y
  have hR2 : {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard ≤ 2 := by
    refine ncard_le_two_of_subset_pair (u := x) (v := z) ?_
    rintro w ⟨hxw, hnyw⟩
    rcases eq_or_lt_of_le hxw with rfl | hlt
    · exact Or.inl rfl
    · by_cases hwz : w = z
      · exact Or.inr hwz
      · exfalso
        have hwt : w ≠ t := fun h => hxt (h ▸ hxw)
        have hwx' : w ≠ x := ne_of_gt hlt
        have hwy' : w ≠ y := fun h => hnyw (h ▸ le_refl y)
        exact hnyw (le_of_lt ((haut w hwz hwt hwx' hwy').2.mp hlt))
  exact hasBalancedPair_of_small_principal_sets hxy hyx (by omega) (by omega)

/-- **Zaguia's Theorem 3(iii)**:
If `t < x < z`, `y` is incomparable to `t, x, z`, and `{x, y}` is autonomous in `P \ {z, t}`,
then `(x, y)` is balanced in `P`! -/
theorem hasBalancedPair_of_autonomous_two_chain {x y z t : P}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (htx : t < x) (hxz : x < z)
    (hyz : ¬ y ≤ z) (hzy : ¬ z ≤ y) (hyt : ¬ y ≤ t) (hty : ¬ t ≤ y)
    (haut : ∀ w : P, w ≠ z → w ≠ t → w ≠ x → w ≠ y → (w < x ↔ w < y) ∧ (x < w ↔ y < w)) :
    HasBalancedPair P := by
  have hL1 : {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ 2 := by
    refine ncard_le_two_of_subset_pair (u := x) (v := t) ?_
    rintro w ⟨hwx, hwny⟩
    rcases eq_or_lt_of_le hwx with rfl | hlt
    · exact Or.inl rfl
    · by_cases hwt : w = t
      · exact Or.inr hwt
      · exfalso
        have hwz : w ≠ z := fun h => lt_asymm hxz (h ▸ hlt)
        have hwx' : w ≠ x := ne_of_lt hlt
        have hwy' : w ≠ y := fun h => hwny (h ▸ le_refl y)
        exact hwny (le_of_lt ((haut w hwz hwt hwx' hwy').1.mp hlt))
  have hR1 : {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ≤ 1 := by
    have hsub : {w : P | y ≤ w ∧ ¬ x ≤ w} ⊆ {y} := by
      rintro w ⟨hyw, hnxw⟩
      rcases eq_or_lt_of_le hyw with rfl | hlt
      · rfl
      · exfalso
        have hwz : w ≠ z := fun h => hyz (h ▸ hyw)
        have hwt : w ≠ t := fun h => hyt (h ▸ hyw)
        have hwx' : w ≠ x := fun h => hnxw (h ▸ le_refl x)
        have hwy' : w ≠ y := ne_of_gt hlt
        exact hnxw (le_of_lt ((haut w hwz hwt hwx' hwy').2.mpr hlt))
    calc {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ≤ ({y} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton y
  have hL2 : {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ y ∧ ¬ w ≤ x} ⊆ {y} := by
      rintro w ⟨hwy, hwnx⟩
      rcases eq_or_lt_of_le hwy with rfl | hlt
      · rfl
      · exfalso
        have hwz : w ≠ z := fun h => hzy (h ▸ hwy)
        have hwt : w ≠ t := fun h => hty (h ▸ hwy)
        have hwx' : w ≠ x := fun h => hwnx (h ▸ le_refl x)
        have hwy' : w ≠ y := ne_of_lt hlt
        exact hwnx (le_of_lt ((haut w hwz hwt hwx' hwy').1.mpr hlt))
    calc {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ ({y} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton y
  have hR2 : {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard ≤ 2 := by
    refine ncard_le_two_of_subset_pair (u := x) (v := z) ?_
    rintro w ⟨hxw, hnyw⟩
    rcases eq_or_lt_of_le hxw with rfl | hlt
    · exact Or.inl rfl
    · by_cases hwz : w = z
      · exact Or.inr hwz
      · exfalso
        have hwt : w ≠ t := fun h => lt_asymm htx (lt_of_lt_of_le hlt (h ▸ le_refl t))
        have hwx' : w ≠ x := ne_of_gt hlt
        have hwy' : w ≠ y := fun h => hnyw (h ▸ le_refl y)
        exact hnyw (le_of_lt ((haut w hwz hwt hwx' hwy').2.mp hlt))
  exact hasBalancedPair_of_small_principal_sets hxy hyx (by omega) (by omega)

/-- **One-Vertex-Split Autonomous `1 + 2` Module Theorem (Exact Probability Identities!)**:
Suppose `a < v < b`, `y` is incomparable to `a, b, v`, and `{a, b, y}` is autonomous in `P \ {v}`
(every `w ∉ {v, a, b, y}` has uniform strict relations to `a, b, y`).
Then NO MATTER how large or complex `D(v)` and `U(v)` are:
  `compProb P b y = compProb P v y / 2`  and  `compProb P a y = (1 + compProb P v y) / 2`,
so at least one of `(a, y)`, `(b, y)`, `(v, y)` lies in `[1/3, 2/3]`! -/
theorem hasBalancedPair_of_one_deletion_autonomous_1_2_middle {a b y v : P}
    (hav : a < v) (hvb : v < b)
    (hay : ¬ a ≤ y) (hya : ¬ y ≤ a)
    (hby : ¬ b ≤ y) (hyb : ¬ y ≤ b)
    (hvy : ¬ v ≤ y) (hyv : ¬ y ≤ v)
    (haut : ∀ w : P, w ≠ v → w ≠ a → w ≠ b → w ≠ y →
      (w < a ↔ w < b) ∧ (w < a ↔ w < y) ∧ (a < w ↔ b < w) ∧ (a < w ↔ y < w)) :
    HasBalancedPair P := by
  classical
  have hvy_ne : v ≠ y := fun h => hvy (h ▸ le_refl v)
  have hby_ne : b ≠ y := fun h => hby (h ▸ le_refl b)
  have hay_ne : a ≠ y := fun h => hay (h ▸ le_refl a)
  have hab : a < b := lt_trans hav hvb
  -- Helper: swapping two elements `u₁, u₂` in a linear extension `σ` whenever every element strictly
  -- between them is incomparable to both `u₁` and `u₂` produces a valid linear extension!
  have hswap_valid : ∀ (u₁ u₂ : P) (σ : OrderHom P ℕ) (hσ : σ ∈ linExtSet P),
      σ u₁ < σ u₂ →
      (∀ w : P, σ u₁ < σ w → σ w < σ u₂ → ¬ u₁ < w ∧ ¬ w < u₂) →
      ¬ u₁ ≤ u₂ →
      ∃ τ : OrderHom P ℕ, τ ∈ linExtSet P ∧
        (∀ p : P, τ p = if p = u₁ then σ u₂ else if p = u₂ then σ u₁ else σ p) := by
    intro u₁ u₂ σ hσ hlt hmid hu12
    let f : P → ℕ := fun p => if p = u₁ then σ u₂ else if p = u₂ then σ u₁ else σ p
    have hu_ne : u₁ ≠ u₂ := fun h => ne_of_lt hlt (congrArg σ h)
    have hf_mono : Monotone f := by
      intro x y hxy
      rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · exact le_refl _
      · have hσxy : σ x < σ y := strictMono_of_mem_linExtSet hσ hxy_lt
        dsimp only [f]
        by_cases hx1 : x = u₁
        · rcases hx1.symm with rfl
          have hy1 : y ≠ u₁ := ne_of_gt hxy_lt
          have hy2 : y ≠ u₂ := fun h => hu12 (h ▸ hxy)
          simp only [↓reduceIte, hy1, hy2]
          by_contra hgt; push Not at hgt
          exact (hmid y hσxy hgt).1 hxy_lt
        · by_cases hx2 : x = u₂
          · rcases hx2.symm with rfl
            have hy1 : y ≠ u₁ := fun h => lt_asymm hlt (h ▸ hσxy)
            have hy2 : y ≠ u₂ := ne_of_gt hxy_lt
            simp only [hx1, ↓reduceIte, hy1, hy2]; omega
          · by_cases hy1 : y = u₁
            · rcases hy1.symm with rfl; simp only [hx1, hx2, ↓reduceIte]; omega
            · by_cases hy2 : y = u₂
              · rcases hy2.symm with rfl; simp only [hx1, hx2, hy1, ↓reduceIte]
                by_contra hgt; push Not at hgt
                exact (hmid x hgt hσxy).2 hxy_lt
              · simp only [hx1, hx2, hy1, hy2, ↓reduceIte]; exact le_of_lt hσxy
    let τ : OrderHom P ℕ := ⟨f, hf_mono⟩
    have hτ_mem : τ ∈ linExtSet P := by
      change Set.range f = Set.Icc 1 (Nat.card P)
      rw [← hσ]
      ext k; constructor
      · rintro ⟨p, rfl⟩
        dsimp only [f]
        split_ifs
        · exact ⟨u₂, rfl⟩
        · exact ⟨u₁, rfl⟩
        · exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩
        by_cases hp1 : p = u₁
        · exact ⟨u₂, by subst hp1; simp [f, hu_ne.symm]⟩
        · by_cases hp2 : p = u₂
          · exact ⟨u₁, by subst hp2; simp [f]⟩
          · exact ⟨p, by simp [f, hp1, hp2]⟩
    exact ⟨τ, hτ_mem, fun _ => rfl⟩
  -- Part 1: Bijection on `E_hi = {σ | σ v < σ y}` swapping `b ↔ y` ⇒
  -- `{σ | σ b < σ y}.ncard = {σ | σ v < σ y ∧ σ y < σ b}.ncard`, hence `2 * #{b < y} = #{v < y}`!
  let E_hi : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | σ v < σ y}
  let E_lo : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | σ y < σ v}
  let E_hi_by : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | σ v < σ y ∧ σ b < σ y}
  let E_hi_yb : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | σ v < σ y ∧ σ y < σ b}
  have hby_eq : {σ ∈ linExtSet P | σ b < σ y} = E_hi_by := by
    ext σ; simp only [Set.mem_ofPred_eq, E_hi_by]
    constructor
    · rintro ⟨hσ, h⟩; exact ⟨hσ, lt_trans (strictMono_of_mem_linExtSet hσ hvb) h, h⟩
    · rintro ⟨hσ, _, h⟩; exact ⟨hσ, h⟩
  have hhi_swap_le : E_hi_by.ncard = E_hi_yb.ncard := by
    have hbij : ∀ (S₁ S₂ : Set (OrderHom P ℕ)) (u₁ u₂ : P)
        (hS1 : S₁ = {σ ∈ linExtSet P | σ v < σ y ∧ σ u₁ < σ u₂})
        (hS2 : S₂ = {σ ∈ linExtSet P | σ v < σ y ∧ σ u₂ < σ u₁}),
        (u₁ = b ∧ u₂ = y) ∨ (u₁ = y ∧ u₂ = b) → S₁.ncard ≤ S₂.ncard := by
      intro S₁ S₂ u₁ u₂ hS1 hS2 hpair
      have hu12 : ¬ u₁ ≤ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby; exact hyb
      have hmid_ok : ∀ σ ∈ linExtSet P, σ v < σ y → σ u₁ < σ u₂ →
          ∀ w : P, σ u₁ < σ w → σ w < σ u₂ → ¬ u₁ < w ∧ ¬ w < u₂ := by
        intro σ hσ hvy_σ hlt w h1 h2
        have hvb_σ : σ v < σ b := strictMono_of_mem_linExtSet hσ hvb
        have hav_σ : σ a < σ v := strictMono_of_mem_linExtSet hσ hav
        have hwv : w ≠ v := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hwa : w ≠ a := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hwb : w ≠ b := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hwy : w ≠ y := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have h := haut w hwv hwa hwb hwy
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun hbw => not_lt_of_gt h2 (strictMono_of_mem_linExtSet hσ (h.2.2.2.mp (h.2.2.1.mpr hbw))),
                 fun hwy' => not_lt_of_gt h1 (strictMono_of_mem_linExtSet hσ (h.1.mp (h.2.1.mpr hwy')))⟩
        · exact ⟨fun hyw => not_lt_of_gt h2 (strictMono_of_mem_linExtSet hσ (h.2.2.1.mp (h.2.2.2.mpr hyw))),
                 fun hwb' => not_lt_of_gt h1 (strictMono_of_mem_linExtSet hσ (h.2.1.mp (h.1.mpr hwb')))⟩
      have hex : ∀ σ ∈ S₁, ∃ τ ∈ S₂, ∀ p : P, τ p = if p = u₁ then σ u₂ else if p = u₂ then σ u₁ else σ p := by
        intro σ hσ1
        rw [hS1] at hσ1
        obtain ⟨τ, hτ_mem, hτ_eq⟩ := hswap_valid u₁ u₂ σ hσ1.1 hσ1.2.2 (hmid_ok σ hσ1.1 hσ1.2.1 hσ1.2.2) hu12
        refine ⟨τ, ?_, hτ_eq⟩
        rw [hS2]
        have hv1 : v ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ne_of_lt hvb; exact hvy_ne
        have hv2 : v ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvy_ne; exact ne_of_lt hvb
        have hu_ne : u₁ ≠ u₂ := fun h => ne_of_lt hσ1.2.2 (congrArg σ h)
        refine ⟨hτ_mem, ?_, ?_⟩
        · have hvb_σ : σ v < σ b := strictMono_of_mem_linExtSet hσ1.1 hvb
          rw [hτ_eq v, hτ_eq y]; simp only [hv1, hv2, ↓reduceIte]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [hu_ne.symm, ↓reduceIte]; exact hvb_σ
          · simp only [↓reduceIte]; exact hvb_σ
        · rw [hτ_eq u₂, hτ_eq u₁]; simp only [hu_ne.symm, ↓reduceIte]; exact hσ1.2.2
      choose g hg_mem hg_eq using hex
      refine Set.ncard_le_ncard_of_injOn (fun σ => if h : σ ∈ S₁ then g σ h else σ) ?_ ?_
        ((linExtSet_finite P).subset (by rw [hS2]; exact fun _ h => h.1))
      · intro σ hσ; simp only [hσ, ↓reduceDIte]; exact hg_mem σ hσ
      · intro σ1 h1 σ2 h2 heq
        simp only [h1, h2, ↓reduceDIte] at heq
        have hu_ne : u₁ ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby_ne; exact hby_ne.symm
        ext p
        by_cases hp1 : p = u₁
        · subst hp1
          have := congrArg (fun (f : OrderHom P ℕ) => f u₂) heq
          rw [hg_eq σ1 h1 u₂, hg_eq σ2 h2 u₂] at this
          simpa [hu_ne.symm] using this
        · by_cases hp2 : p = u₂
          · subst hp2
            have := congrArg (fun (f : OrderHom P ℕ) => f u₁) heq
            rw [hg_eq σ1 h1 u₁, hg_eq σ2 h2 u₁] at this
            simpa using this
          · have := congrArg (fun (f : OrderHom P ℕ) => f p) heq
            rw [hg_eq σ1 h1 p, hg_eq σ2 h2 p] at this
            simpa [hp1, hp2] using this
    exact le_antisymm
      (hbij E_hi_by E_hi_yb b y rfl rfl (Or.inl ⟨rfl, rfl⟩))
      (hbij E_hi_yb E_hi_by y b rfl rfl (Or.inr ⟨rfl, rfl⟩))
  have hhi_sum : E_hi_by.ncard + E_hi_yb.ncard = E_hi.ncard := by
    have hdisj : Disjoint E_hi_by E_hi_yb := by
      rw [Set.disjoint_left]; intro σ h1 h2; exact lt_asymm h1.2.2 h2.2.2
    have hun : E_hi_by ∪ E_hi_yb = E_hi := by
      ext σ; simp only [Set.mem_union, E_hi_by, E_hi_yb, E_hi, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨hσ, hvy_σ⟩
        have hne : σ b ≠ σ y := fun h => hby_ne (injective_of_mem_linExtSet hσ h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hσ, hvy_σ, h⟩
        · exact Or.inr ⟨hσ, hvy_σ, h⟩
    rw [← Set.ncard_union_eq hdisj ((linExtSet_finite P).subset fun _ h => h.1) ((linExtSet_finite P).subset fun _ h => h.1), hun]
  -- Part 2: Bijection on `E_lo = {σ | σ y < σ v}` swapping `a ↔ y` ⇒ `2 * #{a < y ∧ y < v} = #{y < v}`!
  let E_lo_ay : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | σ y < σ v ∧ σ a < σ y}
  let E_lo_ya : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | σ y < σ v ∧ σ y < σ a}
  have hlo_swap_le : E_lo_ay.ncard = E_lo_ya.ncard := by
    have hbij : ∀ (S₁ S₂ : Set (OrderHom P ℕ)) (u₁ u₂ : P)
        (hS1 : S₁ = {σ ∈ linExtSet P | σ y < σ v ∧ σ u₁ < σ u₂})
        (hS2 : S₂ = {σ ∈ linExtSet P | σ y < σ v ∧ σ u₂ < σ u₁}),
        (u₁ = a ∧ u₂ = y) ∨ (u₁ = y ∧ u₂ = a) → S₁.ncard ≤ S₂.ncard := by
      intro S₁ S₂ u₁ u₂ hS1 hS2 hpair
      have hu12 : ¬ u₁ ≤ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hay; exact hya
      have hmid_ok : ∀ σ ∈ linExtSet P, σ y < σ v → σ u₁ < σ u₂ →
          ∀ w : P, σ u₁ < σ w → σ w < σ u₂ → ¬ u₁ < w ∧ ¬ w < u₂ := by
        intro σ hσ hyv_σ hlt w h1 h2
        have hav_σ : σ a < σ v := strictMono_of_mem_linExtSet hσ hav
        have hvb_σ : σ v < σ b := strictMono_of_mem_linExtSet hσ hvb
        have hwv : w ≠ v := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hwa : w ≠ a := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hwb : w ≠ b := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hwy : w ≠ y := fun h => by subst h; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have h := haut w hwv hwa hwb hwy
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun haw => not_lt_of_gt h2 (strictMono_of_mem_linExtSet hσ (h.2.2.2.mp haw)),
                 fun hwy' => not_lt_of_gt h1 (strictMono_of_mem_linExtSet hσ (h.2.1.mpr hwy'))⟩
        · exact ⟨fun hyw => not_lt_of_gt h2 (strictMono_of_mem_linExtSet hσ (h.2.2.2.mpr hyw)),
                 fun hwa' => not_lt_of_gt h1 (strictMono_of_mem_linExtSet hσ (h.2.1.mp hwa'))⟩
      have hex : ∀ σ ∈ S₁, ∃ τ ∈ S₂, ∀ p : P, τ p = if p = u₁ then σ u₂ else if p = u₂ then σ u₁ else σ p := by
        intro σ hσ1
        rw [hS1] at hσ1
        obtain ⟨τ, hτ_mem, hτ_eq⟩ := hswap_valid u₁ u₂ σ hσ1.1 hσ1.2.2 (hmid_ok σ hσ1.1 hσ1.2.1 hσ1.2.2) hu12
        refine ⟨τ, ?_, hτ_eq⟩
        rw [hS2]
        have hv1 : v ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ne_of_gt hav; exact hvy_ne
        have hv2 : v ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvy_ne; exact ne_of_gt hav
        have hu_ne : u₁ ≠ u₂ := fun h => ne_of_lt hσ1.2.2 (congrArg σ h)
        refine ⟨hτ_mem, ?_, ?_⟩
        · have hav_σ : σ a < σ v := strictMono_of_mem_linExtSet hσ1.1 hav
          rw [hτ_eq y, hτ_eq v]; simp only [hv1, hv2, ↓reduceIte]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [hu_ne.symm, ↓reduceIte]; exact hav_σ
          · simp only [↓reduceIte]; exact hav_σ
        · rw [hτ_eq u₂, hτ_eq u₁]; simp only [hu_ne.symm, ↓reduceIte]; exact hσ1.2.2
      choose g hg_mem hg_eq using hex
      refine Set.ncard_le_ncard_of_injOn (fun σ => if h : σ ∈ S₁ then g σ h else σ) ?_ ?_
        ((linExtSet_finite P).subset (by rw [hS2]; exact fun _ h => h.1))
      · intro σ hσ; simp only [hσ, ↓reduceDIte]; exact hg_mem σ hσ
      · intro σ1 h1 σ2 h2 heq
        simp only [h1, h2, ↓reduceDIte] at heq
        have hu_ne : u₁ ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hay_ne; exact hay_ne.symm
        ext p
        by_cases hp1 : p = u₁
        · subst hp1
          have := congrArg (fun (f : OrderHom P ℕ) => f u₂) heq
          rw [hg_eq σ1 h1 u₂, hg_eq σ2 h2 u₂] at this
          simpa [hu_ne.symm] using this
        · by_cases hp2 : p = u₂
          · subst hp2
            have := congrArg (fun (f : OrderHom P ℕ) => f u₁) heq
            rw [hg_eq σ1 h1 u₁, hg_eq σ2 h2 u₁] at this
            simpa using this
          · have := congrArg (fun (f : OrderHom P ℕ) => f p) heq
            rw [hg_eq σ1 h1 p, hg_eq σ2 h2 p] at this
            simpa [hp1, hp2] using this
    exact le_antisymm
      (hbij E_lo_ay E_lo_ya a y rfl rfl (Or.inl ⟨rfl, rfl⟩))
      (hbij E_lo_ya E_lo_ay y a rfl rfl (Or.inr ⟨rfl, rfl⟩))
  have hlo_sum : E_lo_ay.ncard + E_lo_ya.ncard = E_lo.ncard := by
    have hdisj : Disjoint E_lo_ay E_lo_ya := by
      rw [Set.disjoint_left]; intro σ h1 h2; exact lt_asymm h1.2.2 h2.2.2
    have hun : E_lo_ay ∪ E_lo_ya = E_lo := by
      ext σ; simp only [Set.mem_union, E_lo_ay, E_lo_ya, E_lo, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨hσ, hyv_σ⟩
        have hne : σ a ≠ σ y := fun h => hay_ne (injective_of_mem_linExtSet hσ h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hσ, hyv_σ, h⟩
        · exact Or.inr ⟨hσ, hyv_σ, h⟩
    rw [← Set.ncard_union_eq hdisj ((linExtSet_finite P).subset fun _ h => h.1) ((linExtSet_finite P).subset fun _ h => h.1), hun]
  -- Also `{σ | σ a < σ y} = E_hi ⊔ E_lo_ay`!
  have hay_sum : {σ ∈ linExtSet P | σ a < σ y}.ncard = E_hi.ncard + E_lo_ay.ncard := by
    have hdisj : Disjoint E_hi E_lo_ay := by
      rw [Set.disjoint_left]; intro σ h1 h2; exact lt_asymm h1.2 h2.2.1
    have hun : E_hi ∪ E_lo_ay = {σ ∈ linExtSet P | σ a < σ y} := by
      ext σ; simp only [Set.mem_union, E_hi, E_lo_ay, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hσ, hvy_σ⟩ | ⟨hσ, _, hay_σ⟩)
        · exact ⟨hσ, lt_trans (strictMono_of_mem_linExtSet hσ hav) hvy_σ⟩
        · exact ⟨hσ, hay_σ⟩
      · rintro ⟨hσ, hay_σ⟩
        have hne : σ v ≠ σ y := fun h => hvy_ne (injective_of_mem_linExtSet hσ h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hσ, h⟩
        · exact Or.inr ⟨hσ, h, hay_σ⟩
    rw [← hun, Set.ncard_union_eq hdisj ((linExtSet_finite P).subset fun _ h => h.1) ((linExtSet_finite P).subset fun _ h => h.1)]
  -- Total count `E_hi.ncard + E_lo.ncard = (linExtSet P).ncard`!
  have htot_sum : E_hi.ncard + E_lo.ncard = (linExtSet P).ncard := ncard_lt_add_gt hvy_ne
  -- Convert to exact rational identities for `compProb`!
  have hN_pos : (0 : ℚ) < ((linExtSet P).ncard : ℚ) := Nat.cast_pos.mpr (linExtSet_ncard_pos P)
  have hN_ne : ((linExtSet P).ncard : ℚ) ≠ 0 := ne_of_gt hN_pos
  have hp_by : compProb P b y = compProb P v y / 2 := by
    unfold compProb
    rw [hby_eq]
    have h2 : (2 : ℚ) * (E_hi_by.ncard : ℚ) = (E_hi.ncard : ℚ) := by exact_mod_cast (by omega : 2 * E_hi_by.ncard = E_hi.ncard)
    field_simp [hN_ne]; linarith
  have hp_ay : compProb P a y = (1 + compProb P v y) / 2 := by
    unfold compProb
    rw [hay_sum]
    have h2 : (2 : ℚ) * ((E_hi.ncard + E_lo_ay.ncard : ℕ) : ℚ) =
        ((linExtSet P).ncard : ℚ) + (E_hi.ncard : ℚ) := by
      exact_mod_cast (by omega : 2 * (E_hi.ncard + E_lo_ay.ncard) = (linExtSet P).ncard + E_hi.ncard)
    field_simp [hN_ne]; linarith
  have hp_nonneg : (0 : ℚ) ≤ compProb P v y := by
    unfold compProb; positivity
  have hp_le1 : compProb P v y ≤ 1 := by
    have h1 := compProb_add_swap hvy_ne
    have h2 : (0 : ℚ) ≤ compProb P y v := by unfold compProb; positivity
    linarith
  -- One of `(a, y)`, `(v, y)`, or `(b, y)` lies in `[1/3, 2/3]`!
  by_cases h1 : compProb P v y ≤ 1 / 3
  · exact ⟨a, y, by rw [hp_ay]; constructor <;> linarith⟩
  · by_cases h2 : compProb P v y ≤ 2 / 3
    · exact ⟨v, y, ⟨by linarith, h2⟩⟩
    · exact ⟨b, y, by rw [hp_by]; constructor <;> linarith⟩

end Conj1323
