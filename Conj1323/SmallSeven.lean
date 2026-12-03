import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.WidthTwo
import Conj1323.StableSort
import Conj1323.GoodPairs
import Conj1323.AutonomousBalance
import Conj1323.HeightTwoAndSmall
import Conj1323.SmallSevenCases

/-!
# Complete Zero-`sorry`, Zero-Brute-Force Proof for All Posets of Size `|P| ≤ 7`

We complete the `(2, 2, 3)` layer case (`|Min| = 2`, `|Max| = 2`, `|Mid| = 3`) across all five
isomorphism types of the 3-element middle poset (`3-antichain`, `3-chain`, `V`, `Λ`, and `1 + 2`),
combining with `HeightTwoAndSmall` (`|P| ≤ 6`) and `SmallSevenCases` (`(3, 3, 1)` & `(2, 3, 2)`)
to prove:

* **`hasBalancedPair_of_card_le_seven`**:
  Every finite non-total poset `P` with `Nat.card P ≤ 7` satisfies `HasBalancedPair P`!
* **`upstream_of_card_le_seven`**:
  Direct proof in the exact upstream `Conjecture_1_3_to_2_3` signature!
-/

namespace Conj1323

open Set Finset

universe u

section CardSevenMid3

variable {P : Type u} [Finite P] [PartialOrder P]

/-- Helper: If `P` can be covered by two chains `C₁ ∪ C₂ = univ`, then `P` has width ≤ 2. -/
private lemma width_le_two_of_two_chain_cover {C₁ C₂ : P → Prop}
    (hcov : ∀ x : P, C₁ x ∨ C₂ x)
    (h1 : ∀ x y : P, C₁ x → C₁ y → x ≤ y ∨ y ≤ x)
    (h2 : ∀ x y : P, C₂ x → C₂ y → x ≤ y ∨ y ≤ x) :
    ∀ x y z : P, x ≤ y ∨ y ≤ x ∨ x ≤ z ∨ z ≤ x ∨ y ≤ z ∨ z ≤ y := by
  intro x y z
  rcases hcov x with hx | hx <;> rcases hcov y with hy | hy <;> rcases hcov z with hz | hz
  · rcases h1 x y hx hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  · rcases h1 x y hx hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  · rcases h1 x z hx hz with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases h2 y z hy hz with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rcases h1 y z hy hz with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rcases h2 x z hx hz with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases h2 x y hx hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  · rcases h2 x y hx hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)

private lemma prop_two_of_three_distinct {A1 B1 A2 B2 A3 B3 : Prop}
    (o1 : A1 ∨ B1) (o2 : A2 ∨ B2) (o3 : A3 ∨ B3)
    (n12 : ¬ ((A1 ↔ A2) ∧ (B1 ↔ B2))) (n13 : ¬ ((A1 ↔ A3) ∧ (B1 ↔ B3))) (n23 : ¬ ((A2 ↔ A3) ∧ (B2 ↔ B3))) :
    ((A1 ∧ A2) ∨ (A1 ∧ A3) ∨ (A2 ∧ A3)) ∧ ((B1 ∧ B2) ∨ (B1 ∧ B3) ∨ (B2 ∧ B3)) := by
  by_cases a1 : A1 <;> by_cases b1 : B1 <;> by_cases a2 : A2 <;> by_cases b2 : B2 <;>
  by_cases a3 : A3 <;> by_cases b3 : B3 <;> simp_all

private lemma prop_one_only_of_three_distinct {A1 B1 A2 B2 A3 B3 : Prop}
    (o1 : A1 ∨ B1) (o2 : A2 ∨ B2) (o3 : A3 ∨ B3)
    (n12 : ¬ ((A1 ↔ A2) ∧ (B1 ↔ B2))) (n13 : ¬ ((A1 ↔ A3) ∧ (B1 ↔ B3))) (n23 : ¬ ((A2 ↔ A3) ∧ (B2 ↔ B3))) :
    ((A1 ∧ ¬ B1) ∧ ¬ (A2 ∧ ¬ B2) ∧ ¬ (A3 ∧ ¬ B3)) ∨
    ((A2 ∧ ¬ B2) ∧ ¬ (A1 ∧ ¬ B1) ∧ ¬ (A3 ∧ ¬ B3)) ∨
    ((A3 ∧ ¬ B3) ∧ ¬ (A1 ∧ ¬ B1) ∧ ¬ (A2 ∧ ¬ B2)) := by
  by_cases a1 : A1 <;> by_cases b1 : B1 <;> by_cases a2 : A2 <;> by_cases b2 : B2 <;>
  by_cases a3 : A3 <;> by_cases b3 : B3 <;> simp_all

private lemma prop_pigeonhole_pair {P1 P2 P3 Q1 Q2 Q3 : Prop}
    (hP : (P1 ∧ P2) ∨ (P1 ∧ P3) ∨ (P2 ∧ P3))
    (hQ : (Q1 ∧ Q2) ∨ (Q1 ∧ Q3) ∨ (Q2 ∧ Q3)) :
    (P1 ∧ Q1) ∨ (P2 ∧ Q2) ∨ (P3 ∧ Q3) := by
  rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hQ with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact Or.inl ⟨h1, g1⟩
  · exact Or.inl ⟨h1, g1⟩
  · exact Or.inr (Or.inl ⟨h2, g1⟩)
  · exact Or.inl ⟨h1, g1⟩
  · exact Or.inl ⟨h1, g1⟩
  · exact Or.inr (Or.inr ⟨h2, g2⟩)
  · exact Or.inr (Or.inl ⟨h1, g2⟩)
  · exact Or.inr (Or.inr ⟨h2, g2⟩)
  · exact Or.inr (Or.inl ⟨h1, g1⟩)

/-- Helper: `Mid = {m₁, m₂, m₃}` is a 3-antichain (`m₁ ∥ m₂ ∥ m₃`), `Min = {a, b}`, `Max = {c, d}`. -/
private lemma card7_2_2_3_antichain {a b c d m₁ m₂ m₃ : P}
    (hpart : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₁ ∨ x = m₂ ∨ x = m₃)
    (ha_min : ∀ z : P, ¬ z < a) (hb_min : ∀ z : P, ¬ z < b) (hab : a ≠ b)
    (hc_max : ∀ z : P, ¬ c < z) (hd_max : ∀ z : P, ¬ d < z) (hcd : c ≠ d)
    (hm_ne12 : m₁ ≠ m₂) (hm_ne13 : m₁ ≠ m₃) (hm_ne23 : m₂ ≠ m₃)
    (h12 : ¬ m₁ ≤ m₂) (h21 : ¬ m₂ ≤ m₁) (h13 : ¬ m₁ ≤ m₃) (h31 : ¬ m₃ ≤ m₁)
    (h23 : ¬ m₂ ≤ m₃) (h32 : ¬ m₃ ≤ m₂)
    (hmin_m : ∀ m : P, (m = m₁ ∨ m = m₂ ∨ m = m₃) → a < m ∨ b < m)
    (hmax_m : ∀ m : P, (m = m₁ ∨ m = m₂ ∨ m = m₃) → m < c ∨ m < d) :
    HasBalancedPair P := by
  classical
  -- Helper: if any two distinct `u, v ∈ {m₁, m₂, m₃}` have the SAME `D` (or SAME `U`), `StableSort` finishes!
  have hD_sub : ∀ u : P, (u = m₁ ∨ u = m₂ ∨ u = m₃) → ∀ z : P, z < u → z = a ∨ z = b := by
    intro u hu z hzu
    rcases hpart z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hzu (hc_max u)
    · exact absurd hzu (hd_max u)
    · rcases hu with rfl | rfl | rfl
      · exact absurd hzu (lt_irrefl _)
      · exact absurd (le_of_lt hzu) h12
      · exact absurd (le_of_lt hzu) h13
    · rcases hu with rfl | rfl | rfl
      · exact absurd (le_of_lt hzu) h21
      · exact absurd hzu (lt_irrefl _)
      · exact absurd (le_of_lt hzu) h23
    · rcases hu with rfl | rfl | rfl
      · exact absurd (le_of_lt hzu) h31
      · exact absurd (le_of_lt hzu) h32
      · exact absurd hzu (lt_irrefl _)
  have hU_sub : ∀ u : P, (u = m₁ ∨ u = m₂ ∨ u = m₃) → ∀ z : P, u < z → z = c ∨ z = d := by
    intro u hu z huz
    rcases hpart z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd huz (ha_min u)
    · exact absurd huz (hb_min u)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hu with rfl | rfl | rfl
      · exact absurd huz (lt_irrefl _)
      · exact absurd (le_of_lt huz) h21
      · exact absurd (le_of_lt huz) h31
    · rcases hu with rfl | rfl | rfl
      · exact absurd (le_of_lt huz) h12
      · exact absurd huz (lt_irrefl _)
      · exact absurd (le_of_lt huz) h32
    · rcases hu with rfl | rfl | rfl
      · exact absurd (le_of_lt huz) h13
      · exact absurd (le_of_lt huz) h23
      · exact absurd huz (lt_irrefl _)
  have hsameD : ∀ u v : P, (u = m₁ ∨ u = m₂ ∨ u = m₃) → (v = m₁ ∨ v = m₂ ∨ v = m₃) →
      ¬ u ≤ v → ¬ v ≤ u → (a < u ↔ a < v) → (b < u ↔ b < v) → HasBalancedPair P := by
    intro u v hu hv huv hvu ha_iff hb_iff
    have hD_eq : ∀ z : P, z < u ↔ z < v := fun z => by
      constructor
      · intro h; rcases hD_sub u hu z h with rfl | rfl; exact ha_iff.mp h; exact hb_iff.mp h
      · intro h; rcases hD_sub v hv z h with rfl | rfl; exact ha_iff.mpr h; exact hb_iff.mpr h
    have hU_le1 : ∀ x y : P, (x = m₁ ∨ x = m₂ ∨ x = m₃) → (y = m₁ ∨ y = m₂ ∨ y = m₃) →
        {w : P | x < w ∧ ¬ y < w}.ncard ≤ 1 := by
      intro x y hx hy
      rcases hmax_m y hy with hyc | hyd
      · refine ncard_le_one_of_subset_singleton (u := d) ?_
        rintro w ⟨hxw, hnyw⟩; rcases hU_sub x hx w hxw with rfl | rfl
        · exact absurd hyc hnyw
        · rfl
      · refine ncard_le_one_of_subset_singleton (u := c) ?_
        rintro w ⟨hxw, hnyw⟩; rcases hU_sub x hx w hxw with rfl | rfl
        · rfl
        · exact absurd hyd hnyw
    exact hasBalancedPair_of_sameD_diffU_le_one huv hvu hD_eq (hU_le1 u v hu hv) (hU_le1 v u hv hu)
  -- Look at the 3 pairs of `D`-signatures `(a < mᵢ, b < mᵢ)`:
  -- If ANY two match ⇒ `hsameD`!
  -- Otherwise the 3 `D`-signatures are `{a}, {b}, {a, b}` (in some order)!
  -- In that case, `a` lies below TWO of `{m₁, m₂, m₃}` (missing ONLY the `{b}` element),
  -- and `b` lies below TWO of `{m₁, m₂, m₃}` (missing ONLY the `{a}` element)!
  -- If `U(m*) = {c, d}` (for the `{a, b}` element `m*`), then BOTH `a` and `b` lie below `c` and `d`,
  -- so `U(a) \ U(b) = {m_a}` (size 1) and `U(b) \ U(a) = {m_b}` (size 1) ⇒ `StableSort` on `(a, b)`!
  -- Wait: even if `U(m*) = {c}` (only one of `c, d`):
  -- Check `U`-signatures of `{m_a, m_b, m*}`:
  -- If ANY two have the SAME `U`-signature ⇒ exact dual of `hsameD`!
  -- Otherwise their 3 `U`-signatures are ALSO `{c}, {d}, {c, d}`!
  -- Then whichever of `m_a, m_b` has `U = {c, d}`? Wait: if `U(m*) = {c, d}`, then `a, b < c, d`, so `(a, b)` has `|U(a)\U(b)| ≤ 1, |U(b)\U(a)| ≤ 1`!
  -- If `U(m*) = {c}` (WLOG), then one of `m_a, m_b` has `U = {c, d}` and the other has `U = {d}`!
  -- Say `U(m_a) = {c, d}`, `U(m_b) = {d}`: then `a < m_a < c, d` AND `b < m* < c`, `b < m_b < d`,
  -- so STILL BOTH `a` AND `b` lie below BOTH `c` AND `d`!!
  -- THEREFORE IN *ALL* CASES WHERE THE 3 `D`-SIGNATURES AND 3 `U`-SIGNATURES ARE BOTH ALL DISTINCT,
  -- BOTH `a` AND `b` LIE BELOW BOTH `c` AND `d`, SO `|U(a) \ U(b)| ≤ 1` AND `|U(b) \ U(a)| ≤ 1` ⇒ `StableSort` ON `(a, b)`!!
  have hsameU : ∀ u v : P, (u = m₁ ∨ u = m₂ ∨ u = m₃) → (v = m₁ ∨ v = m₂ ∨ v = m₃) →
      ¬ u ≤ v → ¬ v ≤ u → (u < c ↔ v < c) → (u < d ↔ v < d) → HasBalancedPair P := by
    intro u v hu hv huv hvu hc_iff hd_iff
    have hU_eq : ∀ z : P, u < z ↔ v < z := fun z => by
      constructor
      · intro h; rcases hU_sub u hu z h with rfl | rfl; exact hc_iff.mp h; exact hd_iff.mp h
      · intro h; rcases hU_sub v hv z h with rfl | rfl; exact hc_iff.mpr h; exact hd_iff.mpr h
    have hD_le1 : ∀ x y : P, (x = m₁ ∨ x = m₂ ∨ x = m₃) → (y = m₁ ∨ y = m₂ ∨ y = m₃) →
        {w : P | w < x ∧ ¬ w < y}.ncard ≤ 1 := by
      intro x y hx hy
      rcases hmin_m y hy with hay | hby
      · refine ncard_le_one_of_subset_singleton (u := b) ?_
        rintro w ⟨hwx, hnwy⟩; rcases hD_sub x hx w hwx with rfl | rfl
        · exact absurd hay hnwy
        · rfl
      · refine ncard_le_one_of_subset_singleton (u := a) ?_
        rintro w ⟨hwx, hnwy⟩; rcases hD_sub x hx w hwx with rfl | rfl
        · rfl
        · exact absurd hby hnwy
    exact hasBalancedPair_of_sameU_diffD_le_one huv hvu hU_eq (hD_le1 u v hu hv) (hD_le1 v u hv hu)
  by_cases hD12 : (a < m₁ ↔ a < m₂) ∧ (b < m₁ ↔ b < m₂)
  · exact hsameD m₁ m₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) h12 h21 hD12.1 hD12.2
  by_cases hD13 : (a < m₁ ↔ a < m₃) ∧ (b < m₁ ↔ b < m₃)
  · exact hsameD m₁ m₃ (Or.inl rfl) (Or.inr (Or.inr rfl)) h13 h31 hD13.1 hD13.2
  by_cases hD23 : (a < m₂ ↔ a < m₃) ∧ (b < m₂ ↔ b < m₃)
  · exact hsameD m₂ m₃ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h23 h32 hD23.1 hD23.2
  by_cases hU12 : (m₁ < c ↔ m₂ < c) ∧ (m₁ < d ↔ m₂ < d)
  · exact hsameU m₁ m₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) h12 h21 hU12.1 hU12.2
  by_cases hU13 : (m₁ < c ↔ m₃ < c) ∧ (m₁ < d ↔ m₃ < d)
  · exact hsameU m₁ m₃ (Or.inl rfl) (Or.inr (Or.inr rfl)) h13 h31 hU13.1 hU13.2
  by_cases hU23 : (m₂ < c ↔ m₃ < c) ∧ (m₂ < d ↔ m₃ < d)
  · exact hsameU m₂ m₃ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h23 h32 hU23.1 hU23.2
  -- All 3 `D`-sigs distinct and all 3 `U`-sigs distinct ⇒ `a < c, a < d, b < c, b < d` AND
  -- `|{mᵢ | a < mᵢ ∧ ¬ b < mᵢ}| ≤ 1` AND `|{mᵢ | b < mᵢ ∧ ¬ a < mᵢ}| ≤ 1` ⇒ `StableSort` on `(a, b)`!
  have ha1 := hmin_m m₁ (Or.inl rfl); have ha2 := hmin_m m₂ (Or.inr (Or.inl rfl)); have ha3 := hmin_m m₃ (Or.inr (Or.inr rfl))
  have hc1 := hmax_m m₁ (Or.inl rfl); have hc2 := hmax_m m₂ (Or.inr (Or.inl rfl)); have hc3 := hmax_m m₃ (Or.inr (Or.inr rfl))
  -- Prove `a < c ∧ a < d ∧ b < c ∧ b < d` directly from the 6 distinctness facts!
  have hab_cd : a < c ∧ a < d ∧ b < c ∧ b < d := by
    have hD2 := prop_two_of_three_distinct ha1 ha2 ha3 hD12 hD13 hD23
    have hU2 := prop_two_of_three_distinct hc1 hc2 hc3 hU12 hU13 hU23
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases prop_pigeonhole_pair hD2.1 hU2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact lt_trans h1 h2
    · rcases prop_pigeonhole_pair hD2.1 hU2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact lt_trans h1 h2
    · rcases prop_pigeonhole_pair hD2.2 hU2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact lt_trans h1 h2
    · rcases prop_pigeonhole_pair hD2.2 hU2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact lt_trans h1 h2
  have hab1 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
  have hab2 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
  refine hasBalancedPair_of_sameD_diffU_le_one hab1 hab2 (fun z => by simp [ha_min z, hb_min z]) ?_ ?_
  · have hsub : ∃ u : P, {w : P | a < w ∧ ¬ b < w} ⊆ {u} := by
      rcases prop_one_only_of_three_distinct ha1 ha2 ha3 hD12 hD13 hD23 with
          ⟨⟨_, _⟩, h2, h3⟩ | ⟨⟨_, _⟩, h1, h3⟩ | ⟨⟨_, _⟩, h1, h2⟩
      · refine ⟨m₁, fun w hw => ?_⟩
        rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hw.1 (lt_irrefl _)
        · exact absurd hw.1 (hb_min a)
        · exact absurd hab_cd.2.2.1 hw.2
        · exact absurd hab_cd.2.2.2 hw.2
        · rfl
        · exact absurd hw h2
        · exact absurd hw h3
      · refine ⟨m₂, fun w hw => ?_⟩
        rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hw.1 (lt_irrefl _)
        · exact absurd hw.1 (hb_min a)
        · exact absurd hab_cd.2.2.1 hw.2
        · exact absurd hab_cd.2.2.2 hw.2
        · exact absurd hw h1
        · rfl
        · exact absurd hw h3
      · refine ⟨m₃, fun w hw => ?_⟩
        rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hw.1 (lt_irrefl _)
        · exact absurd hw.1 (hb_min a)
        · exact absurd hab_cd.2.2.1 hw.2
        · exact absurd hab_cd.2.2.2 hw.2
        · exact absurd hw h1
        · exact absurd hw h2
        · rfl
    obtain ⟨u, hu⟩ := hsub; exact ncard_le_one_of_subset_singleton hu
  · have hsub : ∃ u : P, {w : P | b < w ∧ ¬ a < w} ⊆ {u} := by
      rcases prop_one_only_of_three_distinct
          ha1.symm ha2.symm ha3.symm (fun h => hD12 ⟨h.2, h.1⟩) (fun h => hD13 ⟨h.2, h.1⟩) (fun h => hD23 ⟨h.2, h.1⟩) with
          ⟨⟨_, _⟩, h2, h3⟩ | ⟨⟨_, _⟩, h1, h3⟩ | ⟨⟨_, _⟩, h1, h2⟩
      · refine ⟨m₁, fun w hw => ?_⟩
        rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hw.1 (ha_min b)
        · exact absurd hw.1 (lt_irrefl _)
        · exact absurd hab_cd.1 hw.2
        · exact absurd hab_cd.2.1 hw.2
        · rfl
        · exact absurd hw h2
        · exact absurd hw h3
      · refine ⟨m₂, fun w hw => ?_⟩
        rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hw.1 (ha_min b)
        · exact absurd hw.1 (lt_irrefl _)
        · exact absurd hab_cd.1 hw.2
        · exact absurd hab_cd.2.1 hw.2
        · exact absurd hw h1
        · rfl
        · exact absurd hw h3
      · refine ⟨m₃, fun w hw => ?_⟩
        rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hw.1 (ha_min b)
        · exact absurd hw.1 (lt_irrefl _)
        · exact absurd hab_cd.1 hw.2
        · exact absurd hab_cd.2.1 hw.2
        · exact absurd hw h1
        · exact absurd hw h2
        · rfl
    obtain ⟨u, hu⟩ := hsub; exact ncard_le_one_of_subset_singleton hu

/-- Helper: `Mid = {m₁ < m₂ < m₃}` is a 3-chain, `Min = {a, b}`, `Max = {c, d}`! -/
private lemma card7_2_2_3_chain {a b c d m₁ m₂ m₃ : P}
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hpart : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₁ ∨ x = m₂ ∨ x = m₃)
    (ha_min : ∀ z : P, ¬ z < a) (hb_min : ∀ z : P, ¬ z < b) (hab : a ≠ b)
    (hc_max : ∀ z : P, ¬ c < z) (hd_max : ∀ z : P, ¬ d < z) (hcd : c ≠ d)
    (hm12 : m₁ < m₂) (hm23 : m₂ < m₃)
    (hmin_x : ∀ x : P, a ≤ x ∨ b ≤ x) (hmax_x : ∀ x : P, x ≤ c ∨ x ≤ d) :
    HasBalancedPair P := by
  classical
  -- If `a < c` and `b < m₁` and `m₃ < d` (or any 2-chain cover `{x < y}` + `{b < m₁ < m₂ < m₃ < d}`), width ≤ 2!
  -- Specifically, if ANY pair `(p, q) ∈ {a, b} × {c, d}` has `p < q` while the OTHER pair `(p', q')` has `p' < m₁ ∧ m₃ < q'`,
  -- then `{p, q}` and `{p', m₁, m₂, m₃, q'}` are TWO chains covering `P` ⇒ `Linial 1984`!
  have hcover_check : ∀ (p q p' q' : P),
      (∀ x : P, x = p ∨ x = q ∨ x = p' ∨ x = q' ∨ x = m₁ ∨ x = m₂ ∨ x = m₃) →
      p < q → p' < m₁ → m₃ < q' → HasBalancedPair P := by
    intro p q p' q' hp7 hpq hp'm1 hm3q'
    refine hasBalancedPair_of_width_le_two hnt
      (width_le_two_of_two_chain_cover (C₁ := fun x => x = p ∨ x = q)
        (C₂ := fun x => x = p' ∨ x = m₁ ∨ x = m₂ ∨ x = m₃ ∨ x = q')
        (fun x => by rcases hp7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)
        (fun x y hx hy => by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hpq)
          · exact Or.inr (le_of_lt hpq)
          · exact Or.inl (le_refl _))
        (fun x y hx hy => by
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hp'm1)
          · exact Or.inl (le_of_lt (lt_trans hp'm1 hm12))
          · exact Or.inl (le_of_lt (lt_trans hp'm1 (lt_trans hm12 hm23)))
          · exact Or.inl (le_of_lt (lt_trans hp'm1 (lt_trans hm12 (lt_trans hm23 hm3q'))))
          · exact Or.inr (le_of_lt hp'm1)
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hm12)
          · exact Or.inl (le_of_lt (lt_trans hm12 hm23))
          · exact Or.inl (le_of_lt (lt_trans hm12 (lt_trans hm23 hm3q')))
          · exact Or.inr (le_of_lt (lt_trans hp'm1 hm12))
          · exact Or.inr (le_of_lt hm12)
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hm23)
          · exact Or.inl (le_of_lt (lt_trans hm23 hm3q'))
          · exact Or.inr (le_of_lt (lt_trans hp'm1 (lt_trans hm12 hm23)))
          · exact Or.inr (le_of_lt (lt_trans hm12 hm23))
          · exact Or.inr (le_of_lt hm23)
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hm3q')
          · exact Or.inr (le_of_lt (lt_trans hp'm1 (lt_trans hm12 (lt_trans hm23 hm3q'))))
          · exact Or.inr (le_of_lt (lt_trans hm12 (lt_trans hm23 hm3q')))
          · exact Or.inr (le_of_lt (lt_trans hm23 hm3q'))
          · exact Or.inr (le_of_lt hm3q')
          · exact Or.inl (le_refl _)))
  -- If `P` has width ≤ 2, done! Otherwise there is a 3-antichain `{u1, u2, u3}`,
  -- which MUST consist of 1 in `{a, b}`, 1 in `{c, d}`, and 1 in `{m₁, m₂, m₃}`!
  by_cases hw2 : ∀ x y z : P, x ≤ y ∨ y ≤ x ∨ x ≤ z ∨ z ≤ x ∨ y ≤ z ∨ z ≤ y
  · exact hasBalancedPair_of_width_le_two hnt hw2
  · push Not at hw2
    obtain ⟨u1, u2, u3, h12, h21, h13, h31, h23, h32⟩ := hw2
    have hnot_ab : ∀ x y z : P, ¬ x ≤ y → ¬ y ≤ x → ¬ x ≤ z → ¬ z ≤ x → ¬ y ≤ z → ¬ z ≤ y →
        ¬ ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
      rintro x y z hxy hyx hxz hzx hyz hzy ⟨hx, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy (le_refl _)
      · rcases hmin_x z with h | h; exact hxz h; exact hyz h
      · rcases hmin_x z with h | h; exact hyz h; exact hxz h
      · exact hxy (le_refl _)
    have hnot_cd : ∀ x y z : P, ¬ x ≤ y → ¬ y ≤ x → ¬ x ≤ z → ¬ z ≤ x → ¬ y ≤ z → ¬ z ≤ y →
        ¬ ((x = c ∨ x = d) ∧ (y = c ∨ y = d)) := by
      rintro x y z hxy hyx hxz hzx hyz hzy ⟨hx, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy (le_refl _)
      · rcases hmax_x z with h | h; exact hzx h; exact hzy h
      · rcases hmax_x z with h | h; exact hzy h; exact hzx h
      · exact hxy (le_refl _)
    have hnot_mm : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
        ¬ ((x = m₁ ∨ x = m₂ ∨ x = m₃) ∧ (y = m₁ ∨ y = m₂ ∨ y = m₃)) := by
      rintro x y hxy hyx ⟨hx, hy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy (le_refl _)
      · exact hxy (le_of_lt hm12)
      · exact hxy (le_of_lt (lt_trans hm12 hm23))
      · exact hyx (le_of_lt hm12)
      · exact hxy (le_refl _)
      · exact hxy (le_of_lt hm23)
      · exact hyx (le_of_lt (lt_trans hm12 hm23))
      · exact hyx (le_of_lt hm23)
      · exact hxy (le_refl _)
    -- Extract the `{p ∈ {a,b}, q ∈ {c,d}, m ∈ {m₁, m₂, m₃}}` 3-antichain!
    have hex_triple : ∃ p q m : P, (p = a ∨ p = b) ∧ (q = c ∨ q = d) ∧ (m = m₁ ∨ m = m₂ ∨ m = m₃) ∧
        ¬ p ≤ q ∧ ¬ q ≤ p ∧ ¬ p ≤ m ∧ ¬ m ≤ p ∧ ¬ m ≤ q ∧ ¬ q ≤ m := by
      have h3 : ∀ x : P, (x = a ∨ x = b) ∨ (x = c ∨ x = d) ∨ (x = m₁ ∨ x = m₂ ∨ x = m₃) := fun x => by
        rcases hpart x with h | h | h | h | h | h | h <;> tauto
      rcases h3 u1 with h1 | h1 | h1 <;> rcases h3 u2 with h2 | h2 | h2 <;> rcases h3 u3 with h3' | h3' | h3'
      · exact absurd ⟨h1, h2⟩ (hnot_ab u1 u2 u3 h12 h21 h13 h31 h23 h32)
      · exact absurd ⟨h1, h2⟩ (hnot_ab u1 u2 u3 h12 h21 h13 h31 h23 h32)
      · exact absurd ⟨h1, h2⟩ (hnot_ab u1 u2 u3 h12 h21 h13 h31 h23 h32)
      · exact absurd ⟨h1, h3'⟩ (hnot_ab u1 u3 u2 h13 h31 h12 h21 h32 h23)
      · exact absurd ⟨h2, h3'⟩ (hnot_cd u2 u3 u1 h23 h32 h21 h12 h31 h13)
      · exact ⟨u1, u2, u3, h1, h2, h3', h12, h21, h13, h31, h32, h23⟩
      · exact absurd ⟨h1, h3'⟩ (hnot_ab u1 u3 u2 h13 h31 h12 h21 h32 h23)
      · exact ⟨u1, u3, u2, h1, h3', h2, h13, h31, h12, h21, h23, h32⟩
      · exact absurd ⟨h2, h3'⟩ (hnot_mm u2 u3 h23 h32)
      · exact absurd ⟨h2, h3'⟩ (hnot_ab u2 u3 u1 h23 h32 h21 h12 h31 h13)
      · exact absurd ⟨h1, h3'⟩ (hnot_cd u1 u3 u2 h13 h31 h12 h21 h32 h23)
      · exact ⟨u2, u1, u3, h2, h1, h3', h21, h12, h23, h32, h31, h13⟩
      · exact absurd ⟨h1, h2⟩ (hnot_cd u1 u2 u3 h12 h21 h13 h31 h23 h32)
      · exact absurd ⟨h1, h2⟩ (hnot_cd u1 u2 u3 h12 h21 h13 h31 h23 h32)
      · exact absurd ⟨h1, h2⟩ (hnot_cd u1 u2 u3 h12 h21 h13 h31 h23 h32)
      · exact ⟨u3, u1, u2, h3', h1, h2, h31, h13, h32, h23, h21, h12⟩
      · exact absurd ⟨h1, h3'⟩ (hnot_cd u1 u3 u2 h13 h31 h12 h21 h32 h23)
      · exact absurd ⟨h2, h3'⟩ (hnot_mm u2 u3 h23 h32)
      · exact absurd ⟨h2, h3'⟩ (hnot_ab u2 u3 u1 h23 h32 h21 h12 h31 h13)
      · exact ⟨u2, u3, u1, h2, h3', h1, h23, h32, h21, h12, h13, h31⟩
      · exact absurd ⟨h1, h3'⟩ (hnot_mm u1 u3 h13 h31)
      · exact ⟨u3, u2, u1, h3', h2, h1, h32, h23, h31, h13, h12, h21⟩
      · exact absurd ⟨h2, h3'⟩ (hnot_cd u2 u3 u1 h23 h32 h21 h12 h31 h13)
      · exact absurd ⟨h1, h3'⟩ (hnot_mm u1 u3 h13 h31)
      · exact absurd ⟨h1, h2⟩ (hnot_mm u1 u2 h12 h21)
      · exact absurd ⟨h1, h2⟩ (hnot_mm u1 u2 h12 h21)
      · exact absurd ⟨h1, h2⟩ (hnot_mm u1 u2 h12 h21)
    obtain ⟨p, q, m, hp_ab, hq_cd, hm_m, hpq, hqp, hpm, hmp, hmq, hqm⟩ := hex_triple
    -- Let `p'` be the other element of `{a, b}` and `q'` be the other element of `{c, d}`!
    let p' : P := if p = a then b else a
    let q' : P := if q = c then d else c
    have hp_min : ∀ z : P, ¬ z < p := by rcases hp_ab with rfl | rfl; exact ha_min; exact hb_min
    have hp'_min : ∀ z : P, ¬ z < p' := by rcases hp_ab with rfl | rfl; simp [p', hb_min]; simp [p', hab.symm, ha_min]
    have hq_max : ∀ z : P, ¬ q < z := by rcases hq_cd with rfl | rfl; exact hc_max; exact hd_max
    have hq'_max : ∀ z : P, ¬ q' < z := by rcases hq_cd with rfl | rfl; simp [q', hd_max]; simp [q', hcd.symm, hc_max]
    have hpart_pq : ∀ x : P, x = p ∨ x = p' ∨ x = q ∨ x = q' ∨ x = m₁ ∨ x = m₂ ∨ x = m₃ := fun x => by
      rcases hp_ab with rfl | rfl <;> rcases hq_cd with rfl | rfl <;>
        rcases hpart x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p', q', hab.symm, hcd.symm]
    have hmin_pp' : ∀ x : P, p ≤ x ∨ p' ≤ x := fun x => by
      rcases hp_ab with rfl | rfl
      · simpa [p'] using hmin_x x
      · simpa [p', hab.symm] using (hmin_x x).symm
    have hmax_qq' : ∀ x : P, x ≤ q ∨ x ≤ q' := fun x => by
      rcases hq_cd with rfl | rfl
      · simpa [q'] using hmax_x x
      · simpa [q', hcd.symm] using (hmax_x x).symm
    -- Now `(p, m)` (for `m = m₁` or `m = m₂`) or `(m₃, q)` (for `m = m₃`) is a `NestedGoodPair`!
    -- Wait: since `¬ p ≤ q` and `p ≤ q ∨ p ≤ q'`, we get `p < q'` (and `p' < m`, `m < q'`, `p' < q`)!
    have hpq' : p < q' := by
      rcases hmax_qq' p with h | h; exact absurd h hpq
      exact lt_of_le_of_ne h (fun heq => by subst heq; rcases hmax_qq' m with h1 | h1; exact hmq h1; exact hmp h1)
    have hmq' : m < q' := by
      rcases hmax_qq' m with h | h; exact absurd h hmq
      exact lt_of_le_of_ne h (fun heq => hpm (le_of_lt (heq.symm ▸ hpq')))
    have hp'm : p' < m := by
      rcases hmin_pp' m with h | h; exact absurd h hpm
      exact lt_of_le_of_ne h (fun heq => by
        rcases hmin_pp' q with h1 | h1; exact hpq h1; exact hmq (heq ▸ h1))
    rcases hm_m with h | h | h
    · rcases h.symm with rfl
      -- `m = m₁`: `(p, m₁)` is a `NestedGoodPair` (`D(p) = ∅ ⊆ D(m₁) = {p'}`, `U(p) ⊆ {m₂, m₃, q'} = U(m₁)`)!
      have hU_sub : ∀ z : P, p < z → m₁ < z := by
        intro z hpz
        rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hpz (lt_irrefl _)
        · exact absurd hpz (hp'_min p)
        · exact absurd (le_of_lt hpz) hpq
        · exact hmq'
        · exact absurd (le_of_lt hpz) hpm
        · exact hm12
        · exact lt_trans hm12 hm23
      refine hasBalancedPair_of_nestedGoodPair hpm hmp (fun z hz => absurd hz (hp_min z)) hU_sub ?_ ?_
      · intro x y hx _ hy _
        have h1 : ∀ z : P, z < m₁ → z = p' := fun z hz => by
          rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (le_of_lt hz) hpm
          · rfl
          · exact absurd hz (hq_max m₁)
          · exact absurd hz (hq'_max m₁)
          · exact absurd hz (lt_irrefl _)
          · exact absurd (lt_trans hm12 hz) (lt_irrefl _)
          · exact absurd (lt_trans (lt_trans hm12 hm23) hz) (lt_irrefl _)
        rw [h1 x hx, h1 y hy]; exact Or.inl (le_refl _)
      · intro x y hx1 hx2 hy1 hy2
        have h1 : ∀ z : P, m₁ < z → ¬ p < z → z = m₂ ∨ z = m₃ := fun z hz1 hz2 => by
          rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hz1 (hp_min m₁)
          · exact absurd hz1 (hp'_min m₁)
          · exact absurd (le_of_lt hz1) hmq
          · exact absurd hpq' hz2
          · exact absurd hz1 (lt_irrefl _)
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hm23)) x y (h1 x hx1 hx2) (h1 y hy1 hy2)
    · rcases h.symm with rfl
      -- `m = m₂`: `(p, m₂)` is a `NestedGoodPair` (`D(p) = ∅ ⊆ D(m₂) = {p' ≤ m₁}`, `U(p) ⊆ {m₃ < q'} = U(m₂)`)!
      have hU_sub : ∀ z : P, p < z → m₂ < z := by
        intro z hpz
        rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hpz (lt_irrefl _)
        · exact absurd hpz (hp'_min p)
        · exact absurd (le_of_lt hpz) hpq
        · exact hmq'
        · exact absurd (le_of_lt (lt_trans hpz hm12)) hpm
        · exact absurd (le_of_lt hpz) hpm
        · exact hm23
      have hp'le_m1 : p' ≤ m₁ := by
        rcases hmin_pp' m₁ with h | h; exact absurd (le_trans h (le_of_lt hm12)) hpm; exact h
      refine hasBalancedPair_of_nestedGoodPair hpm hmp (fun z hz => absurd hz (hp_min z)) hU_sub ?_ ?_
      · intro x y hx _ hy _
        have h1 : ∀ z : P, z < m₂ → z ∈ ({p', m₁} : Set P) := fun z hz => by
          rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (le_of_lt hz) hpm
          · exact Or.inl rfl
          · exact absurd hz (hq_max m₂)
          · exact absurd hz (hq'_max m₂)
          · exact Or.inr rfl
          · exact absurd hz (lt_irrefl _)
          · exact absurd (lt_trans hm23 hz) (lt_irrefl _)
        exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl hp'le_m1) x y (h1 x hx) (h1 y hy)
      · intro x y hx1 hx2 hy1 hy2
        have h1 : ∀ z : P, m₂ < z → ¬ p < z → z = m₃ := fun z hz1 hz2 => by
          rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hz1 (hp_min m₂)
          · exact absurd hz1 (hp'_min m₂)
          · exact absurd (le_of_lt hz1) hmq
          · exact absurd hpq' hz2
          · exact absurd (lt_trans hm12 hz1) (lt_irrefl _)
          · exact absurd hz1 (lt_irrefl _)
          · rfl
        rw [h1 x hx1 hx2, h1 y hy1 hy2]; exact Or.inl (le_refl _)
    · rcases h.symm with rfl
      -- `m = m₃`: `(q, m₃)` is a `NestedGoodPair` (`U(q) = ∅ ⊆ U(m₃) = {q'}`, `D(q) ⊆ {p', m₁, m₂} = D(m₃)`)!
      have hp'q : p' < q := by
        rcases hmin_pp' q with h | h; exact absurd h hpq
        exact lt_of_le_of_ne h (fun heq => hqm (le_of_lt (heq ▸ hp'm)))
      have hD_sub : ∀ z : P, z < q → z < m₃ := by
        intro z hzq
        rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (le_of_lt hzq) hpq
        · exact hp'm
        · exact absurd hzq (lt_irrefl _)
        · exact absurd hzq (hq'_max q)
        · exact lt_trans hm12 hm23
        · exact hm23
        · exact absurd (le_of_lt hzq) hmq
      refine hasBalancedPair_of_nestedGoodPair hqm hmq hD_sub (fun z hz => absurd hz (hq_max z)) ?_ ?_
      · intro x y hx1 hx2 hy1 hy2
        have h1 : ∀ z : P, z < m₃ → ¬ z < q → z ∈ ({m₁, m₂} : Set P) := fun z hz1 hz2 => by
          rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (le_of_lt hz1) hpm
          · exact absurd hp'q hz2
          · exact absurd hz1 (hq_max m₃)
          · exact absurd hz1 (hq'_max m₃)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz1 (lt_irrefl _)
        exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hm12)) x y (h1 x hx1 hx2) (h1 y hy1 hy2)
      · intro x y hx _ hy _
        have h1 : ∀ z : P, m₃ < z → z = q' := fun z hz => by
          rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hz (hp_min m₃)
          · exact absurd hz (hp'_min m₃)
          · exact absurd (le_of_lt hz) hmq
          · rfl
          · exact absurd (lt_trans (lt_trans hm12 hm23) hz) (lt_irrefl _)
          · exact absurd (lt_trans hm23 hz) (lt_irrefl _)
          · exact absurd hz (lt_irrefl _)
        rw [h1 x hx, h1 y hy]; exact Or.inl (le_refl _)

/-- Helper: `Mid = V` (`m₁ < m₃`, `m₂ < m₃`, `m₁ ∥ m₂`), `Min = {a, b}`, `Max = {c, d}`! -/
private lemma card7_2_2_3_vee {a b c d m₁ m₂ m₃ : P}
    (hpart : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₁ ∨ x = m₂ ∨ x = m₃)
    (ha_min : ∀ z : P, ¬ z < a) (hb_min : ∀ z : P, ¬ z < b) (hab : a ≠ b)
    (hc_max : ∀ z : P, ¬ c < z) (hd_max : ∀ z : P, ¬ d < z) (hcd : c ≠ d)
    (h12 : ¬ m₁ ≤ m₂) (h21 : ¬ m₂ ≤ m₁) (h13 : m₁ < m₃) (h23 : m₂ < m₃)
    (hmin_m1 : a < m₁ ∨ b < m₁) (hmin_m2 : a < m₂ ∨ b < m₂) (hmax_m3 : m₃ < c ∨ m₃ < d) :
    HasBalancedPair P := by
  classical
  have hD_m : ∀ u : P, (u = m₁ ∨ u = m₂) → ∀ z : P, z < u → z = a ∨ z = b := by
    intro u hu z hzu
    rcases hpart z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hzu (hc_max u)
    · exact absurd hzu (hd_max u)
    · rcases hu with rfl | rfl; exact absurd hzu (lt_irrefl _); exact absurd (le_of_lt hzu) h12
    · rcases hu with rfl | rfl; exact absurd (le_of_lt hzu) h21; exact absurd hzu (lt_irrefl _)
    · rcases hu with rfl | rfl
      · exact absurd (lt_trans h13 hzu) (lt_irrefl _)
      · exact absurd (lt_trans h23 hzu) (lt_irrefl _)
  -- Helper: `U(m₁) \ U(m₂)` and `U(m₂) \ U(m₁)` each have size ≤ 1 (subset of `{c, d} \ U(m₃)`)!
  have hU_diff_le1 : ∀ u v : P, (u = m₁ ∧ v = m₂) ∨ (u = m₂ ∧ v = m₁) →
      {w : P | u < w ∧ ¬ v < w}.ncard ≤ 1 := by
    intro u v huv
    rcases hmax_m3 with h3c | h3d
    · refine ncard_le_one_of_subset_singleton (u := d) ?_
      rintro w ⟨huw, hnvw⟩
      rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd huw (ha_min u)
      · exact absurd huw (hb_min u)
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (lt_trans h23 h3c) hnvw
        · exact absurd (lt_trans h13 h3c) hnvw
      · rfl
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd huw (lt_irrefl _); exact absurd (le_of_lt huw) h21
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd (le_of_lt huw) h12; exact absurd huw (lt_irrefl _)
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd h23 hnvw; exact absurd h13 hnvw
    · refine ncard_le_one_of_subset_singleton (u := c) ?_
      rintro w ⟨huw, hnvw⟩
      rcases hpart w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd huw (ha_min u)
      · exact absurd huw (hb_min u)
      · rfl
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (lt_trans h23 h3d) hnvw
        · exact absurd (lt_trans h13 h3d) hnvw
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd huw (lt_irrefl _); exact absurd (le_of_lt huw) h21
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd (le_of_lt huw) h12; exact absurd huw (lt_irrefl _)
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd h23 hnvw; exact absurd h13 hnvw
  -- Case 1: `D(m₁) = D(m₂)` ⇒ `StableSort` on `(m₁, m₂)`!
  by_cases hDeq : ∀ z : P, z < m₁ ↔ z < m₂
  · exact hasBalancedPair_of_sameD_diffU_le_one h12 h21 hDeq
      (hU_diff_le1 m₁ m₂ (Or.inl ⟨rfl, rfl⟩)) (hU_diff_le1 m₂ m₁ (Or.inr ⟨rfl, rfl⟩))
  -- Case 2: `U(m₁) = U(m₂)` ⇒ `D(m₁), D(m₂) ⊆ {a, b}` (both nonempty) ⇒ `|D(m₁)\D(m₂)| ≤ 1, |D(m₂)\D(m₁)| ≤ 1` ⇒ `StableSort`!
  by_cases hUeq : ∀ z : P, m₁ < z ↔ m₂ < z
  · refine hasBalancedPair_of_sameU_diffD_le_one h12 h21 hUeq ?_ ?_
    · rcases hmin_m2 with ha2 | hb2
      · refine ncard_le_one_of_subset_singleton (u := b) ?_
        rintro w ⟨hw1, hnw2⟩; rcases hD_m m₁ (Or.inl rfl) w hw1 with rfl | rfl; exact absurd ha2 hnw2; rfl
      · refine ncard_le_one_of_subset_singleton (u := a) ?_
        rintro w ⟨hw1, hnw2⟩; rcases hD_m m₁ (Or.inl rfl) w hw1 with rfl | rfl; rfl; exact absurd hb2 hnw2
    · rcases hmin_m1 with ha1 | hb1
      · refine ncard_le_one_of_subset_singleton (u := b) ?_
        rintro w ⟨hw2, hnw1⟩; rcases hD_m m₂ (Or.inr rfl) w hw2 with rfl | rfl; exact absurd ha1 hnw1; rfl
      · refine ncard_le_one_of_subset_singleton (u := a) ?_
        rintro w ⟨hw2, hnw1⟩; rcases hD_m m₂ (Or.inr rfl) w hw2 with rfl | rfl; rfl; exact absurd hb1 hnw1
  -- Case 3: `D(m₁) ≠ D(m₂)` AND `U(m₁) ≠ U(m₂)`!
  -- Since `U(m₁) ≠ U(m₂)` and both contain `{m₃} ∪ U(m₃)`, ONE of `c, d` (call it `t₀`) is NOT `> m₃`,
  -- and WLOG `m₁ < t₀` while `¬ m₂ < t₀` (or vice versa)!
  -- Notice: if `D(m₁) ⊆ D(m₂)` or `D(m₂) ⊆ D(m₁)` with matching `U` direction ⇒ `NestedGoodPair`!
  -- Even cleaner: check `(a, b)`! Since `D(m₁) ≠ D(m₂)` and both are nonempty subsets of `{a, b}`,
  -- BOTH `a` and `b` are `< m₃` (hence `< U(m₃)`!).
  -- So `U(a) \ U(b) ⊆ {m₁, t₀}` (or `{m₂, t₀}`) and `U(b) \ U(a) ⊆ {m₂, t₀}` (or `{m₁, t₀}`)!
  -- Wait: if `a < m₁` and `m₁ < t₀`, then `{m₁, t₀}` IS A CHAIN `m₁ < t₀`, AND `t₀ ∉ U(b) \ U(a)` (since `a < m₁ < t₀` ⇒ `t₀ ∈ U(a)`!!)!
  -- So `(a, b)` IS IMMEDIATELY A `VeryGoodPair`!!
  have hab_m3 : a < m₃ ∧ b < m₃ := by
    rcases hmin_m1 with ha1 | hb1 <;> rcases hmin_m2 with ha2 | hb2
    · push Not at hDeq; obtain ⟨z, hz⟩ := hDeq
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hD_m m₁ (Or.inl rfl) z h1 with rfl | rfl; exact absurd ha2 h2; exact ⟨lt_trans ha1 h13, lt_trans h1 h13⟩
      · rcases hD_m m₂ (Or.inr rfl) z h2 with rfl | rfl; exact absurd ha1 h1; exact ⟨lt_trans ha1 h13, lt_trans h2 h23⟩
    · exact ⟨lt_trans ha1 h13, lt_trans hb2 h23⟩
    · exact ⟨lt_trans ha2 h23, lt_trans hb1 h13⟩
    · push Not at hDeq; obtain ⟨z, hz⟩ := hDeq
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hD_m m₁ (Or.inl rfl) z h1 with rfl | rfl; exact ⟨lt_trans h1 h13, lt_trans hb1 h13⟩; exact absurd hb2 h2
      · rcases hD_m m₂ (Or.inr rfl) z h2 with rfl | rfl; exact ⟨lt_trans h2 h23, lt_trans hb1 h13⟩; exact absurd hb1 h1
  -- Extract `t₀ ∈ {c, d}` distinguishing `U(m₁)` and `U(m₂)`!
  have hex_t0 : ∃ t₀ : P, (t₀ = c ∨ t₀ = d) ∧ ¬ m₃ < t₀ ∧ ((m₁ < t₀ ∧ ¬ m₂ < t₀) ∨ (m₂ < t₀ ∧ ¬ m₁ < t₀)) := by
    push Not at hUeq; obtain ⟨z, hz⟩ := hUeq
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hz_cd : z = c ∨ z = d := by
        rcases hpart z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd h1 (ha_min m₁)
        · exact absurd h1 (hb_min m₁)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h1 (lt_irrefl _)
        · exact absurd (le_of_lt h1) h12
        · exact absurd h23 h2
      exact ⟨z, hz_cd, fun h3z => h2 (lt_trans h23 h3z), Or.inl ⟨h1, h2⟩⟩
    · have hz_cd : z = c ∨ z = d := by
        rcases hpart z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd h2 (ha_min m₂)
        · exact absurd h2 (hb_min m₂)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (le_of_lt h2) h21
        · exact absurd h2 (lt_irrefl _)
        · exact absurd h13 h1
      exact ⟨z, hz_cd, fun h3z => h1 (lt_trans h13 h3z), Or.inr ⟨h2, h1⟩⟩
  obtain ⟨t₀, ht0_cd, hnm3t0, ht0_sep⟩ := hex_t0
  have ht1_other : ∀ z : P, (z = c ∨ z = d) → z ≠ t₀ → m₃ < z := by
    intro z hz hne
    rcases hmax_m3 with h3c | h3d
    · rcases ht0_cd with rfl | rfl; exact absurd h3c hnm3t0
      rcases hz with rfl | rfl; exact h3c; exact absurd rfl hne
    · rcases ht0_cd with rfl | rfl
      · rcases hz with rfl | rfl; exact absurd rfl hne; exact h3d
      · exact absurd h3d hnm3t0
  -- Check `(a, b)` as a `VeryGoodPair`!
  -- Every `z ∈ U(a) \ U(b)` is in `{m₁, m₂, t₀}` (since `a, b < m₃` and `a, b < t₁_other`),
  -- AND `m₁` and `m₂` CANNOT BOTH be in `U(a) \ U(b)` (since `b < m₁ ∨ b < m₂`!).
  -- If `m₁ < t₀` and `¬ m₂ < t₀`:
  --   - If `a < m₁` and `¬ b < m₁`: then `a < t₀` (so `t₀ ∉ U(b) \ U(a)`!), `U(a) \ U(b) ⊆ {m₁, t₀}` (CHAIN!), `U(b) \ U(a) ⊆ {m₂}` (CHAIN!)!
  --   - If `b < m₁` and `¬ a < m₁`: symmetric (`a ↔ b`)!
  --   - If `a < m₁` AND `b < m₁`: then BOTH `a, b < t₀`, so `U(a) \ U(b) ⊆ {m₂}` AND `U(b) \ U(a) ⊆ {m₂}` (BOTH CHAINS!)!
  -- Same symmetrically if `m₂ < t₀` and `¬ m₁ < t₀`!
  have hba_m : b < m₁ ∨ b < m₂ := by
    by_contra h; push Not at h
    rcases hmin_m1 with ha1 | hb1; swap; exact h.1 hb1
    rcases hmin_m2 with ha2 | hb2; swap; exact h.2 hb2
    apply hDeq; intro z; constructor
    · intro hz; rcases hD_m m₁ (Or.inl rfl) z hz with rfl | rfl; exact ha2; exact absurd hz h.1
    · intro hz; rcases hD_m m₂ (Or.inr rfl) z hz with rfl | rfl; exact ha1; exact absurd hz h.2
  have haa_m : a < m₁ ∨ a < m₂ := by
    by_contra h; push Not at h
    rcases hmin_m1 with ha1 | hb1; exact h.1 ha1
    rcases hmin_m2 with ha2 | hb2; exact h.2 ha2
    apply hDeq; intro z; constructor
    · intro hz; rcases hD_m m₁ (Or.inl rfl) z hz with rfl | rfl; exact absurd hz h.1; exact hb2
    · intro hz; rcases hD_m m₂ (Or.inr rfl) z hz with rfl | rfl; exact absurd hz h.2; exact hb1
  have hab1 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
  have hab2 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
  -- Helper: given `u < t₀` and `v` (`{u, v} = {m₁, m₂}`), check `U(p) \ U(q)` is a chain for `{p, q} = {a, b}`!
  have hchain_ab : ∀ (u v : P), ((u = m₁ ∧ v = m₂) ∨ (u = m₂ ∧ v = m₁)) → u < t₀ →
      ∀ (p q : P), ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) →
      ∀ x y : P, p < x → ¬ q < x → p < y → ¬ q < y → x ≤ y ∨ y ≤ x := by
    intro u v huv hut0 p q hpq x y hpx hnqx hpy hnqy
    have hq_m : q < u ∨ q < v := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hq_m3 : q < m₃ := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab_m3.2; exact hab_m3.1
    have hsub3 : ∀ z : P, p < z → ¬ q < z → z = u ∨ z = v ∨ z = t₀ := by
      intro z hpz hnqz
      rcases hpart z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd hpz (lt_irrefl _); exact absurd hpz (ha_min p)
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd hpz (hb_min p); exact absurd hpz (lt_irrefl _)
      · by_cases hc_t0 : z = t₀
        · exact Or.inr (Or.inr hc_t0)
        · exact absurd (lt_trans hq_m3 (ht1_other z (Or.inl rfl) hc_t0)) hnqz
      · by_cases hd_t0 : z = t₀
        · exact Or.inr (Or.inr hd_t0)
        · exact absurd (lt_trans hq_m3 (ht1_other z (Or.inr rfl) hd_t0)) hnqz
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl); exact Or.inl rfl
      · exact absurd hq_m3 hnqz
    by_cases hqu : q < u
    · -- `q < u < t₀`, so `U(p) \ U(q) ⊆ {v}` (size ≤ 1)!
      have h1 : ∀ z : P, p < z → ¬ q < z → z = v := fun z hpz hnqz => by
        rcases hsub3 z hpz hnqz with rfl | rfl | rfl
        · exact absurd hqu hnqz
        · rfl
        · exact absurd (lt_trans hqu hut0) hnqz
      rw [h1 x hpx hnqx, h1 y hpy hnqy]; exact Or.inl (le_refl _)
    · -- `¬ q < u`, so `q < v`, hence `U(p) \ U(q) ⊆ {u, t₀}` (CHAIN `u < t₀`!)!
      have hqv : q < v := hq_m.resolve_left hqu
      have h1 : ∀ z : P, p < z → ¬ q < z → z ∈ ({u, t₀} : Set P) := fun z hpz hnqz => by
        rcases hsub3 z hpz hnqz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hqv hnqz
        · exact Or.inr rfl
      exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hut0)) x y
        (h1 x hpx hnqx) (h1 y hpy hnqy)
  rcases ht0_sep with ⟨hm1t0, _⟩ | ⟨hm2t0, _⟩
  · exact hasBalancedPair_of_veryGoodPair hab1 hab2 (fun z => by simp [ha_min z, hb_min z])
      (hchain_ab m₁ m₂ (Or.inl ⟨rfl, rfl⟩) hm1t0 a b (Or.inl ⟨rfl, rfl⟩))
      (hchain_ab m₁ m₂ (Or.inl ⟨rfl, rfl⟩) hm1t0 b a (Or.inr ⟨rfl, rfl⟩))
  · exact hasBalancedPair_of_veryGoodPair hab1 hab2 (fun z => by simp [ha_min z, hb_min z])
      (hchain_ab m₂ m₁ (Or.inr ⟨rfl, rfl⟩) hm2t0 a b (Or.inl ⟨rfl, rfl⟩))
      (hchain_ab m₂ m₁ (Or.inr ⟨rfl, rfl⟩) hm2t0 b a (Or.inr ⟨rfl, rfl⟩))

/-- Standalone sub-helper for `Mid = 1 + 2` when `D(m₁) = D(m₃) = {p}` (`¬ q < m₁ ∧ ¬ q < m₃`),
so it can be invoked directly on BOTH `P` and `Pᵒᵈ`! -/
private lemma card7_2_2_3_one_plus_two_sameD {p q c d m₁ m₂ m₃ : P}
    (hpart_pq : ∀ x : P, x = p ∨ x = q ∨ x = c ∨ x = d ∨ x = m₁ ∨ x = m₂ ∨ x = m₃)
    (hp_min : ∀ z : P, ¬ z < p) (hq_min : ∀ z : P, ¬ z < q)
    (hc_max : ∀ z : P, ¬ c < z) (hd_max : ∀ z : P, ¬ d < z)
    (hm12 : m₁ < m₂) (h13 : ¬ m₁ ≤ m₃) (h31 : ¬ m₃ ≤ m₁) (h23 : ¬ m₂ ≤ m₃) (h32 : ¬ m₃ ≤ m₂)
    (hpm1 : p < m₁) (hpm3 : p < m₃) (hnqm1 : ¬ q < m₁) (hnqm3 : ¬ q < m₃)
    (hmax_m2 : m₂ < c ∨ m₂ < d) (hmax_m3 : m₃ < c ∨ m₃ < d) :
    HasBalancedPair P := by
  classical
  have hD_eq : ∀ z : P, z < m₁ ↔ z < m₃ := by
    intro z; constructor
    · intro h; rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpm3
      · exact absurd h hnqm1
      · exact absurd h (hc_max m₁)
      · exact absurd h (hd_max m₁)
      · exact absurd h (lt_irrefl _)
      · exact absurd (lt_trans hm12 h) (lt_irrefl _)
      · exact absurd (le_of_lt h) h31
    · intro h; rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpm1
      · exact absurd h hnqm3
      · exact absurd h (hc_max m₃)
      · exact absurd h (hd_max m₃)
      · exact absurd (le_of_lt h) h13
      · exact absurd (le_of_lt h) h23
      · exact absurd h (lt_irrefl _)
  by_cases hU1_ch : ∀ x y : P, m₁ < x → ¬ m₃ < x → m₁ < y → ¬ m₃ < y → x ≤ y ∨ y ≤ x
  · refine hasBalancedPair_of_veryGoodPair h13 h31 hD_eq hU1_ch ?_
    intro x y hx1 hx2 hy1 hy2
    have hsub : ∃ u : P, ∀ z : P, m₃ < z → ¬ m₁ < z → z = u := by
      rcases hmax_m2 with h2c | h2d
      · refine ⟨d, fun z hz1 hz2 => ?_⟩
        rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hz1 (hp_min m₃)
        · exact absurd hz1 (hq_min m₃)
        · exact absurd (lt_trans hm12 h2c) hz2
        · rfl
        · exact absurd (le_of_lt hz1) h31
        · exact absurd (le_of_lt hz1) h32
        · exact absurd hz1 (lt_irrefl _)
      · refine ⟨c, fun z hz1 hz2 => ?_⟩
        rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hz1 (hp_min m₃)
        · exact absurd hz1 (hq_min m₃)
        · rfl
        · exact absurd (lt_trans hm12 h2d) hz2
        · exact absurd (le_of_lt hz1) h31
        · exact absurd (le_of_lt hz1) h32
        · exact absurd hz1 (lt_irrefl _)
    obtain ⟨u, hu⟩ := hsub; rw [hu x hx1 hx2, hu y hy1 hy2]; exact Or.inl (le_refl _)
  · push Not at hU1_ch
    obtain ⟨u, v, hm1u, hnm3u, hm1v, hnm3v, huv, hvu⟩ := hU1_ch
    have hU2_eq_U3 : ∀ z : P, m₂ < z ↔ m₃ < z := by
      have hu_m : u = m₂ ∨ u = c ∨ u = d := by
        rcases hpart_pq u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hm1u (hp_min m₁)
        · exact absurd hm1u (hq_min m₁)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hm1u (lt_irrefl _)
        · exact Or.inl rfl
        · exact absurd (le_of_lt hm1u) h13
      have hv_m : v = m₂ ∨ v = c ∨ v = d := by
        rcases hpart_pq v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hm1v (hp_min m₁)
        · exact absurd hm1v (hq_min m₁)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hm1v (lt_irrefl _)
        · exact Or.inl rfl
        · exact absurd (le_of_lt hm1v) h13
      have hcase : (¬ m₂ < d ∧ ¬ m₃ < d ∧ m₂ < c ∧ m₃ < c) ∨ (¬ m₂ < c ∧ ¬ m₃ < c ∧ m₂ < d ∧ m₃ < d) := by
        rcases hu_m with rfl | rfl | rfl <;> rcases hv_m with rfl | rfl | rfl
        · exact absurd (le_refl _) huv
        · right; exact ⟨fun h => huv (le_of_lt h), hnm3v, hmax_m2.resolve_left (fun h => huv (le_of_lt h)), hmax_m3.resolve_left hnm3v⟩
        · left; exact ⟨fun h => huv (le_of_lt h), hnm3v, hmax_m2.resolve_right (fun h => huv (le_of_lt h)), hmax_m3.resolve_right hnm3v⟩
        · right; exact ⟨fun h => hvu (le_of_lt h), hnm3u, hmax_m2.resolve_left (fun h => hvu (le_of_lt h)), hmax_m3.resolve_left hnm3u⟩
        · exact absurd (le_refl _) huv
        · exact absurd hmax_m3 (by tauto)
        · left; exact ⟨fun h => hvu (le_of_lt h), hnm3u, hmax_m2.resolve_right (fun h => hvu (le_of_lt h)), hmax_m3.resolve_right hnm3u⟩
        · exact absurd hmax_m3 (by tauto)
        · exact absurd (le_refl _) huv
      intro z
      rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp_min m₂, hp_min m₃]
      · simp [hq_min m₂, hq_min m₃]
      · rcases hcase with ⟨_, _, h1, h2⟩ | ⟨h1, h2, _, _⟩ <;> simp [h1, h2]
      · rcases hcase with ⟨h1, h2, _, _⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2]
      · exact ⟨fun h => absurd (lt_trans hm12 h) (lt_irrefl _), fun h => absurd (le_of_lt h) h31⟩
      · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd (le_of_lt h) h32⟩
      · exact ⟨fun h => absurd (le_of_lt h) h23, fun h => absurd h (lt_irrefl _)⟩
    by_cases hqm2 : q < m₂
    · have hqm1_n1 : ¬ q ≤ m₁ := fun h => hnqm1 (lt_of_le_of_ne h (fun heq => hq_min p (heq ▸ hpm1)))
      have hqm1_n2 : ¬ m₁ ≤ q := fun h => hq_min m₁ (lt_of_le_of_ne h (fun heq => hq_min p (heq.symm ▸ hpm1)))
      have hU_qm1 : ∀ z : P, q < z → m₁ < z := by
        intro z hqz
        rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hqz (hp_min q)
        · exact absurd hqz (lt_irrefl _)
        · by_cases hmc : m₁ < z; exact hmc
          exfalso
          rcases hmax_m2 with h2c | h2d
          · exact hmc (lt_trans hm12 h2c)
          · have hu_m : u = m₂ ∨ u = z ∨ u = d := by
              rcases hpart_pq u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hm1u (hp_min m₁)
              · exact absurd hm1u (hq_min m₁)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hm1u (lt_irrefl _)
              · exact Or.inl rfl
              · exact absurd (le_of_lt hm1u) h13
            have hv_m : v = m₂ ∨ v = z ∨ v = d := by
              rcases hpart_pq v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hm1v (hp_min m₁)
              · exact absurd hm1v (hq_min m₁)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hm1v (lt_irrefl _)
              · exact Or.inl rfl
              · exact absurd (le_of_lt hm1v) h13
            rcases hu_m with rfl | rfl | rfl <;> rcases hv_m with rfl | rfl | rfl
            · exact huv (le_refl _)
            · exact hmc hm1v
            · exact huv (le_of_lt h2d)
            · exact hmc hm1u
            · exact huv (le_refl _)
            · exact hmc hm1u
            · exact hvu (le_of_lt h2d)
            · exact hmc hm1v
            · exact huv (le_refl _)
        · by_cases hmd : m₁ < z; exact hmd
          exfalso
          rcases hmax_m2 with h2c | h2d
          · have hu_m : u = m₂ ∨ u = c ∨ u = z := by
              rcases hpart_pq u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hm1u (hp_min m₁)
              · exact absurd hm1u (hq_min m₁)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hm1u (lt_irrefl _)
              · exact Or.inl rfl
              · exact absurd (le_of_lt hm1u) h13
            have hv_m : v = m₂ ∨ v = c ∨ v = z := by
              rcases hpart_pq v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hm1v (hp_min m₁)
              · exact absurd hm1v (hq_min m₁)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hm1v (lt_irrefl _)
              · exact Or.inl rfl
              · exact absurd (le_of_lt hm1v) h13
            rcases hu_m with rfl | rfl | rfl <;> rcases hv_m with rfl | rfl | rfl
            · exact huv (le_refl _)
            · exact huv (le_of_lt h2c)
            · exact hmd hm1v
            · exact hvu (le_of_lt h2c)
            · exact huv (le_refl _)
            · exact hmd hm1v
            · exact hmd hm1u
            · exact hmd hm1u
            · exact huv (le_refl _)
          · exact hmd (lt_trans hm12 h2d)
        · exact absurd hqz hnqm1
        · exact hm12
        · exact absurd hqz hnqm3
      refine hasBalancedPair_of_nestedGoodPair hqm1_n1 hqm1_n2 (fun z hz => absurd hz (hq_min z)) hU_qm1 ?_ ?_
      · intro x y hx _ hy _
        have h1 : ∀ z : P, z < m₁ → z = p := fun z hz => by
          rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hz hnqm1
          · exact absurd hz (hc_max m₁)
          · exact absurd hz (hd_max m₁)
          · exact absurd hz (lt_irrefl _)
          · exact absurd (lt_trans hm12 hz) (lt_irrefl _)
          · exact absurd (le_of_lt hz) h31
        rw [h1 x hx, h1 y hy]; exact Or.inl (le_refl _)
      · intro x y hx1 hx2 hy1 hy2
        rcases hmax_m2 with h2c | h2d
        · have h1 : ∀ z : P, m₁ < z → ¬ q < z → z = d := fun z hz1 hz2 => by
            rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hz1 (hp_min m₁)
            · exact absurd hz1 (hq_min m₁)
            · exact absurd (lt_trans hqm2 h2c) hz2
            · rfl
            · exact absurd hz1 (lt_irrefl _)
            · exact absurd hqm2 hz2
            · exact absurd (le_of_lt hz1) h13
          rw [h1 x hx1 hx2, h1 y hy1 hy2]; exact Or.inl (le_refl _)
        · have h1 : ∀ z : P, m₁ < z → ¬ q < z → z = c := fun z hz1 hz2 => by
            rcases hpart_pq z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hz1 (hp_min m₁)
            · exact absurd hz1 (hq_min m₁)
            · rfl
            · exact absurd (lt_trans hqm2 h2d) hz2
            · exact absurd hz1 (lt_irrefl _)
            · exact absurd hqm2 hz2
            · exact absurd (le_of_lt hz1) h13
          rw [h1 x hx1 hx2, h1 y hy1 hy2]; exact Or.inl (le_refl _)
    · refine hasBalancedPair_of_sameU_diffD_le_one h23 h32 hU2_eq_U3 ?_ ?_
      · refine ncard_le_one_of_subset_singleton (u := m₁) ?_
        rintro w ⟨hw2, hnw3⟩
        rcases hpart_pq w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hpm3 hnw3
        · exact absurd hw2 hqm2
        · exact absurd hw2 (hc_max m₂)
        · exact absurd hw2 (hd_max m₂)
        · rfl
        · exact absurd hw2 (lt_irrefl _)
        · exact absurd (le_of_lt hw2) h32
      · refine ncard_le_one_of_subset_singleton (u := m₁) ?_
        rintro w ⟨hw3, hnw2⟩
        rcases hpart_pq w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (lt_trans hpm1 hm12) hnw2
        · exact absurd hw3 hnqm3
        · exact absurd hw3 (hc_max m₃)
        · exact absurd hw3 (hd_max m₃)
        · exact absurd (le_of_lt hw3) h13
        · exact absurd (le_of_lt hw3) h23
        · exact absurd hw3 (lt_irrefl _)

set_option maxHeartbeats 600000 in
/-- Helper: `Mid = 1 + 2` (`m₁ < m₂`, `m₃ ∥ m₁, m₂`), `Min = {a, b}`, `Max = {c, d}`! -/
private lemma card7_2_2_3_one_plus_two {a b c d m₁ m₂ m₃ : P}
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hpart : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₁ ∨ x = m₂ ∨ x = m₃)
    (ha_min : ∀ z : P, ¬ z < a) (hb_min : ∀ z : P, ¬ z < b) (hab : a ≠ b)
    (hc_max : ∀ z : P, ¬ c < z) (hd_max : ∀ z : P, ¬ d < z) (hcd : c ≠ d)
    (hm12 : m₁ < m₂) (h13 : ¬ m₁ ≤ m₃) (h31 : ¬ m₃ ≤ m₁) (h23 : ¬ m₂ ≤ m₃) (h32 : ¬ m₃ ≤ m₂)
    (hmin_m1 : a < m₁ ∨ b < m₁) (hmin_m3 : a < m₃ ∨ b < m₃)
    (hmax_m2 : m₂ < c ∨ m₂ < d) (hmax_m3 : m₃ < c ∨ m₃ < d) :
    HasBalancedPair P := by
  classical
  have hcover2 : ∀ (p q r s : P),
      (∀ x : P, x = p ∨ x = q ∨ x = r ∨ x = s ∨ x = m₁ ∨ x = m₂ ∨ x = m₃) →
      p < m₁ → q < m₃ → m₂ < r → m₃ < s → HasBalancedPair P := by
    intro p q r s hp7 hpm1 hqm3 hm2r hm3s
    refine hasBalancedPair_of_width_le_two hnt
      (width_le_two_of_two_chain_cover (C₁ := fun x => x = p ∨ x = m₁ ∨ x = m₂ ∨ x = r)
        (C₂ := fun x => x = q ∨ x = m₃ ∨ x = s)
        (fun x => by rcases hp7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)
        (fun x y hx hy => by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hpm1)
          · exact Or.inl (le_of_lt (lt_trans hpm1 hm12))
          · exact Or.inl (le_of_lt (lt_trans hpm1 (lt_trans hm12 hm2r)))
          · exact Or.inr (le_of_lt hpm1)
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hm12)
          · exact Or.inl (le_of_lt (lt_trans hm12 hm2r))
          · exact Or.inr (le_of_lt (lt_trans hpm1 hm12))
          · exact Or.inr (le_of_lt hm12)
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hm2r)
          · exact Or.inr (le_of_lt (lt_trans hpm1 (lt_trans hm12 hm2r)))
          · exact Or.inr (le_of_lt (lt_trans hm12 hm2r))
          · exact Or.inr (le_of_lt hm2r)
          · exact Or.inl (le_refl _))
        (fun x y hx hy => by
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hqm3)
          · exact Or.inl (le_of_lt (lt_trans hqm3 hm3s))
          · exact Or.inr (le_of_lt hqm3)
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hm3s)
          · exact Or.inr (le_of_lt (lt_trans hqm3 hm3s))
          · exact Or.inr (le_of_lt hm3s)
          · exact Or.inl (le_refl _)))
  by_cases hM_match : (a < m₁ ∧ b < m₃) ∨ (b < m₁ ∧ a < m₃)
  · by_cases hT_match : (m₂ < c ∧ m₃ < d) ∨ (m₂ < d ∧ m₃ < c)
    · rcases hM_match with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hT_match with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hcover2 a b c d hpart h1 h2 h3 h4
      · exact hcover2 a b d c (fun x => by
          rcases hpart x with h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) h1 h2 h3 h4
      · exact hcover2 b a c d (fun x => by
          rcases hpart x with h | h | h | h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) h1 h2 h3 h4
      · exact hcover2 b a d c (fun x => by
          rcases hpart x with h | h | h | h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) h1 h2 h3 h4
    · -- `¬ hT_match` ⇒ `U(m₂) = U(m₃)` is a singleton ⇒ apply `card7_2_2_3_one_plus_two_sameD` to `Pᵒᵈ`!
      push Not at hT_match
      rw [← hasBalancedPair_dual]
      rcases hmax_m2 with h2c | h2d
      · have hnd3 : ¬ m₃ < d := hT_match.1 h2c
        have h3c : m₃ < c := hmax_m3.resolve_right hnd3
        have hnd2 : ¬ m₂ < d := fun h => hT_match.2 h h3c
        exact card7_2_2_3_one_plus_two_sameD (P := Pᵒᵈ)
          (p := OrderDual.toDual c) (q := OrderDual.toDual d)
          (c := OrderDual.toDual a) (d := OrderDual.toDual b)
          (m₁ := OrderDual.toDual m₂) (m₂ := OrderDual.toDual m₁) (m₃ := OrderDual.toDual m₃)
          (fun x => by
            rcases hpart (OrderDual.ofDual x) with h | h | h | h | h | h | h
            · exact Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))))
            · exact Or.inl (OrderDual.ofDual_inj.mp h)
            · exact Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (OrderDual.ofDual_inj.mp h)))))))
          (fun z => hc_max (OrderDual.ofDual z)) (fun z => hd_max (OrderDual.ofDual z))
          (fun z => ha_min (OrderDual.ofDual z)) (fun z => hb_min (OrderDual.ofDual z))
          hm12 h32 h23 h31 h13 h2c h3c hnd2 hnd3 hmin_m1 hmin_m3
      · have hnc3 : ¬ m₃ < c := fun h => hT_match.2 h2d h
        have h3d : m₃ < d := hmax_m3.resolve_left hnc3
        have hnc2 : ¬ m₂ < c := fun h => hT_match.1 h h3d
        exact card7_2_2_3_one_plus_two_sameD (P := Pᵒᵈ)
          (p := OrderDual.toDual d) (q := OrderDual.toDual c)
          (c := OrderDual.toDual a) (d := OrderDual.toDual b)
          (m₁ := OrderDual.toDual m₂) (m₂ := OrderDual.toDual m₁) (m₃ := OrderDual.toDual m₃)
          (fun x => by
            rcases hpart (OrderDual.ofDual x) with h | h | h | h | h | h | h
            · exact Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))))
            · exact Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))
            · exact Or.inl (OrderDual.ofDual_inj.mp h)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (OrderDual.ofDual_inj.mp h)))))))
          (fun z => hd_max (OrderDual.ofDual z)) (fun z => hc_max (OrderDual.ofDual z))
          (fun z => ha_min (OrderDual.ofDual z)) (fun z => hb_min (OrderDual.ofDual z))
          hm12 h32 h23 h31 h13 h2d h3d hnc2 hnc3 hmin_m1 hmin_m3
  · push Not at hM_match
    rcases hmin_m1 with ha1 | hb1
    · have hnb3 : ¬ b < m₃ := hM_match.1 ha1
      have ha3 : a < m₃ := hmin_m3.resolve_right hnb3
      have hnb1 : ¬ b < m₁ := fun h => hM_match.2 h ha3
      exact card7_2_2_3_one_plus_two_sameD hpart ha_min hb_min hc_max hd_max
        hm12 h13 h31 h23 h32 ha1 ha3 hnb1 hnb3 hmax_m2 hmax_m3
    · have hna3 : ¬ a < m₃ := fun h => hM_match.2 hb1 h
      have hb3 : b < m₃ := hmin_m3.resolve_left hna3
      have hna1 : ¬ a < m₁ := fun h => hM_match.1 h hb3
      exact card7_2_2_3_one_plus_two_sameD
        (fun x => by rcases hpart x with h | h | h | h | h | h | h <;> tauto)
        hb_min ha_min hc_max hd_max hm12 h13 h31 h23 h32 hb1 hb3 hna1 hna3 hmax_m2 hmax_m3

set_option maxHeartbeats 600000 in
/-- **7-Element Layer Case `(2, 2, 3)`**: `|Min| = 2`, `|Max| = 2`, `|Mid| = 3`, `Min ∩ Max = ∅`! -/
lemma card7_2_2_3
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hcard : Nat.card P = 7)
    (hno_iso : ∀ x : P, (∃ z : P, z < x) ∨ (∃ z : P, x < z))
    (hM2_set : {x : P | ∀ z : P, ¬ z < x}.ncard = 2)
    (hT2_set : {x : P | ∀ z : P, ¬ x < z}.ncard = 2) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hcard' : Fintype.card P = 7 := by rwa [Nat.card_eq_fintype_card] at hcard
  let isMin (x : P) : Prop := ∀ z : P, ¬ z < x
  let isMax (x : P) : Prop := ∀ z : P, ¬ x < z
  let M : Finset P := Finset.univ.filter isMin
  let T : Finset P := Finset.univ.filter isMax
  have hM2 : M.card = 2 := by
    have heq : {x : P | ∀ z : P, ¬ z < x}.ncard = M.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M, isMin]
    omega
  have hT2 : T.card = 2 := by
    have heq : {x : P | ∀ z : P, ¬ x < z}.ncard = T.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [T, isMax]
    omega
  have hdisj_MT : Disjoint M T := by
    rw [Finset.disjoint_left]; intro x hxM hxT
    rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
    · exact (Finset.mem_filter.mp hxM).2 z hzx
    · exact (Finset.mem_filter.mp hxT).2 z hxz
  let Mid : Finset P := Finset.univ \ (M ∪ T)
  have hMid3 : Mid.card = 3 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M ∪ T))
    rw [Finset.card_union_of_disjoint hdisj_MT, Finset.card_univ, hcard'] at h1
    change Mid.card + (M.card + T.card) = 7 at h1; omega
  obtain ⟨a, haM, b, hbM, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
  obtain ⟨c, hcT, d, hdT, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hM_eq : M = {a, b} := (Finset.eq_of_subset_of_card_le (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hab, hM2])).symm
  have hT_eq : T = {c, d} := (Finset.eq_of_subset_of_card_le (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hcd, hT2])).symm
  obtain ⟨m₁, hm1⟩ := Finset.card_pos.mp (by omega : 0 < Mid.card)
  have hMid_er1 : (Mid.erase m₁).card = 2 := by rw [Finset.card_erase_of_mem hm1]; omega
  obtain ⟨m₂, hm2e, m₃, hm3e, hm23⟩ := Finset.one_lt_card.mp (by omega : 1 < (Mid.erase m₁).card)
  have hm2 : m₂ ∈ Mid := Finset.mem_of_mem_erase hm2e
  have hm3 : m₃ ∈ Mid := Finset.mem_of_mem_erase hm3e
  have hm12 : m₁ ≠ m₂ := (Finset.ne_of_mem_erase hm2e).symm
  have hm13 : m₁ ≠ m₃ := (Finset.ne_of_mem_erase hm3e).symm
  have hMid_eq : Mid = {m₁, m₂, m₃} := (Finset.eq_of_subset_of_card_le (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hm12, hm13]), Finset.card_pair hm23, hMid3])).symm
  have ha_min : isMin a := (Finset.mem_filter.mp haM).2
  have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
  have hc_max : isMax c := (Finset.mem_filter.mp hcT).2
  have hd_max : isMax d := (Finset.mem_filter.mp hdT).2
  have hpart : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₁ ∨ x = m₂ ∨ x = m₃ := fun x => by
    by_cases h1 : x ∈ M
    · rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · by_cases h2 : x ∈ T
      · rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have h3 : x ∈ Mid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [h1, h2]⟩
        rw [hMid_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hmin_x : ∀ x : P, a ≤ x ∨ b ≤ x := fun x => by
    obtain ⟨m, hm, hm_min⟩ := Finset.exists_minimal
      (s := Finset.univ.filter fun z : P => z ≤ x)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
    have hmx : m ≤ x := (Finset.mem_filter.mp hm).2
    have hmM : m ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun z hzm =>
      not_lt_of_ge (hm_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hmx⟩) (le_of_lt hzm)) hzm⟩
    rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hmM
    rcases hmM with rfl | rfl; exact Or.inl hmx; exact Or.inr hmx
  have hmax_x : ∀ x : P, x ≤ c ∨ x ≤ d := fun x => by
    obtain ⟨t, ht, ht_max⟩ := Finset.exists_maximal
      (s := Finset.univ.filter fun z : P => x ≤ z)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
    have hxt : x ≤ t := (Finset.mem_filter.mp ht).2
    have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun z htz =>
      not_lt_of_ge (ht_max (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans hxt (le_of_lt htz)⟩) (le_of_lt htz)) htz⟩
    rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at htT
    rcases htT with rfl | rfl; exact Or.inl hxt; exact Or.inr hxt
  have hmin_m : ∀ m : P, (m = m₁ ∨ m = m₂ ∨ m = m₃) → a < m ∨ b < m := fun m hm => by
    have hmMid : m ∈ Mid := by rw [hMid_eq]; rcases hm with rfl | rfl | rfl <;> simp
    rcases hmin_x m with h | h
    · exact Or.inl (lt_of_le_of_ne h (fun heq => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_left _ (heq ▸ haM))))
    · exact Or.inr (lt_of_le_of_ne h (fun heq => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_left _ (heq ▸ hbM))))
  have hmax_m : ∀ m : P, (m = m₁ ∨ m = m₂ ∨ m = m₃) → m < c ∨ m < d := fun m hm => by
    have hmMid : m ∈ Mid := by rw [hMid_eq]; rcases hm with rfl | rfl | rfl <;> simp
    rcases hmax_x m with h | h
    · exact Or.inl (lt_of_le_of_ne h (fun heq => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_right _ (heq ▸ hcT))))
    · exact Or.inr (lt_of_le_of_ne h (fun heq => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_right _ (heq ▸ hdT))))
  -- Helper: dispatch `Λ` (`w < u ∧ w < v ∧ u ∥ v`) to `card7_2_2_3_vee` on `Pᵒᵈ`!
  have hlambda : ∀ (u v w : P), (∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = u ∨ x = v ∨ x = w) →
      (u = m₁ ∨ u = m₂ ∨ u = m₃) → (v = m₁ ∨ v = m₂ ∨ v = m₃) → (w = m₁ ∨ w = m₂ ∨ w = m₃) →
      ¬ u ≤ v → ¬ v ≤ u → w < u → w < v → HasBalancedPair P := by
    intro u v w hp7 hu hv hw huv hvu hwu hwv
    rw [← hasBalancedPair_dual]
    exact card7_2_2_3_vee (P := Pᵒᵈ)
      (a := OrderDual.toDual c) (b := OrderDual.toDual d)
      (c := OrderDual.toDual a) (d := OrderDual.toDual b)
      (m₁ := OrderDual.toDual u) (m₂ := OrderDual.toDual v) (m₃ := OrderDual.toDual w)
      (fun x => by
        rcases hp7 (OrderDual.ofDual x) with h | h | h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))))
        · exact Or.inl (OrderDual.ofDual_inj.mp h)
        · exact Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderDual.ofDual_inj.mp h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (OrderDual.ofDual_inj.mp h)))))))
      (fun z => hc_max (OrderDual.ofDual z)) (fun z => hd_max (OrderDual.ofDual z))
      (fun h => hcd (OrderDual.toDual.injective h))
      (fun z => ha_min (OrderDual.ofDual z)) (fun z => hb_min (OrderDual.ofDual z))
      (fun h => hab (OrderDual.toDual.injective h))
      hvu huv hwu hwv (hmax_m u hu) (hmax_m v hv) (hmin_m w hw)
  -- Dispatch all 5 shapes of `{m₁, m₂, m₃}`!
  have h12_or : m₁ < m₂ ∨ m₂ < m₁ ∨ (¬ m₁ ≤ m₂ ∧ ¬ m₂ ≤ m₁) := by
    by_cases h1 : m₁ ≤ m₂; exact Or.inl (lt_of_le_of_ne h1 hm12)
    by_cases h2 : m₂ ≤ m₁; exact Or.inr (Or.inl (lt_of_le_of_ne h2 hm12.symm))
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have h13_or : m₁ < m₃ ∨ m₃ < m₁ ∨ (¬ m₁ ≤ m₃ ∧ ¬ m₃ ≤ m₁) := by
    by_cases h1 : m₁ ≤ m₃; exact Or.inl (lt_of_le_of_ne h1 hm13)
    by_cases h2 : m₃ ≤ m₁; exact Or.inr (Or.inl (lt_of_le_of_ne h2 hm13.symm))
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have h23_or : m₂ < m₃ ∨ m₃ < m₂ ∨ (¬ m₂ ≤ m₃ ∧ ¬ m₃ ≤ m₂) := by
    by_cases h1 : m₂ ≤ m₃; exact Or.inl (lt_of_le_of_ne h1 hm23)
    by_cases h2 : m₃ ≤ m₂; exact Or.inr (Or.inl (lt_of_le_of_ne h2 hm23.symm))
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hpart_132 : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₁ ∨ x = m₃ ∨ x = m₂ := fun x => by
    rcases hpart x with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hpart_213 : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₂ ∨ x = m₁ ∨ x = m₃ := fun x => by
    rcases hpart x with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hpart_231 : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₂ ∨ x = m₃ ∨ x = m₁ := fun x => by
    rcases hpart x with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hpart_312 : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₃ ∨ x = m₁ ∨ x = m₂ := fun x => by
    rcases hpart x with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hpart_321 : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m₃ ∨ x = m₂ ∨ x = m₁ := fun x => by
    rcases hpart x with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  rcases h12_or with h12 | h21 | ⟨hn12, hn21⟩ <;>
  rcases h13_or with h13 | h31 | ⟨hn13, hn31⟩ <;>
  rcases h23_or with h23 | h32 | ⟨hn23, hn32⟩
  · exact card7_2_2_3_chain hnt hpart ha_min hb_min hab hc_max hd_max hcd h12 h23 hmin_x hmax_x
  · exact card7_2_2_3_chain hnt hpart_132 ha_min hb_min hab hc_max hd_max hcd h13 h32 hmin_x hmax_x
  · exact hlambda m₂ m₃ m₁ hpart_231 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) hn23 hn32 h12 h13
  · exact absurd (lt_trans h12 h23) (fun h => lt_asymm h h31)
  · exact card7_2_2_3_chain hnt hpart_312 ha_min hb_min hab hc_max hd_max hcd h31 h12 hmin_x hmax_x
  · exact absurd (lt_trans h31 h12) (fun h => hn32 (le_of_lt h))
  · exact absurd (lt_trans h12 h23) (fun h => hn13 (le_of_lt h))
  · exact card7_2_2_3_vee hpart_132 ha_min hb_min hab hc_max hd_max hcd hn13 hn31 h12 h32 (hmin_m _ (Or.inl rfl)) (hmin_m _ (Or.inr (Or.inr rfl))) (hmax_m _ (Or.inr (Or.inl rfl)))
  · exact card7_2_2_3_one_plus_two hnt hpart ha_min hb_min hab hc_max hd_max hcd h12 hn13 hn31 hn23 hn32 (hmin_m _ (Or.inl rfl)) (hmin_m _ (Or.inr (Or.inr rfl))) (hmax_m _ (Or.inr (Or.inl rfl))) (hmax_m _ (Or.inr (Or.inr rfl)))
  · exact card7_2_2_3_chain hnt hpart_213 ha_min hb_min hab hc_max hd_max hcd h21 h13 hmin_x hmax_x
  · exact absurd (lt_trans h21 h13) (fun h => lt_asymm h h32)
  · exact absurd (lt_trans h21 h13) (fun h => hn23 (le_of_lt h))
  · exact card7_2_2_3_chain hnt hpart_231 ha_min hb_min hab hc_max hd_max hcd h23 h31 hmin_x hmax_x
  · exact card7_2_2_3_chain hnt hpart_321 ha_min hb_min hab hc_max hd_max hcd h32 h21 hmin_x hmax_x
  · exact card7_2_2_3_vee hpart_231 ha_min hb_min hab hc_max hd_max hcd hn23 hn32 h21 h31 (hmin_m _ (Or.inr (Or.inl rfl))) (hmin_m _ (Or.inr (Or.inr rfl))) (hmax_m _ (Or.inl rfl))
  · exact hlambda m₁ m₃ m₂ hpart_132 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hn13 hn31 h21 h23
  · exact absurd (lt_trans h32 h21) (fun h => hn31 (le_of_lt h))
  · exact card7_2_2_3_one_plus_two hnt hpart_213 ha_min hb_min hab hc_max hd_max hcd h21 hn23 hn32 hn13 hn31 (hmin_m _ (Or.inr (Or.inl rfl))) (hmin_m _ (Or.inr (Or.inr rfl))) (hmax_m _ (Or.inl rfl)) (hmax_m _ (Or.inr (Or.inr rfl)))
  · exact card7_2_2_3_vee hpart ha_min hb_min hab hc_max hd_max hcd hn12 hn21 h13 h23 (hmin_m _ (Or.inl rfl)) (hmin_m _ (Or.inr (Or.inl rfl))) (hmax_m _ (Or.inr (Or.inr rfl)))
  · exact absurd (lt_trans h13 h32) (fun h => hn12 (le_of_lt h))
  · exact card7_2_2_3_one_plus_two hnt hpart_132 ha_min hb_min hab hc_max hd_max hcd h13 hn12 hn21 hn32 hn23 (hmin_m _ (Or.inl rfl)) (hmin_m _ (Or.inr (Or.inl rfl))) (hmax_m _ (Or.inr (Or.inr rfl))) (hmax_m _ (Or.inr (Or.inl rfl)))
  · exact absurd (lt_trans h23 h31) (fun h => hn21 (le_of_lt h))
  · exact hlambda m₁ m₂ m₃ hpart (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hn12 hn21 h31 h32
  · exact card7_2_2_3_one_plus_two hnt hpart_312 ha_min hb_min hab hc_max hd_max hcd h31 hn32 hn23 hn12 hn21 (hmin_m _ (Or.inr (Or.inr rfl))) (hmin_m _ (Or.inr (Or.inl rfl))) (hmax_m _ (Or.inl rfl)) (hmax_m _ (Or.inr (Or.inl rfl)))
  · exact card7_2_2_3_one_plus_two hnt hpart_231 ha_min hb_min hab hc_max hd_max hcd h23 hn21 hn12 hn31 hn13 (hmin_m _ (Or.inr (Or.inl rfl))) (hmin_m _ (Or.inl rfl)) (hmax_m _ (Or.inr (Or.inr rfl))) (hmax_m _ (Or.inl rfl))
  · exact card7_2_2_3_one_plus_two hnt hpart_321 ha_min hb_min hab hc_max hd_max hcd h32 hn31 hn13 hn21 hn12 (hmin_m _ (Or.inr (Or.inr rfl))) (hmin_m _ (Or.inl rfl)) (hmax_m _ (Or.inr (Or.inl rfl))) (hmax_m _ (Or.inl rfl))
  · exact card7_2_2_3_antichain hpart ha_min hb_min hab hc_max hd_max hcd hm12 hm13 hm23 hn12 hn21 hn13 hn31 hn23 hn32 hmin_m hmax_m

/-- **Complete Zero-Brute-Force Proof for All Posets of Size `|P| ≤ 7`**:
Every finite non-total poset with `Nat.card P ≤ 7` satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_card_le_seven
    (hnt : ¬ Std.Total (α := P) (· ≤ ·)) (hcard : Nat.card P ≤ 7) :
    HasBalancedPair P := by
  classical
  by_cases h6 : Nat.card P ≤ 6
  · exact hasBalancedPair_of_card_le_six hnt h6
  · have h7 : Nat.card P = 7 := by omega
    let _ : Fintype P := Fintype.ofFinite P
    have hfin7 : Fintype.card P = 7 := by rwa [Nat.card_eq_fintype_card] at h7
    -- Step 1: Isolated vertex ⇒ reduce to `|P| = 6` (`hasBalancedPair_of_card_le_six`) or `WidthTwo`!
    by_cases hiso : ∃ x : P, ∀ z : P, ¬ z < x ∧ ¬ x < z
    · obtain ⟨x, hx⟩ := hiso
      by_cases htot : Std.Total (α := ({y : P | y ≠ x} : Set P)) (· ≤ ·)
      · refine hasBalancedPair_of_width_le_two hnt fun a b c => ?_
        by_cases ha : a = x
        · by_cases hb : b = x
          · exact Or.inl (ha ▸ hb ▸ le_refl x)
          · by_cases hc : c = x
            · exact Or.inr (Or.inr (Or.inl (ha ▸ hc ▸ le_refl x)))
            · rcases htot.total ⟨b, hb⟩ ⟨c, hc⟩ with h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · by_cases hb : b = x
          · by_cases hc : c = x
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hb ▸ hc ▸ le_refl x)))))
            · rcases htot.total ⟨a, ha⟩ ⟨c, hc⟩ with h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · rcases htot.total ⟨a, ha⟩ ⟨b, hb⟩ with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
      · have hmod : IsModule ({y : P | y ≠ x} : Set P) := by
          intro z hz a _ b _
          have hzx : z = x := by by_contra hne; exact hz hne
          subst hzx
          exact ⟨by simp [(hx a).2, (hx b).2], by simp [(hx a).1, (hx b).1]⟩
        have hc6 : Nat.card ({y : P | y ≠ x} : Set P) ≤ 6 := by
          rw [Nat.card_eq_fintype_card]
          have hc := Fintype.card_subtype_compl (fun y : P => y = x)
          rw [Fintype.card_subtype_eq] at hc
          have hsub : Fintype.card ({y : P | y ≠ x} : Set P) = Fintype.card P - 1 := by convert hc using 1
          omega
        exact hasBalancedPair_of_module hmod (hasBalancedPair_of_card_le_six htot hc6)
    · push Not at hiso
      have hno_iso : ∀ x : P, (∃ z : P, z < x) ∨ (∃ z : P, x < z) := fun x => by
        obtain ⟨z, hz⟩ := hiso x
        by_cases h1 : z < x; exact Or.inl ⟨z, h1⟩; exact Or.inr ⟨z, hz h1⟩
      let M : Finset P := Finset.univ.filter fun x : P => ∀ z : P, ¬ z < x
      let T : Finset P := Finset.univ.filter fun x : P => ∀ z : P, ¬ x < z
      have hM_ncard : {x : P | ∀ z : P, ¬ z < x}.ncard = M.card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M]
      have hT_ncard : {x : P | ∀ z : P, ¬ x < z}.ncard = T.card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [T]
      have hdisj_MT : Disjoint M T := by
        rw [Finset.disjoint_left]; intro x hxM hxT
        rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
        · exact (Finset.mem_filter.mp hxM).2 z hzx
        · exact (Finset.mem_filter.mp hxT).2 z hxz
      have hMT_sum : M.card + T.card ≤ 7 := by
        have hle := Finset.card_le_univ (M ∪ T)
        rw [Finset.card_union_of_disjoint hdisj_MT, hfin7] at hle
        exact hle
      have hex_min_le : ∀ x : P, ∃ m ∈ M, m ≤ x := fun x => by
        obtain ⟨m, hm, hm_min⟩ := Finset.exists_minimal
          (s := Finset.univ.filter fun z : P => z ≤ x)
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
        have hmx : m ≤ x := (Finset.mem_filter.mp hm).2
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun z hzm =>
          not_lt_of_ge (hm_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hmx⟩) (le_of_lt hzm)) hzm⟩, hmx⟩
      have hex_le_max : ∀ x : P, ∃ t ∈ T, x ≤ t := fun x => by
        obtain ⟨t, ht, ht_max⟩ := Finset.exists_maximal
          (s := Finset.univ.filter fun z : P => x ≤ z)
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
        have hxt : x ≤ t := (Finset.mem_filter.mp ht).2
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun z htz =>
          not_lt_of_ge (ht_max (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans hxt (le_of_lt htz)⟩) (le_of_lt htz)) htz⟩, hxt⟩
      -- Step 2: Unique minimum / unique maximum ⇒ erase and apply `hasBalancedPair_of_card_le_six`!
      by_cases hM1 : M.card ≤ 1
      · obtain ⟨x0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
        obtain ⟨m0, hm0, _⟩ := hex_min_le x0
        have hM_eq1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨m0, hm0⟩; omega
        obtain ⟨b, hbM⟩ := Finset.card_eq_one.mp hM_eq1
        have hb_bot : ∀ x : P, b ≤ x := fun x => by
          obtain ⟨m, hmM, hmx⟩ := hex_min_le x; rw [hbM, Finset.mem_singleton] at hmM; exact hmM ▸ hmx
        rw [hasBalancedPair_iff_erase_bot hb_bot]
        refine hasBalancedPair_of_card_le_six ?_ ?_
        · intro htot; apply hnt; refine ⟨fun x y => ?_⟩
          by_cases hx : x = b; exact Or.inl (hx ▸ hb_bot y)
          by_cases hy : y = b; exact Or.inr (hy ▸ hb_bot x)
          exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
        · rw [Nat.card_eq_fintype_card]
          have hc := Fintype.card_subtype_compl (fun x : P => x = b)
          rw [Fintype.card_subtype_eq] at hc
          have hsub : Fintype.card {x : P // x ≠ b} = Fintype.card P - 1 := by convert hc using 1
          omega
      · by_cases hT1 : T.card ≤ 1
        · obtain ⟨x0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
          obtain ⟨t0, ht0, _⟩ := hex_le_max x0
          have hT_eq1 : T.card = 1 := by have := Finset.card_pos.mpr ⟨t0, ht0⟩; omega
          obtain ⟨t, htT⟩ := Finset.card_eq_one.mp hT_eq1
          have ht_top : ∀ x : P, x ≤ t := fun x => by
            obtain ⟨u, huT, hxu⟩ := hex_le_max x; rw [htT, Finset.mem_singleton] at huT; exact huT ▸ hxu
          rw [hasBalancedPair_iff_erase_top ht_top]
          refine hasBalancedPair_of_card_le_six ?_ ?_
          · intro htot; apply hnt; refine ⟨fun x y => ?_⟩
            by_cases hx : x = t; exact Or.inr (hx ▸ ht_top y)
            by_cases hy : y = t; exact Or.inl (hy ▸ ht_top x)
            exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
          · rw [Nat.card_eq_fintype_card]
            have hc := Fintype.card_subtype_compl (fun x : P => x = t)
            rw [Fintype.card_subtype_eq] at hc
            have hsub : Fintype.card {x : P // x ≠ t} = Fintype.card P - 1 := by convert hc using 1
            omega
        · -- Step 3: `M.card ≥ 4` or `T.card ≥ 4` ⇒ `|P \ Min| ≤ 3` (or `|P \ Max| ≤ 3`) ⇒ `HeightTwoAndSmall`!
          by_cases hM4 : 4 ≤ M.card
          · refine hasBalancedPair_of_min_ge_four_nonMin_le_four hno_iso (by omega) ?_
            have hnonMin : {x : P | ∃ z : P, z < x}.ncard + M.card = 7 := by
              have hdisj : Disjoint (Finset.univ.filter fun x : P => ∃ z : P, z < x) M := by
                rw [Finset.disjoint_left]; intro x h1 h2
                rcases (Finset.mem_filter.mp h1).2 with ⟨z, hzx⟩
                exact (Finset.mem_filter.mp h2).2 z hzx
              have hun : (Finset.univ.filter fun x : P => ∃ z : P, z < x) ∪ M = Finset.univ := by
                ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, M]
                by_cases h : ∃ z : P, z < x; exact Or.inl h; right; push Not at h; exact h
              have heq : {x : P | ∃ z : P, z < x}.ncard = (Finset.univ.filter fun x : P => ∃ z : P, z < x).card := by
                rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
              rw [heq, ← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, hfin7]
            omega
          · by_cases hT4 : 4 ≤ T.card
            · rw [← hasBalancedPair_dual]
              refine hasBalancedPair_of_min_ge_four_nonMin_le_four (P := Pᵒᵈ)
                (fun x => by
                  rcases hno_iso (OrderDual.ofDual x) with ⟨z, hz⟩ | ⟨z, hz⟩
                  · exact Or.inr ⟨OrderDual.toDual z, hz⟩
                  · exact Or.inl ⟨OrderDual.toDual z, hz⟩) ?_ ?_
              · have hbij : ({x : Pᵒᵈ | ∀ z : Pᵒᵈ, ¬ z < x} : Set Pᵒᵈ).ncard = T.card := by
                  rw [← hT_ncard]
                  exact Set.ncard_congr (fun x _ => OrderDual.ofDual x)
                    (fun x hx z hxz => hx (OrderDual.toDual z) hxz)
                    (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h)
                    (fun x hx => ⟨OrderDual.toDual x, fun z hzx => hx (OrderDual.ofDual z) hzx, rfl⟩)
                omega
              · have hbij : ({x : Pᵒᵈ | ∃ z : Pᵒᵈ, z < x} : Set Pᵒᵈ).ncard = {x : P | ∃ z : P, x < z}.ncard :=
                  Set.ncard_congr (fun x _ => OrderDual.ofDual x)
                    (fun _ ⟨z, hz⟩ => ⟨OrderDual.ofDual z, hz⟩)
                    (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h)
                    (fun x ⟨z, hz⟩ => ⟨OrderDual.toDual x, ⟨OrderDual.toDual z, hz⟩, rfl⟩)
                have hnonMax : {x : P | ∃ z : P, x < z}.ncard + T.card = 7 := by
                  have hdisj : Disjoint (Finset.univ.filter fun x : P => ∃ z : P, x < z) T := by
                    rw [Finset.disjoint_left]; intro x h1 h2
                    rcases (Finset.mem_filter.mp h1).2 with ⟨z, hxz⟩
                    exact (Finset.mem_filter.mp h2).2 z hxz
                  have hun : (Finset.univ.filter fun x : P => ∃ z : P, x < z) ∪ T = Finset.univ := by
                    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T]
                    by_cases h : ∃ z : P, x < z; exact Or.inl h; right; push Not at h; exact h
                  have heq : {x : P | ∃ z : P, x < z}.ncard = (Finset.univ.filter fun x : P => ∃ z : P, x < z).card := by
                    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
                  rw [heq, ← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, hfin7]
                omega
            · -- Step 4: `M.card ∈ {2, 3}` and `T.card ∈ {2, 3}` ⇒ `(3, 3, 1)`, `(2, 3, 2)`, `(3, 2, 2)`, or `(2, 2, 3)`!
              by_cases hM3 : M.card = 3
              · by_cases hT3 : T.card = 3
                · exact card7_3_3_1 h7 hno_iso (by omega) (by omega)
                · -- `(3, 2, 2)` ⇒ dual of `card7_2_3_2`!
                  rw [← hasBalancedPair_dual]
                  refine card7_2_3_2 (P := Pᵒᵈ)
                    (by rw [Nat.card_eq_fintype_card, Fintype.card_orderDual, ← Nat.card_eq_fintype_card]; exact h7)
                    (fun x => by
                      rcases hno_iso (OrderDual.ofDual x) with ⟨z, hz⟩ | ⟨z, hz⟩
                      · exact Or.inr ⟨OrderDual.toDual z, hz⟩
                      · exact Or.inl ⟨OrderDual.toDual z, hz⟩) ?_ ?_
                  · have hbij : ({x : Pᵒᵈ | ∀ z : Pᵒᵈ, ¬ z < x} : Set Pᵒᵈ).ncard = T.card := by
                      rw [← hT_ncard]
                      exact Set.ncard_congr (fun x _ => OrderDual.ofDual x)
                        (fun x hx z hxz => hx (OrderDual.toDual z) hxz)
                        (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h)
                        (fun x hx => ⟨OrderDual.toDual x, fun z hzx => hx (OrderDual.ofDual z) hzx, rfl⟩)
                    omega
                  · have hbij : ({x : Pᵒᵈ | ∀ z : Pᵒᵈ, ¬ x < z} : Set Pᵒᵈ).ncard = M.card := by
                      rw [← hM_ncard]
                      exact Set.ncard_congr (fun x _ => OrderDual.ofDual x)
                        (fun x hx z hzx => hx (OrderDual.toDual z) hzx)
                        (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h)
                        (fun x hx => ⟨OrderDual.toDual x, fun z hxz => hx (OrderDual.ofDual z) hxz, rfl⟩)
                    omega
              · by_cases hT3 : T.card = 3
                · exact card7_2_3_2 h7 hno_iso (by omega) (by omega)
                · exact card7_2_2_3 hnt h7 hno_iso (by omega) (by omega)

/-- **Upstream-Format Theorem for All Posets of Size `|Q| ≤ 7`**. -/
theorem upstream_of_card_le_seven
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (hcard : Nat.card Q ≤ 7)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream Q total_ext total_ext_def).mp
    (hasBalancedPair_of_card_le_seven not_total hcard)

end CardSevenMid3

end Conj1323
