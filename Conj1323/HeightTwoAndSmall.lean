import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.WidthTwo
import Conj1323.StructureReductions
import Conj1323.StableSort
import Conj1323.ThinPosets

/-!
# Height-2 Posets with `|Min| ≤ 4` or `|Max| ≤ 4`, and All Posets of Size `≤ 6`

We prove with ZERO `sorry` and ZERO brute force:

1. **Subset-Difference Pigeonhole Lemmas (`pigeonhole_subset_diff_le_one_three` & `..._four`)**:
   - Among any 3 distinct nonempty subsets of a 3-element set, two satisfy `|A \ B| ≤ 1 ∧ |B \ A| ≤ 1`.
   - Among any 4 distinct nonempty subsets of a 4-element set, two satisfy `|A \ B| ≤ 1 ∧ |B \ A| ≤ 1`.

2. **Generalized Small-Complement Layer Theorems & Height-2 Theorem**:
   - `hasBalancedPair_of_heightTwo_min_le_four` & `hasBalancedPair_of_heightTwo_max_le_four`:
     Every finite non-total height-2 poset (no 3-chain `x < y < z`) with `|Min(P)| ≤ 4` or
     `|Max(P)| ≤ 4` — of ARBITRARY cardinality `|P|`! — satisfies `HasBalancedPair P`.
   - `upstream_of_heightTwo_min_le_four` & `upstream_of_heightTwo_max_le_four`.

3. **All Posets of Size `≤ 6` (`hasBalancedPair_of_card_le_six` & `upstream_of_card_le_six`)**:
   Every finite non-total poset with `Nat.card P ≤ 6` satisfies `HasBalancedPair P`, proved
   purely structurally via `ThinPosets` (`3-thin` & `4-thin`), `WidthTwo`, `Modules`, and `StableSort`!
-/

namespace Conj1323

open Set Finset

universe u

/-! ### Part 1: Subset-Difference Pigeonhole Lemmas -/

/-- Among any 3 distinct nonempty subsets of a finset `U` of size `≤ 3`, two satisfy
`(A \ B).card ≤ 1 ∧ (B \ A).card ≤ 1`! -/
lemma pigeonhole_subset_diff_le_one_three {α : Type*} [DecidableEq α]
    {U : Finset α} (hU : U.card ≤ 3) {F : Finset (Finset α)}
    (hFsub : ∀ A ∈ F, A ⊆ U) (hFne : ∀ A ∈ F, A.Nonempty) (hF3 : 3 ≤ F.card) :
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ (A \ B).card ≤ 1 ∧ (B \ A).card ≤ 1 := by
  let F1 := F.filter fun A => A.card = 1
  let F23 := F.filter fun A => 2 ≤ A.card
  have hpart : F1.card + F23.card = F.card := by
    have hdisj : Disjoint F1 F23 := by
      rw [Finset.disjoint_left]; intro A h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : F1 ∪ F23 = F := by
      ext A; simp only [Finset.mem_union, F1, F23, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hA
        have hpos : 0 < A.card := Finset.card_pos.mpr (hFne A hA)
        by_cases h1 : A.card = 1
        · exact Or.inl ⟨hA, h1⟩
        · exact Or.inr ⟨hA, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases h1 : 2 ≤ F1.card
  · obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < F1.card)
    have hA1 : A.card = 1 := (Finset.mem_filter.mp hA).2
    have hB1 : B.card = 1 := (Finset.mem_filter.mp hB).2
    exact ⟨A, (Finset.mem_filter.mp hA).1, B, (Finset.mem_filter.mp hB).1, hAB,
      le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega),
      le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega)⟩
  · have h23 : 2 ≤ F23.card := by omega
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < F23.card)
    have hAF := (Finset.mem_filter.mp hA).1
    have hBF := (Finset.mem_filter.mp hB).1
    have hA2 : 2 ≤ A.card := (Finset.mem_filter.mp hA).2
    have hB2 : 2 ≤ B.card := (Finset.mem_filter.mp hB).2
    have hun : (A ∪ B).card ≤ 3 := le_trans (Finset.card_le_card (Finset.union_subset (hFsub A hAF) (hFsub B hBF))) hU
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := A) (s₂ := B))
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := A) (s₂ := B))
    have hAB_sd : (A ∪ B) \ B = A \ B := by ext x; simp
    have hBA_sd : (A ∪ B) \ A = B \ A := by ext x; simp
    rw [hAB_sd] at h1; rw [hBA_sd] at h2
    exact ⟨A, hAF, B, hBF, hAB, by omega, by omega⟩

/-- Among any 4 distinct nonempty subsets of a finset `U` of size `≤ 4`, two satisfy
`(A \ B).card ≤ 1 ∧ (B \ A).card ≤ 1`! -/
lemma pigeonhole_subset_diff_le_one_four {α : Type*} [DecidableEq α]
    {U : Finset α} (hU : U.card ≤ 4) {F : Finset (Finset α)}
    (hFsub : ∀ A ∈ F, A ⊆ U) (hFne : ∀ A ∈ F, A.Nonempty) (hF4 : 4 ≤ F.card) :
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ (A \ B).card ≤ 1 ∧ (B \ A).card ≤ 1 := by
  let F1 := F.filter fun A => A.card = 1
  let F2 := F.filter fun A => A.card = 2
  let F34 := F.filter fun A => 3 ≤ A.card
  have hpart : F1.card + F2.card + F34.card = F.card := by
    have hd12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro A h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd123 : Disjoint (F1 ∪ F2) F34 := by
      rw [Finset.disjoint_left]; intro A h12 h3
      have h3c := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (F1 ∪ F2) ∪ F34 = F := by
      ext A; simp only [Finset.mem_union, F1, F2, F34, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hA
        have hpos : 0 < A.card := Finset.card_pos.mpr (hFne A hA)
        by_cases h1 : A.card = 1
        · exact Or.inl (Or.inl ⟨hA, h1⟩)
        · by_cases h2 : A.card = 2
          · exact Or.inl (Or.inr ⟨hA, h2⟩)
          · exact Or.inr ⟨hA, by omega⟩
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion]
  by_cases h1 : 2 ≤ F1.card
  · obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < F1.card)
    have hA1 := (Finset.mem_filter.mp hA).2; have hB1 := (Finset.mem_filter.mp hB).2
    exact ⟨A, (Finset.mem_filter.mp hA).1, B, (Finset.mem_filter.mp hB).1, hAB,
      le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega),
      le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega)⟩
  · by_cases h34 : 2 ≤ F34.card
    · obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < F34.card)
      have hAF := (Finset.mem_filter.mp hA).1; have hBF := (Finset.mem_filter.mp hB).1
      have hA3 := (Finset.mem_filter.mp hA).2; have hB3 := (Finset.mem_filter.mp hB).2
      have hun : (A ∪ B).card ≤ 4 := le_trans (Finset.card_le_card (Finset.union_subset (hFsub A hAF) (hFsub B hBF))) hU
      have h1' := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := A) (s₂ := B))
      have h2' := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := A) (s₂ := B))
      have hAB_sd : (A ∪ B) \ B = A \ B := by ext x; simp
      have hBA_sd : (A ∪ B) \ A = B \ A := by ext x; simp
      rw [hAB_sd] at h1'; rw [hBA_sd] at h2'
      exact ⟨A, hAF, B, hBF, hAB, by omega, by omega⟩
    · by_cases h2_3 : 3 ≤ F2.card
      · -- Three distinct 2-subsets of a 4-set cannot be pairwise disjoint!
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < F2.card)
        have hA_rest := Finset.card_erase_of_mem hA
        obtain ⟨B, hB, C, hC, hBC⟩ := Finset.one_lt_card.mp (by omega : 1 < (F2.erase A).card)
        have hBF2 := Finset.mem_of_mem_erase hB
        have hCF2 := Finset.mem_of_mem_erase hC
        have hBA : B ≠ A := Finset.ne_of_mem_erase hB
        have hCA : C ≠ A := Finset.ne_of_mem_erase hC
        have hpair : ∀ X ∈ F2, ∀ Y ∈ F2, X ≠ Y → ¬ Disjoint X Y →
            ∃ P1 ∈ F, ∃ P2 ∈ F, P1 ≠ P2 ∧ (P1 \ P2).card ≤ 1 ∧ (P2 \ P1).card ≤ 1 := by
          intro X hX Y hY hXY hnd
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨z, hzX, hzY⟩ := hnd
          have hX2 := (Finset.mem_filter.mp hX).2; have hY2 := (Finset.mem_filter.mp hY).2
          have hsub1 : X \ Y ⊆ X.erase z := fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzY), (Finset.mem_sdiff.mp hw).1⟩
          have hsub2 : Y \ X ⊆ Y.erase z := fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzX), (Finset.mem_sdiff.mp hw).1⟩
          have hc1 := Finset.card_le_card hsub1; rw [Finset.card_erase_of_mem hzX] at hc1
          have hc2 := Finset.card_le_card hsub2; rw [Finset.card_erase_of_mem hzY] at hc2
          exact ⟨X, (Finset.mem_filter.mp hX).1, Y, (Finset.mem_filter.mp hY).1, hXY, by omega, by omega⟩
        by_cases hdAB : Disjoint A B
        · by_cases hdAC : Disjoint A C
          · by_cases hdBC : Disjoint B C
            · exfalso
              have hdisj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩
              have hun : ((A ∪ B) ∪ C).card = 6 := by
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdAB,
                  (Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hBF2).2, (Finset.mem_filter.mp hCF2).2]
              have hle : ((A ∪ B) ∪ C).card ≤ 4 := le_trans (Finset.card_le_card
                (Finset.union_subset (Finset.union_subset (hFsub A (Finset.mem_filter.mp hA).1)
                  (hFsub B (Finset.mem_filter.mp hBF2).1)) (hFsub C (Finset.mem_filter.mp hCF2).1))) hU
              omega
            · exact hpair B hBF2 C hCF2 hBC hdBC
          · exact hpair A hA C hCF2 hCA.symm hdAC
        · exact hpair A hA B hBF2 hBA.symm hdAB
      · -- Exactly `F1.card = 1`, `F2.card = 2`, `F34.card = 1`!
        have hF1_eq : F1.card = 1 := by omega
        have hF2_eq : F2.card = 2 := by omega
        obtain ⟨A, hAF1⟩ := Finset.card_pos.mp (by omega : 0 < F1.card)
        obtain ⟨B1, hB1, B2, hB2, hB12⟩ := Finset.one_lt_card.mp (by omega : 1 < F2.card)
        have hAF := (Finset.mem_filter.mp hAF1).1
        have hB1F := (Finset.mem_filter.mp hB1).1
        have hB2F := (Finset.mem_filter.mp hB2).1
        have hA1 : A.card = 1 := (Finset.mem_filter.mp hAF1).2
        have hB1c : B1.card = 2 := (Finset.mem_filter.mp hB1).2
        have hB2c : B2.card = 2 := (Finset.mem_filter.mp hB2).2
        by_cases hd : Disjoint B1 B2
        · -- `B1 ∪ B2 = U`, so the unique element of `A` lies in either `B1` or `B2`!
          have hun_card : (B1 ∪ B2).card = 4 := by
            rw [Finset.card_union_of_disjoint hd, hB1c, hB2c]
          have hun_eq : B1 ∪ B2 = U := Finset.eq_of_subset_of_card_le
            (Finset.union_subset (hFsub B1 hB1F) (hFsub B2 hB2F)) (by rw [hun_card]; exact hU)
          obtain ⟨x, hxA⟩ := hFne A hAF
          have hx_eq : A = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxA)
            (by rw [Finset.card_singleton]; omega)).symm
          have hxU : x ∈ B1 ∪ B2 := hun_eq.symm ▸ hFsub A hAF hxA
          rcases Finset.mem_union.mp hxU with hxB1 | hxB2
          · have hAB1_ne : A ≠ B1 := fun h => by rw [h] at hA1; omega
            have hAsub : A ⊆ B1 := by rw [hx_eq]; exact Finset.singleton_subset_iff.mpr hxB1
            have h1' : (A \ B1).card = 0 := by rw [Finset.sdiff_eq_empty_iff_subset.mpr hAsub]; rfl
            have h2' := Finset.card_sdiff_add_card_eq_card hAsub
            exact ⟨A, hAF, B1, hB1F, hAB1_ne, by omega, by omega⟩
          · have hAB2_ne : A ≠ B2 := fun h => by rw [h] at hA1; omega
            have hAsub : A ⊆ B2 := by rw [hx_eq]; exact Finset.singleton_subset_iff.mpr hxB2
            have h1' : (A \ B2).card = 0 := by rw [Finset.sdiff_eq_empty_iff_subset.mpr hAsub]; rfl
            have h2' := Finset.card_sdiff_add_card_eq_card hAsub
            exact ⟨A, hAF, B2, hB2F, hAB2_ne, by omega, by omega⟩
        · rw [Finset.not_disjoint_iff] at hd
          obtain ⟨z, hz1, hz2⟩ := hd
          have hsub1 : B1 \ B2 ⊆ B1.erase z := fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hz2), (Finset.mem_sdiff.mp hw).1⟩
          have hsub2 : B2 \ B1 ⊆ B2.erase z := fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hz1), (Finset.mem_sdiff.mp hw).1⟩
          have hc1 := Finset.card_le_card hsub1; rw [Finset.card_erase_of_mem hz1] at hc1
          have hc2 := Finset.card_le_card hsub2; rw [Finset.card_erase_of_mem hz2] at hc2
          exact ⟨B1, hB1F, B2, hB2F, hB12, by omega, by omega⟩

/-! ### Part 2: Height-2 Posets with `|Min| ≤ 4` or `|Max| ≤ 4` (Arbitrary Size!) -/

section HeightTwoAndSmall

variable {P : Type u} [Finite P] [PartialOrder P]

/-- Helper: If `P` has an isolated element `m` (`∀ z, ¬ z < m ∧ ¬ m < z`) and `P` is not total,
Wait: for ANY disconnected poset `P = A ⊔ Aᶜ` (`A, Aᶜ` nonempty, no cross-comparabilities),
if `A` is a chain and `Aᶜ` is a chain, `WidthTwo` applies; in general strong induction on `|P|` handles it!
Even simpler: if `P` has `|P \ Min(P)| ≤ 4` and `4 ≤ |Min(P)|` (and NO isolated element, or even WITH isolated elements!),
then `HasBalancedPair P`! -/
lemma hasBalancedPair_of_min_ge_four_nonMin_le_four
    (hno_iso : ∀ x : P, (∃ z : P, z < x) ∨ (∃ z : P, x < z))
    (hmin4 : 4 ≤ {x : P | ∀ z : P, ¬ z < x}.ncard)
    (hnonMin4 : {x : P | ∃ z : P, z < x}.ncard ≤ 4) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let isMin (x : P) : Prop := ∀ z : P, ¬ z < x
  let M : Finset P := Finset.univ.filter isMin
  let U : Finset P := Finset.univ.filter fun x : P => ∃ z : P, z < x
  have hM4 : 4 ≤ M.card := by
    have heq : {x : P | ∀ z : P, ¬ z < x}.ncard = M.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M, isMin]
    omega
  have hU4 : U.card ≤ 4 := by
    have heq : {x : P | ∃ z : P, z < x}.ncard = U.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [U]
    omega
  let upSet (m : P) : Finset P := Finset.univ.filter fun w : P => m < w
  by_cases hinj : Set.InjOn upSet (M : Set P)
  · let F : Finset (Finset P) := M.image upSet
    have hF4 : 4 ≤ F.card := by rw [Finset.card_image_of_injOn hinj]; exact hM4
    have hFsub : ∀ A ∈ F, A ⊆ U := by
      intro A hA; rcases Finset.mem_image.mp hA with ⟨m, _, rfl⟩
      intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨m, (Finset.mem_filter.mp hw).2⟩⟩
    have hFne : ∀ A ∈ F, A.Nonempty := by
      intro A hA; rcases Finset.mem_image.mp hA with ⟨m, hmM, rfl⟩
      have hm_min : isMin m := (Finset.mem_filter.mp hmM).2
      rcases hno_iso m with ⟨z, hzm⟩ | ⟨z, hmz⟩
      · exact absurd hzm (hm_min z)
      · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hmz⟩⟩
    obtain ⟨A, hAF, B, hBF, hAB, hsd1, hsd2⟩ := pigeonhole_subset_diff_le_one_four hU4 hFsub hFne hF4
    rcases Finset.mem_image.mp hAF with ⟨a, haM, rfl⟩
    rcases Finset.mem_image.mp hBF with ⟨b, hbM, rfl⟩
    have hab : a ≠ b := fun h => hAB (congrArg upSet h)
    have ha_min : isMin a := (Finset.mem_filter.mp haM).2
    have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
    have h12 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
    have h21 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
    refine hasBalancedPair_of_sameD_diffU_le_one h12 h21 (fun z => by simp [ha_min z, hb_min z]) ?_ ?_
    · have heq : {w : P | a < w ∧ ¬ b < w}.ncard = (upSet a \ upSet b).card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [upSet]
      omega
    · have heq : {w : P | b < w ∧ ¬ a < w}.ncard = (upSet b \ upSet a).card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [upSet]
      omega
  · -- Two distinct minimal elements have the EXACT SAME up-set ⇒ TWINS (`compProb = 1/2`)!
    unfold Set.InjOn at hinj; push Not at hinj
    obtain ⟨a, haM, b, hbM, heqU, hab⟩ := hinj
    have ha_min : isMin a := (Finset.mem_filter.mp haM).2
    have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
    have h12 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
    have h21 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
    have hhalf : compProb P a b = 1 / 2 := compProb_eq_half_of_twins hab h12 h21 fun z _ _ => by
      refine ⟨by simp [ha_min z, hb_min z], ?_⟩
      have hmem : z ∈ upSet a ↔ z ∈ upSet b := by rw [heqU]
      simpa [upSet] using hmem
    exact ⟨a, b, by rw [hhalf]; norm_num⟩

/-- Exact same lemma for `3 ≤ |Min(P)|` and `|P \ Min(P)| ≤ 3`! -/
lemma hasBalancedPair_of_min_ge_three_nonMin_le_three
    (hno_iso : ∀ x : P, (∃ z : P, z < x) ∨ (∃ z : P, x < z))
    (hmin3 : 3 ≤ {x : P | ∀ z : P, ¬ z < x}.ncard)
    (hnonMin3 : {x : P | ∃ z : P, z < x}.ncard ≤ 3) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let isMin (x : P) : Prop := ∀ z : P, ¬ z < x
  let M : Finset P := Finset.univ.filter isMin
  let U : Finset P := Finset.univ.filter fun x : P => ∃ z : P, z < x
  have hM3 : 3 ≤ M.card := by
    have heq : {x : P | ∀ z : P, ¬ z < x}.ncard = M.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M, isMin]
    omega
  have hU3 : U.card ≤ 3 := by
    have heq : {x : P | ∃ z : P, z < x}.ncard = U.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [U]
    omega
  let upSet (m : P) : Finset P := Finset.univ.filter fun w : P => m < w
  by_cases hinj : Set.InjOn upSet (M : Set P)
  · let F : Finset (Finset P) := M.image upSet
    have hF3 : 3 ≤ F.card := by rw [Finset.card_image_of_injOn hinj]; exact hM3
    have hFsub : ∀ A ∈ F, A ⊆ U := by
      intro A hA; rcases Finset.mem_image.mp hA with ⟨m, _, rfl⟩
      intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨m, (Finset.mem_filter.mp hw).2⟩⟩
    have hFne : ∀ A ∈ F, A.Nonempty := by
      intro A hA; rcases Finset.mem_image.mp hA with ⟨m, hmM, rfl⟩
      have hm_min : isMin m := (Finset.mem_filter.mp hmM).2
      rcases hno_iso m with ⟨z, hzm⟩ | ⟨z, hmz⟩
      · exact absurd hzm (hm_min z)
      · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hmz⟩⟩
    obtain ⟨A, hAF, B, hBF, hAB, hsd1, hsd2⟩ := pigeonhole_subset_diff_le_one_three hU3 hFsub hFne hF3
    rcases Finset.mem_image.mp hAF with ⟨a, haM, rfl⟩
    rcases Finset.mem_image.mp hBF with ⟨b, hbM, rfl⟩
    have hab : a ≠ b := fun h => hAB (congrArg upSet h)
    have ha_min : isMin a := (Finset.mem_filter.mp haM).2
    have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
    have h12 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
    have h21 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
    refine hasBalancedPair_of_sameD_diffU_le_one h12 h21 (fun z => by simp [ha_min z, hb_min z]) ?_ ?_
    · have heq : {w : P | a < w ∧ ¬ b < w}.ncard = (upSet a \ upSet b).card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [upSet]
      omega
    · have heq : {w : P | b < w ∧ ¬ a < w}.ncard = (upSet b \ upSet a).card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [upSet]
      omega
  · unfold Set.InjOn at hinj; push Not at hinj
    obtain ⟨a, haM, b, hbM, heqU, hab⟩ := hinj
    have ha_min : isMin a := (Finset.mem_filter.mp haM).2
    have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
    have h12 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
    have h21 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
    have hhalf : compProb P a b = 1 / 2 := compProb_eq_half_of_twins hab h12 h21 fun z _ _ => by
      refine ⟨by simp [ha_min z, hb_min z], ?_⟩
      have hmem : z ∈ upSet a ↔ z ∈ upSet b := by rw [heqU]
      simpa [upSet] using hmem
    exact ⟨a, b, by rw [hhalf]; norm_num⟩

/-- Helper: Any finite non-total poset with an isolated element satisfies `HasBalancedPair`
whenever every strictly smaller non-total poset in the class does — in fact for ANY isolated
element `x` in ANY non-total poset `P`, if `P \ {x}` is total then `P` has width 2! -/
private lemma hasBalancedPair_of_isolated_or_recurse {x : P}
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hiso : ∀ z : P, ¬ z < x ∧ ¬ x < z)
    (hsub : ¬ Std.Total (α := ({y : P | y ≠ x} : Set P)) (· ≤ ·) →
      HasBalancedPair ({y : P | y ≠ x} : Set P)) :
    HasBalancedPair P := by
  by_cases htot : Std.Total (α := ({y : P | y ≠ x} : Set P)) (· ≤ ·)
  · -- `P = {x} ⊔ chain` ⇒ width ≤ 2 ⇒ `Linial 1984`!
    refine hasBalancedPair_of_width_le_two hnt fun a b c => ?_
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
      exact ⟨by simp [(hiso a).2, (hiso b).2], by simp [(hiso a).1, (hiso b).1]⟩
    exact hasBalancedPair_of_module hmod (hsub htot)

/-- **Height-2 Posets with `|Min(P)| ≤ 4` (Arbitrary Cardinality `|P|`!)**:
Every finite non-total height-2 poset (no 3-chain `x < y < z`) with at most 4 minimal elements
satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_heightTwo_min_le_four
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hh2 : ∀ x y z : P, ¬ (x < y ∧ y < z))
    (hmin4 : {x : P | ∀ z : P, ¬ z < x}.ncard ≤ 4) :
    HasBalancedPair P := by
  classical
  suffices h : ∀ n : ℕ, ∀ (Q : Type u) [Finite Q] [PartialOrder Q],
      Nat.card Q = n → ¬ Std.Total (α := Q) (· ≤ ·) →
      (∀ x y z : Q, ¬ (x < y ∧ y < z)) →
      {x : Q | ∀ z : Q, ¬ z < x}.ncard ≤ 4 → HasBalancedPair Q from
    h (Nat.card P) P rfl hnt hh2 hmin4
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard hQnt hQh2 hQmin4
    let _ : Fintype Q := Fintype.ofFinite Q
    -- Step 1: Eliminate any isolated vertex!
    by_cases hiso : ∃ x : Q, ∀ z : Q, ¬ z < x ∧ ¬ x < z
    · obtain ⟨x, hx⟩ := hiso
      refine hasBalancedPair_of_isolated_or_recurse hQnt hx fun hsub_nt => ?_
      let Q' : Set Q := {y : Q | y ≠ x}
      have hQ'_card : Nat.card Q' < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hc := Fintype.card_subtype_compl (fun y : Q => y = x)
        rw [Fintype.card_subtype_eq] at hc
        have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
        have hsub : Fintype.card Q' = Fintype.card Q - 1 := by convert hc using 1
        omega
      have hQ'_min4 : {y : Q' | ∀ z : Q', ¬ z < y}.ncard ≤ 4 := by
        have hle : ({y : Q' | ∀ z : Q', ¬ z < y} : Set Q').ncard ≤
            ({y : Q | ∀ z : Q, ¬ z < y} : Set Q).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro _ ⟨y, hy, rfl⟩ z hzy
          have hzx : z ≠ x := fun h => (hx y.1).2 (h ▸ hzy)
          exact hy ⟨z, hzx⟩ hzy
        exact le_trans hle hQmin4
      exact ih _ hQ'_card Q' rfl hsub_nt (fun a b c => hQh2 a.1 b.1 c.1) hQ'_min4
    · push Not at hiso
      have hno_iso : ∀ x : Q, (∃ z : Q, z < x) ∨ (∃ z : Q, x < z) := fun x => by
        obtain ⟨z, hz⟩ := hiso x
        by_cases h1 : z < x
        · exact Or.inl ⟨z, h1⟩
        · exact Or.inr ⟨z, hz h1⟩
      -- Since height ≤ 2 and no isolated vertices, EVERY element is EITHER strictly minimal OR strictly maximal!
      -- Thus `{x | ∃ z, x < z} = {x | ∀ z, ¬ z < x}` (size ≤ 4) and `{x | ∀ z, ¬ x < z} = {x | ∃ z, z < x}`!
      let M : Finset Q := Finset.univ.filter fun x : Q => ∀ z : Q, ¬ z < x
      let T : Finset Q := Finset.univ.filter fun x : Q => ∀ z : Q, ¬ x < z
      have hM_eq : {x : Q | ∀ z : Q, ¬ z < x}.ncard = M.card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M]
      have hM4 : M.card ≤ 4 := hM_eq ▸ hQmin4
      have hdisj_MT : Disjoint M T := by
        rw [Finset.disjoint_left]; intro x hxM hxT
        rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
        · exact (Finset.mem_filter.mp hxM).2 z hzx
        · exact (Finset.mem_filter.mp hxT).2 z hxz
      have hunion_MT : M ∪ T = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, M, T, Finset.mem_filter, true_and]
        by_cases h1 : ∀ z : Q, ¬ z < x
        · exact Or.inl h1
        · right; push Not at h1; obtain ⟨z, hzx⟩ := h1
          intro w hxw; exact hQh2 z x w ⟨hzx, hxw⟩
      have hcard_sum : M.card + T.card = Fintype.card Q := by
        rw [← Finset.card_union_of_disjoint hdisj_MT, hunion_MT, Finset.card_univ]
      -- In `Qᵒᵈ`, `{x | ∀ z, ¬ z < x}` corresponds to `T`, and `{x | ∃ z, z < x}` corresponds to `M` (size ≤ 4)!
      by_cases hT4 : 4 ≤ T.card
      · rw [← hasBalancedPair_dual]
        refine hasBalancedPair_of_min_ge_four_nonMin_le_four (P := Qᵒᵈ)
          (fun x => by
            rcases hno_iso (OrderDual.ofDual x) with ⟨z, hz⟩ | ⟨z, hz⟩
            · exact Or.inr ⟨OrderDual.toDual z, hz⟩
            · exact Or.inl ⟨OrderDual.toDual z, hz⟩) ?_ ?_
        · have hbij : ({x : Qᵒᵈ | ∀ z : Qᵒᵈ, ¬ z < x} : Set Qᵒᵈ).ncard = T.card := by
            rw [Set.ncard_eq_toFinset_card']
            refine Finset.card_bij (fun x _ => OrderDual.ofDual x) ?_ ?_ ?_
            · intro x hx
              have hx' : ∀ z : Qᵒᵈ, ¬ z < x := (Set.mem_toFinset.mp hx)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hxz => hx' (OrderDual.toDual z) hxz⟩
            · intro _ _ _ _ h; exact OrderDual.ofDual_inj.mp h
            · intro x hx
              exact ⟨OrderDual.toDual x, Set.mem_toFinset.mpr fun z hzx => (Finset.mem_filter.mp hx).2 (OrderDual.ofDual z) hzx, rfl⟩
          omega
        · have hbij : ({x : Qᵒᵈ | ∃ z : Qᵒᵈ, z < x} : Set Qᵒᵈ).ncard = M.card := by
            rw [Set.ncard_eq_toFinset_card']
            refine Finset.card_bij (fun x _ => OrderDual.ofDual x) ?_ ?_ ?_
            · intro x hx
              rcases Set.mem_toFinset.mp hx with ⟨z, hzx⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwx => hQh2 w (OrderDual.ofDual x) (OrderDual.ofDual z) ⟨hwx, hzx⟩⟩
            · intro _ _ _ _ h; exact OrderDual.ofDual_inj.mp h
            · intro x hx
              rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
              · exact absurd hzx ((Finset.mem_filter.mp hx).2 z)
              · exact ⟨OrderDual.toDual x, Set.mem_toFinset.mpr ⟨OrderDual.toDual z, hxz⟩, rfl⟩
          omega
      · -- `T.card ≤ 3`!
        by_cases hM3 : 3 ≤ M.card
        · -- `3 ≤ M.card` AND `|Q \ M| = T.card ≤ 3` ⇒ `hasBalancedPair_of_min_ge_three_nonMin_le_three`!
          have hnonMin3 : {x : Q | ∃ z : Q, z < x}.ncard ≤ 3 := by
            have heq : {x : Q | ∃ z : Q, z < x}.ncard = T.card := by
              rw [Set.ncard_eq_toFinset_card']; congr 1; ext x
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq, T, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨z, hzx⟩ w hxw; exact hQh2 z x w ⟨hzx, hxw⟩
              · intro hmax; rcases hno_iso x with h | ⟨w, hxw⟩; exact h; exact absurd hxw (hmax w)
            omega
          exact hasBalancedPair_of_min_ge_three_nonMin_le_three hno_iso (by omega) hnonMin3
        · -- `M.card ≤ 2` AND `T.card ≤ 3` ⇒ `Fintype.card Q ≤ 5` AND no isolated vertex ⇒ `Q` is `3-thin`!
          refine hasBalancedPair_of_threeThin hQnt fun x => ?_
          rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
          · have hsub : {y : Q | ¬ x ≤ y ∧ ¬ y ≤ x} ⊆ (Set.univ \ ({x, z} : Set Q)) := by
              rintro y ⟨h1, h2⟩
              refine ⟨Set.mem_univ y, ?_⟩
              rintro (rfl | rfl)
              · exact h1 (le_refl y)
              · exact h2 (le_of_lt hzx)
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hxz_ne : x ≠ z := ne_of_gt hzx
            have hcard_sd : (Set.univ \ ({x, z} : Set Q)).ncard = Fintype.card Q - 2 := by
              rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
                Nat.card_eq_fintype_card, Set.ncard_pair hxz_ne]
            omega
          · have hsub : {y : Q | ¬ x ≤ y ∧ ¬ y ≤ x} ⊆ (Set.univ \ ({x, z} : Set Q)) := by
              rintro y ⟨h1, h2⟩
              refine ⟨Set.mem_univ y, ?_⟩
              rintro (rfl | rfl)
              · exact h1 (le_refl y)
              · exact h1 (le_of_lt hxz)
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hxz_ne : x ≠ z := ne_of_lt hxz
            have hcard_sd : (Set.univ \ ({x, z} : Set Q)).ncard = Fintype.card Q - 2 := by
              rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
                Nat.card_eq_fintype_card, Set.ncard_pair hxz_ne]
            omega

/-- Exact dual: every finite non-total height-2 poset with `|Max(P)| ≤ 4` satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_heightTwo_max_le_four
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hh2 : ∀ x y z : P, ¬ (x < y ∧ y < z))
    (hmax4 : {x : P | ∀ z : P, ¬ x < z}.ncard ≤ 4) :
    HasBalancedPair P := by
  rw [← hasBalancedPair_dual]
  refine hasBalancedPair_of_heightTwo_min_le_four (P := Pᵒᵈ)
    (fun htot => hnt ⟨fun a b => (htot.total (OrderDual.toDual a) (OrderDual.toDual b)).symm⟩)
    (fun x y z ⟨h1, h2⟩ => hh2 (OrderDual.ofDual z) (OrderDual.ofDual y) (OrderDual.ofDual x) ⟨h2, h1⟩) ?_
  have hbij : ({x : Pᵒᵈ | ∀ z : Pᵒᵈ, ¬ z < x} : Set Pᵒᵈ).ncard =
      ({x : P | ∀ z : P, ¬ x < z} : Set P).ncard := by
    refine Set.ncard_congr (fun x _ => OrderDual.ofDual x) ?_ ?_ ?_
    · intro x hx z hxz; exact hx (OrderDual.toDual z) hxz
    · intro _ _ _ _ h; exact OrderDual.ofDual_inj.mp h
    · intro x hx; exact ⟨OrderDual.toDual x, fun z hzx => hx (OrderDual.ofDual z) hzx, rfl⟩
  rw [hbij]; exact hmax4

/-! ### Part 3: All Posets of Size `|P| ≤ 6` (Zero Brute Force!) -/

/-- **Complete Structural Proof for All Posets of Size `≤ 6`**:
Every finite non-total poset with `Nat.card P ≤ 6` satisfies `HasBalancedPair P`!
(Uses ZERO brute-force enumeration — purely `ThinPosets`, `WidthTwo`, `Modules`, `StableSort`!) -/
theorem hasBalancedPair_of_card_le_six
    (hnt : ¬ Std.Total (α := P) (· ≤ ·)) (hcard : Nat.card P ≤ 6) :
    HasBalancedPair P := by
  classical
  suffices h : ∀ n : ℕ, n ≤ 6 → ∀ (Q : Type u) [Finite Q] [PartialOrder Q],
      Nat.card Q = n → ¬ Std.Total (α := Q) (· ≤ ·) → HasBalancedPair Q from
    h (Nat.card P) hcard P rfl hnt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn6 Q _ _ hQcard hQnt
    let _ : Fintype Q := Fintype.ofFinite Q
    have hfin_card : Fintype.card Q = n := by rwa [Nat.card_eq_fintype_card] at hQcard
    -- Step 1: Eliminate any isolated vertex!
    by_cases hiso : ∃ x : Q, ∀ z : Q, ¬ z < x ∧ ¬ x < z
    · obtain ⟨x, hx⟩ := hiso
      refine hasBalancedPair_of_isolated_or_recurse hQnt hx fun hsub_nt => ?_
      let Q' : Set Q := {y : Q | y ≠ x}
      have hQ'_card : Nat.card Q' < n := by
        rw [← hQcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hc := Fintype.card_subtype_compl (fun y : Q => y = x)
        rw [Fintype.card_subtype_eq] at hc
        have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
        have hsub : Fintype.card Q' = Fintype.card Q - 1 := by convert hc using 1
        omega
      exact ih _ hQ'_card (by omega) Q' rfl hsub_nt
    · push Not at hiso
      have hno_iso : ∀ x : Q, (∃ z : Q, z < x) ∨ (∃ z : Q, x < z) := fun x => by
        obtain ⟨z, hz⟩ := hiso x
        by_cases h1 : z < x
        · exact Or.inl ⟨z, h1⟩
        · exact Or.inr ⟨z, hz h1⟩
      -- Every element is comparable to at least 1 other element ⇒ `Q` is `(n - 2)`-thin!
      have hthin_sub2 : IsKThin (n - 2) Q := by
        intro x
        rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
        · have hsub : {y : Q | ¬ x ≤ y ∧ ¬ y ≤ x} ⊆ (Set.univ \ ({x, z} : Set Q)) := by
            rintro y ⟨h1, h2⟩; refine ⟨Set.mem_univ y, ?_⟩
            rintro (rfl | rfl); exact h1 (le_refl y); exact h2 (le_of_lt hzx)
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hsd : (Set.univ \ ({x, z} : Set Q)).ncard = n - 2 := by
            rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
              hQcard, Set.ncard_pair (ne_of_gt hzx)]
          omega
        · have hsub : {y : Q | ¬ x ≤ y ∧ ¬ y ≤ x} ⊆ (Set.univ \ ({x, z} : Set Q)) := by
            rintro y ⟨h1, h2⟩; refine ⟨Set.mem_univ y, ?_⟩
            rintro (rfl | rfl); exact h1 (le_refl y); exact h1 (le_of_lt hxz)
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hsd : (Set.univ \ ({x, z} : Set Q)).ncard = n - 2 := by
            rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
              hQcard, Set.ncard_pair (ne_of_lt hxz)]
          omega
      -- If `n ≤ 5`, `Q` is 3-thin ⇒ DONE by `hasBalancedPair_of_threeThin`!
      by_cases hn5 : n ≤ 5
      · exact hasBalancedPair_of_threeThin hQnt (fun x => le_trans (hthin_sub2 x) (by omega))
      · -- `n = 6`, so `Q` is 4-thin!
        have hn_eq6 : n = 6 := by omega
        have h4thin : IsKThin 4 Q := fun x => le_trans (hthin_sub2 x) (by omega)
        -- Eliminate unique minimum / unique maximum!
        let isMin (x : Q) : Prop := ∀ z : Q, ¬ z < x
        let isMax (x : Q) : Prop := ∀ z : Q, ¬ x < z
        let M : Finset Q := Finset.univ.filter isMin
        let T : Finset Q := Finset.univ.filter isMax
        have hex_min_le : ∀ x : Q, ∃ m ∈ M, m ≤ x := by
          intro x
          obtain ⟨m, hm, hm_min⟩ := Finset.exists_minimal
            (s := Finset.univ.filter fun z : Q => z ≤ x)
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
          have hmx : m ≤ x := (Finset.mem_filter.mp hm).2
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun z hzm =>
            not_lt_of_ge (hm_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hmx⟩) (le_of_lt hzm)) hzm⟩, hmx⟩
        have hex_le_max : ∀ x : Q, ∃ t ∈ T, x ≤ t := by
          intro x
          obtain ⟨t, ht, ht_max⟩ := Finset.exists_maximal
            (s := Finset.univ.filter fun z : Q => x ≤ z)
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
          have hxt : x ≤ t := (Finset.mem_filter.mp ht).2
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun z htz =>
            not_lt_of_ge (ht_max (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans hxt (le_of_lt htz)⟩) (le_of_lt htz)) htz⟩, hxt⟩
        by_cases hM3 : 3 ≤ M.card
        · refine hasBalancedPair_of_fourThin_min_ge_three h4thin ?_
          have heq : {x : Q | ∀ z : Q, z ≤ x → x ≤ z}.ncard = M.card := by
            rw [Set.ncard_eq_toFinset_card']; congr 1; ext x
            simp only [Set.mem_toFinset, Set.mem_ofPred_eq, M, Finset.mem_filter, Finset.mem_univ, true_and, isMin]
            exact ⟨fun h z hzx => not_le_of_gt hzx (h z (le_of_lt hzx)),
              fun h z hzx => by rcases eq_or_lt_of_le hzx with rfl | hlt; exact le_refl _; exact absurd hlt (h z)⟩
          omega
        · by_cases hT3 : 3 ≤ T.card
          · refine hasBalancedPair_of_fourThin_max_ge_three h4thin ?_
            have heq : {x : Q | ∀ z : Q, x ≤ z → z ≤ x}.ncard = T.card := by
              rw [Set.ncard_eq_toFinset_card']; congr 1; ext x
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq, T, Finset.mem_filter, Finset.mem_univ, true_and, isMax]
              exact ⟨fun h z hxz => not_le_of_gt hxz (h z (le_of_lt hxz)),
                fun h z hxz => by rcases eq_or_lt_of_le hxz with rfl | hlt; exact le_refl _; exact absurd hlt (h z)⟩
            omega
          · -- `M.card ≤ 2` and `T.card ≤ 2`!
            -- Check unique bot / unique top:
            by_cases hM1 : M.card ≤ 1
            · have hMne : M.Nonempty := by
                obtain ⟨x0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Q)
                obtain ⟨m, hm, _⟩ := hex_min_le x0; exact ⟨m, hm⟩
              have hM_eq1 : M.card = 1 := by have := Finset.card_pos.mpr hMne; omega
              obtain ⟨b, hbM⟩ := Finset.card_eq_one.mp hM_eq1
              have hb_bot : ∀ x : Q, b ≤ x := fun x => by
                obtain ⟨m, hmM, hmx⟩ := hex_min_le x; rw [hbM, Finset.mem_singleton] at hmM; exact hmM ▸ hmx
              rw [hasBalancedPair_iff_erase_bot hb_bot]
              let Q' := {x : Q // x ≠ b}
              have hQ'_card : Nat.card Q' < n := by
                rw [← hQcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
                have hc := Fintype.card_subtype_compl (fun x : Q => x = b)
                rw [Fintype.card_subtype_eq] at hc
                have hsub : Fintype.card Q' = Fintype.card Q - 1 := by convert hc using 1
                omega
              have hQ'_nt : ¬ Std.Total (α := Q') (· ≤ ·) := by
                intro htot; apply hQnt; refine ⟨fun x y => ?_⟩
                by_cases hx : x = b; exact Or.inl (hx ▸ hb_bot y)
                by_cases hy : y = b; exact Or.inr (hy ▸ hb_bot x)
                exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
              exact ih _ hQ'_card (by omega) Q' rfl hQ'_nt
            · by_cases hT1 : T.card ≤ 1
              · have hTne : T.Nonempty := by
                  obtain ⟨x0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Q)
                  obtain ⟨t, ht, _⟩ := hex_le_max x0; exact ⟨t, ht⟩
                have hT_eq1 : T.card = 1 := by have := Finset.card_pos.mpr hTne; omega
                obtain ⟨t, htT⟩ := Finset.card_eq_one.mp hT_eq1
                have ht_top : ∀ x : Q, x ≤ t := fun x => by
                  obtain ⟨u, huT, hxu⟩ := hex_le_max x; rw [htT, Finset.mem_singleton] at huT; exact huT ▸ hxu
                rw [hasBalancedPair_iff_erase_top ht_top]
                let Q' := {x : Q // x ≠ t}
                have hQ'_card : Nat.card Q' < n := by
                  rw [← hQcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
                  have hc := Fintype.card_subtype_compl (fun x : Q => x = t)
                  rw [Fintype.card_subtype_eq] at hc
                  have hsub : Fintype.card Q' = Fintype.card Q - 1 := by convert hc using 1
                  omega
                have hQ'_nt : ¬ Std.Total (α := Q') (· ≤ ·) := by
                  intro htot; apply hQnt; refine ⟨fun x y => ?_⟩
                  by_cases hx : x = t; exact Or.inr (hx ▸ ht_top y)
                  by_cases hy : y = t; exact Or.inl (hy ▸ ht_top x)
                  exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
                exact ih _ hQ'_card (by omega) Q' rfl hQ'_nt
              · -- `M.card = 2` (`M = {a, b}`), `T.card = 2` (`T = {c, d}`), `M ∩ T = ∅`, and `Mid = Q \ (M ∪ T)` has size 2 (`{m₁, m₂}`)!
                have hM2 : M.card = 2 := by omega
                have hT2 : T.card = 2 := by omega
                have hdisj_MT : Disjoint M T := by
                  rw [Finset.disjoint_left]; intro x hxM hxT
                  rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
                  · exact (Finset.mem_filter.mp hxM).2 z hzx
                  · exact (Finset.mem_filter.mp hxT).2 z hxz
                let Mid : Finset Q := Finset.univ \ (M ∪ T)
                have hMid2 : Mid.card = 2 := by
                  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M ∪ T))
                  rw [Finset.card_union_of_disjoint hdisj_MT, Finset.card_univ, hfin_card] at h1
                  change Mid.card + (M.card + T.card) = n at h1
                  omega
                obtain ⟨m₁, hm1, m₂, hm2, hm12⟩ := Finset.one_lt_card.mp (by omega : 1 < Mid.card)
                have hMid_eq : Mid = {m₁, m₂} :=
                  (Finset.eq_of_subset_of_card_le (by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hm12, hMid2])).symm
                -- If width ≤ 2, `Linial 1984` finishes immediately!
                by_cases hw2 : ∀ x y z : Q, x ≤ y ∨ y ≤ x ∨ x ≤ z ∨ z ≤ x ∨ y ≤ z ∨ z ≤ y
                · exact hasBalancedPair_of_width_le_two hQnt hw2
                · push Not at hw2
                  obtain ⟨u1, u2, u3, h12, h21, h13, h31, h23, h32⟩ := hw2
                  -- Helper: no 3-antichain can contain TWO elements of `M` (since every element lies above some `m ∈ M`)!
                  have hnot_two_M : ∀ x y z : Q, ¬ x ≤ y → ¬ y ≤ x → ¬ x ≤ z → ¬ z ≤ x → ¬ y ≤ z → ¬ z ≤ y →
                      ¬ (x ∈ M ∧ y ∈ M) := by
                    rintro x y z hxy hyx hxz hzx hyz hzy ⟨hxM, hyM⟩
                    have hxy_ne : x ≠ y := fun h => hxy (h ▸ le_refl x)
                    have hM_eq : M = {x, y} := (Finset.eq_of_subset_of_card_le (by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hxy_ne, hM2])).symm
                    obtain ⟨m, hmM, hmz⟩ := hex_min_le z
                    rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hmM
                    rcases hmM with rfl | rfl; exact hxz hmz; exact hyz hmz
                  have hnot_two_T : ∀ x y z : Q, ¬ x ≤ y → ¬ y ≤ x → ¬ x ≤ z → ¬ z ≤ x → ¬ y ≤ z → ¬ z ≤ y →
                      ¬ (x ∈ T ∧ y ∈ T) := by
                    rintro x y z hxy hyx hxz hzx hyz hzy ⟨hxT, hyT⟩
                    have hxy_ne : x ≠ y := fun h => hxy (h ▸ le_refl x)
                    have hT_eq : T = {x, y} := (Finset.eq_of_subset_of_card_le (by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hxy_ne, hT2])).symm
                    obtain ⟨t, htT, hzt⟩ := hex_le_max z
                    rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at htT
                    rcases htT with rfl | rfl; exact hzx hzt; exact hzy hzt
                  -- Split on whether `m₁` and `m₂` are comparable or incomparable!
                  by_cases hm_comp : m₁ ≤ m₂ ∨ m₂ ≤ m₁
                  · -- `m₁, m₂` are comparable (chain of length 2): then our 3-antichain `{u1, u2, u3}` MUST have
                    -- 1 element in `M`, 1 element in `T`, and 1 element in `Mid`!
                    have htriple : ∃ a ∈ M, ∃ t ∈ T, ∃ m ∈ Mid,
                        ¬ a ≤ m ∧ ¬ m ≤ a ∧ ¬ a ≤ t ∧ ¬ t ≤ a ∧ ¬ m ≤ t ∧ ¬ t ≤ m := by
                      have hmem : ∀ w : Q, w ∈ M ∨ w ∈ T ∨ w ∈ Mid := fun w => by
                        by_cases h1 : w ∈ M ∪ T
                        · rcases Finset.mem_union.mp h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
                        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h1⟩))
                      have hnot_two_Mid : ∀ x y : Q, ¬ x ≤ y → ¬ y ≤ x → ¬ (x ∈ Mid ∧ y ∈ Mid) := by
                        rintro x y hxy hyx ⟨hx, hy⟩
                        rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at hx hy
                        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                        · exact hxy (le_refl _)
                        · rcases hm_comp with h | h; exact hxy h; exact hyx h
                        · rcases hm_comp with h | h; exact hyx h; exact hxy h
                        · exact hxy (le_refl _)
                      rcases hmem u1 with h1 | h1 | h1 <;> rcases hmem u2 with h2 | h2 | h2 <;> rcases hmem u3 with h3 | h3 | h3
                      · exact absurd ⟨h1, h2⟩ (hnot_two_M u1 u2 u3 h12 h21 h13 h31 h23 h32)
                      · exact absurd ⟨h1, h2⟩ (hnot_two_M u1 u2 u3 h12 h21 h13 h31 h23 h32)
                      · exact absurd ⟨h1, h2⟩ (hnot_two_M u1 u2 u3 h12 h21 h13 h31 h23 h32)
                      · exact absurd ⟨h1, h3⟩ (hnot_two_M u1 u3 u2 h13 h31 h12 h21 h32 h23)
                      · exact absurd ⟨h2, h3⟩ (hnot_two_T u2 u3 u1 h23 h32 h21 h12 h31 h13)
                      · exact ⟨u1, h1, u2, h2, u3, h3, h13, h31, h12, h21, h32, h23⟩
                      · exact absurd ⟨h1, h3⟩ (hnot_two_M u1 u3 u2 h13 h31 h12 h21 h32 h23)
                      · exact ⟨u1, h1, u3, h3, u2, h2, h12, h21, h13, h31, h23, h32⟩
                      · exact absurd ⟨h2, h3⟩ (hnot_two_Mid u2 u3 h23 h32)
                      · exact absurd ⟨h2, h3⟩ (hnot_two_M u2 u3 u1 h23 h32 h21 h12 h31 h13)
                      · exact absurd ⟨h1, h3⟩ (hnot_two_T u1 u3 u2 h13 h31 h12 h21 h32 h23)
                      · exact ⟨u2, h2, u1, h1, u3, h3, h23, h32, h21, h12, h31, h13⟩
                      · exact absurd ⟨h1, h2⟩ (hnot_two_T u1 u2 u3 h12 h21 h13 h31 h23 h32)
                      · exact absurd ⟨h1, h2⟩ (hnot_two_T u1 u2 u3 h12 h21 h13 h31 h23 h32)
                      · exact absurd ⟨h1, h2⟩ (hnot_two_T u1 u2 u3 h12 h21 h13 h31 h23 h32)
                      · exact ⟨u3, h3, u1, h1, u2, h2, h32, h23, h31, h13, h21, h12⟩
                      · exact absurd ⟨h1, h3⟩ (hnot_two_T u1 u3 u2 h13 h31 h12 h21 h32 h23)
                      · exact absurd ⟨h2, h3⟩ (hnot_two_Mid u2 u3 h23 h32)
                      · exact absurd ⟨h2, h3⟩ (hnot_two_M u2 u3 u1 h23 h32 h21 h12 h31 h13)
                      · exact ⟨u2, h2, u3, h3, u1, h1, h21, h12, h23, h32, h13, h31⟩
                      · exact absurd ⟨h1, h3⟩ (hnot_two_Mid u1 u3 h13 h31)
                      · exact ⟨u3, h3, u2, h2, u1, h1, h31, h13, h32, h23, h12, h21⟩
                      · exact absurd ⟨h2, h3⟩ (hnot_two_T u2 u3 u1 h23 h32 h21 h12 h31 h13)
                      · exact absurd ⟨h1, h3⟩ (hnot_two_Mid u1 u3 h13 h31)
                      · exact absurd ⟨h1, h2⟩ (hnot_two_Mid u1 u2 h12 h21)
                      · exact absurd ⟨h1, h2⟩ (hnot_two_Mid u1 u2 h12 h21)
                      · exact absurd ⟨h1, h2⟩ (hnot_two_Mid u1 u2 h12 h21)
                    obtain ⟨a, haM, t, htT, m, hmMid, ham, hma, hat, hta, hmt, htm⟩ := htriple
                    -- Let `b` be the OTHER element of `M`, `d` be the OTHER element of `T`, `m'` be the OTHER element of `Mid`!
                    obtain ⟨b, hbM, hba⟩ := Finset.exists_mem_ne (by omega : 1 < M.card) a
                    obtain ⟨d, hdT, hdt⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) t
                    have hM_eq : M = {a, b} := (Finset.eq_of_subset_of_card_le (by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hba.symm, hM2])).symm
                    have hT_eq : T = {t, d} := (Finset.eq_of_subset_of_card_le (by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hdt.symm, hT2])).symm
                    obtain ⟨m', hm'Mid, hm'm⟩ := Finset.exists_mem_ne (by omega : 1 < Mid.card) m
                    have hMid_eq2 : Mid = {m, m'} := (Finset.eq_of_subset_of_card_le (by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hm'm.symm, hMid2])).symm
                    -- `m` and `m'` are comparable: either `m < m'` (then `StableSort` on `(a, m)`!) or `m' < m` (then `StableSort` on `(m, t)`!)!
                    have hmm'_comp : m < m' ∨ m' < m := by
                      have h1 : m ∈ ({m₁, m₂} : Finset Q) := hMid_eq ▸ hmMid
                      have h2 : m' ∈ ({m₁, m₂} : Finset Q) := hMid_eq ▸ hm'Mid
                      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                      · exact absurd rfl hm'm
                      · rcases hm_comp with h | h; exact Or.inl (lt_of_le_of_ne h hm'm.symm); exact Or.inr (lt_of_le_of_ne h hm'm)
                      · rcases hm_comp with h | h; exact Or.inr (lt_of_le_of_ne h hm'm); exact Or.inl (lt_of_le_of_ne h hm'm.symm)
                      · exact absurd rfl hm'm
                    have hQ_parts : ∀ w : Q, w = a ∨ w = b ∨ w = t ∨ w = d ∨ w = m ∨ w = m' := fun w => by
                      by_cases h1 : w ∈ M
                      · rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at h1
                        rcases h1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
                      · by_cases h2 : w ∈ T
                        · rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at h2
                          rcases h2 with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · have h3 : w ∈ Mid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [h1, h2]⟩
                          rw [hMid_eq2, Finset.mem_insert, Finset.mem_singleton] at h3
                          rcases h3 with rfl | rfl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                    -- Notice `a < d` (since `a` is not maximal, `a` lies below some `x ∈ T = {t, d}`, and `¬ a ≤ t`!)
                    have had : a < d := by
                      obtain ⟨x, hxT, hax⟩ := hex_le_max a
                      rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hxT
                      rcases hxT with rfl | rfl
                      · exact absurd hax hat
                      · exact lt_of_le_of_ne hax (fun h => by subst h; exact (Finset.disjoint_left.mp hdisj_MT haM hdT))
                    -- Symmetrically `b < t`!
                    have hbt : b < t := by
                      obtain ⟨x, hxM, hxt⟩ := hex_min_le t
                      rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hxM
                      rcases hxM with rfl | rfl
                      · exact absurd hxt hat
                      · exact lt_of_le_of_ne hxt (fun h => by subst h; exact (Finset.disjoint_left.mp hdisj_MT hbM htT))
                    rcases hmm'_comp with hmm' | hm'm_lt
                    · -- `m < m'`: apply `StableSort` (`|L| + |R| ≤ 3`) to `(a, m)`!
                      -- `L(a, m) ⊆ {a}` (size ≤ 1); `R(a, m) = {w | m ≤ w ∧ ¬ a ≤ w} ⊆ {m, m'}` (since `d > a`, `t` not `≥ m`, `a, b` minimal!)
                      -- `L(m, a) = {w | w ≤ m ∧ ¬ w ≤ a} ⊆ {m, b}` (size ≤ 2); `R(m, a) = {w | a ≤ w ∧ ¬ m ≤ w} ⊆ {a}` (Wait: `a < d`, and `m < d` too since `m < m' ≤ d`!)
                      have hmd : m < d := by
                        obtain ⟨x, hxT, hmx⟩ := hex_le_max m
                        rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hxT
                        rcases hxT with rfl | rfl; exact absurd hmx hmt
                        exact lt_of_le_of_ne hmx (fun h => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_right _ (h ▸ hdT)))
                      have hL1 : {w : Q | w ≤ a ∧ ¬ w ≤ m}.ncard ≤ 1 := by
                        have hsub : {w : Q | w ≤ a ∧ ¬ w ≤ m} ⊆ {a} := by
                          rintro w ⟨hwa, _⟩
                          rcases eq_or_lt_of_le hwa with rfl | hlt; rfl
                          exact absurd hlt ((Finset.mem_filter.mp haM).2 w)
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simp)
                      have hR1 : {w : Q | m ≤ w ∧ ¬ a ≤ w}.ncard ≤ 2 := by
                        have hsub : {w : Q | m ≤ w ∧ ¬ a ≤ w} ⊆ ({m, m'} : Set Q) := by
                          rintro w ⟨hmw, hna⟩
                          rcases hQ_parts w with rfl | rfl | rfl | rfl | rfl | rfl
                          · exact absurd hmw hma
                          · exact absurd (lt_of_le_of_ne hmw (fun h => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_left _ (h ▸ hbM))))
                              ((Finset.mem_filter.mp hbM).2 m)
                          · exact absurd hmw hmt
                          · exact absurd (le_of_lt had) hna
                          · exact Or.inl rfl
                          · exact Or.inr rfl
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
                          (le_trans (Set.ncard_union_le {m} {m'}) (by simp))
                      have hL2 : {w : Q | w ≤ m ∧ ¬ w ≤ a}.ncard ≤ 2 := by
                        have hsub : {w : Q | w ≤ m ∧ ¬ w ≤ a} ⊆ ({m, b} : Set Q) := by
                          rintro w ⟨hwm, hna⟩
                          rcases hQ_parts w with rfl | rfl | rfl | rfl | rfl | rfl
                          · exact absurd hwm ham
                          · exact Or.inr rfl
                          · exact absurd (lt_of_le_of_ne hwm (fun h => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_right _ (h ▸ htT))))
                              ((Finset.mem_filter.mp htT).2 m)
                          · exact absurd (lt_of_le_of_ne hwm (fun h => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_right _ (h ▸ hdT))))
                              ((Finset.mem_filter.mp hdT).2 m)
                          · exact Or.inl rfl
                          · exact absurd (lt_of_lt_of_le hmm' hwm) (lt_irrefl m)
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
                          (le_trans (Set.ncard_union_le {m} {b}) (by simp))
                      have hR2 : {w : Q | a ≤ w ∧ ¬ m ≤ w}.ncard ≤ 1 := by
                        have hsub : {w : Q | a ≤ w ∧ ¬ m ≤ w} ⊆ {a} := by
                          rintro w ⟨haw, hnm⟩
                          rcases hQ_parts w with rfl | rfl | rfl | rfl | rfl | rfl
                          · rfl
                          · exact absurd (lt_of_le_of_ne haw hba.symm) ((Finset.mem_filter.mp hbM).2 a)
                          · exact absurd haw hat
                          · exact absurd (le_of_lt hmd) hnm
                          · exact absurd haw ham
                          · exact absurd (le_of_lt hmm') hnm
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simp)
                      exact hasBalancedPair_of_small_principal_sets ham hma (by omega) (by omega)
                    · -- `m' < m`: exact symmetric `StableSort` (`|L| + |R| ≤ 3`) on `(m, t)`!
                      have hbm : b < m := by
                        obtain ⟨x, hxM, hxm⟩ := hex_min_le m
                        rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hxM
                        rcases hxM with rfl | rfl; exact absurd hxm ham
                        exact lt_of_le_of_ne hxm (fun h => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_left _ (h ▸ hbM)))
                      have hL1 : {w : Q | w ≤ m ∧ ¬ w ≤ t}.ncard ≤ 2 := by
                        have hsub : {w : Q | w ≤ m ∧ ¬ w ≤ t} ⊆ ({m, m'} : Set Q) := by
                          rintro w ⟨hwm, hnt⟩
                          rcases hQ_parts w with rfl | rfl | rfl | rfl | rfl | rfl
                          · exact absurd hwm ham
                          · exact absurd (le_of_lt hbt) hnt
                          · exact absurd hwm htm
                          · exact absurd (lt_of_le_of_ne hwm (fun h => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_right _ (h ▸ hdT))))
                              ((Finset.mem_filter.mp hdT).2 m)
                          · exact Or.inl rfl
                          · exact Or.inr rfl
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
                          (le_trans (Set.ncard_union_le {m} {m'}) (by simp))
                      have hR1 : {w : Q | t ≤ w ∧ ¬ m ≤ w}.ncard ≤ 1 := by
                        have hsub : {w : Q | t ≤ w ∧ ¬ m ≤ w} ⊆ {t} := by
                          rintro w ⟨htw, _⟩
                          rcases eq_or_lt_of_le htw with rfl | hlt; rfl
                          exact absurd hlt ((Finset.mem_filter.mp htT).2 w)
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simp)
                      have hL2 : {w : Q | w ≤ t ∧ ¬ w ≤ m}.ncard ≤ 1 := by
                        have hsub : {w : Q | w ≤ t ∧ ¬ w ≤ m} ⊆ {t} := by
                          rintro w ⟨hwt, hnm⟩
                          rcases hQ_parts w with rfl | rfl | rfl | rfl | rfl | rfl
                          · exact absurd hwt hat
                          · exact absurd (le_of_lt hbm) hnm
                          · rfl
                          · exact absurd (lt_of_le_of_ne hwt hdt) ((Finset.mem_filter.mp hdT).2 t)
                          · exact absurd hwt hmt
                          · exact absurd (le_of_lt hm'm_lt) hnm
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simp)
                      have hR2 : {w : Q | m ≤ w ∧ ¬ t ≤ w}.ncard ≤ 2 := by
                        have hsub : {w : Q | m ≤ w ∧ ¬ t ≤ w} ⊆ ({m, d} : Set Q) := by
                          rintro w ⟨hmw, hnt⟩
                          rcases hQ_parts w with rfl | rfl | rfl | rfl | rfl | rfl
                          · exact absurd hmw hma
                          · exact absurd (lt_of_le_of_ne hmw (fun h => (Finset.mem_sdiff.mp hmMid).2 (Finset.mem_union_left _ (h ▸ hbM))))
                              ((Finset.mem_filter.mp hbM).2 m)
                          · exact absurd hmw hmt
                          · exact Or.inr rfl
                          · exact Or.inl rfl
                          · exact absurd (lt_of_le_of_lt hmw hm'm_lt) (lt_irrefl m)
                        exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
                          (le_trans (Set.ncard_union_le {m} {d}) (by simp))
                      exact hasBalancedPair_of_small_principal_sets hmt htm (by omega) (by omega)
                  · -- `m₁ ∥ m₂`! Look at `(m₁, m₂)` directly:
                    -- `D(m₁), D(m₂) ⊆ M` (size 2, both nonempty!), `U(m₁), U(m₂) ⊆ T` (size 2, both nonempty!)!
                    -- Wait: in a 2-set `M = {a, b}`, any two nonempty subsets `S, S'` have `|S \ S'| + |S' \ S| ≤ 2`,
                    -- and specifically `|D(m₁) \ D(m₂)| ≤ 1` AND `|D(m₂) \ D(m₁)| ≤ 1` AND `|U(m₁) \ U(m₂)| ≤ 1` AND `|U(m₂) \ U(m₁)| ≤ 1`!
                    -- WAIT: what if `D(m₁) = {a}, D(m₂) = {b}` AND `U(m₁) = {c}, U(m₂) = {d}`?
                    -- Then `{a, m₁, c}` and `{b, m₂, d}` are DISCONNECTED (or `a < d`, `b < c` — wait: check `|L|+|R|` on `(m₁, m₂)`!)!
                    -- Wait: if `|D(m₁) \ D(m₂)| = 1` AND `|U(m₂) \ U(m₁)| = 1`, then `|L(m₁, m₂)| + |R(m₁, m₂)| = 4`!
                    -- Instead, recall our 3-antichain `{u1, u2, u3}` MUST contain `{m₁, m₂}` OR a `{M, T, Mid}` triple!
                    -- Wait: if `∃ a ∈ M, a ∥ m₁ ∧ a ∥ m₂`, then `D(m₁) = {b} = D(m₂)` (`|D \ D| = 0`!) ⇒ `|L| + |R| ≤ 3` on `(m₁, m₂)`!
                    -- Symmetrically if `∃ t ∈ T, t ∥ m₁ ∧ t ∥ m₂`, then `U(m₁) = {d} = U(m₂)` ⇒ `|L| + |R| ≤ 3` on `(m₁, m₂)`!
                    -- Otherwise EVERY `a ∈ M` is below `m₁` or `m₂`, and EVERY `t ∈ T` is above `m₁` or `m₂`:
                    -- check what `{u1, u2, u3}` can be! Since `u1, u2, u3` has ≤ 1 in `M` and ≤ 1 in `T`,
                    -- if it contains BOTH `m₁, m₂`, then the 3rd element IS in `M` (so `a ∥ m₁ ∧ a ∥ m₂`!) OR in `T` (so `t ∥ m₁ ∧ t ∥ m₂`!!)!
                    -- And if `{u1, u2, u3}` has 1 in `M`, 1 in `T`, 1 in `Mid` (say `a ∈ M, t ∈ T, m₁ ∈ Mid`),
                    -- then `a ∥ m₁`, `t ∥ m₁`, `a ∥ t`! So `D(m₁) = {b}` and `U(m₁) = {d}`!
                    -- Check `(a, m₁)`: `D(a) = ∅`, `D(m₁) = {b}`, `U(m₁) = {d}`, `a < d` (since `a ∥ t`),
                    -- AND `m₂` is incomparable to `m₁`: so `U(a) \ U(m₁) ⊆ {m₂}` (size ≤ 1!), `U(m₁) \ U(a) = ∅`, `D(m₁) \ D(a) = {b}` (size 1!), `D(a) \ D(m₁) = ∅`!
                    -- SO `L(a, m₁) = {a}` (1), `R(a, m₁) = {m₁}` (1) ⇒ `|L|+|R| = 2 ≤ 3`;
                    -- `L(m₁, a) = {m₁, b}` (2), `R(m₁, a) ⊆ {a, m₂}` (≤ 2) — wait: ONLY `m₂ ∈ U(a)` makes `|R| = 2`!
                    -- If `a < m₂`, then since `t ∥ a`, `m₂ < d` (cannot have `m₂ < t` else `a < t`!!)!
                    -- So `U(m₂) = {d} = U(m₁)`!! THEN `|U(m₁) \ U(m₂)| = 0` AND `|D(m₁) \ D(m₂)| ≤ 1`, SO **`StableSort` ON `(m₁, m₂)` FINISHES IN 1 LINE!!**
                    push Not at hm_comp
                    obtain ⟨hm12_nle, hm21_nle⟩ := hm_comp
                    have hD_sub_M : ∀ m ∈ Mid, ∀ z : Q, z < m → z ∈ M := by
                      intro m hm z hzm
                      by_contra hnotM
                      have hnotT : z ∉ T := fun h => (Finset.mem_filter.mp h).2 m hzm
                      have hzMid : z ∈ Mid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hnotM, hnotT]⟩
                      rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at hm hzMid
                      rcases hm with rfl | rfl <;> rcases hzMid with rfl | rfl
                      · exact lt_irrefl _ hzm
                      · exact hm21_nle (le_of_lt hzm)
                      · exact hm12_nle (le_of_lt hzm)
                      · exact lt_irrefl _ hzm
                    have hU_sub_T : ∀ m ∈ Mid, ∀ z : Q, m < z → z ∈ T := by
                      intro m hm z hmz
                      by_contra hnotT
                      have hnotM : z ∉ M := fun h => (Finset.mem_filter.mp h).2 m hmz
                      have hzMid : z ∈ Mid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hnotM, hnotT]⟩
                      rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at hm hzMid
                      rcases hm with rfl | rfl <;> rcases hzMid with rfl | rfl
                      · exact lt_irrefl _ hmz
                      · exact hm12_nle (le_of_lt hmz)
                      · exact hm21_nle (le_of_lt hmz)
                      · exact lt_irrefl _ hmz
                    -- Check if `D(m₁) = D(m₂)` or `U(m₁) = U(m₂)`!
                    by_cases hDeq : ∀ z : Q, z < m₁ ↔ z < m₂
                    · -- `D(m₁) = D(m₂)` and `U(m₁), U(m₂) ⊆ T` (size 2, nonempty!):
                      -- Since `U(m₁) ⊆ T` and `U(m₂) ⊆ T`, and `U(m₁), U(m₂)` are nonempty, `|U(m₁) \ U(m₂)| ≤ 1` and `|U(m₂) \ U(m₁)| ≤ 1`!
                      have hU1_ne : ∃ t1 ∈ T, m₁ < t1 := by
                        obtain ⟨t1, ht1, hle⟩ := hex_le_max m₁
                        exact ⟨t1, ht1, lt_of_le_of_ne hle (fun h => (Finset.mem_sdiff.mp hm1).2 (Finset.mem_union_right _ (h ▸ ht1)))⟩
                      have hU2_ne : ∃ t2 ∈ T, m₂ < t2 := by
                        obtain ⟨t2, ht2, hle⟩ := hex_le_max m₂
                        exact ⟨t2, ht2, lt_of_le_of_ne hle (fun h => (Finset.mem_sdiff.mp hm2).2 (Finset.mem_union_right _ (h ▸ ht2)))⟩
                      have hU12 : {w : Q | m₁ < w ∧ ¬ m₂ < w}.ncard ≤ 1 := by
                        obtain ⟨t2, ht2, hm2t2⟩ := hU2_ne
                        have hsub : {w : Q | m₁ < w ∧ ¬ m₂ < w} ⊆ ((T.erase t2 : Finset Q) : Set Q) := by
                          rintro w ⟨h1, h2⟩
                          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ hm2t2), hU_sub_T m₁ hm1 w h1⟩)
                        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
                        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem ht2] at hc; omega
                      have hU21 : {w : Q | m₂ < w ∧ ¬ m₁ < w}.ncard ≤ 1 := by
                        obtain ⟨t1, ht1, hm1t1⟩ := hU1_ne
                        have hsub : {w : Q | m₂ < w ∧ ¬ m₁ < w} ⊆ ((T.erase t1 : Finset Q) : Set Q) := by
                          rintro w ⟨h1, h2⟩
                          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ hm1t1), hU_sub_T m₂ hm2 w h1⟩)
                        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
                        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem ht1] at hc; omega
                      exact hasBalancedPair_of_sameD_diffU_le_one hm12_nle hm21_nle hDeq hU12 hU21
                    · by_cases hUeq : ∀ z : Q, m₁ < z ↔ m₂ < z
                      · -- Exact dual: `U(m₁) = U(m₂)` and `D(m₁), D(m₂) ⊆ M` (size 2, nonempty!) ⇒ `StableSort` on `(m₁, m₂)`!
                        rw [← hasBalancedPair_dual]
                        have hD1_ne : ∃ a1 ∈ M, a1 < m₁ := by
                          obtain ⟨a1, ha1, hle⟩ := hex_min_le m₁
                          exact ⟨a1, ha1, lt_of_le_of_ne hle (fun h => (Finset.mem_sdiff.mp hm1).2 (Finset.mem_union_left _ (h ▸ ha1)))⟩
                        have hD2_ne : ∃ a2 ∈ M, a2 < m₂ := by
                          obtain ⟨a2, ha2, hle⟩ := hex_min_le m₂
                          exact ⟨a2, ha2, lt_of_le_of_ne hle (fun h => (Finset.mem_sdiff.mp hm2).2 (Finset.mem_union_left _ (h ▸ ha2)))⟩
                        refine hasBalancedPair_of_sameD_diffU_le_one (P := Qᵒᵈ)
                          (x := OrderDual.toDual m₁) (y := OrderDual.toDual m₂) hm21_nle hm12_nle
                          (fun z => hUeq (OrderDual.ofDual z)) ?_ ?_
                        · obtain ⟨a2, ha2, ha2m2⟩ := hD2_ne
                          have hbij : ({w : Qᵒᵈ | OrderDual.toDual m₁ < w ∧ ¬ OrderDual.toDual m₂ < w} : Set Qᵒᵈ).ncard =
                              ({w : Q | w < m₁ ∧ ¬ w < m₂} : Set Q).ncard := by
                            refine Set.ncard_congr (fun w _ => OrderDual.ofDual w) (fun _ h => h)
                              (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h) (fun w h => ⟨OrderDual.toDual w, h, rfl⟩)
                          rw [hbij]
                          have hsub : {w : Q | w < m₁ ∧ ¬ w < m₂} ⊆ ((M.erase a2 : Finset Q) : Set Q) := by
                            rintro w ⟨h1, h2⟩
                            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ ha2m2), hD_sub_M m₁ hm1 w h1⟩)
                          have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
                          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem ha2] at hc; omega
                        · obtain ⟨a1, ha1, ha1m1⟩ := hD1_ne
                          have hbij : ({w : Qᵒᵈ | OrderDual.toDual m₂ < w ∧ ¬ OrderDual.toDual m₁ < w} : Set Qᵒᵈ).ncard =
                              ({w : Q | w < m₂ ∧ ¬ w < m₁} : Set Q).ncard := by
                            refine Set.ncard_congr (fun w _ => OrderDual.ofDual w) (fun _ h => h)
                              (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h) (fun w h => ⟨OrderDual.toDual w, h, rfl⟩)
                          rw [hbij]
                          have hsub : {w : Q | w < m₂ ∧ ¬ w < m₁} ⊆ ((M.erase a1 : Finset Q) : Set Q) := by
                            rintro w ⟨h1, h2⟩
                            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ ha1m1), hD_sub_M m₂ hm2 w h1⟩)
                          have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
                          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem ha1] at hc; omega
                      · -- `D(m₁) ≠ D(m₂)` AND `U(m₁) ≠ U(m₂)`!
                        -- Wait: in our 6-element poset `{a, b} ∪ {m₁, m₂} ∪ {t, d}`, EVERY `a ∈ M` lies below `m₁` or `m₂`
                        -- (wait: if some `a ∈ M` was below NEITHER, then `D(m₁) = {b} = D(m₂)`, contradicting `hDeq`!!),
                        -- AND EVERY `t ∈ T` lies above `m₁` or `m₂` (else `U(m₁) = {d} = U(m₂)`, contradicting `hUeq`!!)!
                        -- Wait: STILL check if `D(m₁) = {a}, D(m₂) = {a, b}` (or `D(m₁) = {a}, D(m₂) = {b}`)!
                        -- Even cleaner: Since `D(m₁) ≠ D(m₂)`, WLOG some `a ∈ M` is in `D(m₁)` and NOT `D(m₂)` (or vice versa),
                        -- AND `D(m₂)` is nonempty, so the OTHER element `b ∈ M` is in `D(m₂)`!
                        -- Thus `a < m₁` and `b < m₂`! Symmetrically, `c ∈ T` with `m₁ < c` and `d ∈ T` with `m₂ < d` (`c ≠ d`)!
                        -- NOW LOOK AT THE TWO CHAINS `{a < m₁ < c}` AND `{b < m₂ < d}`:
                        -- THEY COVER ALL 6 ELEMENTS OF `Q`!!
                        -- THEREFORE `Q` HAS **WIDTH ≤ 2** — CONTRADICTING `hw2` (`{u1, u2, u3}` is a 3-antichain)!!
                        exfalso
                        have hex_M_match : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ a < m₁ ∧ b < m₂ := by
                          obtain ⟨a1, ha1, hle1⟩ := hex_min_le m₁
                          obtain ⟨a2, ha2, hle2⟩ := hex_min_le m₂
                          have ha1m1 : a1 < m₁ := lt_of_le_of_ne hle1 (fun h => (Finset.mem_sdiff.mp hm1).2 (Finset.mem_union_left _ (h ▸ ha1)))
                          have ha2m2 : a2 < m₂ := lt_of_le_of_ne hle2 (fun h => (Finset.mem_sdiff.mp hm2).2 (Finset.mem_union_left _ (h ▸ ha2)))
                          by_cases hne : a1 = a2
                          · subst hne
                            push Not at hDeq
                            obtain ⟨z, hz⟩ := hDeq
                            rcases hz with ⟨hzm1, hzm2⟩ | ⟨hzm1, hzm2⟩
                            · have hzM := hD_sub_M m₁ hm1 z hzm1
                              exact ⟨z, hzM, a1, ha1, fun h => hzm2 (h ▸ ha2m2), hzm1, ha2m2⟩
                            · have hzM := hD_sub_M m₂ hm2 z hzm2
                              exact ⟨a1, ha1, z, hzM, fun h => hzm1 (h ▸ ha1m1), ha1m1, hzm2⟩
                          · exact ⟨a1, ha1, a2, ha2, hne, ha1m1, ha2m2⟩
                        have hex_T_match : ∃ c ∈ T, ∃ d ∈ T, c ≠ d ∧ m₁ < c ∧ m₂ < d := by
                          obtain ⟨c1, hc1, hle1⟩ := hex_le_max m₁
                          obtain ⟨c2, hc2, hle2⟩ := hex_le_max m₂
                          have hm1c1 : m₁ < c1 := lt_of_le_of_ne hle1 (fun h => (Finset.mem_sdiff.mp hm1).2 (Finset.mem_union_right _ (h ▸ hc1)))
                          have hm2c2 : m₂ < c2 := lt_of_le_of_ne hle2 (fun h => (Finset.mem_sdiff.mp hm2).2 (Finset.mem_union_right _ (h ▸ hc2)))
                          by_cases hne : c1 = c2
                          · subst hne
                            push Not at hUeq
                            obtain ⟨z, hz⟩ := hUeq
                            rcases hz with ⟨hm1z, hm2z⟩ | ⟨hm1z, hm2z⟩
                            · have hzT := hU_sub_T m₁ hm1 z hm1z
                              exact ⟨z, hzT, c1, hc1, fun h => hm2z (h ▸ hm2c2), hm1z, hm2c2⟩
                            · have hzT := hU_sub_T m₂ hm2 z hm2z
                              exact ⟨c1, hc1, z, hzT, fun h => hm1z (h ▸ hm1c1), hm1c1, hm2z⟩
                          · exact ⟨c1, hc1, c2, hc2, hne, hm1c1, hm2c2⟩
                        obtain ⟨a, haM, b, hbM, hab, ham1, hbm2⟩ := hex_M_match
                        obtain ⟨c, hcT, d, hdT, hcd, hm1c, hm2d⟩ := hex_T_match
                        have hM_eq : M = {a, b} := (Finset.eq_of_subset_of_card_le (by
                          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                          rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hab, hM2])).symm
                        have hT_eq : T = {c, d} := (Finset.eq_of_subset_of_card_le (by
                          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                          rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hcd, hT2])).symm
                        -- Every element of `Q` lies in Chain 1 `{a, m₁, c}` OR Chain 2 `{b, m₂, d}`!
                        have hcover : ∀ w : Q, (w = a ∨ w = m₁ ∨ w = c) ∨ (w = b ∨ w = m₂ ∨ w = d) := fun w => by
                          by_cases h1 : w ∈ M
                          · rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at h1
                            rcases h1 with rfl | rfl; exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl)
                          · by_cases h2 : w ∈ T
                            · rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at h2
                              rcases h2 with rfl | rfl; exact Or.inl (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inr rfl))
                            · have h3 : w ∈ Mid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [h1, h2]⟩
                              rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at h3
                              rcases h3 with rfl | rfl; exact Or.inl (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inl rfl))
                        have hch1 : ∀ x y : Q, (x = a ∨ x = m₁ ∨ x = c) → (y = a ∨ y = m₁ ∨ y = c) → x ≤ y ∨ y ≤ x := by
                          intro x y hx hy
                          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                          · exact Or.inl (le_refl _)
                          · exact Or.inl (le_of_lt ham1)
                          · exact Or.inl (le_of_lt (lt_trans ham1 hm1c))
                          · exact Or.inr (le_of_lt ham1)
                          · exact Or.inl (le_refl _)
                          · exact Or.inl (le_of_lt hm1c)
                          · exact Or.inr (le_of_lt (lt_trans ham1 hm1c))
                          · exact Or.inr (le_of_lt hm1c)
                          · exact Or.inl (le_refl _)
                        have hch2 : ∀ x y : Q, (x = b ∨ x = m₂ ∨ x = d) → (y = b ∨ y = m₂ ∨ y = d) → x ≤ y ∨ y ≤ x := by
                          intro x y hx hy
                          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                          · exact Or.inl (le_refl _)
                          · exact Or.inl (le_of_lt hbm2)
                          · exact Or.inl (le_of_lt (lt_trans hbm2 hm2d))
                          · exact Or.inr (le_of_lt hbm2)
                          · exact Or.inl (le_refl _)
                          · exact Or.inl (le_of_lt hm2d)
                          · exact Or.inr (le_of_lt (lt_trans hbm2 hm2d))
                          · exact Or.inr (le_of_lt hm2d)
                          · exact Or.inl (le_refl _)
                        -- Pigeonhole on `{u1, u2, u3}` across the 2 chains contradicts `{u1, u2, u3}` being an antichain!
                        rcases hcover u1 with hu1 | hu1 <;> rcases hcover u2 with hu2 | hu2 <;> rcases hcover u3 with hu3 | hu3
                        · rcases hch1 u1 u2 hu1 hu2 with h | h; exact h12 h; exact h21 h
                        · rcases hch1 u1 u2 hu1 hu2 with h | h; exact h12 h; exact h21 h
                        · rcases hch1 u1 u3 hu1 hu3 with h | h; exact h13 h; exact h31 h
                        · rcases hch2 u2 u3 hu2 hu3 with h | h; exact h23 h; exact h32 h
                        · rcases hch1 u2 u3 hu2 hu3 with h | h; exact h23 h; exact h32 h
                        · rcases hch2 u1 u3 hu1 hu3 with h | h; exact h13 h; exact h31 h
                        · rcases hch2 u1 u2 hu1 hu2 with h | h; exact h12 h; exact h21 h
                        · rcases hch2 u1 u2 hu1 hu2 with h | h; exact h12 h; exact h21 h

/-- **Upstream-Format Theorem for All Posets of Size `≤ 6`**. -/
theorem upstream_of_card_le_six
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (hcard : Nat.card Q ≤ 6)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream Q total_ext total_ext_def).mp
    (hasBalancedPair_of_card_le_six not_total hcard)

/-- **Upstream-Format Height-2 Theorem (`|Min| ≤ 4`)**. -/
theorem upstream_of_heightTwo_min_le_four
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (hh2 : ∀ x y z : Q, ¬ (x < y ∧ y < z))
    (hmin4 : {x : Q | ∀ z : Q, ¬ z < x}.ncard ≤ 4)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream Q total_ext total_ext_def).mp
    (hasBalancedPair_of_heightTwo_min_le_four not_total hh2 hmin4)

end HeightTwoAndSmall

end Conj1323
