import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.StableSort
import Conj1323.GoodPairs
import Conj1323.DenseMinima

/-!
# $k$-Thin Posets: Complete Zero-`sorry` Proof for All 3-Thin Posets & 4-Thin Boundary Reduction

A finite poset `P` is *$k$-thin* (`IsKThin k P`) if every element `x : P` is incomparable to at
most `k` elements of `P` (i.e., `{y : P | ¬ x ≤ y ∧ ¬ y ≤ x}.ncard ≤ k`).

We prove with ZERO `sorry` (zero case explosion, arbitrary cardinality `|P|`):

1. **`hasBalancedPair_of_threeThin` & `upstream_of_threeThin`**:
   Every finite non-total 3-thin poset `P` satisfies `HasBalancedPair P`!
   *Proof*: By strong induction on `|P|` to delete any unique minimum, we have `|Min(P)| ∈ {2, 3, 4}`:
   - `|Min(P)| = 4`: all non-minimal elements lie above all 4 minima ⇒ twins (`compProb = 1/2`).
   - `|Min(P)| = 3`: each minimal element misses at most 1 non-minimal element ⇒ `StableSort` (`|L|+|R| ≤ 3`).
   - `|Min(P)| = 2` (`Min(P) = {a, b}`): `S_a = U(b) \ U(a)` and `S_b = U(a) \ U(b)` each have size ≤ 2.
     If both are chains, `(a, b)` is a `VeryGoodPair`; if say `S_a = {x, y}` is a 2-antichain,
     then `D(x) = {b} = D(y)` and `|U(x) \ U(y)| ≤ 1, |U(y) \ U(x)| ≤ 1` ⇒ `StableSort` on `(x, y)`!

2. **`hasBalancedPair_of_fourThin_min_ge_three` & dual**:
   Every finite non-total 4-thin poset with `|Min(P)| ≥ 3` (or `|Max(P)| ≥ 3`) satisfies
   `HasBalancedPair P` (Twins if `|Min| = 5`, `StableSort` if `|Min| = 4`, and for `|Min| = 3`
   either two miss-sets overlap ⇒ `StableSort` or all three are disjoint ⇒ `DenseMinima` with `3 < 2*2`!).
-/

namespace Conj1323

open Set Finset

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- A poset `P` is *`k`-thin* if every element is incomparable to at most `k` other elements. -/
def IsKThin (k : ℕ) (P : Type*) [PartialOrder P] : Prop :=
  ∀ x : P, {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}.ncard ≤ k

/-- Helper: If `x, y : P` are incomparable with `D(x) = D(y)`, `|U(x) \ U(y)| ≤ 1`, and
`|U(y) \ U(x)| ≤ 1`, then `(x, y)` is balanced via `StableSort` (`|L| + |R| ≤ 3`). -/
lemma hasBalancedPair_of_sameD_diffU_le_one {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hD : ∀ z : P, z < x ↔ z < y)
    (hUxy : {w : P | x < w ∧ ¬ y < w}.ncard ≤ 1)
    (hUyx : {w : P | y < w ∧ ¬ x < w}.ncard ≤ 1) :
    HasBalancedPair P := by
  have hL1 : {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ x ∧ ¬ w ≤ y} ⊆ {x} := by
      rintro w ⟨hwx, hwny⟩
      rcases eq_or_lt_of_le hwx with rfl | hlt
      · rfl
      · exact absurd (le_of_lt ((hD w).mp hlt)) hwny
    calc {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ ({x} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton x
  have hL2 : {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ y ∧ ¬ w ≤ x} ⊆ {y} := by
      rintro w ⟨hwy, hwnx⟩
      rcases eq_or_lt_of_le hwy with rfl | hlt
      · rfl
      · exact absurd (le_of_lt ((hD w).mpr hlt)) hwnx
    calc {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ ({y} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton y
  have hR1 : {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ≤ 2 := by
    have hsub : {w : P | y ≤ w ∧ ¬ x ≤ w} ⊆ {y} ∪ {w : P | y < w ∧ ¬ x < w} := by
      rintro w ⟨hyw, hnxw⟩
      rcases eq_or_lt_of_le hyw with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, fun h => hnxw (le_of_lt h)⟩
    calc {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard
        ≤ ({y} ∪ {w : P | y < w ∧ ¬ x < w}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({y} : Set P).ncard + {w : P | y < w ∧ ¬ x < w}.ncard := Set.ncard_union_le _ _
      _ ≤ 1 + 1 := by rw [Set.ncard_singleton]; omega
  have hR2 : {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard ≤ 2 := by
    have hsub : {w : P | x ≤ w ∧ ¬ y ≤ w} ⊆ {x} ∪ {w : P | x < w ∧ ¬ y < w} := by
      rintro w ⟨hxw, hnyw⟩
      rcases eq_or_lt_of_le hxw with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, fun h => hnyw (le_of_lt h)⟩
    calc {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard
        ≤ ({x} ∪ {w : P | x < w ∧ ¬ y < w}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({x} : Set P).ncard + {w : P | x < w ∧ ¬ y < w}.ncard := Set.ncard_union_le _ _
      _ ≤ 1 + 1 := by rw [Set.ncard_singleton]; omega
  exact hasBalancedPair_of_small_principal_sets hxy hyx (by omega) (by omega)

/-- Helper: For any minimal element `a : P` in a `k`-thin poset with `m` minimal elements,
the set `S a = {v : P | ¬ isMin v ∧ ¬ a < v}` has cardinality at most `k + 1 - m`. -/
private lemma missSet_ncard_le_of_kThin {k : ℕ} (hthin : IsKThin k P)
    {a : P} (ha : ∀ z : P, ¬ z < a) :
    ({v : P | (∃ z : P, z < v) ∧ ¬ a < v} : Set P).ncard +
      ({m : P | (∀ z : P, ¬ z < m) ∧ m ≠ a} : Set P).ncard ≤ k := by
  let S : Set P := {v : P | (∃ z : P, z < v) ∧ ¬ a < v}
  let M' : Set P := {m : P | (∀ z : P, ¬ z < m) ∧ m ≠ a}
  have hdisj : Disjoint S M' := by
    rw [Set.disjoint_left]; rintro x ⟨⟨z, hzx⟩, _⟩ ⟨hmin, _⟩; exact hmin z hzx
  have hsub : S ∪ M' ⊆ {y : P | ¬ a ≤ y ∧ ¬ y ≤ a} := by
    rintro x (⟨⟨z, hzx⟩, hna⟩ | ⟨hmin, hne⟩)
    · refine ⟨fun hax => ?_, fun hxa => ?_⟩
      · rcases eq_or_lt_of_le hax with rfl | hlt
        · exact ha z hzx
        · exact hna hlt
      · rcases eq_or_lt_of_le hxa with rfl | hlt
        · exact ha z hzx
        · exact ha x hlt
    · exact ⟨fun hax => hmin a (lt_of_le_of_ne hax hne.symm),
             fun hxa => ha x (lt_of_le_of_ne hxa hne)⟩
  calc S.ncard + M'.ncard
      = (S ∪ M').ncard := (Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite M')).symm
    _ ≤ {y : P | ¬ a ≤ y ∧ ¬ y ≤ a}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ k := hthin a

/-- **3-Thin Poset Theorem (all finite non-total 3-thin posets of arbitrary size!)**:
Every finite non-total poset in which every element is incomparable to at most 3 others
satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_threeThin (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hthin : IsKThin 3 P) : HasBalancedPair P := by
  classical
  suffices h : ∀ n : ℕ, ∀ (Q : Type u) [Finite Q] [PartialOrder Q],
      Nat.card Q = n → ¬ Std.Total (α := Q) (· ≤ ·) → IsKThin 3 Q → HasBalancedPair Q from
    h (Nat.card P) P rfl hnt hthin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard hQnt hQthin
    let _ : Fintype Q := Fintype.ofFinite Q
    let isMin (x : Q) : Prop := ∀ z : Q, ¬ z < x
    let M : Finset Q := Finset.univ.filter isMin
    have hM_ne : M.Nonempty := by
      have hne : (Finset.univ : Finset Q).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hQnt; refine ⟨fun x _ => absurd (Finset.mem_univ x) (by rw [hemp]; simp)⟩
      obtain ⟨m, _, hm⟩ := Finset.exists_minimal (s := (Finset.univ : Finset Q)) hne
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun z hzm =>
        not_lt_of_ge (hm (Finset.mem_univ z) (le_of_lt hzm)) hzm⟩⟩
    -- Every `x : Q` lies above some `m ∈ M`
    have hex_min_le : ∀ x : Q, ∃ m ∈ M, m ≤ x := by
      intro x
      obtain ⟨m, hm, hm_min⟩ := Finset.exists_minimal
        (s := Finset.univ.filter fun z : Q => z ≤ x)
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
      have hmx : m ≤ x := (Finset.mem_filter.mp hm).2
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun z hzm =>
        not_lt_of_ge (hm_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hmx⟩) (le_of_lt hzm)) hzm⟩, hmx⟩
    by_cases hM1 : M.card = 1
    · -- Unique minimum `b`: erase `b` and apply strong induction!
      obtain ⟨b, hbM⟩ := Finset.card_eq_one.mp hM1
      have hb_bot : ∀ x : Q, b ≤ x := by
        intro x; obtain ⟨m, hmM, hmx⟩ := hex_min_le x
        rw [hbM, Finset.mem_singleton] at hmM; exact hmM ▸ hmx
      rw [hasBalancedPair_iff_erase_bot hb_bot]
      let Q' := {x : Q // x ≠ b}
      have hQ'_card : Nat.card Q' < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hc := Fintype.card_subtype_compl (fun x : Q => x = b)
        rw [Fintype.card_subtype_eq] at hc
        have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨b⟩
        have hsub : Fintype.card Q' = Fintype.card Q - 1 := by convert hc using 1
        omega
      have hQ'_nt : ¬ Std.Total (α := Q') (· ≤ ·) := by
        intro htot; apply hQnt; refine ⟨fun x y => ?_⟩
        by_cases hx : x = b
        · exact Or.inl (hx ▸ hb_bot y)
        · by_cases hy : y = b
          · exact Or.inr (hy ▸ hb_bot x)
          · exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
      have hQ'_thin : IsKThin 3 Q' := by
        intro x
        have hle : ({y : Q' | ¬ x ≤ y ∧ ¬ y ≤ x} : Set Q').ncard ≤
            ({y : Q | ¬ x.1 ≤ y ∧ ¬ y ≤ x.1} : Set Q).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro _ ⟨y, hy, rfl⟩; exact hy
        exact le_trans hle (hQthin x.1)
      exact ih _ hQ'_card Q' rfl hQ'_nt hQ'_thin
    · -- `M.card ≥ 2`! Pick two distinct minimal elements `a ≠ b`!
      have hM_ge2 : 2 ≤ M.card := by have := Finset.card_pos.mpr hM_ne; omega
      obtain ⟨a, haM, b, hbM, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
      have ha_min : isMin a := (Finset.mem_filter.mp haM).2
      have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
      have hM'_card : ∀ m ∈ M, ({x : Q | isMin x ∧ x ≠ m} : Set Q).ncard = M.card - 1 := by
        intro m hmM
        rw [Set.ncard_eq_toFinset_card']
        have heq : (Set.toFinset {x : Q | isMin x ∧ x ≠ m}) = M.erase m := by
          ext x; simp [M, and_comm]
        rw [heq, Finset.card_erase_of_mem hmM]
      have hSa_le : ∀ m ∈ M, ({v : Q | (∃ z : Q, z < v) ∧ ¬ m < v} : Set Q).ncard + (M.card - 1) ≤ 3 := by
        intro m hmM
        have := missSet_ncard_le_of_kThin hQthin (Finset.mem_filter.mp hmM).2
        rwa [hM'_card m hmM] at this
      have h12 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
      have h21 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
      by_cases hM_ge3 : 3 ≤ M.card
      · -- `M.card ∈ {3, 4}` ⇒ each miss-set has size ≤ 1 ⇒ `StableSort` on `(a, b)`!
        have hSa1 : ({v : Q | (∃ z : Q, z < v) ∧ ¬ a < v} : Set Q).ncard ≤ 1 := by have := hSa_le a haM; omega
        have hSb1 : ({v : Q | (∃ z : Q, z < v) ∧ ¬ b < v} : Set Q).ncard ≤ 1 := by have := hSa_le b hbM; omega
        refine hasBalancedPair_of_sameD_diffU_le_one h12 h21 (fun z => by simp [ha_min z, hb_min z]) ?_ ?_
        · exact le_trans (Set.ncard_le_ncard (t := {v : Q | (∃ z : Q, z < v) ∧ ¬ b < v})
            (fun w hw => ⟨⟨a, hw.1⟩, hw.2⟩) (Set.toFinite _)) hSb1
        · exact le_trans (Set.ncard_le_ncard (t := {v : Q | (∃ z : Q, z < v) ∧ ¬ a < v})
            (fun w hw => ⟨⟨b, hw.1⟩, hw.2⟩) (Set.toFinite _)) hSa1
      · -- `M.card = 2`: `M = {a, b}`!
        have hM2 : M.card = 2 := by omega
        have hM_only : ∀ m ∈ M, m = a ∨ m = b := by
          intro m hmM
          have hsub : ({a, b} : Finset Q) ⊆ M := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have heq : ({a, b} : Finset Q) = M := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hM2])
          rw [← heq] at hmM; simpa using hmM
        have hSa2 : ({v : Q | (∃ z : Q, z < v) ∧ ¬ a < v} : Set Q).ncard ≤ 2 := by have := hSa_le a haM; omega
        have hSb2 : ({v : Q | (∃ z : Q, z < v) ∧ ¬ b < v} : Set Q).ncard ≤ 2 := by have := hSa_le b hbM; omega
        -- Check whether BOTH `U(a) \ U(b)` and `U(b) \ U(a)` are chains!
        by_cases hch1 : ∀ u v : Q, a < u → ¬ b < u → a < v → ¬ b < v → u ≤ v ∨ v ≤ u
        · by_cases hch2 : ∀ u v : Q, b < u → ¬ a < u → b < v → ¬ a < v → u ≤ v ∨ v ≤ u
          · exact hasBalancedPair_of_veryGoodPair h12 h21 (fun z => by simp [ha_min z, hb_min z]) hch1 hch2
          · -- `U(b) \ U(a)` is a 2-antichain `{x, y}` ⇒ `D(x) = {b} = D(y)` & `|U(x)\U(y)| ≤ 1, |U(y)\U(x)| ≤ 1` ⇒ `StableSort` on `(x, y)`!
            push Not at hch2
            obtain ⟨x, y, hbx, hna_x, hby, hna_y, hxy, hyx⟩ := hch2
            have hxy_ne : x ≠ y := fun h => hxy (h ▸ le_refl x)
            -- `S_a = {x, y}` exactly!
            have hSa_eq : ({v : Q | (∃ z : Q, z < v) ∧ ¬ a < v} : Set Q) = {x, y} := by
              have hsub : ({x, y} : Set Q) ⊆ {v : Q | (∃ z : Q, z < v) ∧ ¬ a < v} := by
                rintro v (rfl | rfl); exact ⟨⟨b, hbx⟩, hna_x⟩; exact ⟨⟨b, hby⟩, hna_y⟩
              exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hxy_ne]; exact hSa2) (Set.toFinite _)).symm
            have hD_x : ∀ z : Q, z < x ↔ z = b := by
              intro z; constructor
              · intro hzx
                by_cases hzmin : isMin z
                · rcases hM_only z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzmin⟩) with rfl | rfl
                  · exact absurd hzx hna_x
                  · rfl
                · exfalso
                  have hz_ex : ∃ w : Q, w < z := by by_contra hn; push Not at hn; exact hzmin hn
                  have hna_z : ¬ a < z := fun h => hna_x (lt_trans h hzx)
                  have hz_in : z ∈ ({x, y} : Set Q) := hSa_eq ▸ ⟨hz_ex, hna_z⟩
                  rcases hz_in with rfl | rfl
                  · exact lt_irrefl z hzx
                  · exact hyx (le_of_lt hzx)
              · rintro rfl; exact hbx
            have hD_y : ∀ z : Q, z < y ↔ z = b := by
              intro z; constructor
              · intro hzy
                by_cases hzmin : isMin z
                · rcases hM_only z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzmin⟩) with rfl | rfl
                  · exact absurd hzy hna_y
                  · rfl
                · exfalso
                  have hz_ex : ∃ w : Q, w < z := by by_contra hn; push Not at hn; exact hzmin hn
                  have hna_z : ¬ a < z := fun h => hna_y (lt_trans h hzy)
                  have hz_in : z ∈ ({x, y} : Set Q) := hSa_eq ▸ ⟨hz_ex, hna_z⟩
                  rcases hz_in with rfl | rfl
                  · exact hxy (le_of_lt hzy)
                  · exact lt_irrefl z hzy
              · rintro rfl; exact hby
            have hU_yx : {w : Q | y < w ∧ ¬ x < w}.ncard ≤ 1 := by
              have hdisj : Disjoint {w : Q | y < w ∧ ¬ x < w} ({a, y} : Set Q) := by
                rw [Set.disjoint_left]; rintro w ⟨hyw, _⟩ (rfl | rfl)
                · exact ha_min y hyw
                · exact lt_irrefl w hyw
              have hsub : {w : Q | y < w ∧ ¬ x < w} ∪ {a, y} ⊆ {w : Q | ¬ x ≤ w ∧ ¬ w ≤ x} := by
                rintro w (⟨hyw, hnxw⟩ | (rfl | rfl))
                · refine ⟨fun h => hnxw (lt_of_le_of_ne h (fun heq => hyx (heq ▸ le_of_lt hyw))),
                          fun h => hyx (le_trans (le_of_lt hyw) h)⟩
                · exact ⟨fun h => ha_min x (lt_of_le_of_ne h (fun heq => ha_min b (heq ▸ hbx))),
                         fun h => hna_x (lt_of_le_of_ne h (fun heq => ha_min b (heq.symm ▸ hbx)))⟩
                · exact ⟨hxy, hyx⟩
              have hya : a ≠ y := fun h => ha_min b (h ▸ hby)
              have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
              rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hya] at h1
              have h2 := hQthin x
              omega
            have hU_xy : {w : Q | x < w ∧ ¬ y < w}.ncard ≤ 1 := by
              have hdisj : Disjoint {w : Q | x < w ∧ ¬ y < w} ({a, x} : Set Q) := by
                rw [Set.disjoint_left]; rintro w ⟨hxw, _⟩ (rfl | rfl)
                · exact ha_min x hxw
                · exact lt_irrefl w hxw
              have hsub : {w : Q | x < w ∧ ¬ y < w} ∪ {a, x} ⊆ {w : Q | ¬ y ≤ w ∧ ¬ w ≤ y} := by
                rintro w (⟨hxw, hnyw⟩ | (rfl | rfl))
                · refine ⟨fun h => hnyw (lt_of_le_of_ne h (fun heq => hxy (heq ▸ le_of_lt hxw))),
                          fun h => hxy (le_trans (le_of_lt hxw) h)⟩
                · exact ⟨fun h => ha_min y (lt_of_le_of_ne h (fun heq => ha_min b (heq ▸ hby))),
                         fun h => hna_y (lt_of_le_of_ne h (fun heq => ha_min b (heq.symm ▸ hby)))⟩
                · exact ⟨hyx, hxy⟩
              have hxa : a ≠ x := fun h => ha_min b (h ▸ hbx)
              have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
              rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hxa] at h1
              have h2 := hQthin y
              omega
            exact hasBalancedPair_of_sameD_diffU_le_one hxy hyx (fun z => (hD_x z).trans (hD_y z).symm) hU_xy hU_yx
        · -- Symmetric: `U(a) \ U(b)` is a 2-antichain `{x, y}`!
          push Not at hch1
          obtain ⟨x, y, hax, hnb_x, hay, hnb_y, hxy, hyx⟩ := hch1
          have hxy_ne : x ≠ y := fun h => hxy (h ▸ le_refl x)
          have hSb_eq : ({v : Q | (∃ z : Q, z < v) ∧ ¬ b < v} : Set Q) = {x, y} := by
            have hsub : ({x, y} : Set Q) ⊆ {v : Q | (∃ z : Q, z < v) ∧ ¬ b < v} := by
              rintro v (rfl | rfl); exact ⟨⟨a, hax⟩, hnb_x⟩; exact ⟨⟨a, hay⟩, hnb_y⟩
            exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hxy_ne]; exact hSb2) (Set.toFinite _)).symm
          have hD_x : ∀ z : Q, z < x ↔ z = a := by
            intro z; constructor
            · intro hzx
              by_cases hzmin : isMin z
              · rcases hM_only z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzmin⟩) with rfl | rfl
                · rfl
                · exact absurd hzx hnb_x
              · exfalso
                have hz_ex : ∃ w : Q, w < z := by by_contra hn; push Not at hn; exact hzmin hn
                have hnb_z : ¬ b < z := fun h => hnb_x (lt_trans h hzx)
                have hz_in : z ∈ ({x, y} : Set Q) := hSb_eq ▸ ⟨hz_ex, hnb_z⟩
                rcases hz_in with rfl | rfl
                · exact lt_irrefl z hzx
                · exact hyx (le_of_lt hzx)
            · rintro rfl; exact hax
          have hD_y : ∀ z : Q, z < y ↔ z = a := by
            intro z; constructor
            · intro hzy
              by_cases hzmin : isMin z
              · rcases hM_only z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzmin⟩) with rfl | rfl
                · rfl
                · exact absurd hzy hnb_y
              · exfalso
                have hz_ex : ∃ w : Q, w < z := by by_contra hn; push Not at hn; exact hzmin hn
                have hnb_z : ¬ b < z := fun h => hnb_y (lt_trans h hzy)
                have hz_in : z ∈ ({x, y} : Set Q) := hSb_eq ▸ ⟨hz_ex, hnb_z⟩
                rcases hz_in with rfl | rfl
                · exact hxy (le_of_lt hzy)
                · exact lt_irrefl z hzy
            · rintro rfl; exact hay
          have hU_yx : {w : Q | y < w ∧ ¬ x < w}.ncard ≤ 1 := by
            have hdisj : Disjoint {w : Q | y < w ∧ ¬ x < w} ({b, y} : Set Q) := by
              rw [Set.disjoint_left]; rintro w ⟨hyw, _⟩ (rfl | rfl)
              · exact hb_min y hyw
              · exact lt_irrefl w hyw
            have hsub : {w : Q | y < w ∧ ¬ x < w} ∪ {b, y} ⊆ {w : Q | ¬ x ≤ w ∧ ¬ w ≤ x} := by
              rintro w (⟨hyw, hnxw⟩ | (rfl | rfl))
              · refine ⟨fun h => hnxw (lt_of_le_of_ne h (fun heq => hyx (heq ▸ le_of_lt hyw))),
                        fun h => hyx (le_trans (le_of_lt hyw) h)⟩
              · exact ⟨fun h => hb_min x (lt_of_le_of_ne h (fun heq => hb_min a (heq ▸ hax))),
                       fun h => hnb_x (lt_of_le_of_ne h (fun heq => hb_min a (heq.symm ▸ hax)))⟩
              · exact ⟨hxy, hyx⟩
            have hyb : b ≠ y := fun h => hb_min a (h ▸ hay)
            have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hyb] at h1
            have h2 := hQthin x
            omega
          have hU_xy : {w : Q | x < w ∧ ¬ y < w}.ncard ≤ 1 := by
            have hdisj : Disjoint {w : Q | x < w ∧ ¬ y < w} ({b, x} : Set Q) := by
              rw [Set.disjoint_left]; rintro w ⟨hxw, _⟩ (rfl | rfl)
              · exact hb_min x hxw
              · exact lt_irrefl w hxw
            have hsub : {w : Q | x < w ∧ ¬ y < w} ∪ {b, x} ⊆ {w : Q | ¬ y ≤ w ∧ ¬ w ≤ y} := by
              rintro w (⟨hxw, hnyw⟩ | (rfl | rfl))
              · refine ⟨fun h => hnyw (lt_of_le_of_ne h (fun heq => hxy (heq ▸ le_of_lt hxw))),
                        fun h => hxy (le_trans (le_of_lt hxw) h)⟩
              · exact ⟨fun h => hb_min y (lt_of_le_of_ne h (fun heq => hb_min a (heq ▸ hay))),
                       fun h => hnb_y (lt_of_le_of_ne h (fun heq => hb_min a (heq.symm ▸ hay)))⟩
              · exact ⟨hyx, hxy⟩
            have hxb : b ≠ x := fun h => hb_min a (h ▸ hax)
            have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hxb] at h1
            have h2 := hQthin y
            omega
          exact hasBalancedPair_of_sameD_diffU_le_one hxy hyx (fun z => (hD_x z).trans (hD_y z).symm) hU_xy hU_yx

/-- **Upstream-Format 3-Thin Poset Theorem**. -/
theorem upstream_of_threeThin
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (hthin : IsKThin 3 Q)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream Q total_ext total_ext_def).mp
    (hasBalancedPair_of_threeThin not_total hthin)

/-- **4-Thin Poset with `≥ 3` Minimal Elements Theorem**:
Every finite 4-thin poset with at least 3 minimal elements satisfies `HasBalancedPair P`!
(Twins if `|Min| = 5`, `StableSort` if `|Min| = 4`, and for `|Min| = 3` either two miss-sets
overlap ⇒ `StableSort` or all three are pairwise disjoint ⇒ `DenseMinima` with `3 < 2 * 2`!) -/
theorem hasBalancedPair_of_fourThin_min_ge_three (hthin : IsKThin 4 P)
    (hmin3 : 3 ≤ {x : P | ∀ z : P, z ≤ x → x ≤ z}.ncard) : HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let isMin (x : P) : Prop := ∀ z : P, ¬ z < x
  have hisMin_iff : ∀ x : P, isMin x ↔ (∀ z : P, z ≤ x → x ≤ z) := fun x =>
    ⟨fun h z hzx => by rcases eq_or_lt_of_le hzx with rfl | hlt; exact le_refl _; exact absurd hlt (h z),
     fun h z hzx => not_le_of_gt hzx (h z (le_of_lt hzx))⟩
  let M : Finset P := Finset.univ.filter isMin
  have hM_card_eq : {x : P | ∀ z : P, z ≤ x → x ≤ z}.ncard = M.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M, hisMin_iff]
  have hM_ge3 : 3 ≤ M.card := hM_card_eq ▸ hmin3
  have hM'_card : ∀ m ∈ M, ({x : P | isMin x ∧ x ≠ m} : Set P).ncard = M.card - 1 := by
    intro m hmM
    rw [Set.ncard_eq_toFinset_card']
    have heq : (Set.toFinset {x : P | isMin x ∧ x ≠ m}) = M.erase m := by
      ext x; simp [M, and_comm]
    rw [heq, Finset.card_erase_of_mem hmM]
  have hSa_le : ∀ m ∈ M, ({v : P | (∃ z : P, z < v) ∧ ¬ m < v} : Set P).ncard + (M.card - 1) ≤ 4 := by
    intro m hmM
    have := missSet_ncard_le_of_kThin hthin (Finset.mem_filter.mp hmM).2
    rwa [hM'_card m hmM] at this
  by_cases hM_ge4 : 4 ≤ M.card
  · obtain ⟨a, haM, b, hbM, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
    have ha_min : isMin a := (Finset.mem_filter.mp haM).2
    have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
    have h12 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
    have h21 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
    have hSa1 : ({v : P | (∃ z : P, z < v) ∧ ¬ a < v} : Set P).ncard ≤ 1 := by have := hSa_le a haM; omega
    have hSb1 : ({v : P | (∃ z : P, z < v) ∧ ¬ b < v} : Set P).ncard ≤ 1 := by have := hSa_le b hbM; omega
    refine hasBalancedPair_of_sameD_diffU_le_one h12 h21 (fun z => by simp [ha_min z, hb_min z]) ?_ ?_
    · exact le_trans (Set.ncard_le_ncard (t := {v : P | (∃ z : P, z < v) ∧ ¬ b < v})
        (fun w hw => ⟨⟨a, hw.1⟩, hw.2⟩) (Set.toFinite _)) hSb1
    · exact le_trans (Set.ncard_le_ncard (t := {v : P | (∃ z : P, z < v) ∧ ¬ a < v})
        (fun w hw => ⟨⟨b, hw.1⟩, hw.2⟩) (Set.toFinite _)) hSa1
  · -- `M.card = 3`: either two distinct `a, b ∈ M` share a missed non-minimal element `w` ⇒ `StableSort` on `(a, b)`,
    -- OR every non-minimal element lies above at least 2 elements of `M` ⇒ `DenseMinima` with `d = 2` (`3 < 4`)!
    have hM3 : M.card = 3 := by omega
    by_cases hoverlap : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ∃ v : P, (∃ z : P, z < v) ∧ ¬ a < v ∧ ¬ b < v
    · obtain ⟨a, haM, b, hbM, hab, v, hv_nm, hna, hnb⟩ := hoverlap
      have ha_min : isMin a := (Finset.mem_filter.mp haM).2
      have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
      have h12 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
      have h21 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
      have hSa2 : ({w : P | (∃ z : P, z < w) ∧ ¬ a < w} : Set P).ncard ≤ 2 := by have := hSa_le a haM; omega
      have hSb2 : ({w : P | (∃ z : P, z < w) ∧ ¬ b < w} : Set P).ncard ≤ 2 := by have := hSa_le b hbM; omega
      -- Since `v ∈ S_a` and `v ∉ U(b) \ U(a)`, `|U(b) \ U(a)| ≤ |S_a \ {v}| ≤ 1` (and symmetrically)!
      have hU_ab : {w : P | a < w ∧ ¬ b < w}.ncard ≤ 1 := by
        have hsub : {w : P | a < w ∧ ¬ b < w} ⊆ {w : P | (∃ z : P, z < w) ∧ ¬ b < w} \ {v} := by
          rintro w ⟨haw, hnbw⟩
          exact ⟨⟨⟨a, haw⟩, hnbw⟩, fun h => hna (h ▸ haw)⟩
        have hv_in : v ∈ ({w : P | (∃ z : P, z < w) ∧ ¬ b < w} : Set P) := ⟨hv_nm, hnb⟩
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_sdiff_singleton_of_mem hv_in] at h1
        omega
      have hU_ba : {w : P | b < w ∧ ¬ a < w}.ncard ≤ 1 := by
        have hsub : {w : P | b < w ∧ ¬ a < w} ⊆ {w : P | (∃ z : P, z < w) ∧ ¬ a < w} \ {v} := by
          rintro w ⟨hbw, hnaw⟩
          exact ⟨⟨⟨b, hbw⟩, hnaw⟩, fun h => hnb (h ▸ hbw)⟩
        have hv_in : v ∈ ({w : P | (∃ z : P, z < w) ∧ ¬ a < w} : Set P) := ⟨hv_nm, hna⟩
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_sdiff_singleton_of_mem hv_in] at h1
        omega
      exact hasBalancedPair_of_sameD_diffU_le_one h12 h21 (fun z => by simp [ha_min z, hb_min z]) hU_ab hU_ba
    · -- No overlap ⇒ every non-minimal `v` misses at most ONE element of `M`, hence lies above ≥ 2 elements of `M`!
      push Not at hoverlap
      refine hasBalancedPair_of_dense_second_layer 2 (by omega) (by rw [hM_card_eq, hM3]; omega) (by rw [hM_card_eq, hM3]; omega) ?_
      intro v hv_nm
      have hv_ex : ∃ z : P, z < v := by
        by_contra hno; push Not at hno
        exact hv_nm ((hisMin_iff v).mp hno)
      let below : Finset P := M.filter fun m => m < v
      let miss : Finset P := M.filter fun m => ¬ m < v
      have hmiss_le1 : miss.card ≤ 1 := by
        by_contra hgt1
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < miss.card)
        exact (Finset.mem_filter.mp hb).2 (hoverlap a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab v hv_ex
          (Finset.mem_filter.mp ha).2)
      have hpart : below.card + miss.card = M.card := Finset.card_filter_add_card_filter_not _
      have heq : {m : P | (∀ z : P, z ≤ m → m ≤ z) ∧ m < v}.ncard = below.card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext m; simp [below, M, hisMin_iff]
      omega

/-- Exact dual: every finite 4-thin poset with at least 3 maximal elements satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_fourThin_max_ge_three (hthin : IsKThin 4 P)
    (hmax3 : 3 ≤ {x : P | ∀ z : P, x ≤ z → z ≤ x}.ncard) : HasBalancedPair P := by
  rw [← hasBalancedPair_dual]
  refine hasBalancedPair_of_fourThin_min_ge_three (P := Pᵒᵈ) ?_ ?_
  · intro x
    have hbij : ({y : Pᵒᵈ | ¬ x ≤ y ∧ ¬ y ≤ x} : Set Pᵒᵈ).ncard =
        ({y : P | ¬ OrderDual.ofDual x ≤ y ∧ ¬ y ≤ OrderDual.ofDual x} : Set P).ncard := by
      refine Set.ncard_congr (fun y _ => OrderDual.ofDual y) ?_ ?_ ?_
      · rintro y ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · intro _ _ _ _ h; exact OrderDual.ofDual_inj.mp h
      · rintro y ⟨h1, h2⟩; exact ⟨OrderDual.toDual y, ⟨h2, h1⟩, rfl⟩
    rw [hbij]; exact hthin (OrderDual.ofDual x)
  · have hbij : ({x : Pᵒᵈ | ∀ z : Pᵒᵈ, z ≤ x → x ≤ z} : Set Pᵒᵈ).ncard =
        ({x : P | ∀ z : P, x ≤ z → z ≤ x} : Set P).ncard := by
      refine Set.ncard_congr (fun x _ => OrderDual.ofDual x) ?_ ?_ ?_
      · intro x hx z hxz; exact hx (OrderDual.toDual z) hxz
      · intro _ _ _ _ h; exact OrderDual.ofDual_inj.mp h
      · intro x hx; exact ⟨OrderDual.toDual x, fun z hzx => hx (OrderDual.ofDual z) hzx, rfl⟩
    rw [hbij]; exact hmax3

end Conj1323
