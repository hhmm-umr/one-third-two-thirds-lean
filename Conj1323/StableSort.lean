import Mathlib
import Conj1323.Basic
import Conj1323.Modules

/-!
# Stable-Sorting Principal-Set Inequality & Corollaries

For any incomparable elements `x, y : P` in a finite partial order `P`, define the two disjoint
exclusive principal sets:
  `L := {z : P | z ≤ x ∧ ¬ z ≤ y}` (contains `x`),
  `R := {z : P | y ≤ z ∧ ¬ x ≤ z}` (contains `y`).

We prove with ZERO `sorry`:
1. `compProb_ge_inv_choose`:
   `1 / ((|L| + |R|).choose |L| : ℚ) ≤ compProb P x y`.
   Proof: Given any linear extension `σ ∈ linExtSet P`, collect the `|L| + |R|` rank slots
   occupied by `L ∪ R`. Reassign the smallest `|L|` of those slots to `L` (preserving `σ`'s
   relative order within `L`) and the largest `|R|` of those slots to `R` (preserving `σ`'s
   relative order within `R`), keeping all elements outside `L ∪ R` fixed.
   - Order-preservation: any `a ∉ L` with `a < l ∈ L` must have `a ≤ y` (else `a ∈ L`), hence
     `a < r` for every `r ∈ R`, so `σ a < min(σ(R))` and `σ a < σ l`, hence `σ a` stays below
     every slot of `L ∪ R` that `l` could move to! Dually for `r < b` with `b ∉ R`, `x ≤ b` so
     `σ b` stays above every slot of `L ∪ R` that `r` could move to! And inside `L ∪ R`, no `r ∈ R`
     can satisfy `r ≤ l ∈ L` (else `y ≤ r ≤ l ≤ x`, contradicting `¬ y ≤ x`).
   - Fiber bound: knowing the output `τ` AND the `|L|`-element subset `S_L ⊆ L ∪ R`'s slots that
     originally held `L` uniquely reconstructs `σ`! Hence every output `τ` (which satisfies `τ x < τ y`)
     has at most `(|L| + |R|).choose |L|` preimages!

2. `hasBalancedPair_of_small_principal_sets`:
   If `|L_{xy}| + |R_{xy}| ≤ 3` and `|L_{yx}| + |R_{yx}| ≤ 3`, then `compProb P x y ∈ [1/3, 2/3]`.

3. `hasBalancedPair_of_one_deletion_1_2`:
   If deleting a single vertex `v : P` leaves an autonomous `1 + 2` triple `{a, b, y}` (`a < b`,
   `y` incomparable to `a, b`, and every `z ∉ {v, a, b, y}` bears uniform relations to `{a, b, y}`),
   then `HasBalancedPair P`!
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- Helper: rank of `k ∈ S` inside a `Finset ℕ` (0-indexed: `#{r ∈ S | r < k}`). -/
private def idxInFinset (S : Finset ℕ) (k : ℕ) : ℕ :=
  (S.filter (· < k)).card

private lemma idxInFinset_lt_card {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) :
    idxInFinset S k < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ S, fun heq => ?_⟩
  have hmem : k ∈ S.filter (· < k) := heq.symm ▸ hk
  exact lt_irrefl k (Finset.mem_filter.mp hmem).2

private lemma idxInFinset_strictMono {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (_hb : b ∈ S) (hab : a < b) :
    idxInFinset S a < idxInFinset S b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun r hr => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, lt_trans hr.2 hab⟩
  · have ha_in : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← heq] at ha_in
    exact lt_irrefl a (Finset.mem_filter.mp ha_in).2

private lemma orderIsoOfFin_idxInFinset {S : Finset ℕ} {m : ℕ} (hcard : S.card = m)
    {a : ℕ} (ha : a ∈ S) :
    (S.orderIsoOfFin hcard ⟨idxInFinset S a, hcard ▸ idxInFinset_lt_card ha⟩).1 = a := by
  let e := S.orderIsoOfFin hcard
  let i : Fin m := e.symm ⟨a, ha⟩
  have hfilt : S.filter (· < a) = (Finset.univ.filter fun j : Fin m => j < i).image (fun j => (e j).1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrS, hrlt⟩
      refine ⟨e.symm ⟨r, hrS⟩, ?_, by simp [e]⟩
      have h1 : (e (e.symm ⟨r, hrS⟩) : ℕ) < (e i : ℕ) := by simpa [i, e] using hrlt
      exact e.lt_iff_lt.mp h1
    · rintro ⟨j, hji, rfl⟩
      refine ⟨(e j).2, ?_⟩
      have hlt : (e j).1 < (e i).1 := e.strictMono hji
      have hei : (e i).1 = a := by simp [i, e]
      exact hei ▸ hlt
  have hidx_eq : idxInFinset S a = i.1 := by
    unfold idxInFinset
    rw [hfilt, Finset.card_image_of_injective _ (fun j1 j2 h => e.injective (Subtype.ext h))]
    have hIio : (Finset.univ.filter fun j : Fin m => j < i) = Finset.Iio i := by ext j; simp
    rw [hIio, Fin.card_Iio]
  have hfin_eq : (⟨idxInFinset S a, hcard ▸ idxInFinset_lt_card ha⟩ : Fin m) = i := Fin.ext hidx_eq
  rw [hfin_eq]
  simp [i, e]

private lemma idxInFinset_orderIsoOfFin {S : Finset ℕ} {m : ℕ} (hcard : S.card = m) (i : Fin m) :
    idxInFinset S (S.orderIsoOfFin hcard i).1 = i.1 := by
  let e := S.orderIsoOfFin hcard
  have hfilt : S.filter (· < (e i).1) = (Finset.univ.filter fun j : Fin m => j < i).image (fun j => (e j).1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrS, hrlt⟩
      refine ⟨e.symm ⟨r, hrS⟩, ?_, by simp [e]⟩
      have h1 : (e (e.symm ⟨r, hrS⟩) : ℕ) < (e i : ℕ) := by simpa [e] using hrlt
      exact e.lt_iff_lt.mp h1
    · rintro ⟨j, hji, rfl⟩
      exact ⟨(e j).2, e.strictMono hji⟩
  unfold idxInFinset
  rw [hfilt, Finset.card_image_of_injective _ (fun j1 j2 h => e.injective (Subtype.ext h))]
  have hIio : (Finset.univ.filter fun j : Fin m => j < i) = Finset.Iio i := by ext j; simp
  rw [hIio, Fin.card_Iio]

/-- If `a` moves to the `k`-th smallest element of `S` (0-indexed), then `a_moved ≥ a` if at least
`k + 1` elements of `S` are `≤ a`, and `a_moved ≤ a` if `k ≤ idxInFinset S a`. -/
private lemma orderIsoOfFin_le_of_le_idx {S : Finset ℕ} {m : ℕ} (hcard : S.card = m)
    {a : ℕ} (ha : a ∈ S) (i : Fin m) (hi : i.1 ≤ idxInFinset S a) :
    (S.orderIsoOfFin hcard i).1 ≤ a := by
  have h1 : i ≤ ⟨idxInFinset S a, hcard ▸ idxInFinset_lt_card ha⟩ := hi
  calc
    (S.orderIsoOfFin hcard i).1
      ≤ (S.orderIsoOfFin hcard ⟨idxInFinset S a, hcard ▸ idxInFinset_lt_card ha⟩).1 :=
        (S.orderIsoOfFin hcard).monotone h1
    _ = a := orderIsoOfFin_idxInFinset hcard ha

private lemma le_orderIsoOfFin_of_idx_le {S : Finset ℕ} {m : ℕ} (hcard : S.card = m)
    {a : ℕ} (ha : a ∈ S) (i : Fin m) (hi : idxInFinset S a ≤ i.1) :
    a ≤ (S.orderIsoOfFin hcard i).1 := by
  have h1 : ⟨idxInFinset S a, hcard ▸ idxInFinset_lt_card ha⟩ ≤ i := hi
  calc
    a = (S.orderIsoOfFin hcard ⟨idxInFinset S a, hcard ▸ idxInFinset_lt_card ha⟩).1 :=
        (orderIsoOfFin_idxInFinset hcard ha).symm
    _ ≤ (S.orderIsoOfFin hcard i).1 := (S.orderIsoOfFin hcard).monotone h1

private lemma orderIsoOfFin_congr {S1 S2 : Finset ℕ} {m : ℕ}
    (h1 : S1.card = m) (h2 : S2.card = m) (hS : S1 = S2)
    (i1 i2 : Fin m) (hi : i1.1 = i2.1) :
    (S1.orderIsoOfFin h1 i1).1 = (S2.orderIsoOfFin h2 i2).1 := by
  subst hS
  have heq : i1 = i2 := Fin.ext hi
  subst heq
  rfl

/-- **Stable-Sorting Principal-Set Inequality**:
For any incomparable `x, y : P`, with `L = {z | z ≤ x ∧ ¬ z ≤ y}` and `R = {z | y ≤ z ∧ ¬ x ≤ z}`,
`1 / ((|L| + |R|).choose |L| : ℚ) ≤ compProb P x y`. -/
theorem compProb_ge_inv_choose {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    (1 : ℚ) / (((( {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard + {z : P | y ≤ z ∧ ¬ x ≤ z}.ncard ).choose
      {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard) : ℕ) : ℚ) ≤ compProb P x y := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let L : Finset P := Finset.univ.filter fun z : P => z ≤ x ∧ ¬ z ≤ y
  let R : Finset P := Finset.univ.filter fun z : P => y ≤ z ∧ ¬ x ≤ z
  have hL_ncard : {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard = L.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [L]
  have hR_ncard : {z : P | y ≤ z ∧ ¬ x ≤ z}.ncard = R.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [R]
  rw [hL_ncard, hR_ncard]
  have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x, hxy⟩
  have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_refl y, hxy⟩
  have hLR_disj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    have h1 := (Finset.mem_filter.mp hzL).2
    have h2 := (Finset.mem_filter.mp hzR).2
    exact hyx (le_trans h2.1 h1.1)
  -- No element of R can be ≤ an element of L!
  have hnot_R_le_L : ∀ r ∈ R, ∀ l ∈ L, ¬ r ≤ l := by
    intro r hr l hl hrl
    have h1 := (Finset.mem_filter.mp hr).2.1
    have h2 := (Finset.mem_filter.mp hl).2.1
    exact hyx (le_trans h1 (le_trans hrl h2))
  let U : Finset P := L ∪ R
  let a : ℕ := L.card
  let b : ℕ := R.card
  have hU_card : U.card = a + b := Finset.card_union_of_disjoint hLR_disj
  have ha_pos : 0 < a := Finset.card_pos.mpr ⟨x, hxL⟩
  have hb_pos : 0 < b := Finset.card_pos.mpr ⟨y, hyR⟩
  have hfin : (linExtSet P).Finite := linExtSet_finite P
  let Ext : Finset (OrderHom P ℕ) := hfin.toFinset
  let Good : Finset (OrderHom P ℕ) := Ext.filter fun σ => σ x < σ y
  -- Define stable-sort map `stSort : Ext → Good` together with pattern `pat : Ext → Finset (Fin (a + b))`!
  -- For σ ∈ Ext:
  --   S_U = U.image σ (size a + b), e_U : Fin (a + b) ≃o S_U
  --   S_L = L.image σ (size a), S_R = R.image σ (size b)
  --   stSort(σ)(p):
  --     if p ∈ L: e_U (idxInFinset S_L (σ p))                (indices 0 .. a - 1)
  --     if p ∈ R: e_U (a + idxInFinset S_R (σ p))            (indices a .. a + b - 1)
  --     else:     σ p
  --   pat(σ) = Finset.univ.filter (fun i : Fin (a + b) => (e_U i).1 ∈ S_L)  (an a-subset of Fin (a + b)!)
  let stSortFun (σ : OrderHom P ℕ) (hσ : σ ∈ linExtSet P) (p : P) : ℕ :=
    let SU := U.image σ
    let SL := L.image σ
    let SR := R.image σ
    have hSU : SU.card = a + b := by
      rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ), hU_card]
    let eU := SU.orderIsoOfFin hSU
    if hpL : p ∈ L then
      (eU ⟨idxInFinset SL (σ p), by
        have hlt : idxInFinset SL (σ p) < SL.card := idxInFinset_lt_card (Finset.mem_image_of_mem σ hpL)
        have hSL : SL.card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
        omega⟩).1
    else if hpR : p ∈ R then
      (eU ⟨a + idxInFinset SR (σ p), by
        have hlt : idxInFinset SR (σ p) < SR.card := idxInFinset_lt_card (Finset.mem_image_of_mem σ hpR)
        have hSR : SR.card = b := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
        omega⟩).1
    else σ p
  -- Helper lemmas on stSortFun values:
  have hst_L : ∀ σ (hσ : σ ∈ linExtSet P) (p : P) (hpL : p ∈ L),
      stSortFun σ hσ p ≤ σ p := by
    intro σ hσ p hpL
    dsimp only [stSortFun]
    simp only [hpL, ↓reduceDIte]
    -- `idxInFinset SL (σ p) ≤ idxInFinset SU (σ p)` since `SL ⊆ SU`!
    have hsub : L.image σ ⊆ U.image σ := Finset.image_subset_image Finset.subset_union_left
    have hle_idx : idxInFinset (L.image σ) (σ p) ≤ idxInFinset (U.image σ) (σ p) :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    exact orderIsoOfFin_le_of_le_idx _ (Finset.mem_image_of_mem σ (Finset.mem_union_left R hpL)) _ hle_idx
  have hst_R : ∀ σ (hσ : σ ∈ linExtSet P) (p : P) (hpR : p ∈ R),
      σ p ≤ stSortFun σ hσ p := by
    intro σ hσ p hpR
    have hpNotL : p ∉ L := fun hpL => (Finset.disjoint_left.mp hLR_disj) hpL hpR
    dsimp only [stSortFun]
    simp only [hpNotL, hpR, ↓reduceDIte]
    -- `idxInFinset SU (σ p) ≤ a + idxInFinset SR (σ p)` since every element of `SU` is in `SL` or `SR`!
    have hUimg : U.image σ = L.image σ ∪ R.image σ := Finset.image_union _ _
    have hidx_le : idxInFinset (U.image σ) (σ p) ≤ a + idxInFinset (R.image σ) (σ p) := by
      unfold idxInFinset
      rw [hUimg, Finset.filter_union]
      have h1 := Finset.card_union_le ((L.image σ).filter (· < σ p)) ((R.image σ).filter (· < σ p))
      have h2 : ((L.image σ).filter (· < σ p)).card ≤ a := by
        have hSL : (L.image σ).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
        rw [← hSL]; exact Finset.card_le_card (Finset.filter_subset _ _)
      omega
    exact le_orderIsoOfFin_of_idx_le _ (Finset.mem_image_of_mem σ (Finset.mem_union_right L hpR)) _ hidx_le
  -- Monotonicity of `stSortFun σ hσ`!
  have hst_mono : ∀ σ (hσ : σ ∈ linExtSet P), Monotone (stSortFun σ hσ) := by
    intro σ hσ p q hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_refl _
    · have hSU : (U.image σ).card = a + b := by
        rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ), hU_card]
      by_cases hpL : p ∈ L
      · by_cases hqL : q ∈ L
        · -- L -> L: preserves relative order of σ!
          dsimp only [stSortFun]; simp only [hpL, hqL, ↓reduceDIte]
          apply ((U.image σ).orderIsoOfFin hSU).monotone
          show idxInFinset (L.image σ) (σ p) ≤ idxInFinset (L.image σ) (σ q)
          exact le_of_lt (idxInFinset_strictMono (Finset.mem_image_of_mem σ hpL)
            (Finset.mem_image_of_mem σ hqL) (strictMono_of_mem_linExtSet hσ hlt))
        · by_cases hqR : q ∈ R
          · -- L -> R: every L-slot (< a) is strictly below every R-slot (≥ a)!
            dsimp only [stSortFun]; simp only [hpL, hqL, hqR, ↓reduceDIte]
            apply ((U.image σ).orderIsoOfFin hSU).monotone
            show idxInFinset (L.image σ) (σ p) ≤ a + idxInFinset (R.image σ) (σ q)
            have hlt1 := idxInFinset_lt_card (Finset.mem_image_of_mem σ hpL)
            have hSL : (L.image σ).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
            omega
          · -- L -> outside U: stSort p ≤ σ p ≤ σ q = stSort q!
            have h1 := hst_L σ hσ p hpL
            have h2 : stSortFun σ hσ q = σ q := by dsimp only [stSortFun]; simp [hqL, hqR]
            rw [h2]; exact le_trans h1 (σ.monotone hpq)
      · by_cases hpR : p ∈ R
        · by_cases hqL : q ∈ L
          · exact absurd hpq (hnot_R_le_L p hpR q hqL)
          · by_cases hqR : q ∈ R
            · -- R -> R: preserves relative order of σ!
              dsimp only [stSortFun]; simp only [hpL, hpR, hqL, hqR, ↓reduceDIte]
              apply ((U.image σ).orderIsoOfFin hSU).monotone
              show a + idxInFinset (R.image σ) (σ p) ≤ a + idxInFinset (R.image σ) (σ q)
              have := idxInFinset_strictMono (Finset.mem_image_of_mem σ hpR)
                (Finset.mem_image_of_mem σ hqR) (strictMono_of_mem_linExtSet hσ hlt)
              omega
            · -- R -> outside U: since y ≤ p ≤ q and q ∉ R, we MUST have x ≤ q!
              -- Thus EVERY l ∈ L has l ≤ x ≤ q, so σ l < σ q (Wait: l = q impossible since q ∉ L),
              -- and EVERY r ∈ R with σ r ≤ σ p has σ r ≤ σ p < σ q... wait: what about r ∈ R with σ r > σ q?
              -- Careful! We need `stSort p ≤ σ q`!
              -- `stSort p` is at index `a + idxInFinset SR (σ p)` in `SU`!
              -- How many elements of `U = L ∪ R` have `σ u < σ q`?
              -- ALL `a` elements of `L` (since every `l ∈ L` satisfies `l ≤ x ≤ q`, and `q ∉ L` so `l < q`, hence `σ l < σ q`!),
              -- PLUS `p` itself (since `p < q`!), PLUS every `r ∈ R` with `σ r < σ p` (since `σ r < σ p < σ q`!)!
              -- So `SU` has at least `a + idxInFinset SR (σ p) + 1` elements STRICTLY BELOW `σ q`!
              -- Therefore the `(a + idxInFinset SR (σ p))`-th element of `SU` is STRICTLY `< σ q`!!
              have hxq : x ≤ q := by
                have hyq : y ≤ q := le_trans (Finset.mem_filter.mp hpR).2.1 hpq
                by_contra hnxq
                exact hqR (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hyq, hnxq⟩)
              have hq_val : stSortFun σ hσ q = σ q := by dsimp only [stSortFun]; simp [hqL, hqR]
              rw [hq_val]
              dsimp only [stSortFun]; simp only [hpL, hpR, ↓reduceDIte]
              -- Show `((U.image σ).orderIsoOfFin hSU ⟨a + idxInFinset SR (σ p), _⟩).1 < σ q`!
              let k : ℕ := a + idxInFinset (R.image σ) (σ p)
              have hk_lt : k < a + b := by
                have := idxInFinset_lt_card (Finset.mem_image_of_mem σ hpR)
                have hSR : (R.image σ).card = b := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
                omega
              let Slt : Finset ℕ := (U.image σ).filter (· < σ q)
              have hSlt_ge : k + 1 ≤ Slt.card := by
                -- `L.image σ ∪ ((R.image σ).filter (· ≤ σ p)) ⊆ Slt`!
                let Rle := (R.image σ).filter (· ≤ σ p)
                have hdisj_img : Disjoint (L.image σ) Rle := by
                  rw [Finset.disjoint_left]
                  intro v hvL hvR
                  rcases Finset.mem_image.mp hvL with ⟨l, hl, rfl⟩
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp hvR).1 with ⟨r, hr, hrl⟩
                  exact (Finset.disjoint_left.mp hLR_disj) hl ((injective_of_mem_linExtSet hσ hrl) ▸ hr)
                have hsub_Slt : L.image σ ∪ Rle ⊆ Slt := by
                  intro v hv
                  rcases Finset.mem_union.mp hv with hvL | hvR
                  · rcases Finset.mem_image.mp hvL with ⟨l, hl, rfl⟩
                    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem σ (Finset.mem_union_left R hl), ?_⟩
                    have hlq : l < q := lt_of_le_of_ne (le_trans (Finset.mem_filter.mp hl).2.1 hxq)
                      (fun h => hqL (h ▸ hl))
                    exact strictMono_of_mem_linExtSet hσ hlq
                  · rcases Finset.mem_filter.mp hvR with ⟨hvR', hvle⟩
                    rcases Finset.mem_image.mp hvR' with ⟨r, hr, rfl⟩
                    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem σ (Finset.mem_union_right L hr), ?_⟩
                    exact lt_of_le_of_lt hvle (strictMono_of_mem_linExtSet hσ hlt)
                have hRle_card : Rle.card = idxInFinset (R.image σ) (σ p) + 1 := by
                  have hpeq : Rle = insert (σ p) ((R.image σ).filter (· < σ p)) := by
                    ext v; simp only [Rle, Finset.mem_filter, Finset.mem_insert]
                    constructor
                    · rintro ⟨hv, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt'
                      · exact Or.inl rfl
                      · exact Or.inr ⟨hv, hlt'⟩
                    · rintro (rfl | ⟨hv, hlt'⟩)
                      · exact ⟨Finset.mem_image_of_mem σ hpR, le_refl _⟩
                      · exact ⟨hv, le_of_lt hlt'⟩
                  rw [hpeq, Finset.card_insert_of_notMem (by simp)]
                  rfl
                have hSL : (L.image σ).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
                have hc := Finset.card_le_card hsub_Slt
                rw [Finset.card_union_of_disjoint hdisj_img, hSL, hRle_card] at hc
                exact hc
              -- Since `(U.image σ).filter (· < σ q)` has ≥ k + 1 elements, the k-th element of `U.image σ` is < σ q!
              by_contra hge
              have hle_q : σ q ≤ ((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).1 := le_of_lt (not_le.mp hge)
              -- Then every element of Slt is strictly below `eU k`, so `Slt.card ≤ k`, contradicting `k + 1 ≤ Slt.card`!
              have hSlt_sub : Slt ⊆ (U.image σ).filter (· < ((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).1) := by
                intro v hv
                rcases Finset.mem_filter.mp hv with ⟨hvU, hvlt⟩
                exact Finset.mem_filter.mpr ⟨hvU, lt_of_lt_of_le hvlt hle_q⟩
              have hc2 := Finset.card_le_card hSlt_sub
              have hidx_k : ((U.image σ).filter (· < ((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).1)).card = k :=
                idxInFinset_orderIsoOfFin hSU ⟨k, hk_lt⟩
              omega
        · -- p ∉ L and p ∉ R!
          have hp_val : stSortFun σ hσ p = σ p := by dsimp only [stSortFun]; simp [hpL, hpR]
          rw [hp_val]
          by_cases hqL : q ∈ L
          · -- outside U -> L: since p ≤ q ≤ x and p ∉ L, we MUST have p ≤ y!
            -- Hence EVERY r ∈ R has p ≤ y ≤ r (and p ≠ r since p ∉ R), so σ p < σ r!
            -- Plus q itself and all l ∈ L with σ l ≥ σ q satisfy σ p < σ l!
            -- Thus `U.image σ` has at least `(a - idxInFinset SL (σ q)) + b` elements strictly > σ p,
            -- leaving at most `idxInFinset SL (σ q)` elements ≤ σ p, so `eU (idxInFinset SL (σ q)) > σ p`!
            have hpy : p ≤ y := by
              have hpx : p ≤ x := le_trans hpq (Finset.mem_filter.mp hqL).2.1
              by_contra hnpy
              exact hpL (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpx, hnpy⟩)
            dsimp only [stSortFun]; simp only [hqL, ↓reduceDIte]
            let k : ℕ := idxInFinset (L.image σ) (σ q)
            have hk_lt : k < a + b := by
              have := idxInFinset_lt_card (Finset.mem_image_of_mem σ hqL)
              have hSL : (L.image σ).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
              omega
            -- Every `v ∈ U.image σ` with `v ≤ σ p` must lie in `(L.image σ).filter (· < σ q)`!
            have hle_sub : (U.image σ).filter (· ≤ σ p) ⊆ (L.image σ).filter (· < σ q) := by
              intro v hv
              rcases Finset.mem_filter.mp hv with ⟨hvU, hvle⟩
              rcases Finset.mem_image.mp hvU with ⟨u, huU, rfl⟩
              rcases Finset.mem_union.mp huU with huL | huR
              · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem σ huL,
                  lt_of_le_of_lt hvle (strictMono_of_mem_linExtSet hσ hlt)⟩
              · exfalso
                have hpu : p < u := lt_of_le_of_ne (le_trans hpy (Finset.mem_filter.mp huR).2.1)
                  (fun h => hpR (h ▸ huR))
                exact not_lt.mpr hvle (strictMono_of_mem_linExtSet hσ hpu)
            have hc_le : ((U.image σ).filter (· ≤ σ p)).card ≤ k := Finset.card_le_card hle_sub
            by_contra hgt
            have hlt_p : ((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).1 < σ p := not_le.mp hgt
            have hsub2 : insert ((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).1
                ((U.image σ).filter (· < ((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).1)) ⊆
                (U.image σ).filter (· ≤ σ p) := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact Finset.mem_filter.mpr ⟨((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).2, le_of_lt hlt_p⟩
              · rcases Finset.mem_filter.mp hv' with ⟨hvU, hvlt⟩
                exact Finset.mem_filter.mpr ⟨hvU, le_of_lt (lt_trans hvlt hlt_p)⟩
            have hc2 := Finset.card_le_card hsub2
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true])] at hc2
            have hidx_k : ((U.image σ).filter (· < ((U.image σ).orderIsoOfFin hSU ⟨k, hk_lt⟩).1)).card = k :=
              idxInFinset_orderIsoOfFin hSU ⟨k, hk_lt⟩
            omega
          · by_cases hqR : q ∈ R
            · -- outside U -> R: σ p ≤ σ q ≤ stSort q!
              exact le_trans (σ.monotone hpq) (hst_R σ hσ q hqR)
            · -- outside U -> outside U: unchanged!
              have hq_val : stSortFun σ hσ q = σ q := by dsimp only [stSortFun]; simp [hqL, hqR]
              rw [hq_val]; exact σ.monotone hpq
  -- Verify `stSort σ ∈ Good` (it's in `linExtSet P` and satisfies `stSort σ x < stSort σ y`)!
  let stSort (σ : OrderHom P ℕ) (hσ : σ ∈ linExtSet P) : OrderHom P ℕ :=
    ⟨stSortFun σ hσ, hst_mono σ hσ⟩
  have hst_mem_Good : ∀ σ (hσ : σ ∈ linExtSet P), stSort σ hσ ∈ Good := by
    intro σ hσ
    have hSU : (U.image σ).card = a + b := by
      rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ), hU_card]
    have hSL : (L.image σ).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
    have hSR : (R.image σ).card = b := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
    let eU := (U.image σ).orderIsoOfFin hSU
    have hlin : stSort σ hσ ∈ linExtSet P := by
      change Set.range (stSortFun σ hσ) = Set.Icc 1 (Nat.card P)
      rw [← hσ]
      ext r
      constructor
      · rintro ⟨p, rfl⟩
        dsimp only [stSortFun]
        by_cases hpL : p ∈ L
        · simp only [hpL, ↓reduceDIte]
          have hmem : (eU ⟨idxInFinset (L.image σ) (σ p), by
              have := idxInFinset_lt_card (Finset.mem_image_of_mem σ hpL); omega⟩).1 ∈ U.image σ :=
            (eU _).2
          rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩; exact ⟨u, hu⟩
        · by_cases hpR : p ∈ R
          · simp only [hpL, hpR, ↓reduceDIte]
            have hmem : (eU ⟨a + idxInFinset (R.image σ) (σ p), by
                have := idxInFinset_lt_card (Finset.mem_image_of_mem σ hpR); omega⟩).1 ∈ U.image σ :=
              (eU _).2
            rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩; exact ⟨u, hu⟩
          · simp only [hpL, hpR, ↓reduceDIte]; exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩
        by_cases hpU : p ∈ U
        · have hpS : σ p ∈ U.image σ := Finset.mem_image_of_mem σ hpU
          let idx : ℕ := idxInFinset (U.image σ) (σ p)
          have hidx_lt : idx < a + b := hSU ▸ idxInFinset_lt_card hpS
          by_cases hlt_a : idx < a
          · -- Take the idx-th element of L.image σ!
            have hval_in : ((L.image σ).orderIsoOfFin hSL ⟨idx, hlt_a⟩).1 ∈ L.image σ :=
              ((L.image σ).orderIsoOfFin hSL ⟨idx, hlt_a⟩).2
            rcases Finset.mem_image.mp hval_in with ⟨l, hl, hle⟩
            refine ⟨l, ?_⟩
            dsimp only [stSortFun]; simp only [hl, ↓reduceDIte]
            have hidx_l : idxInFinset (L.image σ) (σ l) = idx := by
              rw [hle]; exact idxInFinset_orderIsoOfFin hSL ⟨idx, hlt_a⟩
            have hfin_eq : (⟨idxInFinset (L.image σ) (σ l), by omega⟩ : Fin (a + b)) = ⟨idx, hidx_lt⟩ :=
              Fin.ext hidx_l
            change (eU _).1 = σ p
            rw [hfin_eq]
            exact orderIsoOfFin_idxInFinset hSU hpS
          · -- Take the (idx - a)-th element of R.image σ!
            have hlt_b : idx - a < b := by omega
            have hval_in : ((R.image σ).orderIsoOfFin hSR ⟨idx - a, hlt_b⟩).1 ∈ R.image σ :=
              ((R.image σ).orderIsoOfFin hSR ⟨idx - a, hlt_b⟩).2
            rcases Finset.mem_image.mp hval_in with ⟨r0, hr0, hre⟩
            have hr0NotL : r0 ∉ L := fun h => (Finset.disjoint_left.mp hLR_disj) h hr0
            refine ⟨r0, ?_⟩
            dsimp only [stSortFun]; simp only [hr0NotL, hr0, ↓reduceDIte]
            have hidx_r : idxInFinset (R.image σ) (σ r0) = idx - a := by
              rw [hre]; exact idxInFinset_orderIsoOfFin hSR ⟨idx - a, hlt_b⟩
            have hfin_eq : (⟨a + idxInFinset (R.image σ) (σ r0), by omega⟩ : Fin (a + b)) = ⟨idx, hidx_lt⟩ :=
              Fin.ext (by change a + idxInFinset (R.image σ) (σ r0) = idx; omega)
            change (eU _).1 = σ p
            rw [hfin_eq]
            exact orderIsoOfFin_idxInFinset hSU hpS
        · have hpL : p ∉ L := fun h => hpU (Finset.mem_union_left R h)
          have hpR : p ∉ R := fun h => hpU (Finset.mem_union_right L h)
          exact ⟨p, by dsimp only [stSortFun]; simp [hpL, hpR]⟩
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hlin, ?_⟩
    -- Show `stSort σ x < stSort σ y` (x is in L-slots `< a`, y is in R-slots `≥ a`!)
    have hyNotL : y ∉ L := fun h => (Finset.disjoint_left.mp hLR_disj) h hyR
    change stSortFun σ hσ x < stSortFun σ hσ y
    dsimp only [stSortFun]
    simp only [hxL, hyNotL, hyR, ↓reduceDIte]
    apply eU.strictMono
    show idxInFinset (L.image σ) (σ x) < a + idxInFinset (R.image σ) (σ y)
    have := idxInFinset_lt_card (Finset.mem_image_of_mem σ hxL)
    omega
  -- Now inject `Ext` into `Good × (Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))))`!
  let pat (σ : OrderHom P ℕ) (hσ : σ ∈ linExtSet P) : Finset (Fin (a + b)) :=
    have hSU : (U.image σ).card = a + b := by
      rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ), hU_card]
    Finset.univ.filter fun i : Fin (a + b) => ((U.image σ).orderIsoOfFin hSU i).1 ∈ L.image σ
  have hpat_card : ∀ σ (hσ : σ ∈ linExtSet P), (pat σ hσ).card = a := by
    intro σ hσ
    have hSU : (U.image σ).card = a + b := by
      rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ), hU_card]
    have hSL : (L.image σ).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
    let eU := (U.image σ).orderIsoOfFin hSU
    suffices hEq : (pat σ hσ).card = (L.image σ).card by omega
    refine Finset.card_bij (fun i _ => (eU i).1) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i1 _ i2 _ h; exact eU.injective (Subtype.ext h)
    · intro v hv
      have hvU : v ∈ U.image σ := Finset.image_subset_image Finset.subset_union_left hv
      refine ⟨eU.symm ⟨v, hvU⟩, ?_, by simp [eU]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eU] using hv⟩
  -- Key reconstruction: `(stSort σ, pat σ)` uniquely determines `σ`!
  have hinj_pair : ∀ σ1 (h1 : σ1 ∈ linExtSet P) σ2 (h2 : σ2 ∈ linExtSet P),
      stSort σ1 h1 = stSort σ2 h2 → pat σ1 h1 = pat σ2 h2 → σ1 = σ2 := by
    intro σ1 h1 σ2 h2 hst_eq hpat_eq
    -- First: `U.image σ1 = U.image σ2` (because `U.image σ = U.image (stSort σ)`!)
    have hUimg_st : ∀ σ (hσ : σ ∈ linExtSet P), U.image (stSort σ hσ) = U.image σ := by
      intro σ hσ
      have hSU : (U.image σ).card = a + b := by
        rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ), hU_card]
      have hsub : U.image (stSort σ hσ) ⊆ U.image σ := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨p, hpU, rfl⟩
        change stSortFun σ hσ p ∈ U.image σ
        dsimp only [stSortFun]
        by_cases hpL : p ∈ L
        · simp only [hpL, ↓reduceDIte]; exact ((U.image σ).orderIsoOfFin hSU _).2
        · have hpR : p ∈ R := (Finset.mem_union.mp hpU).resolve_left hpL
          simp only [hpL, hpR, ↓reduceDIte]; exact ((U.image σ).orderIsoOfFin hSU _).2
      have hlin' := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp (hst_mem_Good σ hσ)).1
      have hc1 : (U.image (stSort σ hσ)).card = U.card :=
        Finset.card_image_of_injective _ (injective_of_mem_linExtSet hlin')
      have hc2 : (U.image σ).card = U.card :=
        Finset.card_image_of_injective _ (injective_of_mem_linExtSet hσ)
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hSU_eq : U.image σ1 = U.image σ2 := by
      rw [← hUimg_st σ1 h1, ← hUimg_st σ2 h2, hst_eq]
    have hSU1 : (U.image σ1).card = a + b := by
      rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet h1), hU_card]
    have hSU2 : (U.image σ2).card = a + b := by
      rw [Finset.card_image_of_injective _ (injective_of_mem_linExtSet h2), hU_card]
    -- Second: `L.image σ1 = L.image σ2` (determined by `U.image σ` and `pat σ`!)
    have hSL_eq : L.image σ1 = L.image σ2 := by
      ext v
      constructor
      · intro hv
        have hvU1 : v ∈ U.image σ1 := Finset.image_subset_image Finset.subset_union_left hv
        let i := ((U.image σ1).orderIsoOfFin hSU1).symm ⟨v, hvU1⟩
        have hi1 : i ∈ pat σ1 h1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i] using hv⟩
        rw [hpat_eq] at hi1
        have hi2 : (((U.image σ2).orderIsoOfFin hSU2) i).1 ∈ L.image σ2 := (Finset.mem_filter.mp hi1).2
        have heq_e : (((U.image σ2).orderIsoOfFin hSU2) i).1 = (((U.image σ1).orderIsoOfFin hSU1) i).1 :=
          orderIsoOfFin_congr hSU2 hSU1 hSU_eq.symm i i rfl
        simpa [heq_e, i] using hi2
      · intro hv
        have hvU2 : v ∈ U.image σ2 := Finset.image_subset_image Finset.subset_union_left hv
        let i := ((U.image σ2).orderIsoOfFin hSU2).symm ⟨v, hvU2⟩
        have hi2 : i ∈ pat σ2 h2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i] using hv⟩
        rw [← hpat_eq] at hi2
        have hi1 : (((U.image σ1).orderIsoOfFin hSU1) i).1 ∈ L.image σ1 := (Finset.mem_filter.mp hi2).2
        have heq_e : (((U.image σ1).orderIsoOfFin hSU1) i).1 = (((U.image σ2).orderIsoOfFin hSU2) i).1 :=
          orderIsoOfFin_congr hSU1 hSU2 hSU_eq i i rfl
        simpa [heq_e, i] using hi1
    -- Third: `R.image σ1 = R.image σ2` (complement of `L.image σ` in `U.image σ`!)
    have hSR_eq : R.image σ1 = R.image σ2 := by
      have hcompl : ∀ σ (hσ : σ ∈ linExtSet P), R.image σ = U.image σ \ L.image σ := by
        intro σ hσ
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨r, Finset.mem_union_right L hr, rfl⟩, ?_⟩
          rintro ⟨l, hl, hlr⟩
          exact (Finset.disjoint_left.mp hLR_disj) hl ((injective_of_mem_linExtSet hσ hlr) ▸ hr)
        · rintro ⟨⟨u, hu, rfl⟩, hnotL⟩
          rcases Finset.mem_union.mp hu with huL | huR
          · exact absurd ⟨u, huL, rfl⟩ hnotL
          · exact ⟨u, huR, rfl⟩
      rw [hcompl σ1 h1, hcompl σ2 h2, hSU_eq, hSL_eq]
    -- Fourth: recover `σ1 p = σ2 p` for every `p : P`!
    ext p
    have hst_p : stSortFun σ1 h1 p = stSortFun σ2 h2 p :=
      congrArg (fun (f : OrderHom P ℕ) => f p) hst_eq
    by_cases hpL : p ∈ L
    · dsimp only [stSortFun] at hst_p
      simp only [hpL, ↓reduceDIte] at hst_p
      have hSL1 : (L.image σ1).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet h1)
      have hSL2 : (L.image σ2).card = a := Finset.card_image_of_injective _ (injective_of_mem_linExtSet h2)
      have hidx_eq : idxInFinset (L.image σ1) (σ1 p) = idxInFinset (L.image σ2) (σ2 p) := by
        have h1' : (((U.image σ1).orderIsoOfFin hSU1) ⟨idxInFinset (L.image σ1) (σ1 p), by
            have := idxInFinset_lt_card (Finset.mem_image_of_mem σ1 hpL); omega⟩).1 =
          (((U.image σ1).orderIsoOfFin hSU1) ⟨idxInFinset (L.image σ2) (σ2 p), by
            have := idxInFinset_lt_card (Finset.mem_image_of_mem σ2 hpL); omega⟩).1 :=
          hst_p.trans (orderIsoOfFin_congr _ hSU1 hSU_eq.symm _ _ rfl)
        exact congrArg Fin.val (((U.image σ1).orderIsoOfFin hSU1).injective (Subtype.ext h1'))
      rw [← orderIsoOfFin_idxInFinset hSL1 (Finset.mem_image_of_mem σ1 hpL),
          ← orderIsoOfFin_idxInFinset hSL2 (Finset.mem_image_of_mem σ2 hpL)]
      exact orderIsoOfFin_congr hSL1 hSL2 hSL_eq _ _ hidx_eq
    · by_cases hpR : p ∈ R
      · dsimp only [stSortFun] at hst_p
        simp only [hpL, hpR, ↓reduceDIte] at hst_p
        have hSR1 : (R.image σ1).card = b := Finset.card_image_of_injective _ (injective_of_mem_linExtSet h1)
        have hSR2 : (R.image σ2).card = b := Finset.card_image_of_injective _ (injective_of_mem_linExtSet h2)
        have hidx_eq : idxInFinset (R.image σ1) (σ1 p) = idxInFinset (R.image σ2) (σ2 p) := by
          have h1' : (((U.image σ1).orderIsoOfFin hSU1) ⟨a + idxInFinset (R.image σ1) (σ1 p), by
              have := idxInFinset_lt_card (Finset.mem_image_of_mem σ1 hpR); omega⟩).1 =
            (((U.image σ1).orderIsoOfFin hSU1) ⟨a + idxInFinset (R.image σ2) (σ2 p), by
              have := idxInFinset_lt_card (Finset.mem_image_of_mem σ2 hpR); omega⟩).1 :=
            hst_p.trans (orderIsoOfFin_congr _ hSU1 hSU_eq.symm _ _ rfl)
          have hv := congrArg Fin.val (((U.image σ1).orderIsoOfFin hSU1).injective (Subtype.ext h1'))
          dsimp only at hv; omega
        rw [← orderIsoOfFin_idxInFinset hSR1 (Finset.mem_image_of_mem σ1 hpR),
            ← orderIsoOfFin_idxInFinset hSR2 (Finset.mem_image_of_mem σ2 hpR)]
        exact orderIsoOfFin_congr hSR1 hSR2 hSR_eq _ _ hidx_eq
      · dsimp only [stSortFun] at hst_p
        simpa [hpL, hpR] using hst_p
  -- Count via injection `Ext ↪ Good × powersetCard a univ`!
  let Pats := (Finset.univ : Finset (Fin (a + b))).powersetCard a
  have hcard_le : Ext.card ≤ (Good ×ˢ Pats).card := by
    refine Finset.card_le_card_of_injOn
      (fun σ => if hσ : σ ∈ linExtSet P then (stSort σ hσ, pat σ hσ) else (σ, ∅))
      ?_ ?_
    · intro σ hσE
      have hσ : σ ∈ linExtSet P := (Set.Finite.mem_toFinset hfin).mp hσE
      simp only [hσ, ↓reduceDIte]
      exact Finset.mem_product.mpr ⟨hst_mem_Good σ hσ,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpat_card σ hσ⟩⟩
    · intro σ1 h1E σ2 h2E heq
      have h1 : σ1 ∈ linExtSet P := (Set.Finite.mem_toFinset hfin).mp h1E
      have h2 : σ2 ∈ linExtSet P := (Set.Finite.mem_toFinset hfin).mp h2E
      simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      exact hinj_pair σ1 h1 σ2 h2 heq.1 heq.2
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_le
  -- Convert `Ext.card ≤ Good.card * (a + b).choose a` to `1 / choose ≤ compProb P x y`!
  have hN_eq : Ext.card = (linExtSet P).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  have hGood_eq : Good.card = {σ ∈ linExtSet P | σ x < σ y}.ncard := by
    have hsub : {σ ∈ linExtSet P | σ x < σ y}.Finite := hfin.subset fun _ h => h.1
    rw [Set.ncard_eq_toFinset_card _ hsub]
    congr 1; ext σ; simp [Good, Ext]
  have hN_pos : (0 : ℚ) < ((linExtSet P).ncard : ℚ) := Nat.cast_pos.mpr (linExtSet_ncard_pos P)
  have hch_pos : (0 : ℚ) < (((a + b).choose a : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
  unfold compProb
  rw [div_le_div_iff₀ hch_pos hN_pos, one_mul]
  rw [hN_eq, hGood_eq] at hcard_le
  have hq : ((linExtSet P).ncard : ℚ) ≤
      ({σ ∈ linExtSet P | σ x < σ y}.ncard : ℚ) * (((a + b).choose a : ℕ) : ℚ) := by
    exact_mod_cast hcard_le
  linarith

/-- **Small Principal-Set Balance Criterion**:
If `x, y : P` are incomparable and both exclusive principal-set sums satisfy `|L_{xy}| + |R_{xy}| ≤ 3`
and `|L_{yx}| + |R_{yx}| ≤ 3`, then `compProb P x y ∈ [1/3, 2/3]`, hence `HasBalancedPair P`! -/
theorem hasBalancedPair_of_small_principal_sets {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (h1 : {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard + {z : P | y ≤ z ∧ ¬ x ≤ z}.ncard ≤ 3)
    (h2 : {z : P | z ≤ y ∧ ¬ z ≤ x}.ncard + {z : P | x ≤ z ∧ ¬ y ≤ z}.ncard ≤ 3) :
    HasBalancedPair P := by
  have hne : x ≠ y := fun h => hxy (h ▸ le_refl x)
  have hch_le_3 : ∀ s r : ℕ, s ≤ 3 → s.choose r ≤ 3 := by
    intro s r hs
    interval_cases s <;> cases r with
    | zero => decide
    | succ r' =>
      cases r' with
      | zero => decide
      | succ r'' =>
        cases r'' with
        | zero => decide
        | succ r''' =>
          cases r''' with
          | zero => decide
          | succ _ => simp [Nat.choose_eq_zero_of_lt]
  have hp1 : (1 / 3 : ℚ) ≤ compProb P x y := by
    have hb := compProb_ge_inv_choose hxy hyx
    have hc := hch_le_3 _ {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard h1
    have hc_pos : 0 < ({z : P | z ≤ x ∧ ¬ z ≤ y}.ncard + {z : P | y ≤ z ∧ ¬ x ≤ z}.ncard).choose
        {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard := Nat.choose_pos (Nat.le_add_right _ _)
    have hinv : (1 / 3 : ℚ) ≤ 1 / (((({z : P | z ≤ x ∧ ¬ z ≤ y}.ncard +
        {z : P | y ≤ z ∧ ¬ x ≤ z}.ncard).choose {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard) : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hc_pos)]
      have hcq : (((({z : P | z ≤ x ∧ ¬ z ≤ y}.ncard + {z : P | y ≤ z ∧ ¬ x ≤ z}.ncard).choose
          {z : P | z ≤ x ∧ ¬ z ≤ y}.ncard) : ℕ) : ℚ) ≤ 3 := by exact_mod_cast hc
      linarith
    exact le_trans hinv hb
  have hp2 : (1 / 3 : ℚ) ≤ compProb P y x := by
    have hb := compProb_ge_inv_choose hyx hxy
    have hc := hch_le_3 _ {z : P | z ≤ y ∧ ¬ z ≤ x}.ncard h2
    have hc_pos : 0 < ({z : P | z ≤ y ∧ ¬ z ≤ x}.ncard + {z : P | x ≤ z ∧ ¬ y ≤ z}.ncard).choose
        {z : P | z ≤ y ∧ ¬ z ≤ x}.ncard := Nat.choose_pos (Nat.le_add_right _ _)
    have hinv : (1 / 3 : ℚ) ≤ 1 / (((({z : P | z ≤ y ∧ ¬ z ≤ x}.ncard +
        {z : P | x ≤ z ∧ ¬ y ≤ z}.ncard).choose {z : P | z ≤ y ∧ ¬ z ≤ x}.ncard) : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hc_pos)]
      have hcq : (((({z : P | z ≤ y ∧ ¬ z ≤ x}.ncard + {z : P | x ≤ z ∧ ¬ y ≤ z}.ncard).choose
          {z : P | z ≤ y ∧ ¬ z ≤ x}.ncard) : ℕ) : ℚ) ≤ 3 := by exact_mod_cast hc
      linarith
    exact le_trans hinv hb
  have hsum := compProb_add_swap hne
  exact ⟨x, y, ⟨hp1, by linarith⟩⟩

end Conj1323
