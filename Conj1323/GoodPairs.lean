import Mathlib
import Conj1323.Basic

/-!
# Zaguia's Good Pair & Very Good Pair Theorems (2012 / 2019)

We prove with ZERO `sorry`:

1. `compProb_ge_half_of_critical` (Critical Pair Lemma):
   If `x, y : P` are incomparable with `D(x) ⊆ D(y)` and `U(y) ⊆ U(x)`, then swapping `x` and `y`
   injects `{σ | σ y < σ x}` into `{σ | σ x < σ y}`, giving `compProb P x y ≥ 1/2`.

2. `hasBalancedPair_of_goodPair` (Zaguia's Theorem 2):
   If `a, b : P` are incomparable with:
   - `D(a) ⊆ D(b)` (`∀ z, z < a → z < b`),
   - `U(b) \ U(a)` is a chain (`∀ u v, b < u → ¬ a < u → b < v → ¬ a < v → u ≤ v ∨ v ≤ u`),
   - `compProb P a b ≤ 1/2`,
   then `HasBalancedPair P`!
   (Proof: enumerate `B = {b} ∪ (U(b) \ U(a))` as `b₀ < b₁ < ... < b_{m-1}` with `b₀ = b`.
    For every extension `σ` in slot `j + 1` (`σ b_j < σ a`, and `σ a < σ b_{j+1}` if `j + 1 < m`),
    every element `z` strictly between `b_j` and `a` in `σ` is incomparable to BOTH `b_j` and `a`!
    Thus swapping `σ a` and `σ b_j` gives a valid linear extension in slot `j`, proving
    `q 0 ≥ q 1 ≥ ... ≥ q m`. Since `q 0 / N = compProb P a b ≤ 1/2`, either `q 0 / N ≥ 1/3`
    or some partial sum `compProb P a b_k ∈ [1/3, 2/3)`!)

3. `hasBalancedPair_of_veryGoodPair` & `hasBalancedPair_of_veryGoodPair_dual`:
   If `a ≠ b` are incomparable with `D(a) = D(b)` and BOTH `U(a) \ U(b)` and `U(b) \ U(a)` are
   chains (or dually `U(a) = U(b)` and `D(a) \ D(b)`, `D(b) \ D(a)` are chains), then
   `HasBalancedPair P`!
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- **Critical Pair Lemma**:
If `x, y : P` are incomparable with `D(x) ⊆ D(y)` and `U(y) ⊆ U(x)`, then
`1/2 ≤ compProb P x y`. -/
theorem compProb_ge_half_of_critical {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hD : ∀ z : P, z < x → z < y) (hU : ∀ z : P, y < z → x < z) :
    (1 / 2 : ℚ) ≤ compProb P x y := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hne : x ≠ y := fun h => hxy (h ▸ le_refl x)
  have hfin : (linExtSet P).Finite := linExtSet_finite P
  let A := {σ ∈ linExtSet P | σ y < σ x}
  let B := {σ ∈ linExtSet P | σ x < σ y}
  let swapFun (σ : OrderHom P ℕ) (p : P) : ℕ :=
    if p = x then σ y else if p = y then σ x else σ p
  have hswap_mono : ∀ σ ∈ A, Monotone (swapFun σ) := by
    rintro σ ⟨hσ, hyx_lt⟩ p q hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_refl _
    · dsimp only [swapFun]
      by_cases hp1 : p = x
      · rw [hp1] at hlt ⊢
        have hq1 : q ≠ x := ne_of_gt hlt
        have hq2 : q ≠ y := fun h => hxy (le_of_lt (h ▸ hlt))
        simp only [↓reduceIte, hq1, hq2]
        exact le_of_lt (lt_trans hyx_lt (strictMono_of_mem_linExtSet hσ hlt))
      · by_cases hp2 : p = y
        · rw [hp2] at hlt ⊢
          have hq1 : q ≠ x := fun h => hyx (le_of_lt (h ▸ hlt))
          have hq2 : q ≠ y := ne_of_gt hlt
          simp only [hne.symm, ↓reduceIte, hq1, hq2]
          exact le_of_lt (strictMono_of_mem_linExtSet hσ (hU q hlt))
        · by_cases hq1 : q = x
          · rw [hq1] at hlt ⊢
            simp only [hp1, hp2, ↓reduceIte]
            exact le_of_lt (strictMono_of_mem_linExtSet hσ (hD p hlt))
          · by_cases hq2 : q = y
            · rw [hq2] at hlt ⊢
              simp only [hp1, hp2, hne.symm, ↓reduceIte]
              exact le_of_lt (lt_trans (strictMono_of_mem_linExtSet hσ hlt) hyx_lt)
            · simp only [hp1, hp2, hq1, hq2, ↓reduceIte]
              exact σ.monotone hpq
  have hcard_le : A.ncard ≤ B.ncard := by
    have hA_fin : A.Finite := hfin.subset (fun _ h => h.1)
    have hB_fin : B.Finite := hfin.subset (fun _ h => h.1)
    let _ : Fintype A := hA_fin.fintype
    let _ : Fintype B := hB_fin.fintype
    rw [Set.ncard_eq_toFinset_card _ hA_fin, Set.ncard_eq_toFinset_card _ hB_fin]
    let f : A → B := fun ⟨σ, hσ⟩ =>
      ⟨⟨swapFun σ, hswap_mono σ hσ⟩, by
        refine ⟨?_, ?_⟩
        · change Set.range (swapFun σ) = Set.Icc 1 (Nat.card P)
          rw [← hσ.1]
          ext r
          constructor
          · rintro ⟨p, rfl⟩
            dsimp only [swapFun]
            by_cases h1 : p = x
            · simp only [h1, ↓reduceIte]; exact ⟨y, rfl⟩
            · by_cases h2 : p = y
              · rw [h2]; simp only [hne.symm, ↓reduceIte]; exact ⟨x, rfl⟩
              · simp only [h1, h2, ↓reduceIte]; exact ⟨p, rfl⟩
          · rintro ⟨p, rfl⟩
            by_cases h1 : p = x
            · rw [h1]; exact ⟨y, by simp [swapFun, hne.symm]⟩
            · by_cases h2 : p = y
              · rw [h2]; exact ⟨x, by simp [swapFun]⟩
              · exact ⟨p, by simp [swapFun, h1, h2]⟩
        · change swapFun σ x < swapFun σ y
          simp only [swapFun, ↓reduceIte, hne.symm]
          exact hσ.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨σ1, h1⟩ ⟨σ2, h2⟩ heq
      apply Subtype.ext
      ext p
      have hv := congrArg (fun (z : B) => z.1 p) heq
      by_cases hp1 : p = x
      · rw [hp1]
        have hv2 := congrArg (fun (z : B) => z.1 y) heq
        change swapFun σ1 y = swapFun σ2 y at hv2
        simpa [swapFun, hne.symm] using hv2
      · by_cases hp2 : p = y
        · rw [hp2]
          have hv2 := congrArg (fun (z : B) => z.1 x) heq
          change swapFun σ1 x = swapFun σ2 x at hv2
          simpa [swapFun] using hv2
        · change swapFun σ1 p = swapFun σ2 p at hv
          simpa [swapFun, hp1, hp2] using hv
    have hc := Fintype.card_le_of_injective f hf_inj
    simpa [Set.toFinset_card] using hc
  have hsum := compProb_add_swap hne
  have hle_prob : compProb P y x ≤ compProb P x y := by
    unfold compProb
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)
  linarith

/-- **Zaguia's Good Pair Theorem (Theorem 2 of arXiv:1610.00809)**:
If `a, b : P` are incomparable with `D(a) ⊆ D(b)`, `U(b) \ U(a)` a chain (possibly empty),
and `compProb P a b ≤ 1/2`, then `HasBalancedPair P`! -/
theorem hasBalancedPair_of_goodPair {a b : P} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hD : ∀ z : P, z < a → z < b)
    (hU_chain : ∀ u v : P, b < u → ¬ a < u → b < v → ¬ a < v → u ≤ v ∨ v ≤ u)
    (hprob : compProb P a b ≤ 1 / 2) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  -- Enumerate `Bset = {z : P | b ≤ z ∧ ¬ a < z}` as a chain `b_0 < b_1 < ... < b_{m-1}` with `b_0 = b`!
  let Bset : Set P := {z : P | b ≤ z ∧ ¬ a < z}
  let _ : Fintype Bset := Fintype.ofFinite Bset
  have hb_mem : b ∈ Bset := ⟨le_refl b, fun h => hab (le_of_lt h)⟩
  have hB_chain : ∀ u v : P, u ∈ Bset → v ∈ Bset → u ≤ v ∨ v ≤ u := by
    intro u v ⟨hbu, hnau⟩ ⟨hbv, hnav⟩
    rcases eq_or_lt_of_le hbu with rfl | hlt_u
    · exact Or.inl hbv
    · rcases eq_or_lt_of_le hbv with rfl | hlt_v
      · exact Or.inr (le_of_lt hlt_u)
      · exact hU_chain u v hlt_u hnau hlt_v hnav
  let linB : LinearOrder Bset :=
    { (inferInstance : PartialOrder Bset) with
      le_total := fun x y => hB_chain x.1 y.1 x.2 y.2
      toDecidableLE := Classical.decRel _ }
  let m : ℕ := Fintype.card Bset
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨b, hb_mem⟩⟩
  have _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let e : Fin m ≃o Bset := @Fintype.orderIsoFinOfCardEq Bset linB _ m rfl
  let bk : Fin m → P := fun i => (e i).1
  have hbk_ge_b : ∀ i : Fin m, b ≤ bk i := fun i => (e i).2.1
  have hbk_not_gt_a : ∀ i : Fin m, ¬ a < bk i := fun i => (e i).2.2
  have hbk_ne_a : ∀ i : Fin m, bk i ≠ a := fun i h => hba (h ▸ hbk_ge_b i)
  have hbk_not_le_a : ∀ i : Fin m, ¬ bk i ≤ a := fun i h => hba (le_trans (hbk_ge_b i) h)
  have hbk_not_ge_a : ∀ i : Fin m, ¬ a ≤ bk i := fun i h =>
    hbk_not_gt_a i (lt_of_le_of_ne h (hbk_ne_a i).symm)
  have hbk_strictMono : StrictMono bk := fun i j hij => e.strictMono hij
  have hbk_surj : ∀ z : P, b ≤ z → ¬ a < z → ∃ i : Fin m, bk i = z :=
    fun z hz1 hz2 => ⟨e.symm ⟨z, hz1, hz2⟩, by simp [bk]⟩
  have hb0_eq : bk ⟨0, hm_pos⟩ = b := by
    obtain ⟨i0, hi0⟩ := hbk_surj b (le_refl b) (fun h => hab (le_of_lt h))
    have h1 : b ≤ bk ⟨0, hm_pos⟩ := hbk_ge_b _
    have h2 : bk ⟨0, hm_pos⟩ ≤ bk i0 := hbk_strictMono.monotone (Nat.zero_le _)
    exact le_antisymm (hi0 ▸ h2) h1
  -- Slot j: number of elements of `Bset` strictly preceding `a` in `σ`!
  let slotCount (σ : OrderHom P ℕ) : ℕ := (Finset.univ.filter fun i : Fin m => σ (bk i) < σ a).card
  let Slot (j : ℕ) : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | slotCount σ = j}
  have hslot_le_m : ∀ σ, slotCount σ ≤ m := fun σ => by
    simpa [slotCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => σ (bk i) < σ a)
  have hlt_iff : ∀ σ ∈ linExtSet P, ∀ i : Fin m, σ (bk i) < σ a ↔ i.1 < slotCount σ := by
    intro σ hσ i
    let F : Finset (Fin m) := Finset.univ.filter fun k : Fin m => σ (bk k) < σ a
    have hdown : ∀ k1 k2 : Fin m, k1 ≤ k2 → k2 ∈ F → k1 ∈ F := by
      intro k1 k2 h12 hk2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk2 ⊢
      exact lt_of_le_of_lt (σ.monotone (hbk_strictMono.monotone h12)) hk2
    have hF_eq : F = Finset.univ.filter fun k : Fin m => k.1 < F.card := by
      have hsub : ∀ k : Fin m, k ∈ F → k.1 < F.card := by
        intro k hk
        have hIic : Finset.Iic k ⊆ F := fun x hx => hdown x k (Finset.mem_Iic.mp hx) hk
        have hc := Finset.card_le_card hIic
        rw [Fin.card_Iic] at hc; omega
      have hF_sub : F ⊆ Finset.univ.filter fun k : Fin m => k.1 < F.card :=
        fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsub k hk⟩
      have hcard_rhs : (Finset.univ.filter fun k : Fin m => k.1 < F.card).card = F.card := by
        have hle : F.card ≤ m := by simpa using Finset.card_le_univ F
        refine (Finset.card_bij (fun (k : Fin m) _ => k.1) ?_ ?_ ?_).trans (Finset.card_range F.card)
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro r hr; rw [Finset.mem_range] at hr; exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      exact Finset.eq_of_subset_of_card_le hF_sub (by omega)
    have hiF : i ∈ F ↔ σ (bk i) < σ a := by simp [F]
    rw [← hiF, hF_eq]; simp [slotCount, F]
  -- KEY LEMMA: `Slot (j + 1) ↪ Slot j` by swapping the positions of `a` and `bk j`!
  have hslot_anti : ∀ j : ℕ, j < m → (Slot (j + 1)).ncard ≤ (Slot j).ncard := by
    intro j hj
    let bj : P := bk ⟨j, hj⟩
    have hbj_ne_a : bj ≠ a := hbk_ne_a ⟨j, hj⟩
    let swapFun (σ : OrderHom P ℕ) (p : P) : ℕ :=
      if p = a then σ bj else if p = bj then σ a else σ p
    have hswap_mono : ∀ σ ∈ Slot (j + 1), Monotone (swapFun σ) := by
      rintro σ ⟨hσ, hcnt⟩ p q hpq
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact le_refl _
      · have hbj_lt_a : σ bj < σ a := (hlt_iff σ hσ ⟨j, hj⟩).mpr (by rw [hcnt]; exact Nat.lt_succ_self j)
        dsimp only [swapFun]
        by_cases hp1 : p = a
        · rw [hp1] at hlt ⊢
          have hq1 : q ≠ a := ne_of_gt hlt
          have hq2 : q ≠ bj := fun h => hbk_not_ge_a ⟨j, hj⟩ (le_of_lt (by rwa [h] at hlt))
          simp only [↓reduceIte, hq1, hq2]
          exact le_of_lt (lt_trans hbj_lt_a (strictMono_of_mem_linExtSet hσ hlt))
        · by_cases hp2 : p = bj
          · rw [hp2] at hlt ⊢
            have hq1 : q ≠ a := fun h => hbk_not_le_a ⟨j, hj⟩ (le_of_lt (h ▸ hlt))
            have hq2 : q ≠ bj := ne_of_gt hlt
            simp only [hbj_ne_a, ↓reduceIte, hq1, hq2]
            -- Must show `σ a ≤ σ q`!
            -- Suppose `σ q < σ a`: then `¬ a < q` (else `σ a < σ q`), and `b ≤ bj < q`, so `q ∈ Bset`!
            -- Hence `q = bk r` with `r > j`, so `r ≥ j + 1`, contradicting `slotCount σ = j + 1`!
            by_contra hlt_qa
            have hqa : σ q < σ a := not_le.mp hlt_qa
            have hnaq : ¬ a < q := fun haq => not_lt.mpr (le_of_lt hqa) (strictMono_of_mem_linExtSet hσ haq)
            obtain ⟨r, hr⟩ := hbk_surj q (le_trans (hbk_ge_b ⟨j, hj⟩) (le_of_lt hlt)) hnaq
            have hr_gt : (⟨j, hj⟩ : Fin m) < r := by
              by_contra hle
              exact not_lt_of_ge (hbk_strictMono.monotone (not_lt.mp hle)) (show bk ⟨j, hj⟩ < bk r from hr ▸ hlt)
            have hr_lt_cnt : r.1 < j + 1 := hcnt ▸ (hlt_iff σ hσ r).mp (hr.symm ▸ hqa)
            change j < r.1 at hr_gt
            omega
          · by_cases hq1 : q = a
            · rw [hq1] at hlt ⊢
              simp only [hp1, hp2, ↓reduceIte]
              -- `p < a` implies `p < b ≤ bj` (by `hD`), so `σ p < σ bj`!
              exact le_of_lt (strictMono_of_mem_linExtSet hσ (lt_of_lt_of_le (hD p hlt) (hbk_ge_b ⟨j, hj⟩)))
            · by_cases hq2 : q = bj
              · rw [hq2] at hlt ⊢
                simp only [hp1, hp2, hbj_ne_a, ↓reduceIte]
                exact le_of_lt (lt_trans (strictMono_of_mem_linExtSet hσ hlt) hbj_lt_a)
              · simp only [hp1, hp2, hq1, hq2, ↓reduceIte]
                exact σ.monotone hpq
    let swap (σ : OrderHom P ℕ) (hσ : σ ∈ Slot (j + 1)) : OrderHom P ℕ :=
      ⟨swapFun σ, hswap_mono σ hσ⟩
    have hswap_mem : ∀ σ (hσ : σ ∈ Slot (j + 1)), swap σ hσ ∈ Slot j := by
      intro σ hσ
      obtain ⟨hlin, hcnt⟩ := hσ
      have hbj_lt_a : σ bj < σ a := (hlt_iff σ hlin ⟨j, hj⟩).mpr (by rw [hcnt]; exact Nat.lt_succ_self j)
      have hlin' : swap σ ⟨hlin, hcnt⟩ ∈ linExtSet P := by
        change Set.range (swapFun σ) = Set.Icc 1 (Nat.card P)
        rw [← hlin]
        ext r
        constructor
        · rintro ⟨p, rfl⟩
          dsimp only [swapFun]
          by_cases h1 : p = a
          · simp only [h1, ↓reduceIte]; exact ⟨bj, rfl⟩
          · by_cases h2 : p = bj
            · rw [h2]; simp only [hbj_ne_a, ↓reduceIte]; exact ⟨a, rfl⟩
            · simp only [h1, h2, ↓reduceIte]; exact ⟨p, rfl⟩
        · rintro ⟨p, rfl⟩
          by_cases h1 : p = a
          · rw [h1]; exact ⟨bj, by simp [swapFun, hbj_ne_a]⟩
          · by_cases h2 : p = bj
            · rw [h2]; exact ⟨a, by simp [swapFun]⟩
            · exact ⟨p, by simp [swapFun, h1, h2]⟩
      refine ⟨hlin', ?_⟩
      -- In `swap σ`, `bk i < a` iff `i.1 < j`!
      have hfilt : (Finset.univ.filter fun i : Fin m => swap σ ⟨hlin, hcnt⟩ (bk i) < swap σ ⟨hlin, hcnt⟩ a) =
          Finset.univ.filter fun i : Fin m => i.1 < j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsa' : swap σ ⟨hlin, hcnt⟩ a = σ bj := by change swapFun σ a = σ bj; simp [swapFun]
        rw [hsa']
        by_cases hij : i.1 = j
        · have heq : bk i = bj := by simp [bj, show i = ⟨j, hj⟩ from Fin.ext hij]
          change swapFun σ (bk i) < σ bj ↔ i.1 < j
          rw [heq]; simp only [swapFun, hbj_ne_a, ↓reduceIte]; omega
        · have hne_bj : bk i ≠ bj := fun h => hij (congrArg Fin.val (hbk_strictMono.injective h))
          change swapFun σ (bk i) < σ bj ↔ i.1 < j
          simp only [swapFun, hbk_ne_a i, hne_bj, ↓reduceIte]
          constructor
          · intro hlt
            by_contra hge
            have hle : (⟨j, hj⟩ : Fin m) ≤ i := not_lt.mp hge
            exact not_lt.mpr (σ.monotone (hbk_strictMono.monotone hle)) hlt
          · intro hi_lt
            exact strictMono_of_mem_linExtSet hlin (hbk_strictMono hi_lt)
      change (Finset.univ.filter fun i : Fin m => swap σ ⟨hlin, hcnt⟩ (bk i) < swap σ ⟨hlin, hcnt⟩ a).card = j
      rw [hfilt]
      refine (Finset.card_bij (fun (i : Fin m) _ => i.1) ?_ ?_ ?_).trans (Finset.card_range j)
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    have hswap_inj : ∀ σ1 (h1 : σ1 ∈ Slot (j + 1)) σ2 (h2 : σ2 ∈ Slot (j + 1)),
        swap σ1 h1 = swap σ2 h2 → σ1 = σ2 := by
      intro σ1 _ σ2 _ heq
      ext p
      by_cases hp1 : p = a
      · rw [hp1]
        have hv := congrArg (fun (f : OrderHom P ℕ) => f bj) heq
        change swapFun σ1 bj = swapFun σ2 bj at hv
        simpa [swapFun, hbj_ne_a] using hv
      · by_cases hp2 : p = bj
        · rw [hp2]
          have hv := congrArg (fun (f : OrderHom P ℕ) => f a) heq
          change swapFun σ1 a = swapFun σ2 a at hv
          simpa [swapFun] using hv
        · have hv := congrArg (fun (f : OrderHom P ℕ) => f p) heq
          change swapFun σ1 p = swapFun σ2 p at hv
          simpa [swapFun, hp1, hp2] using hv
    have hfin1 : (Slot (j + 1)).Finite := (linExtSet_finite P).subset (fun _ h => h.1)
    have hfin0 : (Slot j).Finite := (linExtSet_finite P).subset (fun _ h => h.1)
    let _ : Fintype (Slot (j + 1)) := hfin1.fintype
    let _ : Fintype (Slot j) := hfin0.fintype
    rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin0]
    have hinj_coe : Function.Injective (fun x : Slot (j + 1) => (⟨swap x.1 x.2, hswap_mem x.1 x.2⟩ : Slot j)) :=
      fun x y h => Subtype.ext (hswap_inj x.1 x.2 y.1 y.2 (congrArg Subtype.val h))
    simpa [Set.toFinset_card] using Fintype.card_le_of_injective _ hinj_coe
  -- Now finish identically to `WidthTwo.lean`: partial sums of `q j = (Slot j).ncard`!
  have hq_le_q0 : ∀ j : ℕ, j ≤ m → (Slot j).ncard ≤ (Slot 0).ncard := by
    intro j
    induction j with
    | zero => intro _; exact le_refl _
    | succ k ih => intro hk; exact le_trans (hslot_anti k (by omega)) (ih (by omega))
  let q (j : ℕ) : ℕ := (Slot j).ncard
  let N : ℕ := (linExtSet P).ncard
  have hN_pos : 0 < N := linExtSet_ncard_pos P
  have hdisj_slot : ∀ i j : ℕ, i ≠ j → Disjoint (Slot i) (Slot j) := by
    intro i j hij; rw [Set.disjoint_left]; rintro σ ⟨_, h1⟩ ⟨_, h2⟩; exact hij (h1.symm.trans h2)
  have hsum_range : ∀ k : ℕ, (⋃ j ∈ Finset.range k, Slot j).ncard = ∑ j ∈ Finset.range k, q j := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
      have hunion : (⋃ j ∈ insert r (Finset.range r), Slot j) = Slot r ∪ (⋃ j ∈ Finset.range r, Slot j) := by
        ext σ; simp
      have hdisj_r : Disjoint (Slot r) (⋃ j ∈ Finset.range r, Slot j) := by
        rw [Set.disjoint_right]; intro σ hσ hr
        simp only [Set.mem_iUnion, Finset.mem_range] at hσ
        rcases hσ with ⟨j, hj, hσj⟩; exact (hdisj_slot r j (by omega)).le_bot ⟨hr, hσj⟩
      have hfin_r : (Slot r).Finite := (linExtSet_finite P).subset (fun _ h => h.1)
      have hfin_u : (⋃ j ∈ Finset.range r, Slot j).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet _) (fun j _ => (linExtSet_finite P).subset (fun _ h => h.1))
      rw [hunion, Set.ncard_union_eq hdisj_r hfin_r hfin_u, ih]
  have hall_eq : (⋃ j ∈ Finset.range (m + 1), Slot j) = linExtSet P := by
    ext σ; simp only [Set.mem_iUnion, Finset.mem_range, Slot, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hσ, _⟩ => hσ, fun hσ => ⟨slotCount σ, Nat.lt_succ_of_le (hslot_le_m σ), hσ, rfl⟩⟩
  have hsum_all : ∑ j ∈ Finset.range (m + 1), q j = N := by rw [← hsum_range (m + 1), hall_eq]
  have hlt_eq_union : ∀ k : Fin m,
      {σ ∈ linExtSet P | σ a < σ (bk k)} = ⋃ j ∈ Finset.range (k.1 + 1), Slot j := by
    intro k; ext σ; simp only [Set.mem_iUnion, Finset.mem_range, Slot, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hσ, hlt⟩
      have hnot : ¬ σ (bk k) < σ a := not_lt.mpr (le_of_lt hlt)
      have hle : slotCount σ ≤ k.1 := not_lt.mp ((hlt_iff σ hσ k).not.mp hnot)
      exact ⟨slotCount σ, Nat.lt_succ_of_le hle, hσ, rfl⟩
    · rintro ⟨j, hj, hσ, hcnt⟩
      refine ⟨hσ, ?_⟩
      have hne : σ a ≠ σ (bk k) := fun h => (hbk_ne_a k).symm (injective_of_mem_linExtSet hσ h)
      have hnot : ¬ σ (bk k) < σ a := fun h => by have := (hlt_iff σ hσ k).mp h; omega
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
  have hcomp_eq : ∀ k : Fin m,
      compProb P a (bk k) = ((∑ j ∈ Finset.range (k.1 + 1), q j : ℕ) : ℚ) / (N : ℚ) := by
    intro k; unfold compProb; rw [hlt_eq_union k, hsum_range (k.1 + 1)]
  by_cases h13 : (1 / 3 : ℚ) ≤ compProb P a b
  · exact ⟨a, b, ⟨h13, by linarith⟩⟩
  · have hq0_lt : 3 * q 0 < N := by
      have h0 : compProb P a b = (q 0 : ℚ) / (N : ℚ) := by
        rw [← hb0_eq, hcomp_eq ⟨0, hm_pos⟩]; simp
      rw [h0] at h13; push Not at h13
      have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
      rw [div_lt_iff₀ hNq] at h13
      have : ((3 * q 0 : ℕ) : ℚ) < (N : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have hqj_lt : ∀ j ≤ m, 3 * q j < N := fun j hj =>
      lt_of_le_of_lt (Nat.mul_le_mul_left 3 (hq_le_q0 j hj)) hq0_lt
    let Psum (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), q j
    have hex : ∃ k : ℕ, N ≤ 3 * Psum k := ⟨m, by dsimp only [Psum]; rw [hsum_all]; omega⟩
    let k := Nat.find hex
    have hk_spec : N ≤ 3 * Psum k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec; simp only [Psum, zero_add, Finset.range_one, Finset.sum_singleton] at hk_spec; omega
    have hk_prev : 3 * Psum (k - 1) < N := by have := Nat.find_min hex (show k - 1 < k by omega); omega
    have hk_le_m : k ≤ m := Nat.find_min' hex (by dsimp only [Psum]; rw [hsum_all]; omega)
    have hk_lt_m : k < m := by
      by_contra hge; have hkm : k = m := by omega
      have hstep : Psum m = Psum (m - 1) + q m := by
        dsimp only [Psum]
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]; exact Finset.sum_range_succ q m
      rw [hkm] at hk_prev; have hqm := hqj_lt m (le_refl m); have hpm : Psum m = N := hsum_all; omega
    have hstep : Psum k = Psum (k - 1) + q k := by
      dsimp only [Psum]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]; exact Finset.sum_range_succ q k
    have hqk : 3 * q k < N := hqj_lt k (le_of_lt hk_lt_m)
    have hupper : 3 * Psum k ≤ 2 * N := by omega
    refine ⟨a, bk ⟨k, hk_lt_m⟩, ?_⟩
    rw [hcomp_eq ⟨k, hk_lt_m⟩]
    have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
    have hlo_q : (N : ℚ) ≤ 3 * (Psum k : ℚ) := by exact_mod_cast hk_spec
    have hhi_q : 3 * (Psum k : ℚ) ≤ 2 * (N : ℚ) := by exact_mod_cast hupper
    exact ⟨by rw [le_div_iff₀ hNq]; dsimp only [Psum] at hlo_q; linarith,
           by rw [div_le_iff₀ hNq]; dsimp only [Psum] at hhi_q; linarith⟩

/-- **Zaguia's Very Good Pair Theorem**:
If `a, b : P` are incomparable with `D(a) = D(b)` and BOTH `U(a) \ U(b)` and `U(b) \ U(a)` are
chains, then `HasBalancedPair P`! (No probability assumption needed!) -/
theorem hasBalancedPair_of_veryGoodPair {a b : P} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hD : ∀ z : P, z < a ↔ z < b)
    (hUa : ∀ u v : P, a < u → ¬ b < u → a < v → ¬ b < v → u ≤ v ∨ v ≤ u)
    (hUb : ∀ u v : P, b < u → ¬ a < u → b < v → ¬ a < v → u ≤ v ∨ v ≤ u) :
    HasBalancedPair P := by
  have hne : a ≠ b := fun h => hab (h ▸ le_refl a)
  by_cases hle : compProb P a b ≤ 1 / 2
  · exact hasBalancedPair_of_goodPair hab hba (fun z h => (hD z).mp h) hUb hle
  · have hsum := compProb_add_swap hne
    exact hasBalancedPair_of_goodPair hba hab (fun z h => (hD z).mpr h) hUa (by linarith)

/-- **Dual Very Good Pair Theorem**:
If `a, b : P` are incomparable with `U(a) = U(b)` and BOTH `D(a) \ D(b)` and `D(b) \ D(a)` are
chains, then `HasBalancedPair P`! -/
theorem hasBalancedPair_of_veryGoodPair_dual {a b : P} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hU : ∀ z : P, a < z ↔ b < z)
    (hDa : ∀ u v : P, u < a → ¬ u < b → v < a → ¬ v < b → u ≤ v ∨ v ≤ u)
    (hDb : ∀ u v : P, u < b → ¬ u < a → v < b → ¬ v < a → u ≤ v ∨ v ≤ u) :
    HasBalancedPair P := by
  rw [← hasBalancedPair_dual]
  exact hasBalancedPair_of_veryGoodPair (P := Pᵒᵈ) (a := OrderDual.toDual a) (b := OrderDual.toDual b)
    hba hab (fun z => hU (OrderDual.ofDual z))
    (fun u v h1 h2 h3 h4 => (hDa (OrderDual.ofDual u) (OrderDual.ofDual v) h1 h2 h3 h4).symm)
    (fun u v h1 h2 h3 h4 => (hDb (OrderDual.ofDual u) (OrderDual.ofDual v) h1 h2 h3 h4).symm)

end Conj1323
