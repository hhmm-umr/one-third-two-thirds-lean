import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.WidthTwo
import Conj1323.GoodPairs
import Conj1323.AutonomousBalance

/-!
# Chain-Plus-Antichain Posets (`P = C ∪ A`) — Arbitrary Width & Arbitrary Height

We prove a clean, self-contained theorem for an infinite non-semiorder family of interval orders
of **arbitrary width** and **arbitrary height** (allowing arbitrary `3 + 1`s, cover-graph cycles,
and cover-`N`s), with ZERO `sorry`:

* **`hasBalancedPair_of_chain_union_antichain`** & **`upstream_of_chain_union_antichain`**:
  Every finite non-total poset `P` covered by a chain `C` and an antichain `A`
  (`∀ x : P, x ∈ C ∨ x ∈ A`, `C` totally ordered, `A` pairwise incomparable) satisfies
  `HasBalancedPair P`!

## Proof Overview (3 Clean Steps)
1. By strong induction on `|P|`, eliminate any unique minimum or unique maximum (`Modules`).
   If `|A| ≤ 1`, `P` has width `≤ 2` (`Linial 1984`). If `|C| = 0`, `A` has twins.
2. Since `A` is an antichain, every `D(a)` and `U(a)` (`a ∈ A`) is an initial/final segment of the
   chain `C`. If any two `a ≠ b ∈ A` satisfy `D(a) = D(b)` (`VeryGoodPair`), `U(a) = U(b)` (dual
   `VeryGoodPair`), or `D(a) ⊆ D(b) ∧ U(a) ⊆ U(b)` (`NestedGoodPair`), we are done immediately.
3. Otherwise `A = {a₀, ..., a_{k-1}}` satisfies `∅ = D(a₀) ⊂ D(a₁) ⊂ ... ⊂ D(a_{k-1})` and
   `U(a₀) ⊃ U(a₁) ⊃ ... ⊃ U(a_{k-1})`. Let `c_{r₀}` be the least element of `U(a₀)` in `C`
   (`1 ≤ r₀ < |C|`). Partitioning `linExtSet P` into `Q_0, ..., Q_{r₀}` by the gap of `a₀` along `C`:
   - Swapping `a₀ ↔ c_j` injects `Q_j` into `Q_{j+1}`, giving `|Q_0| ≤ |Q_1| ≤ ... ≤ |Q_{r₀}|`.
   - Conditioning on `τ = σ|_{P \ {a₀}}`, every fiber has size `τ(c_{r₀})`, of which
     `τ(c_{r₀}) - τ(c_{r₀ - 1}) ≤ 1 + r₀ ≤ 2 * r₀ ≤ 2 * τ(c_{r₀ - 1})` lie in `Q_{r₀}`,
     proving `3 * |Q_{r₀}| ≤ 2 * |linExtSet P|` (pointwise on EVERY fiber!).
   - Either `Q_{r₀}` itself balances `(c_{r₀ - 1}, a₀)` or the first partial sum `≥ 1/3` balances `(a₀, c_t)`!
-/

namespace Conj1323

open Set Finset

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- Helper: Deleting a single element `a₀` from a linear extension `σ ∈ linExtSet P` compresses
ranks to a linear extension `delExt a₀ σ ∈ linExtSet {p : P // p ≠ a₀}`! -/
private noncomputable def compressDel (a₀ : P) (σ : OrderHom P ℕ) :
    OrderHom {p : P // p ≠ a₀} ℕ where
  toFun q := if σ q.1 < σ a₀ then σ q.1 else σ q.1 - 1
  monotone' := by
    intro q1 q2 hq
    have hσ := σ.monotone hq
    dsimp only
    split_ifs <;> omega

/-- Helper: Inserting `a₀` into `τ ∈ linExtSet {p : P // p ≠ a₀}` at rank `pos` (`1 ≤ pos ≤ τ(c)`)
when `a₀` is minimal and `∀ z, a₀ < z ↔ c ≤ z` produces a valid linear extension of `P`! -/
private noncomputable def insertAt [DecidableEq P] (a₀ : P) (τ : OrderHom {p : P // p ≠ a₀} ℕ) (pos : ℕ)
    (ha₀_min : ∀ z : P, ¬ z < a₀) {c : {p : P // p ≠ a₀}}
    (ha₀_up : ∀ z : P, a₀ < z ↔ c.1 ≤ z)
    (hpos_le : pos ≤ τ c) : OrderHom P ℕ where
  toFun p :=
    if hp : p = a₀ then pos
    else if τ ⟨p, hp⟩ < pos then τ ⟨p, hp⟩ else τ ⟨p, hp⟩ + 1
  monotone' := by
    intro x y hxy
    dsimp only
    by_cases hx : x = a₀ <;> by_cases hy : y = a₀
    · simp [hx, hy]
    · simp only [hx, hy, ↓reduceDIte]
      have hlt : a₀ < y := lt_of_le_of_ne (hx ▸ hxy) (Ne.symm hy)
      have hcy : c ≤ ⟨y, hy⟩ := (ha₀_up y).mp hlt
      have hτ : τ c ≤ τ ⟨y, hy⟩ := τ.monotone hcy
      split_ifs <;> omega
    · exfalso
      exact ha₀_min x (lt_of_le_of_ne (hy ▸ hxy) hx)
    · simp only [hx, hy, ↓reduceDIte]
      have hτ : τ ⟨x, hx⟩ ≤ τ ⟨y, hy⟩ := τ.monotone hxy
      split_ifs <;> omega

private lemma insertAt_apply [DecidableEq P] (a₀ : P) (τ : OrderHom {p : P // p ≠ a₀} ℕ) (pos : ℕ)
    (ha₀_min : ∀ z : P, ¬ z < a₀) {c : {p : P // p ≠ a₀}}
    (ha₀_up : ∀ z : P, a₀ < z ↔ c.1 ≤ z) (hpos_le : pos ≤ τ c) (p : P) :
    insertAt a₀ τ pos ha₀_min ha₀_up hpos_le p =
      if hp : p = a₀ then pos else if τ ⟨p, hp⟩ < pos then τ ⟨p, hp⟩ else τ ⟨p, hp⟩ + 1 := rfl

/-- Core fiber-counting lemma for a minimal element `a₀` with unique upper cover `c`:
for any `d < c` (`d ≠ a₀`), if EVERY `τ ∈ linExtSet (P \ {a₀})` satisfies
`3 * (τ c - τ d) ≤ 2 * τ c` (equivalently `τ c - τ d ≤ 2 * τ d`), then
`3 * {σ ∈ linExtSet P | σ d < σ a₀}.ncard ≤ 2 * (linExtSet P).ncard`! -/
private lemma fiber_bound_of_unique_upperCover {a₀ d c : P}
    (ha₀_min : ∀ z : P, ¬ z < a₀)
    (ha₀_up : ∀ z : P, a₀ < z ↔ c ≤ z)
    (hdc : d < c) (hda : d ≠ a₀) (hca : c ≠ a₀)
    (hpointwise : ∀ τ ∈ linExtSet {p : P // p ≠ a₀},
      3 * (τ ⟨c, hca⟩ - τ ⟨d, hda⟩) ≤ 2 * τ ⟨c, hca⟩) :
    3 * {σ ∈ linExtSet P | σ d < σ a₀}.ncard ≤ 2 * (linExtSet P).ncard := by
  classical
  let Q := {p : P // p ≠ a₀}
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard : Nat.card P = Nat.card Q + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hc := Fintype.card_subtype_compl (fun p : P => p = a₀)
    rw [Fintype.card_subtype_eq] at hc
    have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨a₀⟩
    have hsub : Fintype.card Q = Fintype.card P - 1 := by convert hc using 1
    omega
  -- Check `compressDel` maps `linExtSet P` into `linExtSet Q`!
  have hcomp_mem : ∀ σ ∈ linExtSet P, compressDel a₀ σ ∈ linExtSet Q := by
    intro σ hσ
    change Set.range (compressDel a₀ σ) = Set.Icc 1 (Nat.card Q)
    ext k; constructor
    · rintro ⟨q, rfl⟩
      have h1 := mem_Icc_of_mem_linExtSet hσ q.1
      have h2 := mem_Icc_of_mem_linExtSet hσ a₀
      have hne : σ q.1 ≠ σ a₀ := fun h => q.2 (injective_of_mem_linExtSet hσ h)
      change 1 ≤ (if σ q.1 < σ a₀ then σ q.1 else σ q.1 - 1) ∧
        (if σ q.1 < σ a₀ then σ q.1 else σ q.1 - 1) ≤ Nat.card Q
      split_ifs <;> omega
    · rintro ⟨hk1, hkQ⟩
      by_cases hlt : k < σ a₀
      · have hmem : k ∈ Set.Icc 1 (Nat.card P) := ⟨hk1, by omega⟩
        rw [← hσ] at hmem; rcases hmem with ⟨p, hp⟩
        have hpa : p ≠ a₀ := fun h => by subst h; omega
        exact ⟨⟨p, hpa⟩, by change (if σ p < σ a₀ then σ p else σ p - 1) = k; simp [hp, hlt]⟩
      · have hmem : k + 1 ∈ Set.Icc 1 (Nat.card P) := ⟨by omega, by omega⟩
        rw [← hσ] at hmem; rcases hmem with ⟨p, hp⟩
        have hpa : p ≠ a₀ := fun h => by subst h; omega
        exact ⟨⟨p, hpa⟩, by
          change (if σ p < σ a₀ then σ p else σ p - 1) = k
          rw [if_neg (by omega), hp]; omega⟩
  -- Check `insertAt` maps `(τ, pos)` (`1 ≤ pos ≤ τ c`) into `linExtSet P` with `compressDel = τ` and `σ a₀ = pos`!
  have hins_mem : ∀ (τ : OrderHom Q ℕ) (hτ : τ ∈ linExtSet Q) (pos : ℕ) (hp1 : 1 ≤ pos)
      (hpc : pos ≤ τ ⟨c, hca⟩),
      insertAt a₀ τ pos ha₀_min ha₀_up hpc ∈ linExtSet P := by
    intro τ hτ pos hp1 hpc
    have hτc_le : τ ⟨c, hca⟩ ≤ Nat.card Q := (mem_Icc_of_mem_linExtSet hτ ⟨c, hca⟩).2
    change Set.range (insertAt a₀ τ pos ha₀_min ha₀_up hpc) = Set.Icc 1 (Nat.card P)
    ext k; constructor
    · rintro ⟨p, rfl⟩
      rw [insertAt_apply]
      by_cases hp : p = a₀
      · simp only [hp, ↓reduceDIte]; exact ⟨hp1, by omega⟩
      · simp only [hp, ↓reduceDIte]
        have h1 := mem_Icc_of_mem_linExtSet hτ ⟨p, hp⟩
        split_ifs <;> exact ⟨by omega, by omega⟩
    · rintro ⟨hk1, hkP⟩
      by_cases hkp : k = pos
      · refine ⟨a₀, ?_⟩
        rw [insertAt_apply]; simp [hkp]
      · by_cases hlt : k < pos
        · have hkQ : k ∈ Set.Icc 1 (Nat.card Q) := ⟨hk1, by omega⟩
          rw [← hτ] at hkQ; rcases hkQ with ⟨⟨qv, hqv⟩, hq⟩
          refine ⟨qv, ?_⟩
          rw [insertAt_apply]
          simp only [hqv, ↓reduceDIte]
          rw [if_pos (by omega), hq]
        · have hkQ : k - 1 ∈ Set.Icc 1 (Nat.card Q) := ⟨by omega, by omega⟩
          rw [← hτ] at hkQ; rcases hkQ with ⟨⟨qv, hqv⟩, hq⟩
          refine ⟨qv, ?_⟩
          rw [insertAt_apply]
          have hnot : ¬ τ ⟨qv, hqv⟩ < pos := by omega
          simp only [hqv, ↓reduceDIte, hnot, ↓reduceIte]; omega
  -- Exact bijection between `linExtSet P` and `Σ τ ∈ ExtQ, Fin (τ c)`!
  let ExtP : Finset (OrderHom P ℕ) := (linExtSet_finite P).toFinset
  let ExtQ : Finset (OrderHom Q ℕ) := (linExtSet_finite Q).toFinset
  have hExtP_card : ExtP.card = (linExtSet P).ncard := (Set.ncard_eq_toFinset_card _ (linExtSet_finite P)).symm
  let BadP : Finset (OrderHom P ℕ) := ExtP.filter fun σ => σ d < σ a₀
  have hBadP_card : BadP.card = {σ ∈ linExtSet P | σ d < σ a₀}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext σ; simp [BadP, ExtP]
  -- Partition `ExtP` and `BadP` by fibers of `compressDel a₀` over `ExtQ`!
  have hExtP_sum : ExtP.card = ∑ τ ∈ ExtQ, (ExtP.filter fun σ => compressDel a₀ σ = τ).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hσ
        have hmem := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp hσ
        exact ⟨compressDel a₀ σ, (Set.Finite.mem_toFinset (linExtSet_finite Q)).mpr (hcomp_mem σ hmem), hσ, rfl⟩
      · rintro ⟨_, _, hσ, _⟩; exact hσ
    · intro τ1 _ τ2 _ hne
      exact Finset.disjoint_left.mpr fun σ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hBadP_sum : BadP.card = ∑ τ ∈ ExtQ, (BadP.filter fun σ => compressDel a₀ σ = τ).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hσ
        have hσP := (Finset.mem_filter.mp hσ).1
        have hmem := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp hσP
        exact ⟨compressDel a₀ σ, (Set.Finite.mem_toFinset (linExtSet_finite Q)).mpr (hcomp_mem σ hmem), hσ, rfl⟩
      · rintro ⟨_, _, hσ, _⟩; exact hσ
    · intro τ1 _ τ2 _ hne
      exact Finset.disjoint_left.mpr fun σ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Compute exact fiber sizes for every `τ ∈ ExtQ`!
  have hfiber_tot : ∀ τ ∈ ExtQ, (ExtP.filter fun σ => compressDel a₀ σ = τ).card = τ ⟨c, hca⟩ := by
    intro τ hτQ
    have hτ : τ ∈ linExtSet Q := (Set.Finite.mem_toFinset (linExtSet_finite Q)).mp hτQ
    have hbi : (ExtP.filter fun σ => compressDel a₀ σ = τ).card = (Finset.Icc 1 (τ ⟨c, hca⟩)).card := by
      refine Finset.card_bij (fun σ _ => σ a₀) ?_ ?_ ?_
      · intro σ hσ
        rcases Finset.mem_filter.mp hσ with ⟨hσP, hcomp⟩
        have hσ_mem : σ ∈ linExtSet P := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp hσP
        have hlt_ac : σ a₀ < σ c := strictMono_of_mem_linExtSet hσ_mem ((ha₀_up c).mpr (le_refl c))
        have hτc : τ ⟨c, hca⟩ = σ c - 1 := by
          have := congrArg (fun f : OrderHom Q ℕ => f ⟨c, hca⟩) hcomp
          change (if σ c < σ a₀ then σ c else σ c - 1) = τ ⟨c, hca⟩ at this
          rw [if_neg (by omega)] at this; exact this.symm
        exact Finset.mem_Icc.mpr ⟨(mem_Icc_of_mem_linExtSet hσ_mem a₀).1, by omega⟩
      · intro σ1 h1 σ2 h2 heq
        rcases Finset.mem_filter.mp h1 with ⟨hσ1, hc1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hσ2, hc2⟩
        have h1m := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp hσ1
        have h2m := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp hσ2
        ext p
        by_cases hp : p = a₀
        · exact hp ▸ heq
        · have hq : compressDel a₀ σ1 ⟨p, hp⟩ = compressDel a₀ σ2 ⟨p, hp⟩ := by rw [hc1, hc2]
          change (if σ1 p < σ1 a₀ then σ1 p else σ1 p - 1) = (if σ2 p < σ2 a₀ then σ2 p else σ2 p - 1) at hq
          have hne1 : σ1 p ≠ σ1 a₀ := fun h => hp (injective_of_mem_linExtSet h1m h)
          have hne2 : σ2 p ≠ σ2 a₀ := fun h => hp (injective_of_mem_linExtSet h2m h)
          split_ifs at hq <;> omega
      · intro pos hpos
        rcases Finset.mem_Icc.mp hpos with ⟨hp1, hpc⟩
        let σ := insertAt a₀ τ pos ha₀_min ha₀_up hpc
        have hσ_mem : σ ∈ linExtSet P := hins_mem τ hτ pos hp1 hpc
        have hcomp : compressDel a₀ σ = τ := by
          ext ⟨qv, hqv⟩
          change (if σ qv < σ a₀ then σ qv else σ qv - 1) = τ ⟨qv, hqv⟩
          dsimp only [σ]
          rw [insertAt_apply, insertAt_apply]
          simp only [hqv, ↓reduceDIte]
          split_ifs <;> omega
        refine ⟨σ, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset (linExtSet_finite P)).mpr hσ_mem, hcomp⟩, ?_⟩
        dsimp only [σ]; rw [insertAt_apply]; simp
    rw [hbi, Nat.card_Icc]; omega
  have hfiber_bad : ∀ τ ∈ ExtQ, (BadP.filter fun σ => compressDel a₀ σ = τ).card ≤ τ ⟨c, hca⟩ - τ ⟨d, hda⟩ := by
    intro τ hτQ
    have hτ : τ ∈ linExtSet Q := (Set.Finite.mem_toFinset (linExtSet_finite Q)).mp hτQ
    have hle : (BadP.filter fun σ => compressDel a₀ σ = τ).card ≤ (Finset.Ioc (τ ⟨d, hda⟩) (τ ⟨c, hca⟩)).card := by
      refine Finset.card_le_card_of_injOn (fun σ => σ a₀) ?_ ?_
      · intro σ hσ
        rcases Finset.mem_filter.mp hσ with ⟨hbad, hcomp⟩
        rcases Finset.mem_filter.mp hbad with ⟨hσP, hda_lt⟩
        have hσ_mem := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp hσP
        have hlt_ac : σ a₀ < σ c := strictMono_of_mem_linExtSet hσ_mem ((ha₀_up c).mpr (le_refl c))
        have hτc : τ ⟨c, hca⟩ = σ c - 1 := by
          have := congrArg (fun f : OrderHom Q ℕ => f ⟨c, hca⟩) hcomp
          change (if σ c < σ a₀ then σ c else σ c - 1) = τ ⟨c, hca⟩ at this
          rw [if_neg (by omega)] at this; exact this.symm
        have hτd : τ ⟨d, hda⟩ = σ d := by
          have := congrArg (fun f : OrderHom Q ℕ => f ⟨d, hda⟩) hcomp
          change (if σ d < σ a₀ then σ d else σ d - 1) = τ ⟨d, hda⟩ at this
          rw [if_pos hda_lt] at this; exact this.symm
        exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr (by dsimp only; exact ⟨by omega, by omega⟩))
      · intro σ1 h1 σ2 h2 heq
        dsimp only at heq
        rcases Finset.mem_filter.mp h1 with ⟨hb1, hc1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hb2, hc2⟩
        have h1m := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp (Finset.mem_filter.mp hb1).1
        have h2m := (Set.Finite.mem_toFinset (linExtSet_finite P)).mp (Finset.mem_filter.mp hb2).1
        ext p
        by_cases hp : p = a₀
        · exact hp ▸ heq
        · have hq : compressDel a₀ σ1 ⟨p, hp⟩ = compressDel a₀ σ2 ⟨p, hp⟩ := by rw [hc1, hc2]
          change (if σ1 p < σ1 a₀ then σ1 p else σ1 p - 1) = (if σ2 p < σ2 a₀ then σ2 p else σ2 p - 1) at hq
          have hne1 : σ1 p ≠ σ1 a₀ := fun h => hp (injective_of_mem_linExtSet h1m h)
          have hne2 : σ2 p ≠ σ2 a₀ := fun h => hp (injective_of_mem_linExtSet h2m h)
          split_ifs at hq <;> omega
    simpa [Nat.card_Ioc] using hle
  -- Sum the pointwise inequality `3 * bad(τ) ≤ 2 * tot(τ)` over `τ ∈ ExtQ`!
  rw [← hExtP_card, ← hBadP_card, hExtP_sum, hBadP_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ hτQ => ?_
  have h1 := hfiber_bad τ hτQ
  have h2 := hfiber_tot τ hτQ
  have h3 := hpointwise τ ((Set.Finite.mem_toFinset (linExtSet_finite Q)).mp hτQ)
  omega

/-- **Chain-Plus-Antichain Theorem (Arbitrary Width & Arbitrary Height!)**:
Every finite non-total poset `P` covered by a chain `C` and an antichain `A` satisfies
`HasBalancedPair P`! -/
theorem hasBalancedPair_of_chain_union_antichain
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (C A : Set P) (hcov : ∀ x : P, x ∈ C ∨ x ∈ A)
    (hC_chain : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)
    (hA_anti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x ≤ y) :
    HasBalancedPair P := by
  classical
  suffices h : ∀ n : ℕ, ∀ (Q : Type u) [Finite Q] [PartialOrder Q],
      Nat.card Q = n → ¬ Std.Total (α := Q) (· ≤ ·) →
      ∀ (C A : Set Q), (∀ x : Q, x ∈ C ∨ x ∈ A) →
        (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) →
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x ≤ y) → HasBalancedPair Q from
    h (Nat.card P) P rfl hnt C A hcov hC_chain hA_anti
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard hQnt C A hcov hC_chain hA_anti
    let _ : Fintype Q := Fintype.ofFinite Q
    -- Make `A` disjoint from `C` by replacing `A` with `A \ C`!
    let A' : Set Q := A \ C
    have hcov' : ∀ x : Q, x ∈ C ∨ x ∈ A' := fun x => by
      by_cases hx : x ∈ C; exact Or.inl hx; exact Or.inr ⟨(hcov x).resolve_left hx, hx⟩
    have hA'_anti : ∀ x ∈ A', ∀ y ∈ A', x ≠ y → ¬ x ≤ y := fun x hx y hy hne => hA_anti x hx.1 y hy.1 hne
    -- Step 1: Eliminate any universal minimum `b`!
    by_cases hbot : ∃ b : Q, ∀ x : Q, b ≤ x
    · obtain ⟨b, hb⟩ := hbot
      rw [hasBalancedPair_iff_erase_bot hb]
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
        by_cases hx : x = b; exact Or.inl (hx ▸ hb y)
        by_cases hy : y = b; exact Or.inr (hy ▸ hb x)
        exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
      exact ih _ hQ'_card Q' rfl hQ'_nt {x : Q' | x.1 ∈ C} {x : Q' | x.1 ∈ A'}
        (fun x => hcov' x.1) (fun x hx y hy => hC_chain x.1 hx y.1 hy)
        (fun x hx y hy hne => hA'_anti x.1 hx y.1 hy (fun h => hne (Subtype.ext h)))
    · -- Step 2: If `|A'| ≤ 1`, then `Q` has width ≤ 2 ⇒ `Linial 1984`!
      let Afin : Finset Q := (Set.toFinite A').toFinset
      let Cfin : Finset Q := (Set.toFinite C).toFinset
      by_cases hA1 : Afin.card ≤ 1
      · refine hasBalancedPair_of_width_le_two hQnt fun x y z => ?_
        have hA_eq : ∀ u ∈ A', ∀ v ∈ A', u = v := fun u hu v hv => by
          by_contra hne
          have hsub : ({u, v} : Finset Q) ⊆ Afin := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> exact (Set.Finite.mem_toFinset _).mpr ‹_›
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; omega
        rcases hcov' x with hx | hx <;> rcases hcov' y with hy | hy <;> rcases hcov' z with hz | hz
        · rcases hC_chain x hx y hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        · rcases hC_chain x hx y hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        · rcases hC_chain x hx z hz with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hA_eq y hy z hz ▸ le_refl y)))))
        · rcases hC_chain y hy z hz with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inl (hA_eq x hx z hz ▸ le_refl x)))
        · exact Or.inl (hA_eq x hx y hy ▸ le_refl x)
        · exact Or.inl (hA_eq x hx y hy ▸ le_refl x)
      · -- `2 ≤ Afin.card`!
        -- Every `z < a` or `a < z` for `a ∈ A'` lies in `C`!
        have hDA_in_C : ∀ a ∈ A', ∀ z : Q, z < a → z ∈ C := fun a ha z hza => by
          rcases hcov' z with h | h; exact h
          exact absurd (le_of_lt hza) (hA'_anti z h a ha (ne_of_lt hza))
        have hUA_in_C : ∀ a ∈ A', ∀ z : Q, a < z → z ∈ C := fun a ha z haz => by
          rcases hcov' z with h | h; exact h
          exact absurd (le_of_lt haz) (hA'_anti a ha z h (ne_of_lt haz))
        -- Therefore `{D(a) | a ∈ A'}` and `{U(a) | a ∈ A'}` are linearly ordered by `⊆`!
        have hD_lin : ∀ a ∈ A', ∀ b ∈ A', (∀ z : Q, z < a → z < b) ∨ (∀ z : Q, z < b → z < a) := by
          intro a ha b hb
          by_contra hnot; push Not at hnot
          obtain ⟨⟨u, hua, hnub⟩, ⟨v, hvb, hnva⟩⟩ := hnot
          rcases hC_chain u (hDA_in_C a ha u hua) v (hDA_in_C b hb v hvb) with huv | hvu
          · exact hnub (lt_of_le_of_lt huv hvb)
          · exact hnva (lt_of_le_of_lt hvu hua)
        have hU_lin : ∀ a ∈ A', ∀ b ∈ A', (∀ z : Q, a < z → b < z) ∨ (∀ z : Q, b < z → a < z) := by
          intro a ha b hb
          by_contra hnot; push Not at hnot
          obtain ⟨⟨u, hau, hnbu⟩, ⟨v, hbv, hnav⟩⟩ := hnot
          rcases hC_chain u (hUA_in_C a ha u hau) v (hUA_in_C b hb v hbv) with huv | hvu
          · exact hnav (lt_of_lt_of_le hau huv)
          · exact hnbu (lt_of_lt_of_le hbv hvu)
        -- Step 3: If ANY two distinct `a, b ∈ A'` have `D(a) = D(b)`, `U(a) = U(b)`, or `D(a) ⊆ D(b) ∧ U(a) ⊆ U(b)`, DONE!
        by_cases hgood : ∃ a ∈ A', ∃ b ∈ A', a ≠ b ∧
            ((∀ z : Q, z < a ↔ z < b) ∨ (∀ z : Q, a < z ↔ b < z) ∨
             ((∀ z : Q, z < a → z < b) ∧ (∀ z : Q, a < z → b < z)))
        · obtain ⟨a, ha, b, hb, hab, hcase⟩ := hgood
          have h12 : ¬ a ≤ b := hA'_anti a ha b hb hab
          have h21 : ¬ b ≤ a := hA'_anti b hb a ha hab.symm
          rcases hcase with hDeq | hUeq | ⟨hDsub, hUsub⟩
          · exact hasBalancedPair_of_veryGoodPair h12 h21 hDeq
              (fun u v hu _ hv _ => hC_chain u (hUA_in_C a ha u hu) v (hUA_in_C a ha v hv))
              (fun u v hu _ hv _ => hC_chain u (hUA_in_C b hb u hu) v (hUA_in_C b hb v hv))
          · exact hasBalancedPair_of_veryGoodPair_dual h12 h21 hUeq
              (fun u v hu _ hv _ => hC_chain u (hDA_in_C a ha u hu) v (hDA_in_C a ha v hv))
              (fun u v hu _ hv _ => hC_chain u (hDA_in_C b hb u hu) v (hDA_in_C b hb v hv))
          · exact hasBalancedPair_of_nestedGoodPair h12 h21 hDsub hUsub
              (fun u v hu _ hv _ => hC_chain u (hDA_in_C b hb u hu) v (hDA_in_C b hb v hv))
              (fun u v hu _ hv _ => hC_chain u (hUA_in_C b hb u hu) v (hUA_in_C b hb v hv))
        · -- Step 4: STRICT monotonicity on `A'`:
          -- For ALL distinct `a, b ∈ A'`, `|D(a)| ≠ |D(b)|`, and `|D(a)| < |D(b)| ↔ U(b) ⊂ U(a)`!
          let Dfin (a : Q) : Finset Q := Finset.univ.filter fun z : Q => z < a
          let Ufin (a : Q) : Finset Q := Finset.univ.filter fun z : Q => a < z
          have hD_inj : Set.InjOn (fun a => (Dfin a).card) A' := by
            intro a ha b hb heq
            by_contra hne
            apply hgood
            refine ⟨a, ha, b, hb, hne, Or.inl ?_⟩
            rcases hD_lin a ha b hb with h1 | h2
            · have hsub : Dfin a ⊆ Dfin b := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1 z (Finset.mem_filter.mp hz).2⟩
              have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
              intro z; have : z ∈ Dfin a ↔ z ∈ Dfin b := by rw [hEq]
              simpa [Dfin] using this
            · have hsub : Dfin b ⊆ Dfin a := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2 z (Finset.mem_filter.mp hz).2⟩
              have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq)
              intro z; have : z ∈ Dfin a ↔ z ∈ Dfin b := by rw [hEq]
              simpa [Dfin] using this
          -- Sort `Afin` strictly by increasing `|Dfin a|`!
          let k := Afin.card
          have hk2 : 2 ≤ k := by omega
          have hex_eA : ∃ eA : Fin k ≃ Afin, ∀ i j : Fin k, i ≤ j ↔ (Dfin (eA i).1).card ≤ (Dfin (eA j).1).card := by
            let linA : LinearOrder Afin := LinearOrder.lift' (fun x : Afin => (Dfin x.1).card) (fun x y h =>
              Subtype.ext (hD_inj ((Set.Finite.mem_toFinset _).mp x.2) ((Set.Finite.mem_toFinset _).mp y.2) h))
            let iso := @Fintype.orderIsoFinOfCardEq Afin linA _ k (Fintype.card_coe Afin)
            exact ⟨iso.toEquiv, fun i j => (iso.map_rel_iff').symm⟩
          obtain ⟨eA, heA_ord⟩ := hex_eA
          let a : Fin k → Q := fun i => (eA i).1
          have ha_mem : ∀ i : Fin k, a i ∈ A' := fun i => (Set.Finite.mem_toFinset _).mp (eA i).2
          have ha_D_lt : ∀ {i j : Fin k}, i < j → (Dfin (a i)).card < (Dfin (a j)).card := by
            intro i j hij
            have hle := (heA_ord i j).mp (le_of_lt hij)
            have hne : a i ≠ a j := fun h => ne_of_lt hij (eA.injective (Subtype.ext h))
            exact lt_of_le_of_ne hle (fun h => hne (hD_inj (ha_mem i) (ha_mem j) h))
          have ha_D_ge : ∀ i : Fin k, i.1 ≤ (Dfin (a i)).card := by
            intro i; rcases i with ⟨idx, hidx⟩
            induction idx with
            | zero => exact Nat.zero_le _
            | succ idx ih =>
              have hprev := ih (by omega)
              have hlt := ha_D_lt (show (⟨idx, by omega⟩ : Fin k) < ⟨idx + 1, hidx⟩ by simp [Fin.lt_def])
              dsimp only at hprev ⊢; omega
          -- Strict reverse inclusion for `U`: for `i < j`, `U(a j) ⊂ U(a i)`!
          have ha_U_gt : ∀ {i j : Fin k}, i < j → ∀ z : Q, a j < z → a i < z := by
            intro i j hij
            have hne : a i ≠ a j := fun h => ne_of_lt hij (eA.injective (Subtype.ext h))
            have hDsub : ∀ z : Q, z < a i → z < a j := by
              rcases hD_lin (a i) (ha_mem i) (a j) (ha_mem j) with h1 | h2
              · exact h1
              · exfalso
                have hsub : Dfin (a j) ⊆ Dfin (a i) := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2 z (Finset.mem_filter.mp hz).2⟩
                have := Finset.card_le_card hsub
                have := ha_D_lt hij; omega
            rcases hU_lin (a i) (ha_mem i) (a j) (ha_mem j) with h1 | h2
            · exact absurd ⟨a i, ha_mem i, a j, ha_mem j, hne, Or.inr (Or.inr ⟨hDsub, h1⟩)⟩ hgood
            · exact h2
          -- Since `k ≥ 2`, `Cfin` MUST be nonempty (`(Dfin (a 1)).card ≥ 1`), so sort `Cfin` as a chain `c : Fin m → Q`!
          let m := Cfin.card
          have hm_pos : 0 < m := by
            have h1 : 1 ≤ (Dfin (a ⟨1, by omega⟩)).card := ha_D_ge ⟨1, by omega⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Dfin (a ⟨1, by omega⟩)).card)
            exact Finset.card_pos.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr (hDA_in_C _ (ha_mem _) z (Finset.mem_filter.mp hz).2)⟩
          have hex_eC : ∃ eC : Fin m ≃ Cfin, ∀ i j : Fin m, i ≤ j ↔ (eC i).1 ≤ (eC j).1 := by
            let linC : LinearOrder Cfin :=
              { (inferInstance : PartialOrder Cfin) with
                le_total := fun x y => hC_chain x.1 ((Set.Finite.mem_toFinset _).mp x.2) y.1 ((Set.Finite.mem_toFinset _).mp y.2)
                toDecidableLE := Classical.decRel _ }
            let iso := @Fintype.orderIsoFinOfCardEq Cfin linC _ m (Fintype.card_coe Cfin)
            exact ⟨iso.toEquiv, fun i j => (iso.map_rel_iff').symm⟩
          obtain ⟨eC, heC_ord⟩ := hex_eC
          let c : Fin m → Q := fun i => (eC i).1
          have hc_mem : ∀ i : Fin m, c i ∈ C := fun i => (Set.Finite.mem_toFinset _).mp (eC i).2
          have hc_mono : ∀ {i j : Fin m}, i < j → c i < c j := fun {i j} hij =>
            lt_of_le_of_ne ((heC_ord i j).mp (le_of_lt hij)) (fun h => ne_of_lt hij (eC.injective (Subtype.ext h)))
          have hc_surj : ∀ x ∈ C, ∃ i : Fin m, c i = x := fun x hx =>
            ⟨eC.symm ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩, by simp [c]⟩
          -- `a 0` MUST be minimal (otherwise `c 0 < a 0 < ...` makes `c 0` a universal minimum, contradicting `hbot`!)
          let a₀ : Q := a ⟨0, by omega⟩
          have ha₀_min : ∀ z : Q, ¬ z < a₀ := by
            intro z hza
            apply hbot
            refine ⟨c ⟨0, hm_pos⟩, fun x => ?_⟩
            rcases hcov' x with hxC | hxA
            · obtain ⟨idx, rfl⟩ := hc_surj x hxC
              exact (heC_ord ⟨0, hm_pos⟩ idx).mp (Nat.zero_le _)
            · obtain ⟨idx, hidx⟩ : ∃ idx : Fin k, a idx = x :=
                ⟨eA.symm ⟨x, (Set.Finite.mem_toFinset _).mpr hxA⟩, by simp [a]⟩
              subst hidx
              have hc0_le_z : c ⟨0, hm_pos⟩ ≤ z := by
                obtain ⟨iz, rfl⟩ := hc_surj z (hDA_in_C a₀ (ha_mem _) z hza)
                exact (heC_ord ⟨0, hm_pos⟩ iz).mp (Nat.zero_le _)
              have hza_idx : z < a idx := by
                by_cases h0 : idx = ⟨0, by omega⟩
                · exact h0 ▸ hza
                · have hlt : (⟨0, by omega⟩ : Fin k) < idx := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm h0)
                  rcases hD_lin a₀ (ha_mem _) (a idx) (ha_mem idx) with h1 | h2
                  · exact h1 z hza
                  · exfalso
                    have hsub : Dfin (a idx) ⊆ Dfin a₀ := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2 w (Finset.mem_filter.mp hw).2⟩
                    have hle1 := Finset.card_le_card hsub
                    have hlt1 := ha_D_lt hlt
                    dsimp only [a₀] at hle1; omega
              exact le_of_lt (lt_of_le_of_lt hc0_le_z hza_idx)
          -- `U(a₀)` is NONEMPTY (since `U(a 1) ⊂ U(a 0)`!)!
          have hUa0_ne : (Finset.univ.filter fun i : Fin m => a₀ < c i).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hUa0_emp : ∀ z : Q, ¬ a₀ < z := fun z hz => by
              obtain ⟨i, rfl⟩ := hc_surj z (hUA_in_C a₀ (ha_mem _) z hz)
              have : i ∈ Finset.univ.filter (fun i : Fin m => a₀ < c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
              rw [hemp] at this; exact Finset.notMem_empty i this
            have hUa1_emp : ∀ z : Q, ¬ a ⟨1, by omega⟩ < z := fun z hz =>
              hUa0_emp z (ha_U_gt (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ from Nat.zero_lt_one) z hz)
            have hne01 : a₀ ≠ a ⟨1, by omega⟩ := fun h => by
              have := eA.injective (Subtype.ext h); simp at this
            exact hgood ⟨a₀, ha_mem _, a ⟨1, by omega⟩, ha_mem _, hne01,
              Or.inr (Or.inl fun z => by simp [hUa0_emp z, hUa1_emp z])⟩
          -- Let `r₀ : Fin m` be the LEAST index with `a₀ < c r₀`!
          let r₀ : Fin m := (Finset.univ.filter fun i : Fin m => a₀ < c i).min' hUa0_ne
          have hr0_lt_m : r₀.1 < m := r₀.2
          have ha0_lt_cr0 : a₀ < c r₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hUa0_ne)).2
          have hr0_min : ∀ i : Fin m, i < r₀ → ¬ a₀ < c i := fun i hi hlt =>
            not_lt_of_ge (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) hi
          -- Check `1 ≤ r₀.1`!
          have hr0_pos : 1 ≤ r₀.1 := by
            by_contra h0
            have hr0_eq0 : r₀ = ⟨0, hm_pos⟩ := Fin.ext (by change r₀.1 = 0; omega)
            have h1 : 1 ≤ (Dfin (a ⟨1, by omega⟩)).card := ha_D_ge ⟨1, by omega⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Dfin (a ⟨1, by omega⟩)).card)
            have hza1 : z < a ⟨1, by omega⟩ := (Finset.mem_filter.mp hz).2
            obtain ⟨iz, rfl⟩ := hc_surj z (hDA_in_C _ (ha_mem _) z hza1)
            have hc0_le : c r₀ ≤ c iz := (heC_ord r₀ iz).mp (by rw [hr0_eq0]; exact Nat.zero_le _)
            have ha0_lt_a1 : a₀ < a ⟨1, by omega⟩ := lt_of_lt_of_le ha0_lt_cr0 (le_trans hc0_le (le_of_lt hza1))
            exact hA'_anti a₀ (ha_mem _) (a ⟨1, by omega⟩) (ha_mem _) (fun h => by have := eA.injective (Subtype.ext h); simp at this) (le_of_lt ha0_lt_a1)
          -- `c r₀` is the UNIQUE upper cover condition for `a₀`: `∀ z, a₀ < z ↔ c r₀ ≤ z`!
          have ha0_up_iff : ∀ z : Q, a₀ < z ↔ c r₀ ≤ z := by
            intro z; constructor
            · intro h
              obtain ⟨iz, rfl⟩ := hc_surj z (hUA_in_C a₀ (ha_mem _) z h)
              exact (heC_ord r₀ iz).mp (Finset.min'_le _ iz (Finset.mem_filter.mpr ⟨Finset.mem_univ iz, h⟩))
            · intro h; exact lt_of_lt_of_le ha0_lt_cr0 h
          -- Now apply `fiber_bound_of_unique_upperCover` with `d = c ⟨r₀.1 - 1, _⟩` and `c = c r₀`!
          let cr0_prev : Q := c ⟨r₀.1 - 1, by omega⟩
          have hprev_lt : cr0_prev < c r₀ := hc_mono (by show r₀.1 - 1 < r₀.1; omega)
          have hprev_ne : cr0_prev ≠ a₀ := fun h => by
            have hmemC : cr0_prev ∈ C := hc_mem ⟨r₀.1 - 1, by omega⟩
            exact (ha_mem ⟨0, by omega⟩).2 (h ▸ hmemC)
          have hcr0_ne : c r₀ ≠ a₀ := fun h => (ha_mem ⟨0, by omega⟩).2 (h ▸ hc_mem _)
          have hlast_le_23 : 3 * {σ ∈ linExtSet Q | σ cr0_prev < σ a₀}.ncard ≤ 2 * (linExtSet Q).ncard := by
            refine fiber_bound_of_unique_upperCover ha₀_min ha0_up_iff hprev_lt hprev_ne hcr0_ne ?_
            intro τ hτ
            let Q' := {p : Q // p ≠ a₀}
            let _ : Fintype Q' := Fintype.ofFinite Q'
            have hlo_ge : r₀.1 ≤ τ ⟨cr0_prev, hprev_ne⟩ := by
              have hcard_le : (Finset.univ.filter fun i : Fin m => i.1 < r₀.1).card ≤
                  (Finset.Icc 1 (τ ⟨cr0_prev, hprev_ne⟩)).card := by
                refine Finset.card_le_card_of_injOn (fun i => τ ⟨c i, fun h => (ha_mem ⟨0, by omega⟩).2 (h ▸ hc_mem i)⟩) ?_ ?_
                · intro i hi
                  have hilt : i.1 < r₀.1 := (Finset.mem_filter.mp hi).2
                  have hle : c i ≤ cr0_prev := (heC_ord i ⟨r₀.1 - 1, by omega⟩).mp (by show i.1 ≤ r₀.1 - 1; omega)
                  have hci_ne : c i ≠ a₀ := fun h => (ha_mem ⟨0, by omega⟩).2 (h ▸ hc_mem i)
                  have h1 := (mem_Icc_of_mem_linExtSet hτ ⟨c i, hci_ne⟩).1
                  have h2 : τ ⟨c i, hci_ne⟩ ≤ τ ⟨cr0_prev, hprev_ne⟩ := τ.monotone hle
                  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)
                · intro i1 _ i2 _ heq
                  have := congrArg Subtype.val (injective_of_mem_linExtSet hτ heq)
                  exact eC.injective (Subtype.ext this)
              have hflt : (Finset.univ.filter fun i : Fin m => i.1 < r₀.1).card = r₀.1 := by
                have heq : (Finset.univ.filter fun i : Fin m => i.1 < r₀.1) = Finset.Iio r₀ := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
                rw [heq, Fin.card_Iio]
              rw [hflt, Nat.card_Icc] at hcard_le; omega
            have hgap_le : τ ⟨c r₀, hcr0_ne⟩ - τ ⟨cr0_prev, hprev_ne⟩ ≤ 1 + r₀.1 := by
              have hlt_τ : τ ⟨cr0_prev, hprev_ne⟩ < τ ⟨c r₀, hcr0_ne⟩ := strictMono_of_mem_linExtSet hτ hprev_lt
              have hmid_card : (Finset.Ioo (τ ⟨cr0_prev, hprev_ne⟩) (τ ⟨c r₀, hcr0_ne⟩)).card ≤ r₀.1 := by
                have hbij : (Finset.Ioo (τ ⟨cr0_prev, hprev_ne⟩) (τ ⟨c r₀, hcr0_ne⟩)).card ≤
                    (Finset.univ.filter fun i : Fin k => 1 ≤ i.1 ∧ i.1 ≤ r₀.1).card := by
                  have hex_i : ∀ t ∈ Finset.Ioo (τ ⟨cr0_prev, hprev_ne⟩) (τ ⟨c r₀, hcr0_ne⟩),
                      ∃ i : Fin k, (1 ≤ i.1 ∧ i.1 ≤ r₀.1) ∧
                        ∃ hne : a i ≠ a₀, τ ⟨a i, hne⟩ = t := by
                    intro t ht
                    rcases Finset.mem_Ioo.mp ht with ⟨ht1, ht2⟩
                    have ht_in : t ∈ Set.Icc 1 (Nat.card Q') :=
                      ⟨le_trans (mem_Icc_of_mem_linExtSet hτ ⟨cr0_prev, hprev_ne⟩).1 (le_of_lt ht1),
                       le_trans (le_of_lt ht2) (mem_Icc_of_mem_linExtSet hτ ⟨c r₀, hcr0_ne⟩).2⟩
                    rw [← hτ] at ht_in; rcases ht_in with ⟨q, hq⟩
                    have hqA : q.1 ∈ A' := by
                      rcases hcov' q.1 with hqC | hqA
                      · exfalso
                        obtain ⟨iq, hiq⟩ := hc_surj q.1 hqC
                        by_cases hle : iq.1 ≤ r₀.1 - 1
                        · have hcle : q.1 ≤ cr0_prev := hiq ▸ (heC_ord iq ⟨r₀.1 - 1, by omega⟩).mp hle
                          have := τ.monotone (show q ≤ ⟨cr0_prev, hprev_ne⟩ from hcle); omega
                        · have hcle : c r₀ ≤ q.1 := hiq ▸ (heC_ord r₀ iq).mp (by show r₀.1 ≤ iq.1; omega)
                          have := τ.monotone (show ⟨c r₀, hcr0_ne⟩ ≤ q from hcle); omega
                      · exact hqA
                    let idx : Fin k := eA.symm ⟨q.1, (Set.Finite.mem_toFinset _).mpr hqA⟩
                    have hidx_eq : a idx = q.1 := by simp [a, idx]
                    have hidx_pos : 1 ≤ idx.1 := by
                      by_contra h0
                      have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext (by change idx.1 = 0; omega)
                      exact q.2 (hidx_eq.symm.trans (congrArg a hidx0))
                    have hD_le_r0 : (Dfin (a idx)).card ≤ r₀.1 := by
                      have hsub : Dfin (a idx) ⊆ (Finset.Iio r₀).image c := by
                        intro w hw
                        have hw_lt : w < a idx := (Finset.mem_filter.mp hw).2
                        obtain ⟨iw, rfl⟩ := hc_surj w (hDA_in_C _ (ha_mem idx) w hw_lt)
                        refine Finset.mem_image.mpr ⟨iw, Finset.mem_Iio.mpr ?_, rfl⟩
                        by_contra hge; push Not at hge
                        have hcr_le : c r₀ ≤ c iw := (heC_ord r₀ iw).mp hge
                        have hcr_lt : c r₀ < q.1 := lt_of_le_of_lt hcr_le (hidx_eq ▸ hw_lt)
                        have := strictMono_of_mem_linExtSet hτ (show ⟨c r₀, hcr0_ne⟩ < q from hcr_lt)
                        omega
                      have hc1 := Finset.card_le_card hsub
                      have hc2 := Finset.card_image_le (f := c) (s := Finset.Iio r₀)
                      rw [Fin.card_Iio] at hc2; omega
                    have hidx_le : idx.1 ≤ r₀.1 := le_trans (ha_D_ge idx) hD_le_r0
                    exact ⟨idx, ⟨hidx_pos, hidx_le⟩, hidx_eq ▸ q.2, by convert hq using 2; exact Subtype.ext hidx_eq⟩
                  choose f hf_bd hf_ne hf_eq using hex_i
                  refine Finset.card_le_card_of_injOn
                    (fun t => if ht : t ∈ Finset.Ioo (τ ⟨cr0_prev, hprev_ne⟩) (τ ⟨c r₀, hcr0_ne⟩) then f t ht else ⟨0, by omega⟩) ?_ ?_
                  · intro t ht
                    have ht' : t ∈ Finset.Ioo (τ ⟨cr0_prev, hprev_ne⟩) (τ ⟨c r₀, hcr0_ne⟩) := Finset.mem_coe.mp ht
                    simp only [ht', ↓reduceDIte]
                    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_bd t ht'⟩)
                  · intro t1 h1 t2 h2 heq
                    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
                    simp only [h1', h2', ↓reduceDIte] at heq
                    rw [← hf_eq t1 h1', ← hf_eq t2 h2']; congr 1; apply Subtype.ext; exact congrArg a heq
                have hfin_le : (Finset.univ.filter fun i : Fin k => 1 ≤ i.1 ∧ i.1 ≤ r₀.1).card ≤ r₀.1 := by
                  have hle : (Finset.univ.filter fun i : Fin k => 1 ≤ i.1 ∧ i.1 ≤ r₀.1).card ≤
                      (Finset.Icc 1 r₀.1).card := by
                    refine Finset.card_le_card_of_injOn Fin.val
                      (fun i hi => Finset.mem_coe.mpr (Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2))
                      (fun _ _ _ _ h => Fin.ext h)
                  rw [Nat.card_Icc] at hle; omega
                exact le_trans hbij hfin_le
              rw [Nat.card_Ioo] at hmid_card; omega
            omega
          -- Step 5: Monotonicity of gaps `|Q_0| ≤ |Q_1| ≤ ... ≤ |Q_{r₀}|` by swapping `a₀ ↔ c j`!
          let gapCount (σ : OrderHom Q ℕ) : ℕ :=
            (Finset.univ.filter fun i : Fin m => i.1 < r₀.1 ∧ σ (c i) < σ a₀).card
          let Slot (j : ℕ) : Set (OrderHom Q ℕ) := {σ ∈ linExtSet Q | gapCount σ = j}
          have hgap_iff : ∀ σ ∈ linExtSet Q, ∀ i : Fin m, i.1 < r₀.1 →
              (σ (c i) < σ a₀ ↔ i.1 < gapCount σ) := by
            intro σ hσ i hi
            let F := Finset.univ.filter fun t : Fin m => t.1 < r₀.1 ∧ σ (c t) < σ a₀
            have hF_eq : F = Finset.univ.filter fun t : Fin m => t.1 < F.card := by
              have hdown : ∀ t1 t2 : Fin m, t1 ≤ t2 → t2 ∈ F → t1 ∈ F := by
                intro t1 t2 h12 ht2
                rcases Finset.mem_filter.mp ht2 with ⟨_, ht2_r, ht2_lt⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ t1, lt_of_le_of_lt h12 ht2_r,
                  lt_of_le_of_lt (σ.monotone ((heC_ord t1 t2).mp h12)) ht2_lt⟩
              have hsub : ∀ t : Fin m, t ∈ F → t.1 < F.card := by
                intro t ht
                have hIic : Finset.Iic t ⊆ F := fun x hx => hdown x t (Finset.mem_Iic.mp hx) ht
                have hc := Finset.card_le_card hIic; rw [Fin.card_Iic] at hc; omega
              have hle_m : F.card ≤ m := by simpa using Finset.card_le_univ F
              refine Finset.eq_of_subset_of_card_le (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsub t ht⟩) ?_
              have hcard_flt : (Finset.univ.filter fun t : Fin m => t.1 < F.card).card = F.card := by
                by_cases hlt : F.card < m
                · have heq : Finset.univ.filter (fun t : Fin m => t.1 < F.card) = Finset.Iio ⟨F.card, hlt⟩ := by
                    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
                  rw [heq, Fin.card_Iio]
                · have heq : Finset.univ.filter (fun t : Fin m => t.1 < F.card) = Finset.univ := by
                    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := t.2; omega
                  rw [heq, Finset.card_univ, Fintype.card_fin]; omega
              rw [hcard_flt]
            have hmem : i ∈ F ↔ i ∈ Finset.univ.filter fun t : Fin m => t.1 < F.card := by
              conv_lhs => rw [hF_eq]
            simp only [F, gapCount, Finset.mem_filter, Finset.mem_univ, true_and, hi] at hmem
            exact hmem
          have hgap_le_r0 : ∀ σ : OrderHom Q ℕ, gapCount σ ≤ r₀.1 := fun σ => by
            have hsub : (Finset.univ.filter fun i : Fin m => i.1 < r₀.1 ∧ σ (c i) < σ a₀) ⊆ Finset.Iio r₀ :=
              fun i hi => Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_filter.mp hi).2.1)
            have hc := Finset.card_le_card hsub; rwa [Fin.card_Iio] at hc
          -- Injection `Slot j → Slot (j + 1)` (`j < r₀.1`) by swapping `a₀` and `c j`!
          have hslot_mono : ∀ j : ℕ, j < r₀.1 → (Slot j).ncard ≤ (Slot (j + 1)).ncard := by
            intro j hj
            let cj : Q := c ⟨j, by omega⟩
            have hcj_ne : cj ≠ a₀ := fun h => by
              have hmemC : cj ∈ C := hc_mem ⟨j, by omega⟩
              exact (ha_mem ⟨0, by omega⟩).2 (h ▸ hmemC)
            have ha0_ncj : ¬ a₀ ≤ cj := fun h => hr0_min ⟨j, by omega⟩ hj (lt_of_le_of_ne h hcj_ne.symm)
            have hex_swap : ∀ σ ∈ Slot j, ∃ τ ∈ Slot (j + 1),
                ∀ p : Q, τ p = if p = a₀ then σ cj else if p = cj then σ a₀ else σ p := by
              intro σ hσ_slot
              rcases hσ_slot with ⟨hσ, hgap⟩
              have hlt : σ a₀ < σ cj := by
                have hnot : ¬ σ cj < σ a₀ := by
                  rw [hgap_iff σ hσ ⟨j, by omega⟩ hj, hgap]; dsimp only; omega
                have hne : σ a₀ ≠ σ cj := fun h => hcj_ne (injective_of_mem_linExtSet hσ h.symm)
                omega
              let f : Q → ℕ := fun p => if p = a₀ then σ cj else if p = cj then σ a₀ else σ p
              have hf_mono : Monotone f := by
                intro x y hxy
                rcases eq_or_lt_of_le hxy with rfl | hxy_lt
                · exact le_refl _
                · have hσxy := strictMono_of_mem_linExtSet hσ hxy_lt
                  dsimp only [f]
                  by_cases hx1 : x = a₀
                  · rcases hx1.symm with rfl
                    have hy1 : y ≠ a₀ := ne_of_gt hxy_lt
                    have hy2 : y ≠ cj := fun h => ha0_ncj (h ▸ hxy)
                    simp only [↓reduceIte, hy1, hy2]
                    have hc_le : c r₀ ≤ y := (ha0_up_iff y).mp hxy_lt
                    have hcj_lt : cj < c r₀ := hc_mono (show (⟨j, by omega⟩ : Fin m) < r₀ from hj)
                    have := strictMono_of_mem_linExtSet hσ (lt_of_lt_of_le hcj_lt hc_le)
                    omega
                  · by_cases hx2 : x = cj
                    · rcases hx2.symm with rfl
                      have hy1 : y ≠ a₀ := fun h => lt_asymm hlt (h ▸ hσxy)
                      have hy2 : y ≠ cj := ne_of_gt hxy_lt
                      simp only [hx1, ↓reduceIte, hy1, hy2]; omega
                    · by_cases hy1 : y = a₀
                      · exfalso; exact ha₀_min x (hy1 ▸ hxy_lt)
                      · by_cases hy2 : y = cj
                        · rcases hy2.symm with rfl
                          simp only [hx1, hx2, hy1, ↓reduceIte]
                          by_contra hgt; push Not at hgt
                          rcases hcov' x with hxC | hxA
                          · obtain ⟨ix, rfl⟩ := hc_surj x hxC
                            have hix_lt : ix.1 < j := by
                              by_contra hge
                              have : cj ≤ c ix := (heC_ord ⟨j, by omega⟩ ix).mp (by show j ≤ ix.1; omega)
                              exact not_lt_of_ge this hxy_lt
                            have := (hgap_iff σ hσ ix (by omega)).mpr (by omega)
                            omega
                          · obtain ⟨idx, hidx⟩ : ∃ idx : Fin k, a idx = x :=
                              ⟨eA.symm ⟨x, (Set.Finite.mem_toFinset _).mpr hxA⟩, by simp [a]⟩
                            have hidx_pos : (⟨0, by omega⟩ : Fin k) < idx :=
                              lt_of_le_of_ne (Nat.zero_le _) (fun h => hx1 (hidx.symm.trans (congrArg a h.symm)))
                            have ha0_cj : a₀ < cj := ha_U_gt hidx_pos cj (hidx.symm ▸ hxy_lt)
                            exact hr0_min ⟨j, by omega⟩ hj ha0_cj
                        · simp only [hx1, hx2, hy1, hy2, ↓reduceIte]; exact le_of_lt hσxy
              let τ : OrderHom Q ℕ := ⟨f, hf_mono⟩
              have hτ_mem : τ ∈ linExtSet Q := by
                change Set.range f = Set.Icc 1 (Nat.card Q)
                rw [← hσ]; ext t; constructor
                · rintro ⟨p, rfl⟩; dsimp [f]; split_ifs
                  · exact ⟨cj, rfl⟩
                  · exact ⟨a₀, rfl⟩
                  · exact ⟨p, rfl⟩
                · rintro ⟨p, rfl⟩
                  by_cases hp1 : p = a₀
                  · exact ⟨cj, by subst hp1; simp [f, hcj_ne]⟩
                  · by_cases hp2 : p = cj
                    · exact ⟨a₀, by subst hp2; simp [f]⟩
                    · exact ⟨p, by simp [f, hp1, hp2]⟩
              have hτ_gap : gapCount τ = j + 1 := by
                have hflt : (Finset.univ.filter fun i : Fin m => i.1 < r₀.1 ∧ τ (c i) < τ a₀) =
                    insert ⟨j, by omega⟩ (Finset.univ.filter fun i : Fin m => i.1 < r₀.1 ∧ σ (c i) < σ a₀) := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  by_cases hij : i = ⟨j, by omega⟩
                  · subst hij; simp only [hj, true_and, τ, OrderHom.coe_mk, f, cj, hcj_ne, ↓reduceIte, true_or, iff_true]; exact hlt
                  · have hci_ne_a0 : c i ≠ a₀ := fun h => (ha_mem ⟨0, by omega⟩).2 (h ▸ hc_mem i)
                    have hci_ne_cj : c i ≠ cj := fun h => hij (eC.injective (Subtype.ext h))
                    simp only [hij, false_or, τ, OrderHom.coe_mk, f, hci_ne_a0, hci_ne_cj, ↓reduceIte]
                    constructor
                    · rintro ⟨hir, hlt'⟩
                      refine ⟨hir, ?_⟩
                      have hi_lt : i.1 < j := by
                        by_contra hge
                        have hle : cj ≤ c i := (heC_ord ⟨j, by omega⟩ i).mp (by show j ≤ i.1; omega)
                        have := σ.monotone hle; omega
                      exact (hgap_iff σ hσ i hir).mpr (by omega)
                    · rintro ⟨hir, hlt'⟩
                      exact ⟨hir, lt_trans hlt' hlt⟩
                have hnot : (⟨j, by omega⟩ : Fin m) ∉ (Finset.univ.filter fun i : Fin m => i.1 < r₀.1 ∧ σ (c i) < σ a₀) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                  intro _; rw [hgap_iff σ hσ ⟨j, by omega⟩ hj, hgap]; dsimp only; omega
                dsimp only [gapCount]; rw [hflt, Finset.card_insert_of_notMem hnot]; exact congrArg (· + 1) hgap
              exact ⟨τ, ⟨hτ_mem, hτ_gap⟩, fun _ => rfl⟩
            choose g hg_mem hg_eq using hex_swap
            refine Set.ncard_le_ncard_of_injOn (fun σ => if h : σ ∈ Slot j then g σ h else σ)
              (fun σ hσ => by simp only [hσ, ↓reduceDIte]; exact hg_mem σ hσ) ?_
              ((linExtSet_finite Q).subset fun _ h => h.1)
            intro σ1 h1 σ2 h2 heq
            simp only [h1, h2, ↓reduceDIte] at heq
            ext p
            by_cases hp1 : p = a₀
            · subst hp1
              have := congrArg (fun (f : OrderHom Q ℕ) => f cj) heq
              rw [hg_eq σ1 h1 cj, hg_eq σ2 h2 cj] at this; simpa [hcj_ne] using this
            · by_cases hp2 : p = cj
              · subst hp2
                have := congrArg (fun (f : OrderHom Q ℕ) => f a₀) heq
                rw [hg_eq σ1 h1 a₀, hg_eq σ2 h2 a₀] at this; simpa using this
              · have := congrArg (fun (f : OrderHom Q ℕ) => f p) heq
                rw [hg_eq σ1 h1 p, hg_eq σ2 h2 p] at this; simpa [hp1, hp2] using this
          have hSlot_last : Slot r₀.1 = {σ ∈ linExtSet Q | σ cr0_prev < σ a₀} := by
            ext σ; simp only [Slot, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hσ, hgap⟩
              exact ⟨hσ, (hgap_iff σ hσ ⟨r₀.1 - 1, by omega⟩ (by show r₀.1 - 1 < r₀.1; omega)).mpr (by show r₀.1 - 1 < gapCount σ; omega)⟩
            · rintro ⟨hσ, hlt⟩
              refine ⟨hσ, le_antisymm (hgap_le_r0 σ) ?_⟩
              have h1 := (hgap_iff σ hσ ⟨r₀.1 - 1, by omega⟩ (by show r₀.1 - 1 < r₀.1; omega)).mp hlt
              dsimp only at h1; omega
          let N := (linExtSet Q).ncard
          have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (linExtSet_ncard_pos Q)
          by_cases hlast_ge : N ≤ 3 * (Slot r₀.1).ncard
          · refine ⟨cr0_prev, a₀, ?_⟩
            unfold compProb
            rw [← hSlot_last]
            rw [Set.mem_Icc, div_le_iff₀ hN_pos, le_div_iff₀ hN_pos]
            have h1 : (N : ℚ) ≤ 3 * ((Slot r₀.1).ncard : ℚ) := by exact_mod_cast hlast_ge
            have h2 : 3 * ((Slot r₀.1).ncard : ℚ) ≤ 2 * (N : ℚ) := by
              rw [hSlot_last]; exact_mod_cast hlast_le_23
            constructor <;> linarith
          · have hslot_lt : ∀ j : ℕ, j ≤ r₀.1 → 3 * (Slot j).ncard < N := by
              have hle_last : ∀ d : ℕ, ∀ j : ℕ, j + d = r₀.1 → (Slot j).ncard ≤ (Slot r₀.1).ncard := by
                intro d; induction d with
                | zero =>
                  intro j hj
                  have h0 : j = r₀.1 := by omega
                  rw [h0]
                | succ d ih =>
                  intro j hj
                  exact le_trans (hslot_mono j (by omega)) (ih (j + 1) (by omega))
              intro j hj
              have := hle_last (r₀.1 - j) j (by omega)
              omega
            let S (t : ℕ) : ℕ := if ht : t < r₀.1 then {σ ∈ linExtSet Q | σ a₀ < σ (c ⟨t, by omega⟩)}.ncard else N
            have hS0 : 3 * S 0 < N := by
              have h0_lt : 0 < r₀.1 := by omega
              dsimp only [S]; rw [dif_pos h0_lt]
              have heq : {σ ∈ linExtSet Q | σ a₀ < σ (c ⟨0, by omega⟩)} = Slot 0 := by
                ext σ; simp only [Slot, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨hσ, hlt⟩
                  refine ⟨hσ, ?_⟩
                  have hnot : ¬ σ (c ⟨0, by omega⟩) < σ a₀ := lt_asymm hlt
                  rw [hgap_iff σ hσ ⟨0, by omega⟩ h0_lt] at hnot; dsimp only at hnot; omega
                · rintro ⟨hσ, h0⟩
                  refine ⟨hσ, ?_⟩
                  have hnot : ¬ σ (c ⟨0, by omega⟩) < σ a₀ := by
                    rw [hgap_iff σ hσ ⟨0, by omega⟩ h0_lt, h0]; dsimp only; omega
                  have hne : σ a₀ ≠ σ (c ⟨0, by omega⟩) := fun h =>
                    (ha_mem ⟨0, by omega⟩).2 ((injective_of_mem_linExtSet hσ h) ▸ hc_mem _)
                  omega
              rw [heq]; exact hslot_lt 0 (Nat.zero_le _)
            have hS_last : N ≤ 3 * S (r₀.1 - 1) := by
              have hlt : r₀.1 - 1 < r₀.1 := by omega
              dsimp only [S]; rw [dif_pos hlt]
              change N ≤ 3 * {σ ∈ linExtSet Q | σ a₀ < σ cr0_prev}.ncard
              have hsum : {σ ∈ linExtSet Q | σ a₀ < σ cr0_prev}.ncard + {σ ∈ linExtSet Q | σ cr0_prev < σ a₀}.ncard = N :=
                ncard_lt_add_gt hprev_ne.symm
              rw [← hSlot_last] at hsum
              have h3 := hslot_lt r₀.1 (le_refl _)
              omega
            have hS_step : ∀ t : ℕ, (ht : t + 1 < r₀.1) → S (t + 1) = S t + (Slot (t + 1)).ncard := by
              intro t ht
              have ht0 : t < r₀.1 := by omega
              dsimp only [S]; rw [dif_pos ht, dif_pos ht0]
              have hdisj : Disjoint {σ ∈ linExtSet Q | σ a₀ < σ (c ⟨t, by omega⟩)} (Slot (t + 1)) := by
                rw [Set.disjoint_left]; rintro σ ⟨hσ, hlt⟩ ⟨_, hgap⟩
                have := (hgap_iff σ hσ ⟨t, by omega⟩ ht0).mpr (by show t < gapCount σ; omega)
                exact lt_asymm hlt this
              have hun : {σ ∈ linExtSet Q | σ a₀ < σ (c ⟨t, by omega⟩)} ∪ Slot (t + 1) =
                  {σ ∈ linExtSet Q | σ a₀ < σ (c ⟨t + 1, by omega⟩)} := by
                ext σ; simp only [Set.mem_union, Slot, Set.mem_ofPred_eq]
                constructor
                · rintro (⟨hσ, hlt⟩ | ⟨hσ, hgap⟩)
                  · exact ⟨hσ, lt_trans hlt (strictMono_of_mem_linExtSet hσ (hc_mono (by show t < t + 1; omega)))⟩
                  · refine ⟨hσ, ?_⟩
                    have hnot : ¬ σ (c ⟨t + 1, by omega⟩) < σ a₀ := by
                      rw [hgap_iff σ hσ ⟨t + 1, by omega⟩ ht, hgap]; dsimp only; omega
                    have hne : σ a₀ ≠ σ (c ⟨t + 1, by omega⟩) := fun h =>
                      (ha_mem ⟨0, by omega⟩).2 ((injective_of_mem_linExtSet hσ h) ▸ hc_mem _)
                    omega
                · rintro ⟨hσ, hlt⟩
                  have hle_gap : gapCount σ ≤ t + 1 := by
                    by_contra hgt
                    have := (hgap_iff σ hσ ⟨t + 1, by omega⟩ ht).mpr (by show t + 1 < gapCount σ; omega)
                    exact lt_asymm hlt this
                  by_cases heq : gapCount σ = t + 1
                  · exact Or.inr ⟨hσ, heq⟩
                  · left; refine ⟨hσ, ?_⟩
                    have hnot : ¬ σ (c ⟨t, by omega⟩) < σ a₀ := by
                      rw [hgap_iff σ hσ ⟨t, by omega⟩ ht0]; dsimp only; omega
                    have hne : σ a₀ ≠ σ (c ⟨t, by omega⟩) := fun h =>
                      (ha_mem ⟨0, by omega⟩).2 ((injective_of_mem_linExtSet hσ h) ▸ hc_mem _)
                    omega
              rw [← hun, Set.ncard_union_eq hdisj ((linExtSet_finite Q).subset fun _ h => h.1)
                ((linExtSet_finite Q).subset fun _ h => h.1)]
            have hex_t : ∃ t : ℕ, N ≤ 3 * S t := ⟨r₀.1 - 1, hS_last⟩
            let t := Nat.find hex_t
            have ht_ge : N ≤ 3 * S t := Nat.find_spec hex_t
            have ht_le : t ≤ r₀.1 - 1 := Nat.find_min' hex_t hS_last
            have ht_pos : 1 ≤ t := by
              by_contra h0; have ht0 : t = 0 := by omega
              rw [ht0] at ht_ge; omega
            have ht_prev : 3 * S (t - 1) < N := not_le.mp (Nat.find_min hex_t (by omega))
            have ht_step := hS_step (t - 1) (by omega)
            have ht_sub : (t - 1) + 1 = t := by omega
            rw [ht_sub] at ht_step
            have hslot_t := hslot_lt t (by omega)
            have ht_le_2N : 3 * S t ≤ 2 * N := by omega
            refine ⟨a₀, c ⟨t, by omega⟩, ?_⟩
            unfold compProb
            have hSt_eq : {σ ∈ linExtSet Q | σ a₀ < σ (c ⟨t, by omega⟩)}.ncard = S t := by
              dsimp only [S]; rw [dif_pos (by omega)]
            rw [hSt_eq, Set.mem_Icc, div_le_iff₀ hN_pos, le_div_iff₀ hN_pos]
            have h1 : (N : ℚ) ≤ 3 * (S t : ℚ) := by exact_mod_cast ht_ge
            have h2 : 3 * (S t : ℚ) ≤ 2 * (N : ℚ) := by exact_mod_cast ht_le_2N
            constructor <;> linarith

/-- **Upstream-Format Chain-Plus-Antichain Theorem**:
Direct proof of the upstream `Conjecture_1_3_to_2_3` statement whenever `Q = C ∪ A` is covered
by a single chain `C` and a single antichain `A` of arbitrary size! -/
theorem upstream_of_chain_union_antichain
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (C A : Set Q) (hcov : ∀ x : Q, x ∈ C ∨ x ∈ A)
    (hC_chain : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)
    (hA_anti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x ≤ y)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream Q total_ext total_ext_def).mp
    (hasBalancedPair_of_chain_union_antichain not_total C A hcov hC_chain hA_anti)

end Conj1323
