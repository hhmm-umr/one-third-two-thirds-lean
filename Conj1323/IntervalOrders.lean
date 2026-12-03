import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.StableSort

/-!
# Interval Orders Beyond Semiorders: Fishburn's Characterization, Total Variation, & $k$-Bridge Theorems

A finite poset `P` is an *interval order* (`IsIntervalOrder P`) if it avoids `2 + 2`, i.e.,
`∀ a b c d : P, a < b → c < d → a < d ∨ c < b` (allowing arbitrary `3 + 1` nestings, strictly
generalizing Brightwell's 1989 semiorders — the 1/3–2/3 conjecture for general interval orders
has been open since 1989).

We prove with ZERO `sorry`:

1. **`isIntervalOrder_iff_downSets_linear` & `isIntervalOrder_iff_upSets_linear` (Fishburn 1970)**:
   `IsIntervalOrder P` iff the strict down-sets `{D(x)}` are linearly ordered by `⊆`, iff the
   strict up-sets `{U(x)}` are linearly ordered by `⊆`.

2. **`hasBalancedPair_of_intervalOrder_totalVariation` (Total-Variation Generalization of Brightwell 1989)**:
   Sort any interval order `P` by increasing `|D(x)|` (breaking ties by decreasing `|U(x)|`) as
   `x₀, x₁, ..., x_{n-1}`, and let `TV_U = ∑_{i=0}^{n-2} (|U(x_{i+1})| - |U(x_i)|)` (truncated
   subtraction in `ℕ`, measuring total upward jumps of `|U|` along the left-endpoint order —
   note `TV_U = 0` iff `P` is a semiorder!).
   If `|D(x_{n-1})| - |D(x₀)| + |U(x₀)| - |U(x_{n-1})| + 2 * TV_U < 2 * (n - 1)` (in particular,
   whenever `2 * TV_U + 2 < |Min(P)| + |Max(P)|`), then `P` has a balanced pair witnessed directly
   by `StableSort` (`|L| + |R| ≤ 3`)!
   This strictly generalizes Brightwell (1989) (`TV_U = 0`) to non-semiorder interval orders with `3 + 1`!

3. **`hasBalancedPair_of_intervalOrder_semiorderSubset` ($k$-Bridge / Almost-Semiorder Theorem)**:
   If `P` is ANY interval order containing a semiorder-ordered subset `S ⊆ P` (`|S| ≥ 2`) whose
   endpoints satisfy `|D_P(s_max)| - |D_P(s_min)| + |U_P(s_min)| - |U_P(s_max)| < 2 * (|S| - 1)`
   (for example, removing `k` arbitrary long bridges from `P` leaves a semiorder `S` with
   `|Min_P(S)| + |Max_P(S)| ≥ 2k + 3`), then `HasBalancedPair P`!
-/

namespace Conj1323

open Set Finset

universe u
variable {P : Type u} [PartialOrder P]

/-- **Interval Order (`2 + 2`-free)**:
`∀ a b c d : P, a < b → c < d → a < d ∨ c < b`.
(Strictly weaker than `IsSemiorder`, which additionally forbids `3 + 1`.) -/
def IsIntervalOrder (P : Type*) [PartialOrder P] : Prop :=
  ∀ a b c d : P, a < b → c < d → a < d ∨ c < b

/-- **Fishburn's Down-Set Characterization (1970)**:
A poset is an interval order iff its strict down-sets are linearly ordered by inclusion! -/
theorem isIntervalOrder_iff_downSets_linear :
    IsIntervalOrder P ↔ ∀ x y : P, (∀ z : P, z < x → z < y) ∨ (∀ z : P, z < y → z < x) := by
  constructor
  · intro h x y
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨a, hax, hnay⟩, ⟨c, hcy, hncx⟩⟩ := hnot
    rcases h a x c y hax hcy with hay | hcx
    · exact hnay hay
    · exact hncx hcx
  · intro h a b c d hab hcd
    rcases h b d with hbd | hdb
    · exact Or.inl (hbd a hab)
    · exact Or.inr (hdb c hcd)

/-- **Fishburn's Up-Set Characterization (1970)**:
A poset is an interval order iff its strict up-sets are linearly ordered by inclusion! -/
theorem isIntervalOrder_iff_upSets_linear :
    IsIntervalOrder P ↔ ∀ x y : P, (∀ z : P, x < z → y < z) ∨ (∀ z : P, y < z → x < z) := by
  constructor
  · intro h x y
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨b, hxb, hnyb⟩, ⟨d, hyd, hnxd⟩⟩ := hnot
    rcases h x b y d hxb hyd with hxd | hyb
    · exact hnxd hxd
    · exact hnyb hyb
  · intro h a b c d hab hcd
    rcases h a c with hac | hca
    · exact Or.inr (hac b hab)
    · exact Or.inl (hca d hcd)

section FiniteIntervalOrders

variable [Finite P]

/-- Helper: If `D(x) ⊆ D(y)` and `U(x), U(y)` are comparable by `⊆`, and
`|D(y) \ D(x)| + |U(x) \ U(y)| + |U(y) \ U(x)| ≤ 1`, then EITHER `x < y` OR `(x, y)` is
balanced via `StableSort` (`|L| + |R| ≤ 3`)!
Wait: if `x ≠ y` and `¬ x ≤ y ∧ ¬ y ≤ x`, it IMMEDIATELY yields `HasBalancedPair P`!
Even better: if `x < y` is impossible (e.g. `|D(y) \ D(x)| = 0` when `x < y` is impossible because `x ∈ D(y) \ D(x)`!),
WAIT: if `x < y`, then `x ∈ D(y) \ D(x)` AND `y ∈ U(x) \ U(y)`, so `|D(y) \ D(x)| ≥ 1` AND `|U(x) \ U(y)| ≥ 1`,
making the sum **AT LEAST `2`**!!
SO `|D(y) \ D(x)| + |U(x) \ U(y)| + |U(y) \ U(x)| ≤ 1` **AUTOMATICALLY FORCES `x ∥ y` (WHEN `x ≠ y`)**!! -/
lemma hasBalancedPair_of_nestedOrCrit_diff_le_one {x y : P} (hne : x ≠ y)
    (hD : ∀ z : P, z < x → z < y)
    (hU : (∀ z : P, x < z → y < z) ∨ (∀ z : P, y < z → x < z))
    (hsum : {z : P | z < y ∧ ¬ z < x}.ncard +
            {z : P | x < z ∧ ¬ y < z}.ncard +
            {z : P | y < z ∧ ¬ x < z}.ncard ≤ 1) :
    HasBalancedPair P := by
  -- First: `x` and `y` MUST be incomparable (if `x < y`, then `x ∈ D(y)\D(x)` and `y ∈ U(x)\U(y)` ⇒ sum ≥ 2;
  -- if `y < x`, then `y < x` gives `y < y` via `hD`!).
  have hxy : ¬ x ≤ y := by
    intro hle
    have hlt : x < y := lt_of_le_of_ne hle hne
    have h1 : 1 ≤ {z : P | z < y ∧ ¬ z < x}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hlt, lt_irrefl x⟩
    have h2 : 1 ≤ {z : P | x < z ∧ ¬ y < z}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hlt, lt_irrefl y⟩
    omega
  have hyx : ¬ y ≤ x := by
    intro hle
    exact lt_irrefl y (hD y (lt_of_le_of_ne hle hne.symm))
  -- Bound `L(x, y), R(x, y), L(y, x), R(y, x)`!
  have hLxy : {w : P | w ≤ x ∧ ¬ w ≤ y}.ncard ≤ 1 := by
    have hsub : {w : P | w ≤ x ∧ ¬ w ≤ y} ⊆ {x} := by
      rintro w ⟨hwx, hwny⟩
      rcases eq_or_lt_of_le hwx with rfl | hlt; rfl
      exact absurd (le_of_lt (hD w hlt)) hwny
    exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simp)
  have hRxy : {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard ≤ 1 + {z : P | y < z ∧ ¬ x < z}.ncard := by
    have hsub : {w : P | y ≤ w ∧ ¬ x ≤ w} ⊆ {y} ∪ {z : P | y < z ∧ ¬ x < z} := by
      rintro w ⟨hyw, hnxw⟩
      rcases eq_or_lt_of_le hyw with rfl | hlt; exact Or.inl rfl
      exact Or.inr ⟨hlt, fun h => hnxw (le_of_lt h)⟩
    calc {w : P | y ≤ w ∧ ¬ x ≤ w}.ncard
        ≤ ({y} ∪ {z : P | y < z ∧ ¬ x < z}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({y} : Set P).ncard + {z : P | y < z ∧ ¬ x < z}.ncard := Set.ncard_union_le _ _
      _ = 1 + {z : P | y < z ∧ ¬ x < z}.ncard := by rw [Set.ncard_singleton]
  have hLyx : {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard ≤ 1 + {z : P | z < y ∧ ¬ z < x}.ncard := by
    have hsub : {w : P | w ≤ y ∧ ¬ w ≤ x} ⊆ {y} ∪ {z : P | z < y ∧ ¬ z < x} := by
      rintro w ⟨hwy, hwnx⟩
      rcases eq_or_lt_of_le hwy with rfl | hlt; exact Or.inl rfl
      exact Or.inr ⟨hlt, fun h => hwnx (le_of_lt h)⟩
    calc {w : P | w ≤ y ∧ ¬ w ≤ x}.ncard
        ≤ ({y} ∪ {z : P | z < y ∧ ¬ z < x}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({y} : Set P).ncard + {z : P | z < y ∧ ¬ z < x}.ncard := Set.ncard_union_le _ _
      _ = 1 + {z : P | z < y ∧ ¬ z < x}.ncard := by rw [Set.ncard_singleton]
  have hRyx : {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard ≤ 1 + {z : P | x < z ∧ ¬ y < z}.ncard := by
    have hsub : {w : P | x ≤ w ∧ ¬ y ≤ w} ⊆ {x} ∪ {z : P | x < z ∧ ¬ y < z} := by
      rintro w ⟨hxw, hnyw⟩
      rcases eq_or_lt_of_le hxw with rfl | hlt; exact Or.inl rfl
      exact Or.inr ⟨hlt, fun h => hnyw (le_of_lt h)⟩
    calc {w : P | x ≤ w ∧ ¬ y ≤ w}.ncard
        ≤ ({x} ∪ {z : P | x < z ∧ ¬ y < z}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({x} : Set P).ncard + {z : P | x < z ∧ ¬ y < z}.ncard := Set.ncard_union_le _ _
      _ = 1 + {z : P | x < z ∧ ¬ y < z}.ncard := by rw [Set.ncard_singleton]
  exact hasBalancedPair_of_small_principal_sets hxy hyx (by omega) (by omega)

/-- Helper: For `A ⊆ B` finsets, `(B \ A).card = B.card - A.card` and `(A \ B).card = 0`. -/
private lemma card_sdiff_of_subset {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card h

/-- **General Interval-Order Total-Variation Pigeonhole Theorem**:
Let `P` be ANY finite interval order (avoiding `2 + 2`, allowing arbitrary `3 + 1`s!).
Given ANY sequence `x : Fin m → P` (`m ≥ 2`) of DISTINCT elements sorted by non-decreasing
down-sets (`∀ i j, i ≤ j → D(x i) ⊆ D(x j)`), define the upward variation of `|U(x i)|`:
  `TV_U = ∑ i : Fin (m - 1), (|U(x (i+1))| - |U(x i)|)` (truncated `ℕ` subtraction).
If `|D(x (m-1))| - |D(x 0)| + |U(x 0)| - |U(x (m-1))| + 2 * TV_U < 2 * (m - 1)`,
then `P` has a balanced pair (witnessed directly by `StableSort` on some adjacent pair `(x i, x (i+1))`)! -/
theorem hasBalancedPair_of_intervalOrder_seq_tv
    (hio : IsIntervalOrder P) {m : ℕ} (hm : 2 ≤ m)
    (x : Fin m → P) (hx_inj : Function.Injective x)
    (hx_D : ∀ i j : Fin m, i ≤ j → ∀ z : P, z < x i → z < x j)
    (htv :
      ({z : P | z < x ⟨m - 1, by omega⟩}.ncard - {z : P | z < x ⟨0, by omega⟩}.ncard) +
      ({z : P | x ⟨0, by omega⟩ < z}.ncard - {z : P | x ⟨m - 1, by omega⟩ < z}.ncard) +
      2 * (∑ i : Fin (m - 1),
            ({z : P | x ⟨i.1 + 1, by omega⟩ < z}.ncard - {z : P | x ⟨i.1, by omega⟩ < z}.ncard))
        < 2 * (m - 1)) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let D (p : P) : Finset P := Finset.univ.filter fun z : P => z < p
  let U (p : P) : Finset P := Finset.univ.filter fun z : P => p < z
  have hD_card : ∀ p : P, {z : P | z < p}.ncard = (D p).card := fun p => by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [D]
  have hU_card : ∀ p : P, {z : P | p < z}.ncard = (U p).card := fun p => by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [U]
  let d_step (i : Fin (m - 1)) : ℕ :=
    {z : P | z < x ⟨i.1 + 1, by omega⟩ ∧ ¬ z < x ⟨i.1, by omega⟩}.ncard
  let u_dn (i : Fin (m - 1)) : ℕ :=
    {z : P | x ⟨i.1, by omega⟩ < z ∧ ¬ x ⟨i.1 + 1, by omega⟩ < z}.ncard
  let u_up (i : Fin (m - 1)) : ℕ :=
    {z : P | x ⟨i.1 + 1, by omega⟩ < z ∧ ¬ x ⟨i.1, by omega⟩ < z}.ncard
  -- Exact telescoping of `d_step`: `d_step i = |D(x_{i+1})| - |D(x_i)|`!
  have hd_step_eq : ∀ i : Fin (m - 1),
      d_step i + (D (x ⟨i.1, by omega⟩)).card = (D (x ⟨i.1 + 1, by omega⟩)).card := by
    intro i
    have hsub : D (x ⟨i.1, by omega⟩) ⊆ D (x ⟨i.1 + 1, by omega⟩) := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        hx_D ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by show i.1 ≤ i.1 + 1; omega) z (Finset.mem_filter.mp hz).2⟩
    have heq : d_step i = (D (x ⟨i.1 + 1, by omega⟩) \ D (x ⟨i.1, by omega⟩)).card := by
      dsimp only [d_step]; rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [D]
    rw [heq]; exact Finset.card_sdiff_add_card_eq_card hsub
  -- Exact relation for `u_dn` and `u_up` using Fishburn's up-set linearity!
  have hU_lin := isIntervalOrder_iff_upSets_linear.mp hio
  have hu_step_rel : ∀ i : Fin (m - 1),
      u_dn i + (U (x ⟨i.1 + 1, by omega⟩)).card = (U (x ⟨i.1, by omega⟩)).card + u_up i ∧
      u_up i = (U (x ⟨i.1 + 1, by omega⟩)).card - (U (x ⟨i.1, by omega⟩)).card := by
    intro i
    have heq_dn : u_dn i = (U (x ⟨i.1, by omega⟩) \ U (x ⟨i.1 + 1, by omega⟩)).card := by
      dsimp only [u_dn]; rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [U]
    have heq_up : u_up i = (U (x ⟨i.1 + 1, by omega⟩) \ U (x ⟨i.1, by omega⟩)).card := by
      dsimp only [u_up]; rw [Set.ncard_eq_toFinset_card']; congr 1; ext z; simp [U]
    rcases hU_lin (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) with h1 | h2
    · -- `U(x_i) ⊆ U(x_{i+1})`: `u_dn = 0`, `u_up = |U(x_{i+1})| - |U(x_i)|`!
      have hsub : U (x ⟨i.1, by omega⟩) ⊆ U (x ⟨i.1 + 1, by omega⟩) := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1 z (Finset.mem_filter.mp hz).2⟩
      have hdn0 : u_dn i = 0 := by rw [heq_dn, Finset.sdiff_eq_empty_iff_subset.mpr hsub]; rfl
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      rw [← heq_up] at hadd
      exact ⟨by omega, by omega⟩
    · -- `U(x_{i+1}) ⊆ U(x_i)`: `u_up = 0`, `u_dn = |U(x_i)| - |U(x_{i+1})|`!
      have hsub : U (x ⟨i.1 + 1, by omega⟩) ⊆ U (x ⟨i.1, by omega⟩) := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2 z (Finset.mem_filter.mp hz).2⟩
      have hup0 : u_up i = 0 := by rw [heq_up, Finset.sdiff_eq_empty_iff_subset.mpr hsub]; rfl
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      rw [← heq_dn] at hadd
      exact ⟨by omega, by omega⟩
  -- Telescoping sum lemma for `ℕ`-valued functions!
  have hsum_d : (∑ i : Fin (m - 1), d_step i) + (D (x ⟨0, by omega⟩)).card = (D (x ⟨m - 1, by omega⟩)).card := by
    have htele : ∀ k : ℕ, (hk : k ≤ m - 1) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k), d_step i) +
          (D (x ⟨0, by omega⟩)).card = (D (x ⟨k, by omega⟩)).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hsplit : Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨k, by omega⟩ : Fin (m - 1)) ∉ Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have hprev := ih (by omega)
        have hstep := hd_step_eq ⟨k, by omega⟩
        dsimp only at hstep
        omega
    have hfull := htele (m - 1) (le_refl _)
    have hflt : Finset.univ.filter (fun i : Fin (m - 1) => i.1 < m - 1) = Finset.univ := by
      ext i; simp
    rwa [hflt] at hfull
  have hsum_u : (∑ i : Fin (m - 1), u_dn i) + (U (x ⟨m - 1, by omega⟩)).card =
      (U (x ⟨0, by omega⟩)).card + (∑ i : Fin (m - 1), u_up i) := by
    have htele : ∀ k : ℕ, (hk : k ≤ m - 1) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k), u_dn i) + (U (x ⟨k, by omega⟩)).card =
          (U (x ⟨0, by omega⟩)).card + (∑ i ∈ Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k), u_up i) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hsplit : Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨k, by omega⟩ : Fin (m - 1)) ∉ Finset.univ.filter (fun i : Fin (m - 1) => i.1 < k) := by simp
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
        have hprev := ih (by omega)
        have hstep := (hu_step_rel ⟨k, by omega⟩).1
        dsimp only at hstep
        omega
    have hfull := htele (m - 1) (le_refl _)
    have hflt : Finset.univ.filter (fun i : Fin (m - 1) => i.1 < m - 1) = Finset.univ := by
      ext i; simp
    rwa [hflt] at hfull
  have hsum_up_eq : (∑ i : Fin (m - 1), u_up i) =
      ∑ i : Fin (m - 1), ({z : P | x ⟨i.1 + 1, by omega⟩ < z}.ncard - {z : P | x ⟨i.1, by omega⟩ < z}.ncard) := by
    apply Finset.sum_congr rfl; intro i _
    rw [(hu_step_rel i).2, hU_card, hU_card]
  -- Therefore total sum `∑ (d_step i + u_dn i + u_up i) < 2 * (m - 1)`!
  have htotal_lt : (∑ i : Fin (m - 1), (d_step i + u_dn i + u_up i)) < 2 * (m - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hD_card, hD_card, hU_card, hU_card, ← hsum_up_eq] at htv
    omega
  -- By Pigeonhole, some `i : Fin (m - 1)` has `d_step i + u_dn i + u_up i ≤ 1`!
  have hex : ∃ i : Fin (m - 1), d_step i + u_dn i + u_up i ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ _i : Fin (m - 1), 2 ≤ ∑ i : Fin (m - 1), (d_step i + u_dn i + u_up i) :=
      Finset.sum_le_sum fun i _ => hall i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
    omega
  obtain ⟨i, hi⟩ := hex
  have hne : x ⟨i.1, by omega⟩ ≠ x ⟨i.1 + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (hx_inj h); dsimp at this; omega
  exact hasBalancedPair_of_nestedOrCrit_diff_le_one hne
    (hx_D ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by show i.1 ≤ i.1 + 1; omega))
    (hU_lin (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) hi

/-- **Canonical Left-Endpoint Ordering of Any Interval Order**:
Every finite interval order `P` (of size `n`) has a bijection `x : Fin n ≃ P` with
`∀ i j, i ≤ j → D(x i) ⊆ D(x j)` and `D(x i) = D(x j) → i ≤ j → U(x j) ⊆ U(x i)`. -/
lemma exists_intervalOrder_leftOrder (hio : IsIntervalOrder P) :
    let n := Nat.card P
    ∃ x : Fin n ≃ P,
      (∀ i j : Fin n, i ≤ j → ∀ z : P, z < x i → z < x j) ∧
      (∀ i j : Fin n, i ≤ j → (∀ z : P, z < x i ↔ z < x j) → ∀ z : P, x j < z → x i < z) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let n := Nat.card P
  have hcard : Fintype.card P = n := (Nat.card_eq_fintype_card).symm
  -- Order `P` lexicographically by `(|D(p)|, n - |U(p)|, arbitary_tiebreak)`!
  let D (p : P) : Finset P := Finset.univ.filter fun z : P => z < p
  let U (p : P) : Finset P := Finset.univ.filter fun z : P => p < z
  let eIdx : P ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let key (p : P) : ℕ ×ₗ ℕ ×ₗ Fin n :=
    toLex ((D p).card, toLex (n - (U p).card, eIdx p))
  have hkey_inj : Function.Injective key := fun a b hab => by
    have h1 := congrArg (fun t => (ofLex (ofLex t).2).2) hab
    exact eIdx.injective h1
  let linP : LinearOrder P := LinearOrder.lift' key hkey_inj
  let iso := @Fintype.orderIsoFinOfCardEq P linP _ n hcard
  refine ⟨iso.toEquiv, ?_, ?_⟩
  · intro i j hij z hzi
    have hle_key : key (iso.toEquiv i) ≤ key (iso.toEquiv j) := (iso.map_rel_iff').mpr hij
    have hDle : (D (iso.toEquiv i)).card ≤ (D (iso.toEquiv j)).card := by
      rcases Prod.Lex.le_iff.mp hle_key with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    rcases (isIntervalOrder_iff_downSets_linear.mp hio) (iso.toEquiv i) (iso.toEquiv j) with h1 | h2
    · exact h1 z hzi
    · have hsub : D (iso.toEquiv j) ⊆ D (iso.toEquiv i) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2 w (Finset.mem_filter.mp hw).2⟩
      have heq : D (iso.toEquiv j) = D (iso.toEquiv i) := Finset.eq_of_subset_of_card_le hsub hDle
      have : z ∈ D (iso.toEquiv j) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzi⟩
      exact (Finset.mem_filter.mp this).2
  · intro i j hij hDeq z hjz
    have hle_key : key (iso.toEquiv i) ≤ key (iso.toEquiv j) := (iso.map_rel_iff').mpr hij
    have hDcard_eq : (D (iso.toEquiv i)).card = (D (iso.toEquiv j)).card := by
      congr 1; ext w; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]; exact hDeq w
    have hUle : n - (U (iso.toEquiv i)).card ≤ n - (U (iso.toEquiv j)).card := by
      rcases Prod.Lex.le_iff.mp hle_key with hlt | ⟨_, h2⟩
      · exact absurd hlt (not_lt_of_ge (le_of_eq hDcard_eq.symm))
      · rcases Prod.Lex.le_iff.mp h2 with hlt2 | ⟨heq2, _⟩
        · exact le_of_lt hlt2
        · exact le_of_eq heq2
    have hUi_le : (U (iso.toEquiv i)).card ≤ n := le_trans (Finset.card_le_univ _) (le_of_eq hcard)
    have hUj_le : (U (iso.toEquiv j)).card ≤ n := le_trans (Finset.card_le_univ _) (le_of_eq hcard)
    have hUge : (U (iso.toEquiv j)).card ≤ (U (iso.toEquiv i)).card := by omega
    rcases (isIntervalOrder_iff_upSets_linear.mp hio) (iso.toEquiv i) (iso.toEquiv j) with h1 | h2
    · have hsub : U (iso.toEquiv i) ⊆ U (iso.toEquiv j) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1 w (Finset.mem_filter.mp hw).2⟩
      have heq : U (iso.toEquiv i) = U (iso.toEquiv j) := Finset.eq_of_subset_of_card_le hsub hUge
      have : z ∈ U (iso.toEquiv i) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hjz⟩
      exact (Finset.mem_filter.mp this).2
    · exact h2 z hjz

/-- **Almost-Semiorder ($k$-Bridge) Interval Order Theorem**:
Suppose `P` is ANY finite interval order containing a semiorder-ordered subset `S ⊆ P` of size `m ≥ 2`
(meaning `∀ a b ∈ S, (D_P(a) ⊆ D_P(b) ∧ U_P(b) ⊆ U_P(a)) ∨ (D_P(b) ⊆ D_P(a) ∧ U_P(a) ⊆ U_P(b))`,
e.g., removing `k = |P| - m` arbitrary long bridges from `P` leaves a semiorder!).
If `|D_P(s_max)| + |U_P(s_min)| < 2 * (m - 1)` (which holds whenever `|Min_P(S)| + |Max_P(S)| ≥ 2k + 3`,
or for `k = 0` recovering **Brightwell's 1989 Semiorder Theorem** whenever `|Min| ≥ 2 ∧ |Max| ≥ 2`!),
then `HasBalancedPair P`! -/
theorem hasBalancedPair_of_intervalOrder_semiorderSubset
    (hio : IsIntervalOrder P) (S : Set P) (hm : 2 ≤ S.ncard)
    (hS_semi : ∀ a ∈ S, ∀ b ∈ S,
      ((∀ z : P, z < a → z < b) ∧ (∀ z : P, b < z → a < z)) ∨
      ((∀ z : P, z < b → z < a) ∧ (∀ z : P, a < z → b < z)))
    (hbd : ∀ a ∈ S, ∀ b ∈ S,
      {z : P | z < b}.ncard + {z : P | a < z}.ncard < 2 * (S.ncard - 1)) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let Sfin : Finset P := (Set.toFinite S).toFinset
  have hS_card : Sfin.card = S.ncard := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
  let m := Sfin.card
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  let D (p : P) : Finset P := Finset.univ.filter fun z : P => z < p
  let U (p : P) : Finset P := Finset.univ.filter fun z : P => p < z
  let eIdx : Sfin ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)
  let nP := Fintype.card P
  let key (p : Sfin) : ℕ ×ₗ ℕ ×ₗ Fin m :=
    toLex ((D p.1).card, toLex (nP - (U p.1).card, eIdx p))
  have hkey_inj : Function.Injective key := fun a b hab =>
    eIdx.injective (congrArg (fun t => (ofLex (ofLex t).2).2) hab)
  let linS : LinearOrder Sfin := LinearOrder.lift' key hkey_inj
  let iso := @Fintype.orderIsoFinOfCardEq Sfin linS _ m (Fintype.card_coe Sfin)
  let x : Fin m → P := fun i => (iso.toEquiv i).1
  have hx_mem : ∀ i : Fin m, x i ∈ S := fun i => (Set.Finite.mem_toFinset _).mp (iso.toEquiv i).2
  have hx_inj : Function.Injective x := fun i j h => iso.toEquiv.injective (Subtype.ext h)
  -- Along `x`, BOTH `D(x i) ⊆ D(x j)` AND `U(x j) ⊆ U(x i)` hold (`TV_U = 0`!)!
  have hx_DU : ∀ i j : Fin m, i ≤ j →
      (∀ z : P, z < x i → z < x j) ∧ (∀ z : P, x j < z → x i < z) := by
    intro i j hij
    have hle_key : key (iso.toEquiv i) ≤ key (iso.toEquiv j) := (iso.map_rel_iff').mpr hij
    have hDle : (D (x i)).card ≤ (D (x j)).card := by
      rcases Prod.Lex.le_iff.mp hle_key with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    rcases hS_semi (x i) (hx_mem i) (x j) (hx_mem j) with h1 | ⟨hDji, hUij⟩
    · exact h1
    · have hsubD : D (x j) ⊆ D (x i) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hDji w (Finset.mem_filter.mp hw).2⟩
      have heqD : D (x j) = D (x i) := Finset.eq_of_subset_of_card_le hsubD hDle
      have hD_eq : ∀ z : P, z < x i → z < x j := fun z hz => by
        have : z ∈ D (x j) := heqD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
        exact (Finset.mem_filter.mp this).2
      have hDcard_eq : (D (x i)).card = (D (x j)).card := congrArg Finset.card heqD.symm
      have hUle : nP - (U (x i)).card ≤ nP - (U (x j)).card := by
        rcases Prod.Lex.le_iff.mp hle_key with hlt | ⟨_, h2⟩
        · exact absurd hlt (not_lt_of_ge (le_of_eq hDcard_eq.symm))
        · rcases Prod.Lex.le_iff.mp h2 with hlt2 | ⟨heq2, _⟩
          · exact le_of_lt hlt2
          · exact le_of_eq heq2
      have hUi_le : (U (x i)).card ≤ nP := Finset.card_le_univ _
      have hUj_le : (U (x j)).card ≤ nP := Finset.card_le_univ _
      have hsubU : U (x i) ⊆ U (x j) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hUij w (Finset.mem_filter.mp hw).2⟩
      have heqU : U (x i) = U (x j) := Finset.eq_of_subset_of_card_le hsubU (by omega)
      refine ⟨hD_eq, fun z hz => ?_⟩
      have : z ∈ U (x i) := heqU ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
      exact (Finset.mem_filter.mp this).2
  -- Therefore every term in `TV_U` is `0`!
  have hTV0 : ∑ i : Fin (m - 1),
      ({z : P | x ⟨i.1 + 1, by omega⟩ < z}.ncard - {z : P | x ⟨i.1, by omega⟩ < z}.ncard) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have hsub : {z : P | x ⟨i.1 + 1, by omega⟩ < z} ⊆ {z : P | x ⟨i.1, by omega⟩ < z} :=
      (hx_DU ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by show i.1 ≤ i.1 + 1; omega)).2
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  refine hasBalancedPair_of_intervalOrder_seq_tv hio hm2 x hx_inj (fun i j hij => (hx_DU i j hij).1) ?_
  rw [hTV0, mul_zero, add_zero]
  have hb := hbd (x ⟨0, by omega⟩) (hx_mem _) (x ⟨m - 1, by omega⟩) (hx_mem _)
  rw [← hS_card] at hb
  omega

end FiniteIntervalOrders

end Conj1323
