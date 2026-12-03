import Mathlib
import Conj1323.Basic
import Conj1323.MajorityAndSymmetry
import Conj1323.YoungAndLattices

/-!
# Products of Posets, Divisor Lattices, & Weak Bruhat Order on $S_n$

We formalize with ZERO `sorry`:

1. **Cartesian Products (`hasHalfBalancedPair_prod_of_swap_left`, `hasHalfBalancedPair_prod_self`,
   `hasHalfBalancedPair_chainProd_of_eq`)**:
   - If `P` has an automorphism with a 2-cycle and `Q` is nonempty, `P × Q` is `1/2`-balanced.
   - For any finite nontrivial poset `Q`, `Q × Q` is `1/2`-balanced.
   - For any finite product of chains `∀ k : ι, Fin (f k)` where two distinct coordinates share
     equal length `f i = f j ≥ 2`, the product is `1/2`-balanced (answering the repeated-exponent
     case of Olson & Sagan 2018 Question 3.9).

2. **Divisor Lattices (`Nat.divisors n` ordered by divisibility `∣`)**:
   - `hasHalfBalancedPair_divisorLattice_of_repeated_exp`: whenever `n > 0` has two distinct
     primes `p ≠ q` with equal positive exponents `n.factorization p = n.factorization q > 0`
     (in particular, every squarefree composite `n`!), the divisor lattice `DivisorPoset n` is
     `1/2`-balanced!
   - `hasBalancedPair_divisorLattice_of_two_primes`: for ANY `n = p^a * q^b` (`p ≠ q` prime,
     `a, b ≥ 1`, arbitrary exponents!), `DivisorPoset n` is order-isomorphic to
     `Fin (a + 1) × Fin (b + 1)` and satisfies `HasBalancedPair`!

3. **Weak Bruhat Order on the Symmetric Group $S_n$ (`n ≥ 3`)**:
   - `WeakBruhat n`: permutations `Equiv.Perm (Fin n)` ordered by right-inversion-set inclusion
     `σ ≤ τ ↔ ∀ i j : Fin n, i < j → σ j < σ i → τ j < τ i`.
   - `hasHalfBalancedPair_weakBruhat`: for all `n ≥ 3`, `WeakBruhat n` is `1/2`-balanced via
     conjugation by the longest element `w₀ = Fin.rev`, which exchanges the adjacent
     transpositions `s₀ = swap 0 1` and `s_{n-2} = swap (n-2) (n-1)`!
-/

namespace Conj1323

open Set Finset

/-! ### Part 1: Cartesian Products of Posets & Products of Chains -/

/-- If `P` has an automorphism `φ` with a 2-cycle `(x, y)` and `Q` is nonempty, then
`P × Q` has a `1/2`-balanced pair! -/
theorem hasHalfBalancedPair_prod_of_swap_left {P Q : Type*} [Finite P] [PartialOrder P]
    [Finite Q] [PartialOrder Q] [Nonempty Q]
    (φ : P ≃o P) {x y : P} (hne : x ≠ y) (hxy : φ x = y) (hyx : φ y = x) :
    ∃ a b : P × Q, compProb (P × Q) a b = 1 / 2 := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let ψ : (P × Q) ≃o (P × Q) :=
    { toFun := fun p => (φ p.1, p.2)
      invFun := fun p => (φ.symm p.1, p.2)
      left_inv := fun p => Prod.ext (φ.left_inv p.1) rfl
      right_inv := fun p => Prod.ext (φ.right_inv p.1) rfl
      map_rel_iff' := fun {a b} => by
        change (φ a.1 ≤ φ b.1 ∧ a.2 ≤ b.2) ↔ (a.1 ≤ b.1 ∧ a.2 ≤ b.2)
        rw [φ.map_rel_iff] }
  have hne' : (x, q₀) ≠ (y, q₀) := fun h => hne (congrArg Prod.fst h)
  exact ⟨(x, q₀), (y, q₀), compProb_eq_half_of_swap ψ hne'
    (Prod.ext hxy rfl) (Prod.ext hyx rfl)⟩

/-- For ANY finite nontrivial poset `Q`, the square `Q × Q` is `1/2`-balanced! -/
theorem hasHalfBalancedPair_prod_self {Q : Type*} [Finite Q] [PartialOrder Q] [Nontrivial Q] :
    ∃ a b : Q × Q, compProb (Q × Q) a b = 1 / 2 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
  let ψ : (Q × Q) ≃o (Q × Q) :=
    { toFun := fun p => (p.2, p.1)
      invFun := fun p => (p.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => and_comm }
  have hne : (x, y) ≠ (y, x) := fun h => hxy (congrArg Prod.fst h)
  exact ⟨(x, y), (y, x), compProb_eq_half_of_swap ψ hne rfl rfl⟩

/-- **Products of Chains with a Repeated Factor (`Olson & Sagan 2018, Q. 3.9` repeated-factor case)**:
For any finite index type `ι` and chain lengths `f : ι → ℕ`, if `i ≠ j` satisfy `f i = f j ≥ 2`
and every `f k ≥ 1`, then the product of chains `(∀ k : ι, Fin (f k))` is `1/2`-balanced! -/
theorem hasHalfBalancedPair_chainProd_of_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : ι → ℕ) (hpos : ∀ k : ι, 0 < f k)
    {i j : ι} (hij : i ≠ j) (heq : f i = f j) (hge2 : 2 ≤ f i) :
    ∃ a b : (∀ k : ι, Fin (f k)), compProb (∀ k : ι, Fin (f k)) a b = 1 / 2 := by
  let sw : Equiv.Perm ι := Equiv.swap i j
  have hf_sw : ∀ k : ι, f (sw k) = f k := by
    intro k
    by_cases hk1 : k = i
    · subst hk1; simp [sw, heq.symm]
    · by_cases hk2 : k = j
      · subst hk2; simp [sw, heq]
      · simp [sw, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have hsw2 : ∀ k : ι, sw (sw k) = k := by
    intro k
    by_cases hk1 : k = i
    · subst hk1; simp [sw]
    · by_cases hk2 : k = j
      · subst hk2; simp [sw]
      · simp [sw, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  let swapFn (x : ∀ k : ι, Fin (f k)) : ∀ k : ι, Fin (f k) :=
    fun k => Fin.cast (hf_sw k) (x (sw k))
  have hinv : ∀ x, swapFn (swapFn x) = x := by
    intro x; funext k; apply Fin.ext
    change (x (sw (sw k))).1 = (x k).1
    rw [hsw2 k]
  let ψ : (∀ k : ι, Fin (f k)) ≃o (∀ k : ι, Fin (f k)) :=
    { toFun := swapFn
      invFun := swapFn
      left_inv := hinv
      right_inv := hinv
      map_rel_iff' := fun {a b} => by
        constructor
        · intro h k
          have hk := h (sw k)
          change (a (sw (sw k))).1 ≤ (b (sw (sw k))).1 at hk
          rw [hsw2 k] at hk; exact hk
        · intro h k
          change (a (sw k)).1 ≤ (b (sw k)).1
          exact h (sw k) }
  let e_i : ∀ k : ι, Fin (f k) := fun k => if hk : k = i then ⟨1, by rw [hk]; omega⟩ else ⟨0, hpos k⟩
  let e_j : ∀ k : ι, Fin (f k) := fun k => if hk : k = j then ⟨1, by rw [hk]; omega⟩ else ⟨0, hpos k⟩
  have hne : e_i ≠ e_j := by
    intro h
    have hi := congrFun h i
    have hval := congrArg Fin.val hi
    simp [e_i, e_j, hij] at hval
  have h1 : ψ e_i = e_j := by
    funext k; apply Fin.ext
    dsimp [ψ, swapFn, e_i, e_j]
    by_cases hk1 : k = j
    · subst hk1; simp [sw]
    · have hsw : sw k ≠ i := fun h => hk1 (by
        have := congrArg sw h; simp [sw] at this; exact this)
      simp [hk1, hsw]
  have h2 : ψ e_j = e_i := by rw [← h1]; exact hinv e_i
  exact ⟨e_i, e_j, compProb_eq_half_of_swap ψ hne h1 h2⟩

/-! ### Part 2: Divisor Lattices `(Nat.divisors n, ∣)` -/

/-- The divisor lattice of a positive natural number `n`, ordered by divisibility `∣`. -/
@[ext]
structure DivisorPoset (n : ℕ) where
  val : ℕ
  mem : val ∈ Nat.divisors n
  deriving DecidableEq

instance (n : ℕ) : Finite (DivisorPoset n) :=
  Finite.of_equiv {d : ℕ // d ∈ Nat.divisors n}
    ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance (n : ℕ) : PartialOrder (DivisorPoset n) where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ h1 h2 := dvd_trans h1 h2
  le_antisymm a b h1 h2 := by
    cases a; cases b; congr; exact Nat.dvd_antisymm h1 h2

/-- **Divisor Lattice of `p^a * q^b` (`p ≠ q` prime, `a, b ≥ 1`)**:
Order-isomorphic to `Fin (a + 1) × Fin (b + 1)`, hence satisfies `HasBalancedPair`! -/
theorem hasBalancedPair_divisorLattice_of_two_primes {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasBalancedPair (DivisorPoset (p ^ a * q ^ b)) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hn_pos : p ^ a * q ^ b ≠ 0 := mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)
  have hmul_mem : ∀ x : Fin (a + 1) × Fin (b + 1), p ^ x.1.1 * q ^ x.2.1 ∈ Nat.divisors (p ^ a * q ^ b) := by
    intro ⟨i, j⟩
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) (Nat.pow_dvd_pow q (by omega)), hn_pos⟩
  have hfac_p : ∀ i j : ℕ, (p ^ i * q ^ j).factorization p = i := by
    intro i j
    rw [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) (pow_ne_zero j hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [Finsupp.single_apply, hpq.symm]
  have hfac_q : ∀ i j : ℕ, (p ^ i * q ^ j).factorization q = j := by
    intro i j
    rw [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) (pow_ne_zero j hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [Finsupp.single_apply, hpq]
  have hdvd_decomp : ∀ d ∈ Nat.divisors (p ^ a * q ^ b),
      d.factorization p ≤ a ∧ d.factorization q ≤ b ∧
      d = p ^ (d.factorization p) * q ^ (d.factorization q) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, _⟩ := hd
    have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hn_pos hdvd
    have hle := (Nat.factorization_le_iff_dvd hd_ne hn_pos).mpr hdvd
    have hfp : d.factorization p ≤ a := by have := hle p; rwa [hfac_p] at this
    have hfq : d.factorization q ≤ b := by have := hle q; rwa [hfac_q] at this
    refine ⟨hfp, hfq, ?_⟩
    apply Nat.eq_of_factorization_eq hd_ne (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
    intro r
    by_cases hrp : r = p
    · subst hrp; rw [hfac_p]
    · by_cases hrq : r = q
      · subst hrq; rw [hfac_q]
      · have h0 : (p ^ a * q ^ b).factorization r = 0 := by
          rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
            Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
          simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq]
        have hd0 : d.factorization r = 0 := Nat.le_zero.mp (h0 ▸ hle r)
        have hm0 : (p ^ d.factorization p * q ^ d.factorization q).factorization r = 0 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
            Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
          simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq]
        rw [hd0, hm0]
  let iso : (Fin (a + 1) × Fin (b + 1)) ≃o DivisorPoset (p ^ a * q ^ b) :=
    { toFun := fun x => ⟨p ^ x.1.1 * q ^ x.2.1, hmul_mem x⟩
      invFun := fun d => (⟨d.val.factorization p, by have := (hdvd_decomp d.val d.mem).1; omega⟩,
                          ⟨d.val.factorization q, by have := (hdvd_decomp d.val d.mem).2.1; omega⟩)
      left_inv := fun ⟨i, j⟩ => Prod.ext (Fin.ext (hfac_p i.1 j.1)) (Fin.ext (hfac_q i.1 j.1))
      right_inv := fun d => by ext; exact (hdvd_decomp d.val d.mem).2.2.symm
      map_rel_iff' := fun {x y} => by
        change (p ^ x.1.1 * q ^ x.2.1 ∣ p ^ y.1.1 * q ^ y.2.1) ↔ (x.1 ≤ y.1 ∧ x.2 ≤ y.2)
        have hnx : p ^ x.1.1 * q ^ x.2.1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
        have hny : p ^ y.1.1 * q ^ y.2.1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
        rw [← Nat.factorization_le_iff_dvd hnx hny]
        constructor
        · intro hle
          have h1 := hle p; rw [hfac_p, hfac_p] at h1
          have h2 := hle q; rw [hfac_q, hfac_q] at h2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩ r
          by_cases hrp : r = p
          · subst hrp; rw [hfac_p, hfac_p]; exact h1
          · by_cases hrq : r = q
            · subst hrq; rw [hfac_q, hfac_q]; exact h2
            · rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
                Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
                Finsupp.add_apply, Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
                hp.factorization_pow, hq.factorization_pow]
              simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq] }
  exact (hasBalancedPair_of_orderIso iso).mp (hasBalancedPair_prod_chains (by omega) (by omega))

/-- **Divisor Lattice with Any Repeated Prime-Power Exponent Is `1/2`-Balanced**:
If `n ≠ 0` has two distinct prime factors `p ≠ q` with equal positive exponents
`n.factorization p = n.factorization q > 0` (covering ALL squarefree composite integers `n`,
all `p^a q^a r^b ...`, etc.!), then `DivisorPoset n` has a `1/2`-balanced pair `(p, q)`! -/
theorem hasHalfBalancedPair_divisorLattice_of_repeated_exp {n p q : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpos : 0 < n.factorization p) (heq : n.factorization p = n.factorization q) :
    ∃ a b : DivisorPoset n, compProb (DivisorPoset n) a b = 1 / 2 := by
  -- Define the involution swapping prime factors `p ↔ q` inside `DivisorPoset n`!
  let swapFac (d : ℕ) : ℕ :=
    (d / (p ^ d.factorization p * q ^ d.factorization q)) * (p ^ d.factorization q * q ^ d.factorization p)
  have hswap_props : ∀ d : ℕ, d ≠ 0 →
      swapFac d ≠ 0 ∧
      (swapFac d).factorization p = d.factorization q ∧
      (swapFac d).factorization q = d.factorization p ∧
      (∀ r : ℕ, r ≠ p → r ≠ q → (swapFac d).factorization r = d.factorization r) := by
    intro d hd
    have hpq_pow_ne : p ^ d.factorization p * q ^ d.factorization q ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
    have hqp_pow_ne : p ^ d.factorization q * q ^ d.factorization p ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
    have hdvd : p ^ d.factorization p * q ^ d.factorization q ∣ d := by
      rw [← Nat.factorization_le_iff_dvd hpq_pow_ne hd]
      intro r
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
      by_cases hrp : r = p
      · subst hrp; simp [Finsupp.single_apply, hpq.symm]
      · by_cases hrq : r = q
        · subst hrq; simp [Finsupp.single_apply, hpq]
        · simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq]
    let rest := d / (p ^ d.factorization p * q ^ d.factorization q)
    have hrest_mul : rest * (p ^ d.factorization p * q ^ d.factorization q) = d := Nat.div_mul_cancel hdvd
    have hrest_ne : rest ≠ 0 := fun h => hd (by rw [← hrest_mul, h, zero_mul])
    have hrest_fac : ∀ r : ℕ, rest.factorization r +
        ((p ^ d.factorization p).factorization r + (q ^ d.factorization q).factorization r) = d.factorization r := by
      intro r
      have h1 := congrArg (fun m => m.factorization r) hrest_mul
      rw [Nat.factorization_mul hrest_ne hpq_pow_ne,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply] at h1
      exact h1
    have hrest_p : rest.factorization p = 0 := by
      have := hrest_fac p
      rw [hp.factorization_pow, hq.factorization_pow] at this
      simp [Finsupp.single_apply, hpq.symm] at this
      exact this
    have hrest_q : rest.factorization q = 0 := by
      have := hrest_fac q
      rw [hp.factorization_pow, hq.factorization_pow] at this
      simp [Finsupp.single_apply, hpq] at this
      exact this
    have hrest_other : ∀ r, r ≠ p → r ≠ q → rest.factorization r = d.factorization r := by
      intro r hrp hrq
      have := hrest_fac r
      rw [hp.factorization_pow, hq.factorization_pow] at this
      simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq] at this
      exact this
    have hsw_ne : swapFac d ≠ 0 := mul_ne_zero hrest_ne hqp_pow_ne
    refine ⟨hsw_ne, ?_, ?_, ?_⟩
    · change (rest * (p ^ d.factorization q * q ^ d.factorization p)).factorization p = _
      rw [Nat.factorization_mul hrest_ne hqp_pow_ne,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply, hrest_p, hp.factorization_pow, hq.factorization_pow]
      simp [Finsupp.single_apply, hpq.symm]
    · change (rest * (p ^ d.factorization q * q ^ d.factorization p)).factorization q = _
      rw [Nat.factorization_mul hrest_ne hqp_pow_ne,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply, hrest_q, hp.factorization_pow, hq.factorization_pow]
      simp [Finsupp.single_apply, hpq]
    · intro r hrp hrq
      change (rest * (p ^ d.factorization q * q ^ d.factorization p)).factorization r = _
      rw [Nat.factorization_mul hrest_ne hqp_pow_ne,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply, hrest_other r hrp hrq,
        hp.factorization_pow, hq.factorization_pow]
      simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq]
  have hswap_mem : ∀ d : DivisorPoset n, swapFac d.val ∈ Nat.divisors n := by
    intro d
    have hd := Nat.mem_divisors.mp d.mem
    have hd_ne : d.val ≠ 0 := ne_zero_of_dvd_ne_zero hn hd.1
    have hsp := hswap_props d.val hd_ne
    rw [Nat.mem_divisors]
    refine ⟨?_, hn⟩
    rw [← Nat.factorization_le_iff_dvd hsp.1 hn]
    have hle := (Nat.factorization_le_iff_dvd hd_ne hn).mpr hd.1
    intro r
    by_cases hrp : r = p
    · subst hrp; rw [hsp.2.1, heq]; exact hle q
    · by_cases hrq : r = q
      · subst hrq; rw [hsp.2.2.1, ← heq]; exact hle p
      · rw [hsp.2.2.2 r hrp hrq]; exact hle r
  have hswap_inv : ∀ d : DivisorPoset n, swapFac (swapFac d.val) = d.val := by
    intro d
    have hd_ne : d.val ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp d.mem).1
    have h1 := hswap_props d.val hd_ne
    have h2 := hswap_props (swapFac d.val) h1.1
    apply Nat.eq_of_factorization_eq h2.1 hd_ne
    intro r
    by_cases hrp : r = p
    · subst hrp; rw [h2.2.1, h1.2.2.1]
    · by_cases hrq : r = q
      · subst hrq; rw [h2.2.2.1, h1.2.1]
      · rw [h2.2.2.2 r hrp hrq, h1.2.2.2 r hrp hrq]
  let φ : DivisorPoset n ≃o DivisorPoset n :=
    { toFun := fun d => ⟨swapFac d.val, hswap_mem d⟩
      invFun := fun d => ⟨swapFac d.val, hswap_mem d⟩
      left_inv := fun d => DivisorPoset.ext (hswap_inv d)
      right_inv := fun d => DivisorPoset.ext (hswap_inv d)
      map_rel_iff' := fun {a b} => by
        change swapFac a.val ∣ swapFac b.val ↔ a.val ∣ b.val
        have ha_ne : a.val ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp a.mem).1
        have hb_ne : b.val ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp b.mem).1
        have hsa := hswap_props a.val ha_ne
        have hsb := hswap_props b.val hb_ne
        rw [← Nat.factorization_le_iff_dvd hsa.1 hsb.1, ← Nat.factorization_le_iff_dvd ha_ne hb_ne]
        constructor
        · intro h r
          by_cases hrp : r = p
          · subst hrp; have := h q; rwa [hsa.2.2.1, hsb.2.2.1] at this
          · by_cases hrq : r = q
            · subst hrq; have := h p; rwa [hsa.2.1, hsb.2.1] at this
            · have := h r; rwa [hsa.2.2.2 r hrp hrq, hsb.2.2.2 r hrp hrq] at this
        · intro h r
          by_cases hrp : r = p
          · subst hrp; rw [hsa.2.1, hsb.2.1]; exact h q
          · by_cases hrq : r = q
            · subst hrq; rw [hsa.2.2.1, hsb.2.2.1]; exact h p
            · rw [hsa.2.2.2 r hrp hrq, hsb.2.2.2 r hrp hrq]; exact h r }
  have hp_mem : p ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hp.dvd_iff_one_le_factorization hn |>.mpr hpos, hn⟩
  have hq_mem : q ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hq.dvd_iff_one_le_factorization hn |>.mpr (by omega), hn⟩
  let dp : DivisorPoset n := ⟨p, hp_mem⟩
  let dq : DivisorPoset n := ⟨q, hq_mem⟩
  have hne : dp ≠ dq := fun h => hpq (congrArg DivisorPoset.val h)
  have h1 : φ dp = dq := by
    apply DivisorPoset.ext
    change swapFac p = q
    have hsp := hswap_props p hp.ne_zero
    apply Nat.eq_of_factorization_eq hsp.1 hq.ne_zero
    intro r
    by_cases hrp : r = p
    · subst hrp; rw [hsp.2.1, hp.factorization, hq.factorization]; simp [Finsupp.single_apply, hpq, hpq.symm]
    · by_cases hrq : r = q
      · subst hrq; rw [hsp.2.2.1, hp.factorization_self, hq.factorization_self]
      · rw [hsp.2.2.2 r hrp hrq, hp.factorization, hq.factorization]; simp [Finsupp.single_apply, Ne.symm hrp, Ne.symm hrq]
  have h2 : φ dq = dp := by rw [← h1]; exact φ.left_inv dp
  exact ⟨dp, dq, compProb_eq_half_of_swap φ hne h1 h2⟩

/-! ### Part 3: Weak Bruhat Order on $S_n$ (`n ≥ 3`) Is `1/2`-Balanced -/

/-- The **Right Weak Bruhat Order** on the symmetric group `S_n = Equiv.Perm (Fin n)`:
`σ ≤ τ` iff the inversion set of `σ` is a subset of the inversion set of `τ`, i.e.,
`∀ i j : Fin n, i < j → σ j < σ i → τ j < τ i`! -/
@[ext]
structure WeakBruhat (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

instance (n : ℕ) : Finite (WeakBruhat n) :=
  Finite.of_equiv (Equiv.Perm (Fin n)) ⟨WeakBruhat.mk, WeakBruhat.perm, fun _ => rfl, fun _ => rfl⟩

/-- Every permutation `σ ∈ S_n` is uniquely determined by its inversion set (`σ a < σ b` for `a < b`),
giving antisymmetry of `WeakBruhat n`! -/
private lemma perm_eq_of_inversions_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, i < j → (σ j < σ i ↔ τ j < τ i)) : σ = τ := by
  classical
  -- For any `i : Fin n`, `σ i` is uniquely determined by `|{k | σ k < σ i}|`!
  have hval : ∀ i : Fin n, (σ i).1 = (Finset.univ.filter fun k : Fin n => σ k < σ i).card := by
    intro i
    have hbij : (Finset.univ.filter fun k : Fin n => σ k < σ i).card = (Finset.Iio (σ i)).card := by
      refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hk).2
      · intro _ _ _ _ heq; exact σ.injective heq
      · intro r hr; exact ⟨σ.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_Iio.mp hr⟩, by simp⟩
    rw [hbij, Fin.card_Iio]
  have hval_τ : ∀ i : Fin n, (τ i).1 = (Finset.univ.filter fun k : Fin n => τ k < τ i).card := by
    intro i
    have hbij : (Finset.univ.filter fun k : Fin n => τ k < τ i).card = (Finset.Iio (τ i)).card := by
      refine Finset.card_bij (fun k _ => τ k) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hk).2
      · intro _ _ _ _ heq; exact τ.injective heq
      · intro r hr; exact ⟨τ.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_Iio.mp hr⟩, by simp⟩
    rw [hbij, Fin.card_Iio]
  ext i
  rw [hval i, hval_τ i]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy k i with hki | rfl | hik
  · -- `k < i`: `σ k < σ i ↔ ¬ (σ i < σ k)`!
    have h1 : σ k < σ i ↔ ¬ σ i < σ k :=
      ⟨fun hlt => lt_asymm hlt, fun hn => lt_of_le_of_ne (not_lt.mp hn) (fun heq => ne_of_lt hki (σ.injective heq))⟩
    have h2 : τ k < τ i ↔ ¬ τ i < τ k :=
      ⟨fun hlt => lt_asymm hlt, fun hn => lt_of_le_of_ne (not_lt.mp hn) (fun heq => ne_of_lt hki (τ.injective heq))⟩
    rw [h1, h2, h k i hki]
  · simp
  · exact h i k hik

instance (n : ℕ) : PartialOrder (WeakBruhat n) where
  le a b := ∀ i j : Fin n, i < j → a.perm j < a.perm i → b.perm j < b.perm i
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h1 h2 i j hij ha := h2 i j hij (h1 i j hij ha)
  le_antisymm a b h1 h2 := by
    cases a; cases b; congr
    exact perm_eq_of_inversions_eq fun i j hij => ⟨h1 i j hij, h2 i j hij⟩

/-- **Weak Bruhat Order on `S_n` (`n ≥ 3`) Is `1/2`-Balanced**:
Conjugation by the longest element `w₀ = Fin.rev` is an order-automorphism of `WeakBruhat n`
exchanging the simple transpositions `s₀ = swap 0 1` and `s_{n-2} = swap (n-2) (n-1)`! -/
theorem hasHalfBalancedPair_weakBruhat {n : ℕ} (hn : 3 ≤ n) :
    ∃ a b : WeakBruhat n, compProb (WeakBruhat n) a b = 1 / 2 := by
  let w0 : Equiv.Perm (Fin n) := Fin.revPerm
  have hw0_inv : ∀ x : Fin n, w0 (w0 x) = x := fun x => Fin.rev_rev x
  have hw0_anti : ∀ {x y : Fin n}, w0 x < w0 y ↔ y < x := fun {x y} => Fin.rev_lt_rev
  let conj (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := w0.trans (σ.trans w0)
  have hconj_apply : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n), conj σ x = w0 (σ (w0 x)) :=
    fun _ _ => rfl
  have hconj_inv : ∀ σ : Equiv.Perm (Fin n), conj (conj σ) = σ := by
    intro σ; ext x; simp [hconj_apply, hw0_inv]
  -- `conj` preserves inversion-set inclusion (`i < j` ↔ `w0 j < w0 i`, and `σ j < σ i` ↔ `w0 (σ i) < w0 (σ j)`)!
  let φ : WeakBruhat n ≃o WeakBruhat n :=
    { toFun := fun a => ⟨conj a.perm⟩
      invFun := fun a => ⟨conj a.perm⟩
      left_inv := fun a => WeakBruhat.ext (hconj_inv a.perm)
      right_inv := fun a => WeakBruhat.ext (hconj_inv a.perm)
      map_rel_iff' := fun {a b} => by
        change (∀ i j : Fin n, i < j → conj a.perm j < conj a.perm i → conj b.perm j < conj b.perm i) ↔
          (∀ i j : Fin n, i < j → a.perm j < a.perm i → b.perm j < b.perm i)
        constructor
        · intro h i j hij ha
          have h1 : w0 j < w0 i := hw0_anti.mpr hij
          have h2 : conj a.perm (w0 i) < conj a.perm (w0 j) := by
            rw [hconj_apply, hconj_apply, hw0_inv, hw0_inv]; exact hw0_anti.mpr ha
          have h3 := h (w0 j) (w0 i) h1 h2
          rw [hconj_apply, hconj_apply, hw0_inv, hw0_inv] at h3
          exact hw0_anti.mp h3
        · intro h i j hij ha
          rw [hconj_apply, hconj_apply] at ha ⊢
          have h1 : w0 j < w0 i := hw0_anti.mpr hij
          have h2 : a.perm (w0 i) < a.perm (w0 j) := hw0_anti.mp ha
          exact hw0_anti.mpr (h (w0 j) (w0 i) h1 h2) }
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let s0 : WeakBruhat n := ⟨Equiv.swap i0 i1⟩
  let s_top : WeakBruhat n := φ s0
  have hne : s0 ≠ s_top := by
    intro heq
    have h0 := congrArg (fun x : WeakBruhat n => x.perm i0) heq
    change Equiv.swap i0 i1 i0 = w0 (Equiv.swap i0 i1 (w0 i0)) at h0
    rw [Equiv.swap_apply_left] at h0
    have hw0_i0_ne0 : w0 i0 ≠ i0 := by
      intro h; have := congrArg Fin.val h; simp [w0, i0, Fin.val_rev] at this; omega
    have hw0_i0_ne1 : w0 i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [w0, i0, i1, Fin.val_rev] at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hw0_i0_ne0 hw0_i0_ne1, hw0_inv] at h0
    have := congrArg Fin.val h0; simp [i0, i1] at this
  exact ⟨s0, s_top, compProb_eq_half_of_swap φ hne rfl (φ.left_inv s0)⟩

end Conj1323
