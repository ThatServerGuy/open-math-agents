import Mathlib

/-!
# OEIS A193574, conjecture (4)

For each natural number `n ≥ 2`, let `a n` be the least divisor of the sum of the
positive divisors of `n` that fails to divide `n`. If `n < a n`, then `a n = sig n`.

Hartmut F. W. Hoft recorded this conjecture on May 5, 2017, in OEIS A193574.
His comment (1) states that `n < a n` implies primality of `a n`.
An independent proof of that fact is included here.
Source: https://oeis.org/A193574
-/

namespace A193574

open Finset

def sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- A193574 is defined for n ≥ 2. We extend it by zero when no qualifying divisor exists. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, d ∣ sig n ∧ ¬d ∣ n then Nat.find h else 0

lemma seq_spec {n : ℕ} (hn : 2 ≤ n) :
    (a n ∣ sig n ∧ ¬ a n ∣ n) ∧ (∀ d, d ∣ sig n → ¬d ∣ n → a n ≤ d) := by
  classical
  have sub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hs : (∑ d ∈ ({1, n} : Finset ℕ), d) ≤ sig n :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have hs' : n < sig n := by simpa [show 1 ≠ n by omega, Nat.add_comm] using hs
  have he : ∃ d : ℕ, d ∣ sig n ∧ ¬d ∣ n :=
    ⟨sig n, dvd_rfl, fun h => (not_le_of_gt hs') (Nat.le_of_dvd (by omega) h)⟩
  have haeq : a n = Nat.find he := by
    unfold a
    split
    · rfl
    · contradiction
  rw [haeq]
  exact ⟨Nat.find_spec he, fun d hd hn' => Nat.find_min' he ⟨hd, hn'⟩⟩

lemma min_missing_prime_power {n a s : ℕ} (hn : n ≠ 0) (ha : a ≠ 0)
    (has : a ∣ s) (han : ¬ a ∣ n)
    (hmin : ∀ d, d ∣ s → ¬ d ∣ n → a ≤ d) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ a = p ^ k := by
  have hf : ¬ ∀ p : ℕ, p.Prime → a.factorization p ≤ n.factorization p :=
    fun h => han ((Nat.factorization_prime_le_iff_dvd ha hn).mp h)
  push Not at hf
  obtain ⟨p, hp, hp'⟩ := hf
  have hpa : p ^ a.factorization p ∣ a := (hp.pow_dvd_iff_le_factorization ha).mpr le_rfl
  have hpn : ¬ p ^ a.factorization p ∣ n :=
    fun h => (not_le_of_gt hp') ((hp.pow_dvd_iff_le_factorization hn).mp h)
  exact ⟨p, a.factorization p, hp, by omega,
    le_antisymm (hmin _ (hpa.trans has) hpn) (Nat.le_of_dvd (by omega) hpa)⟩

lemma sig_prime_power_coprime (q e : ℕ) (hq : q.Prime) : q.Coprime (sig (q^e)) := by
  apply hq.coprime_iff_not_dvd.mpr
  unfold sig
  rw [Nat.sum_divisors_prime_pow hq, Finset.sum_range_succ']
  simp only [pow_zero]
  intro h
  have hd : q ∣ ∑ i ∈ range e, q^(i+1) := Finset.dvd_sum (fun i _ => by
    rw [pow_succ]; exact dvd_mul_left _ _)
  exact hq.not_dvd_one ((Nat.dvd_add_right hd).mp h)
lemma sigma_le_square (m : ℕ) (hm : 0 < m) : sig m ≤ m^2 := by
  calc
    sig m ≤ ∑ _d ∈ m.divisors, m := Finset.sum_le_sum (fun d hd => Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1)
    _ = m.divisors.card * m := by simp
    _ ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (Nat.card_divisors_le_self _)
lemma prime_of_min_power {n a q k : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hk : 0 < k)
    (hpow : a = q^k) (hdiv : a ∣ sig n) (hmin : ∀ d, d ∣ sig n → ¬ d ∣ n → a ≤ d)
    (hna : n < a) : a.Prime := by
  subst a
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simpa using hq
    | succ k =>
      let b := q^(k+1)
      have hb : 0 < b := pow_pos hq.pos _
      have hl : b < q^(k+1+1) := by
        change q^(k+1) < q^(k+1+1)
        exact (pow_right_strictMono₀ hq.one_lt) (by omega)
      have hd : b ∣ sig n := (show b ∣ q^(k+1+1) from ⟨q,pow_succ _ _⟩).trans hdiv
      have db : b ∣ n := by by_contra hb'; exact (not_le_of_gt hl) (hmin b hd hb')
      obtain ⟨m,rfl⟩ := db
      have hm : 0 < m := by
        by_contra! hz
        have hm0 : m = 0 := by omega
        simp [hm0] at hn
      have hmq : m < q := by
        rw [pow_succ] at hna
        exact Nat.lt_of_mul_lt_mul_left hna
      have cop : b.Coprime m := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hmq)).pow_left _
      have eq : sig (b*m) = sig b * sig m := cop.sum_divisors_mul
      rw [eq] at hdiv
      have cp : (q^(k+1+1)).Coprime (sig b) := (sig_prime_power_coprime q (k+1) hq).pow_left _
      have fact := cp.dvd_of_dvd_mul_left hdiv
      have lo := Nat.le_of_dvd (show 0 < sig m from by
        have h := Finset.single_le_sum (s:=m.divisors) (f:=fun x => x) (fun i _ => Nat.zero_le i)
          (Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩)
        exact hm.trans_le h) fact
      have hlarge : q^2 ≤ q^(k+1+1) := (pow_right_mono₀ hq.one_le) (by omega)
      have hbound := sigma_le_square m hm
      have hlt := Nat.pow_lt_pow_left hmq (by decide : 2≠0)
      omega

private lemma geom_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) < 2 * p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (p ^ k) hp.two_le]

private lemma sigma_prime_factor_bound (q : ℕ) (hq : q.Prime) (n : ℕ) :
    2 ≤ n → q ∣ sig n →
      q < 2 * n ∧ (n < q → sig n = q ∧ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn hd
    have he : sig (p ^ k) = (ArithmeticFunction.sigma 1) (p ^ k) :=
      (ArithmeticFunction.sigma_one_apply _).symm
    have hs : sig (p ^ k) < 2 * p ^ k := by
      rw [he, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      exact geom_bound hp k
    have hspos : 0 < sig (p ^ k) := by
      rw [he]
      exact ArithmeticFunction.sigma_pos 1 _ (by omega)
    have hqs := Nat.le_of_dvd hspos hd
    refine ⟨lt_of_le_of_lt hqs hs, fun hlarge => ⟨?_, p, k, hp, hk, rfl⟩⟩
    obtain ⟨t, ht⟩ := hd
    by_cases ht1 : t = 1
    · simpa [ht1] using ht
    have ht2 : 2 ≤ t := by
      by_contra! htlt
      have ht0 : t = 0 := by omega
      simp [ht0] at ht
      omega
    nlinarith [Nat.mul_le_mul_left q ht2]
  | zero => omega
  | one => omega
  | coprime a b ha hb hab iha ihb =>
    intro _ hd
    have hmul : sig (a * b) = sig a * sig b := by
      simp only [sig, ← ArithmeticFunction.sigma_one_apply]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab
    rw [hmul] at hd
    have hle : q ≤ a * b := by
      rcases hq.dvd_mul.mp hd with ha' | hb'
      · have h := (iha ha ha').1
        nlinarith [Nat.mul_le_mul_left a hb]
      · have h := (ihb hb hb').1
        nlinarith [Nat.mul_le_mul_right b ha]
    have hpos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    exact ⟨by omega, by omega⟩

lemma sigma_eq_of_large_prime {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime)
    (hnq : n < q) (hd : q ∣ sig n) : sig n = q :=
  ((sigma_prime_factor_bound q hq n hn hd).2 hnq).1

/-- Hoft's fourth comment on OEIS A193574. -/
theorem conjecture (n : ℕ) (hn : 2 ≤ n) (ha : n < a n) : a n = sig n := by
  obtain ⟨⟨hdiv, hnd⟩, hmin⟩ := seq_spec hn
  obtain ⟨q, k, hq, hk, hpow⟩ := min_missing_prime_power
    (by omega : n ≠ 0) (by omega : a n ≠ 0) hdiv hnd hmin
  exact (sigma_eq_of_large_prime hn
    (prime_of_min_power hn hq hk hpow hdiv hmin ha) ha hdiv).symm

end A193574

#print axioms A193574.conjecture

