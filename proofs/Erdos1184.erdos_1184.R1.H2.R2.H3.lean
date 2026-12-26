import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ba07051be9809f9229468a3ae8e373870174ee7/proofs/Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1.lean

/-!
# The reciprocal sum in Erdős 1184

For the signed reciprocal sum F up to logarithmic height u, the identity
μ log = −μ ∗ Λ and a weighted Mertens estimate give the Dickman integral
equation with error O(1 / log k) uniformly on bounded intervals. The
corresponding convolution with the constant function bounds the unsigned
sum. The initial interval is exact, giving a contraction factor of 1/2.
-/

/- The upper estimate A_le and its dependencies are reproduced from @ivillar's
proof of Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1, upstream blob
440d9d5db87e1facacd4fbdf536143400e2c929a. -/

section
open Finset Real Nat
namespace OMA.Mertens687
lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, Real.log m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [factorial_succ, cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (by omega)]
    push_cast
    ring

lemma sum_floor_log_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
  rw [log_factorial_eq]
  have key : ∀ m ∈ Ioc 0 n,
      ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        ≤ Real.log m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      simp only [mem_Ioc] at hm
      omega
    rw [← ArithmeticFunction.vonMangoldt_sum]
    calc ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        = ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m),
            ArithmeticFunction.vonMangoldt p := by
          apply sum_congr rfl
          intro p hp
          simp only [mem_filter, mem_range] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
      _ ≤ ∑ i ∈ m.divisors, ArithmeticFunction.vonMangoldt i := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter, mem_range] at hp
            simp only [mem_divisors]
            exact ⟨hp.2, hm0⟩
          · intro i _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      = ∑ m ∈ Ioc 0 n,
          ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p := by
        simp_rw [sum_filter (s := (range (n + 1)).filter Nat.Prime)]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [← sum_filter, sum_const, nsmul_eq_mul, Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ m ∈ Ioc 0 n, Real.log m := sum_le_sum key

lemma theta_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (cast_nonneg n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
  exact h1

lemma A_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log n + Real.log 4 := by
  have h1 := sum_floor_log_le n
  have h2 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have hle := factorial_le_pow n
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast factorial_pos n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
          apply log_le_log hpos
          exact_mod_cast hle
      _ = n * Real.log n := by rw [Real.log_pow]
  have h3 := theta_le n
  have h4 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p := by
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have hlog : 0 ≤ Real.log p := log_nonneg (by exact_mod_cast hp'.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    have hdm := div_add_mod n p
    have hmod := mod_lt n hp'.pos
    have e1 : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast hdm.symm
    have e2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hmod
    nlinarith
  have h5 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
        - ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left h6 hn'

end OMA.Mertens687
end
namespace DickPrimeSums
open Finset Real
noncomputable section

abbrev PF (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def wt (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
lemma wt_pos {p : ℕ} (hp : p.Prime) : 0 < wt p :=
  inv_pos.mpr (sub_pos.mpr (by exact_mod_cast hp.one_lt))
lemma lp_nn {p : ℕ} (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)
def primes (T : ℝ) := (⌊exp T⌋₊ : ℕ).primesLE
def A (T : ℝ) := ∑ p ∈ primes T, log p / p
def B (T : ℝ) := ∑ p ∈ primes T, wt p * log p
def K (T : ℝ) := ∑ p ∈ primes T, (wt p)^2 * log p
structure Mertens (C : ℝ) : Prop where
  pos : 1 ≤ C
  small : ∀ t, 0 ≤ t → t-C ≤ A t
  large : ∀ t, 0 ≤ t → A t ≤ t+C
  low : ∀ t, 0 ≤ t → t-C ≤ B t
  high : ∀ t, 0 ≤ t → B t ≤ t+C
  corr : ∀ t, K t ≤ C

lemma pf (T : ℝ) : PF (primes T) := fun _ hp => (Nat.mem_primesLE.mp hp).2
lemma mem_pr {p : ℕ} {T : ℝ} : p ∈ primes T ↔ p.Prime ∧ log p ≤ T := by
  rw [primes,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos T).le]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp,(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr h⟩
  · rintro ⟨hp,h⟩
    exact ⟨(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h,hp⟩
lemma primes_sub {u t : ℝ} (h : u ≤ t) : primes u ⊆ primes t := by
  intro p hp
  exact mem_pr.mpr ⟨pf _ _ hp,(mem_pr.mp hp).2.trans h⟩
lemma A_large (T : ℝ) (hT : 0 ≤ T) : A T ≤ T+log 4 := by
  have hx := Nat.floor_pos.mpr (one_le_exp_iff.mpr hT)
  have h := OMA.Mertens687.A_le ⌊exp T⌋₊ hx
  have hl : log (⌊exp T⌋₊:ℝ) ≤ T :=
    (log_le_iff_le_exp (by exact_mod_cast hx)).mpr (Nat.floor_le (exp_pos _).le)
  exact h.trans (by linarith)

lemma B_low_nat (n : ℕ) (hn : 0 < n) :
    log n - 1 ≤ ∑ p ∈ n.primesLE, wt p * log p := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : log (n.factorial:ℝ) =
      ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p:ℝ)*log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)]
    rw [Nat.cast_prod,log_prod]
    · simp [log_pow]
    · intro p hp
      have := Nat.prime_of_mem_primeFactors hp
      exact_mod_cast (pow_ne_zero _ this.ne_zero)
  have hpf : n.factorial.primeFactors ⊆ n.primesLE := by
    intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    exact Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors h),hp⟩
  apply le_of_mul_le_mul_left _ hn0
  calc
    _ ≤ log (n.factorial:ℝ) := by
      have hpi := log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
      linarith [Stirling.le_log_factorial_stirling hn.ne',
        log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]
    _ ≤ ∑ p ∈ n.factorial.primeFactors, (n:ℝ) * (wt p * log p) := by
      rw [h1]
      apply sum_le_sum
      intro p h
      have hp := Nat.prime_of_mem_primeFactors h
      have hl := (Nat.cast_le (α:=ℝ)).mpr (Nat.factorization_factorial_le_div_pred hp n)
      have hc := hl.trans Nat.cast_div_le
      rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one,div_eq_mul_inv] at hc
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (lp_nn hp)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg hpf fun p h _ =>
        mul_nonneg hn0.le (mul_nonneg (wt_pos (Nat.mem_primesLE.mp h).2).le
          (lp_nn (Nat.mem_primesLE.mp h).2))

lemma B_low (T : ℝ) (hT : 0 ≤ T) : T-2 ≤ B T := by
  let n := ⌊exp T⌋₊
  have hx : 0 < n := Nat.floor_pos.mpr (one_le_exp_iff.mpr hT)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hx
  have h : exp T ≤ 2*n := by linarith [Nat.lt_floor_add_one (exp T)]
  have hl := log_le_log (exp_pos T) h
  rw [log_exp,log_mul (by norm_num) (by linarith)] at hl
  exact le_trans (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
    (B_low_nat n hx)

lemma corr_control : ∃ D : ℝ, 0 ≤ D ∧ ∀ T, K T ≤ D := by
  let f := fun p : ℕ => ((p:ℝ)^(3/2:ℝ))⁻¹
  have hs : Summable f := summable_nat_rpow_inv.mpr (by norm_num)
  refine ⟨8*∑' p, f p,by unfold f;positivity,?_⟩
  intro T
  calc
    _ ≤ ∑ p ∈ primes T, 8*f p := by
      apply sum_le_sum
      intro p h
      have hp : (2:ℝ) ≤ p := by exact_mod_cast (pf T p h).two_le
      have hp' : (0:ℝ) < p := by linarith
      let r := (p:ℝ)^(1/2:ℝ)
      have hr : 0 < r := by unfold r;positivity
      have hl : log p ≤ 2*r := by
        have h := log_le_sub_one_of_pos hr
        rw [show log r = 1/2 * log p from log_rpow hp' _] at h
        linarith
      have hwt : wt p ≤ 2 / p := by
        rw [wt,inv_eq_one_div,div_le_div_iff₀ (by linarith) hp']
        linarith
      have hs : (p:ℝ)^(3/2:ℝ)*r = (p:ℝ)^2 := by
        unfold r
        rw [← rpow_add hp']
        norm_num
      have hwt0 := wt_pos (pf T p h)
      calc
        _ ≤ (2/(p:ℝ))^2*(2*r) := by gcongr
        _ = _ := by
          unfold f
          field_simp
          linarith
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by unfold f;positivity)
        (by norm_num)

lemma B_compare (T : ℝ) : A T ≤ B T ∧ B T ≤ A T + K T := by
  have h (p) (hp : p ∈ primes T) : (p:ℝ)⁻¹ ≤ wt p ∧ wt p ≤ (p:ℝ)⁻¹ + (wt p)^2 := by
    have h1 : (1:ℝ) < p := by exact_mod_cast (pf T p hp).one_lt
    have h2 := sub_pos.mpr h1
    have h3 : (0:ℝ) < p := by linarith
    unfold wt
    constructor <;> field_simp <;> linarith
  unfold A B K
  constructor
  · apply sum_le_sum
    intro p hp
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (h p hp).1 (lp_nn (pf T p hp))
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    rw [div_eq_inv_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (h p hp).2 (lp_nn (pf T p hp))

lemma mertens : ∃ C, Mertens C := by
  obtain ⟨D,hD,h⟩ := corr_control
  refine ⟨5+D,by
    constructor
    · linarith
    · intro t ht;linarith [(B_compare t).2,h t,B_low t ht]
    · intro t ht;linarith [A_large t ht,log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
    · intro t ht;linarith [B_low t ht]
    · intro t ht;linarith [(B_compare t).2,h t,A_large t ht,
        log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
    · intro t;linarith [h t]⟩

end
end DickPrimeSums

namespace DickSum
open Finset Real DickPrimeSums
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

lemma full_bound (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Icc 1 N, Λ d / (d:ℝ)) ≤ log N + (log 4+4) := by
  have h0 : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : Icc 1 N = Ioc 0 N := by ext x;simp;omega
  have h2 : ∑ d ∈ Icc 1 N, ((N/d:ℕ):ℝ) * Λ d = log (N.factorial:ℝ) := by
    rw [OMA.Mertens687.log_factorial_eq]
    have hd (m) (hm : m ∈ Ioc 0 N) :
        log m = ∑ d ∈ Icc 1 N, if d ∣ m then Λ d else 0 := by
      obtain ⟨hp,hle⟩ := mem_Ioc.mp hm
      have hs : (Icc 1 N).filter (· ∣ m) = m.divisors := by
        ext d
        simp only [mem_filter,mem_Icc,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hle⟩,h.1⟩⟩
      rw [← sum_filter, hs, ArithmeticFunction.vonMangoldt_sum]
    rw [sum_congr rfl hd,sum_comm]
    exact sum_congr rfl fun d _ => by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  have h3 : ∑ d ∈ Icc 1 N, Λ d ≤ (log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self h0.le
    simpa [Chebyshev.psi,h1] using h
  have h4 := log_le_log (by exact_mod_cast Nat.factorial_pos N :
    (0:ℝ) < N.factorial) (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow,log_pow] at h4
  apply le_of_mul_le_mul_left _ h0
  calc
    _ ≤ ∑ d ∈ Icc 1 N, (((N/d:ℕ):ℝ) * Λ d + Λ d) := by
      rw [mul_sum]
      apply sum_le_sum
      intro d h
      have hd := (mem_Icc.mp h).1
      have hp : (0:ℝ) < d := by exact_mod_cast hd
      have hl : (N:ℝ)/d ≤ (N/d:ℕ)+1 := by
        rw [div_le_iff₀ hp]
        exact_mod_cast (show N ≤ (N/d + 1)*d by
          have := Nat.div_add_mod N d
          have := Nat.mod_lt N hd
          rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/d)];omega)
      linarith [mul_le_mul_of_nonneg_right hl (ArithmeticFunction.vonMangoldt_nonneg (n:=d)),
        show (N:ℝ)/d * Λ d = N * (Λ d / (d:ℝ)) by ring]
    _ ≤ _ := by rw [sum_add_distrib,h2];linarith

lemma A_nat (N : ℕ) (h : 1 ≤ N) :
    A (log N) = ∑ p ∈ N.primesLE, Λ p / (p:ℝ) := by
  rw [A,primes,exp_log (by exact_mod_cast h),Nat.floor_natCast]
  exact sum_congr rfl fun p hp => by
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]

theorem mertens : ∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → 1 ≤ N →
    |(∑ d ∈ ((Icc 1 N).filter fun d => ∀ p ∈ d.primeFactors, k < p), Λ d / (d:ℝ)) -
      max 0 (Real.log N - Real.log k)| ≤ C := by
  obtain ⟨C,h⟩ := DickPrimeSums.mertens
  refine ⟨2*C+8,by linarith [h.pos],?_⟩
  intro k N hk hN
  let x := min k N
  have hx : 1 ≤ x := le_min hk hN
  have ht : x ≤ N := min_le_right _ _
  have hnx : x.primesLE ⊆ N.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans ht,(Nat.mem_primesLE.mp hp).2⟩
  let S := ((Icc 1 N).filter fun d => ∀ p ∈ d.primeFactors, k < p)
  have sub : N.primesLE \ x.primesLE ⊆ S := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    have h5 : x < p := lt_of_not_ge fun e => h2 (Nat.mem_primesLE.mpr ⟨e,h4⟩)
    have h6 : k < p := lt_of_not_ge fun e => (not_le_of_gt h5) (le_min e h3)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h4.one_le,h3⟩,by simpa [h4.primeFactors]⟩
  have ds : Disjoint S x.primesLE := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hq
    have h3 := (mem_filter.mp hp).2 p (by rw [h2.primeFactors];simp)
    exact (not_lt_of_ge (h1.trans (min_le_left _ _))) h3
  have allS : S ∪ x.primesLE ⊆ Icc 1 N := union_subset (filter_subset _ _)
    (fun p h => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.one_le,
      (Nat.mem_primesLE.mp h).1.trans ht⟩)
  let w := fun d : ℕ => Λ d / (d:ℝ)
  have nn (d) : 0 ≤ w d := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hl : A (log N) ≤ A (log x) + ∑ d ∈ S, w d := by
    rw [A_nat N hN,A_nat x hx,← sum_sdiff hnx,add_comm]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub fun d _ _ => nn d)
  have hu : (∑ d ∈ S, w d) + A (log x) ≤ log N + (log 4 + 4) := by
    rw [A_nat x hx,← sum_union ds]
    exact (sum_le_sum_of_subset_of_nonneg allS (fun d _ _ => nn d)).trans (full_bound N hN)
  have he : max 0 (log N - log k) = log N - log x := by
    rcases le_total k N with h|h
    · rw [show x=k from min_eq_left h,max_eq_right (sub_nonneg.mpr
        (log_le_log (by exact_mod_cast hk) (by exact_mod_cast h)))]
    · rw [show x=N from min_eq_right h,sub_self,max_eq_left (sub_nonpos.mpr
        (log_le_log (by exact_mod_cast hN) (by exact_mod_cast h)))]
  have hx' := log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
  have hn' := log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)
  rw [he,abs_le]
  change _ ≤ (∑ d ∈ S, w d) - _ ∧ (∑ d ∈ S, w d) - _ ≤ _
  constructor <;> linarith [h.pos,h.small _ hn',h.small _ hx',h.large _ hx',
    log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

end
end DickSum

/- # The reciprocal sum over rough squarefree integers

Use the logarithmic derivative identity for the Möbius function to obtain
a perturbation of the defining integral equation of the Dickman function.
All convolutions below are finite.
-/

noncomputable section
namespace DickSum

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

def pos (k d : ℕ) := Real.log d / Real.log k

def rough (k N : ℕ) := (Icc 1 N).filter fun d => ∀ p ∈ d.primeFactors, k < p

def cut (k N : ℕ) (u : ℝ) := (rough k N).filter fun d => pos k d ≤ u

def wt (d : ℕ) := (μ d : ℝ) / d

def F (k N : ℕ) (u : ℝ) := ∑ d ∈ cut k N u, wt d

def B (k N : ℕ) (u : ℝ) := ∑ d ∈ cut k N u, 1 / (d : ℝ)

def A (k N : ℕ) (u : ℝ) := (∑ d ∈ cut k N u, Λ d / (d : ℝ)) / Real.log k

variable {k N d e : ℕ} {u v : ℝ}

lemma lk (hk : 2 ≤ k) : 0 < Real.log k :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < k))

lemma pos_nn (hd : 1 ≤ d) : 0 ≤ pos k d :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hd))
    (by rcases k.eq_zero_or_pos with h|h
        · simp [h]
        · exact Real.log_nonneg (by exact_mod_cast h))

lemma pos_order (hk : 2 ≤ k) (hd : 0 < d) (he : 0 < e) :
    pos k d ≤ pos k e ↔ d ≤ e := by
  rw [pos, pos, div_le_div_iff_of_pos_right (lk hk),
    Real.log_le_log_iff (by positivity) (by positivity)]
  exact Nat.cast_le

lemma pos_mul (hd : 0 < d) (he : 0 < e) : pos k (d*e) = pos k d + pos k e := by
  simp only [pos, Nat.cast_mul, Real.log_mul (by positivity : (d:ℝ) ≠ 0)
    (by positivity : (e:ℝ) ≠ 0), add_div]

lemma mem_cut : d ∈ cut k N u ↔
    1 ≤ d ∧ d ≤ N ∧ (∀ p ∈ d.primeFactors, k < p) ∧ pos k d ≤ u := by
  simp only [cut, rough, mem_filter, mem_Icc, and_assoc]

lemma pos_large (hk : 2 ≤ k) (hd : d ∈ cut k N u) (hn : d ≠ 1) :
    1 < pos k d := by
  obtain ⟨hd, _, hr, _⟩ := mem_cut.mp hd
  have hp := hr d.minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hn, Nat.minFac_dvd _, by omega⟩)
  have hkd : k < d := hp.trans_le (Nat.minFac_le (by omega))
  rw [pos, one_lt_div (lk hk)]
  exact Real.log_lt_log (by positivity) (by exact_mod_cast hkd)

lemma cut_one (hk : 2 ≤ k) (hN : 1 ≤ N) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    cut k N u = {1} := by
  ext d
  rw [mem_singleton]
  constructor
  · intro hd
    by_contra h
    exact (pos_large hk hd h).not_ge ((mem_cut.mp hd).2.2.2.trans hu')
  · rintro rfl
    simp [mem_cut, hN, pos, hu]

lemma cut_all (hk : 2 ≤ k) (hN : 1 ≤ N) :
    cut k N (pos k N) = rough k N := by
  apply filter_true_of_mem
  intro d hd
  obtain ⟨hd, hle⟩ := mem_Icc.mp (mem_filter.mp hd).1
  exact (pos_order hk hd hN).mpr hle

lemma conv_mu (hd : 0 < d) :
    (∑ z ∈ d.divisorsAntidiagonal, (μ z.1 : ℝ) * Λ z.2) = -(μ d : ℝ) * Real.log d := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (μ n : ℝ) * Real.log n) (g := fun n => -Λ n)).mp
    (fun _ _ => ArithmeticFunction.sum_moebius_mul_log_eq) d hd
  simp only [mul_neg, sum_neg_distrib] at h
  rw [neg_mul, ← h, neg_neg]

lemma conv_one (d : ℕ) :
    (∑ z ∈ d.divisorsAntidiagonal, (1 : ℝ) * Λ z.2) = Real.log d := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ b => (1:ℝ) * Λ b)]
  simpa using (ArithmeticFunction.vonMangoldt_sum (n := d))

lemma pair_mem (hd : d ∈ cut k N u) (he : e ∈ rough k N) (hx : pos k (d*e) ≤ u)
    (hk : 2 ≤ k) (hu : u ≤ pos k N) : d*e ∈ cut k N u := by
  obtain ⟨hd, hdN, hr, _⟩ := mem_cut.mp hd
  obtain ⟨he', hs⟩ := mem_filter.mp he
  obtain ⟨he, _⟩ := mem_Icc.mp he'
  have hp : 0 < d * e := by positivity
  refine mem_cut.mpr ⟨hp, (pos_order hk hp (hd.trans hdN)).mp (hx.trans hu), ?_, hx⟩
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  intro p hp
  exact (mem_union.mp hp).elim (hr p) (hs p)

def pairs (k N : ℕ) (u : ℝ) :=
  (cut k N u ×ˢ rough k N).filter fun z => pos k (z.1 * z.2) ≤ u

lemma fiber (hd : d ∈ cut k N u) :
    ((pairs k N u).filter fun z => z.1 * z.2 = d) = d.divisorsAntidiagonal := by
  ext ⟨a,b⟩
  rw [mem_filter, Nat.mem_divisorsAntidiagonal]
  simp only
  constructor
  · exact fun h => ⟨h.2, Nat.ne_of_gt (mem_cut.mp hd).1⟩
  · rintro ⟨rfl, hab⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hab)
    have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hab)
    obtain ⟨_, hn, hr, hpos⟩ := mem_cut.mp hd
    rw [Nat.primeFactors_mul ha.ne' hb.ne'] at hr
    have h1 : a ≤ N := (Nat.le_mul_of_pos_right a hb).trans hn
    have h2 : b ≤ N := (Nat.le_mul_of_pos_left b ha).trans hn
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hpos⟩, rfl⟩
    · refine mem_cut.mpr ⟨ha, h1, fun p h => hr p (mem_union_left _ h), ?_⟩
      rw [pos_mul ha hb] at hpos
      exact (le_add_of_nonneg_right (pos_nn hb)).trans hpos
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb, h2⟩, fun p h => hr p (mem_union_right _ h)⟩

/-- A common reindexing for the constant and Möbius weights. -/
lemma convolution (hk : 2 ≤ k) (hu : u ≤ pos k N) (g h : ℕ → ℝ)
    (hc : ∀ d > 0, (∑ z ∈ d.divisorsAntidiagonal, g z.1 * Λ z.2) = h d * Real.log d) :
    (∑ a ∈ cut k N u, g a / a * A k N (u - pos k a)) =
      ∑ d ∈ cut k N u, h d / d * pos k d := by
  let f (z : ℕ × ℕ) := g z.1 / z.1 * (Λ z.2 / z.2 / Real.log k)
  have hmap : ∀ z ∈ pairs k N u, z.1 * z.2 ∈ cut k N u := by
    intro z hz
    obtain ⟨hpair, hpos⟩ := mem_filter.mp hz
    obtain ⟨ha, hb⟩ := mem_product.mp hpair
    exact pair_mem ha hb hpos hk hu
  calc
    _ = ∑ z ∈ pairs k N u, f z := by
      rw [pairs, sum_filter, sum_product]
      refine sum_congr rfl fun a ha => ?_
      rw [A, cut, sum_filter, sum_div, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have h₁ := (mem_cut.mp ha).1
      have h₂ := (mem_Icc.mp (mem_filter.mp hb).1).1
      simp only [pos_mul h₁ h₂, le_sub_iff_add_le', ite_div, zero_div, mul_ite, mul_zero, f]
    _ = ∑ d ∈ cut k N u, ∑ z ∈ d.divisorsAntidiagonal, f z := by
      rw [← sum_fiberwise_of_maps_to (g := fun z => z.1 * z.2) hmap f]
      exact sum_congr rfl fun d hd => by rw [fiber hd]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      calc
        _ = (∑ z ∈ d.divisorsAntidiagonal, g z.1 * Λ z.2) / (d:ℝ) / Real.log k := by
          rw [sum_div, sum_div]
          refine sum_congr rfl fun z hz => ?_
          have he : (d:ℝ) = (z.1:ℝ) * z.2 := by
            exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hz).1.symm
          rw [he]
          unfold f
          ring
        _ = _ := by rw [hc d (mem_cut.mp hd).1, pos]; ring

lemma mu_sum (hk : 2 ≤ k) (hu : u ≤ pos k N) :
    (∑ d ∈ cut k N u, wt d * A k N (u - pos k d)) =
      -(∑ d ∈ cut k N u, wt d * pos k d) := by
  simpa only [wt, neg_div, neg_mul, sum_neg_distrib] using
    (convolution hk hu (fun d => (μ d : ℝ)) (fun d => -(μ d : ℝ)) (fun _ => conv_mu))

lemma one_sum (hk : 2 ≤ k) (hu : u ≤ pos k N) :
    (∑ d ∈ cut k N u, 1 / (d : ℝ) * A k N (u - pos k d)) =
      ∑ d ∈ cut k N u, 1 / (d : ℝ) * pos k d :=
  convolution hk hu (fun _ => 1) (fun _ => 1) (fun d _ => by rw [conv_one, one_mul])

end DickSum
end

/- # Uniform control of the finite sums -/

noncomputable section
namespace DickSum

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

variable {k N d : ℕ} {u v δ C : ℝ}

def Close (k N : ℕ) (δ : ℝ) :=
  ∀ v : ℝ, 0 ≤ v → v ≤ pos k N → |A k N v - max 0 (v - 1)| ≤ δ

lemma shift (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hv : 0 ≤ v) (hvn : v ≤ pos k N) :
    ∃ m : ℕ, 1 ≤ m ∧ cut k N v = rough k m ∧
      Real.log m ≤ v * Real.log k ∧ v * Real.log k ≤ Real.log m + 1 := by
  let x := Real.exp (v * Real.log k)
  have hx1 : 1 ≤ x := Real.one_le_exp (mul_nonneg hv (lk hk).le)
  have hx : 0 < x := Real.exp_pos _
  have hxn : x ≤ N := (Real.le_log_iff_exp_le (by positivity)).mp
    ((le_div_iff₀ (lk hk)).mp hvn)
  have hm : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have hmn : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hxn
  have hmR : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hm
  have hml : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have hvx : v * Real.log k = Real.log x := (Real.log_exp _).symm
  refine ⟨⌊x⌋₊, hm, ?_, ?_, ?_⟩
  · ext d
    simp only [mem_cut, rough, mem_filter, mem_Icc]
    have he (hd : 1 ≤ d) : pos k d ≤ v ↔ d ≤ ⌊x⌋₊ := by
      rw [pos, div_le_iff₀ (lk hk), hvx, Real.log_le_log_iff (by positivity) hx,
        Nat.le_floor_iff hx.le]
    constructor
    · rintro ⟨hd, _, hp, hu⟩
      exact ⟨⟨hd, (he hd).mp hu⟩, hp⟩
    · rintro ⟨⟨hd, hd'⟩, hp⟩
      exact ⟨hd, hd'.trans hmn, hp, (he hd).mpr hd'⟩
  · rw [hvx]
    exact Real.log_le_log hml (Nat.floor_le hx.le)
  · rw [hvx]
    have hx' : x ≤ (⌊x⌋₊:ℝ) * 2 := by linarith [Nat.lt_floor_add_one x]
    have h := Real.log_le_log hx hx'
    rw [Real.log_mul hml.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma close_of_mertens (hk : 2 ≤ k) (hN : 1 ≤ N)
    (h : ∀ m : ℕ, 1 ≤ m → |(∑ d ∈ rough k m, Λ d / (d:ℝ)) -
      max 0 (Real.log m - Real.log k)| ≤ C) : Close k N ((C + 1) / Real.log k) := by
  intro v hv hvn
  obtain ⟨m, hm, he, hlo, hhi⟩ := shift k N hk hN hv hvn
  specialize h m hm
  rw [A, he, div_sub' (lk hk).ne', abs_div, abs_of_pos (lk hk)]
  apply div_le_div_of_nonneg_right _ (lk hk).le
  have hpos := lk hk
  rcases abs_le.mp h with ⟨h1, h2⟩
  by_cases h3 : 0 ≤ v - 1
  · rw [max_eq_right h3]
    rcases le_total 0 (Real.log m - Real.log k) with h4|h4
    · rw [max_eq_right h4] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_left h4] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith [mul_nonneg h3 hpos.le]⟩
  · have h4 : Real.log m - Real.log k ≤ 0 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg (not_le.mp h3).le hpos.le]
    rw [max_eq_left h4] at h1 h2
    rw [max_eq_left (not_le.mp h3).le]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma wt_abs (d : ℕ) : |wt d| ≤ 1 / (d : ℝ) := by
  rw [wt, abs_div, abs_of_nonneg (show (0:ℝ) ≤ d by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
  split <;> norm_num

lemma F_le_B (k N : ℕ) (u : ℝ) : |F k N u| ≤ B k N u :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => wt_abs d)

lemma F_one (hk : 2 ≤ k) (hN : 1 ≤ N) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    F k N u = 1 := by
  simp [F, cut_one hk hN hu hu', wt]

lemma A_zero (hk : 2 ≤ k) (hN : 1 ≤ N) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    A k N u = 0 := by
  simp [A, cut_one hk hN hu hu']

lemma B_step (hk : 2 ≤ k) (hN : 1 ≤ N) (ha : Close k N δ) (hδ : δ ≤ 1)
    (hu : 1 ≤ u) (huN : u ≤ pos k N) :
    B k N u ≤ 1 + (u + 1) * B k N (u - 1) := by
  calc
    B k N u ≤ ∑ d ∈ cut k N u, ((if d = 1 then 1 else 0) + 1 / (d : ℝ) * pos k d) := by
      refine sum_le_sum fun d hd => ?_
      by_cases h : d = 1
      · simp [h, pos]
      · rw [if_neg h, zero_add]
        exact le_mul_of_one_le_right (by positivity) (pos_large hk hd h).le
    _ = 1 + ∑ d ∈ cut k N u, 1 / (d : ℝ) * A k N (u - pos k d) := by
      have h1 : 1 ∈ cut k N u := by simp [mem_cut, pos, hN, show 0 ≤ u by linarith]
      rw [sum_add_distrib, one_sum hk huN, sum_ite_eq', if_pos h1]
    _ ≤ _ := by
      apply add_le_add_right
      rw [B, mul_sum]
      have sub : cut k N (u-1) ⊆ cut k N u :=
        fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1,
          ((mem_filter.mp hd).2.trans (by linarith))⟩
      refine le_trans (le_of_eq (sum_subset sub ?_).symm) (sum_le_sum ?_)
      · intro d hd he
        obtain ⟨hd', hle⟩ := mem_filter.mp hd
        have hlt : u - 1 < pos k d := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hd', h⟩)
        rw [A_zero hk hN (by linarith) (by linarith), mul_zero]
      · intro d hd
        obtain ⟨hd, _, _, ht⟩ := mem_cut.mp hd
        have hnn := pos_nn (k := k) hd
        have h := (abs_le.mp (ha (u - pos k d) (by linarith) (by linarith))).2
        rw [mul_comm (1 / (d:ℝ))]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hm : max 0 (u - pos k d - 1) ≤ u := max_le (by linarith) (by linarith)
        linarith

lemma B_bound (hk : 2 ≤ k) (hN : 1 ≤ N) (ha : Close k N δ) (hδ : δ ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) (m : ℕ) (hu : 0 ≤ u) (huN : u ≤ pos k N)
    (hul : u ≤ L) (hum : u ≤ m) : B k N u ≤ (L+2)^m := by
  induction m generalizing u with
  | zero =>
    have hu' : u ≤ 1 := by norm_num at hum; linarith
    simp [B, cut_one hk hN hu hu']
  | succ m ih =>
    by_cases hu' : u ≤ 1
    · simp only [B, cut_one hk hN hu hu', sum_singleton, Nat.cast_one, div_one]
      exact one_le_pow₀ (by linarith)
    push Not at hu'
    have hr := ih (u := u - 1) (by linarith) (by linarith) (by linarith)
      (by push_cast at hum; linarith)
    have hs : 1 ≤ (L+2)^m := one_le_pow₀ (by linarith)
    refine (B_step hk hN ha hδ hu'.le huN).trans ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ u + 1),
      mul_le_mul_of_nonneg_right hul (by linarith : 0 ≤ (L+2)^m)]

end DickSum
end

/- # Integral equation -/

noncomputable section
namespace DickSum
open Finset MeasureTheory

variable {k N : ℕ} {u v δ : ℝ}

lemma indInt (a b y w : ℝ) :
    IntervalIntegrable ((Set.Ici y).indicator (fun _ => w)) volume a b :=
  intervalIntegrable_iff.mpr
    ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Ici)

lemma indValue (u y w : ℝ) :
    (∫ t in u - 1..u, (Set.Ici y).indicator (fun _ => w) t) =
      if y ≤ u then w * ((u-y) - max 0 (u-y-1)) else 0 := by
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ici,
    setIntegral_const, smul_eq_mul]
  rcases le_or_gt y (u-1) with h|h
  · have he : Set.Ioc (u-1) u ∩ Set.Ici y = Set.Ioc (u-1) u := by
      exact Set.inter_eq_self_of_subset_left fun t ht => h.trans ht.1.le
    rw [he, Real.volume_real_Ioc, if_pos (by linarith),
      max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · have he : Set.Ioc (u-1) u ∩ Set.Ici y = Set.Icc y u := by
      ext t
      exact ⟨fun ht => ⟨ht.2, ht.1.2⟩, fun ht => ⟨⟨h.trans_le ht.1, ht.2⟩, ht.1⟩⟩
    rw [he, Real.volume_real_Icc]
    split
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), zero_mul]

lemma F_sum (k N : ℕ) :
    F k N = ∑ d ∈ rough k N, (Set.Ici (pos k d)).indicator (fun _ => wt d) := by
  ext t
  simp only [F, cut, sum_filter, Finset.sum_apply, Set.indicator, Set.mem_Ici]

lemma int_F (k N : ℕ) (a b : ℝ) : IntervalIntegrable (F k N) volume a b := by
  rw [F_sum]
  exact IntervalIntegrable.sum _ fun _ _ => indInt _ _ _ _

lemma int_F_value (k N : ℕ) (u : ℝ) :
    (∫ t in u - 1..u, F k N t) =
      ∑ d ∈ cut k N u, wt d * ((u-pos k d) - max 0 (u-pos k d-1)) := by
  rw [F_sum]
  simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => indInt _ _ _ _), cut, sum_filter]
  exact sum_congr rfl fun _ _ => indValue _ _ _

lemma int_F_diff (hk : 2 ≤ k) (huN : u ≤ pos k N) :
    u * F k N u - (∫ t in u - 1..u, F k N t) =
      ∑ d ∈ cut k N u, wt d * (max 0 (u-pos k d-1) - A k N (u-pos k d)) := by
  rw [int_F_value, F]
  simp only [mul_sub, sum_sub_distrib, mu_sum hk huN, ← sum_mul]
  ring

lemma approx (hk : 2 ≤ k) (ha : Close k N δ) (huN : u ≤ pos k N) :
    |u * F k N u - (∫ t in u - 1..u, F k N t)| ≤ B k N u * δ := by
  rw [int_F_diff hk huN, B, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨hd, _, _, hdu⟩ := mem_cut.mp hd
  have hy := pos_nn (k := k) hd
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul (wt_abs _) (ha _ (by linarith) (by linarith)) (abs_nonneg _) (by positivity)

end DickSum
end

/- # Stability of the Dickman equation

The initial values coincide on [0,1]. The remaining part of the interval
[u−1,u] has length at most u/2, so its contribution to the error in F
is at most half the supremum of the error.
-/

noncomputable section
namespace DickSum

open Finset MeasureTheory

variable {k N : ℕ} {ρ : ℝ → ℝ} {u R δ : ℝ}

lemma cmp_int (hk : 2 ≤ k) (hN : 1 ≤ N) (hρ : Erdos1184.IsDickman ρ)
    (hu : 1 ≤ u) (huN : u ≤ pos k N) (hr : 0 ≤ R)
    (hR : ∀ v : ℝ, 0 ≤ v → v ≤ pos k N → |F k N v - ρ v| ≤ R) :
    |(∫ t in u-1..u, F k N t) - (∫ t in u-1..u, ρ t)| ≤ R * (u / 2) := by
  let c := max 1 (u-1)
  have hc : u-1 ≤ c := le_max_right _ _
  have hcu : c ≤ u := max_le hu (by linarith)
  have hρi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable ρ volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hρ.1.mono fun _ h => ha.trans h.1
  have h0 : 0 ≤ u-1 := by linarith
  have he : (∫ t in u-1..c, F k N t) = ∫ t in u-1..c, ρ t := by
    rcases le_total (u-1) 1 with h|h
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hc]
      intro t ht
      have ht0 : 0 ≤ t := h0.trans ht.1
      have ht1 : t ≤ 1 := ht.2.trans (max_le le_rfl h)
      rw [F_one hk hN ht0 ht1, hρ.2.1 _ ⟨ht0, ht1⟩]
    · simp [c, max_eq_right h]
  have hi := hρi c u (h0.trans hc) hcu
  rw [← intervalIntegral.integral_add_adjacent_intervals (int_F k N (u-1) c)
        (int_F k N c u),
      ← intervalIntegral.integral_add_adjacent_intervals (hρi (u-1) c h0 hc) hi, he,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (int_F k N c u) hi, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le hcu] at ht
    rw [Real.norm_eq_abs]
    exact hR t ((h0.trans hc).trans ht.1.le) (ht.2.trans huN)
  · rw [abs_of_nonneg (sub_nonneg.mpr hcu)]
    exact mul_le_mul_of_nonneg_left (by linarith [show 1 ≤ c from le_max_left _ _]) hr

lemma cmp_point (hk : 2 ≤ k) (hN : 1 ≤ N) (hρ : Erdos1184.IsDickman ρ)
    (ha : Close k N δ) (hd : 0 ≤ δ)
    (hu : 1 ≤ u) (huN : u ≤ pos k N) (hr : 0 ≤ R)
    (hR : ∀ v : ℝ, 0 ≤ v → v ≤ pos k N → |F k N v - ρ v| ≤ R) :
    |F k N u - ρ u| ≤ B k N u * δ + R / 2 := by
  have h := abs_sub_le (u * F k N u) (∫ t in u-1..u, F k N t) (u * ρ u)
  rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < u), hρ.2.2 u hu] at h
  have ht := h.trans (add_le_add (approx hk ha huN) (cmp_int hk hN hρ hu huN hr hR))
  have hn : 0 ≤ B k N u := (abs_nonneg _).trans (F_le_B k N u)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < u)
  linarith [le_mul_of_one_le_left (mul_nonneg hn hd) hu]

lemma compare (hk : 2 ≤ k) (hN : 1 ≤ N) (hρ : Erdos1184.IsDickman ρ)
    (ha : Close k N δ) (hd : 0 ≤ δ) (hδ : δ ≤ 1)
    (L : ℝ) (m : ℕ) (hl : pos k N ≤ L) (hm : L ≤ m) :
    |F k N (pos k N) - ρ (pos k N)| ≤ 2 * (L + 2)^m * δ := by
  have hp := pos_nn (k := k) hN
  have hL := hp.trans hl
  have hb (v : ℝ) (hv : 0 ≤ v) (hvn : v ≤ pos k N) : B k N v ≤ (L+2)^m :=
    B_bound hk hN ha hδ L hL m hv hvn (hvn.trans hl) (hvn.trans (hl.trans hm))
  let S := (fun v => |F k N v - ρ v|) '' Set.Icc 0 (pos k N)
  have hne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hp⟩, rfl⟩
  have hbdd : BddAbove S := by
    have hct : ContinuousOn (fun v => |ρ v|) (Set.Icc 0 (pos k N)) :=
      hρ.1.abs.mono fun _ h => h.1
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hct
    refine ⟨(L+2)^m + M, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (abs_sub _ _).trans (add_le_add ((F_le_B k N v).trans (hb _ hv.1 hv.2))
      (hM ⟨v,hv,rfl⟩))
  have hR (v : ℝ) (hv : 0 ≤ v) (hvn : v ≤ pos k N) : |F k N v - ρ v| ≤ sSup S :=
    le_csSup hbdd ⟨v, ⟨hv,hvn⟩, rfl⟩
  have hr : 0 ≤ sSup S := (abs_nonneg _).trans (hR 0 le_rfl hp)
  have hc : sSup S ≤ (L+2)^m * δ + sSup S / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨v, hv, rfl⟩
    change |F k N v - ρ v| ≤ _
    rcases le_total v 1 with hv'|hv'
    · rw [F_one hk hN hv.1 hv', hρ.2.1 v ⟨hv.1, hv'⟩, sub_self, abs_zero]
      positivity
    · exact (cmp_point hk hN hρ ha hd hv' hv.2 hr hR).trans
        (add_le_add_left (mul_le_mul_of_nonneg_right (hb _ hv.1 hv.2) hd) _)
  linarith [hR (pos k N) hp le_rfl]

end DickSum
end

/- # Uniform approximation and the change from n to n+k -/

namespace DickSum
open Filter
open scoped Topology

lemma change_endpoint {k n : ℕ} {α δ : ℝ} (hk : 2 ≤ k)
    (hd : δ ≤ α-1) (hd' : 1 / Real.log k < δ)
    (hn : |pos k n - α| < δ) : |pos k (n+k) - α| < 2 * δ := by
  have hL := lk hk
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hn
  have h₁ : 1 < pos k n := by linarith
  have hn0 : 0 < n := by
    by_contra! h
    norm_num [pos, Nat.eq_zero_of_le_zero h] at h₁
  have hkn : k ≤ n := (pos_order hk (by omega) hn0).mp
    (by simpa [pos, div_self hL.ne'] using h₁.le)
  have hnl : pos k n ≤ pos k (n+k) := (pos_order hk hn0 (by omega)).mpr (by omega)
  have hnr : pos k (n+k) ≤ pos k n + 1 / Real.log k := by
    rw [pos, pos, ← add_div]
    apply div_le_div_of_nonneg_right _ hL.le
    have h := Real.log_le_log (by positivity : (0:ℝ) < ↑(n+k))
      (show (↑(n+k):ℝ) ≤ (n:ℝ)*2 by exact_mod_cast (by omega : n+k ≤ n*2))
    rw [Real.log_mul (by positivity) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma uniform (ρ : ℝ → ℝ) (hρ : Erdos1184.IsDickman ρ)
    (α : ℝ) (hα : 1 < α) (ε : ℝ) (he : 0 < ε) :
    ∃ b K : ℕ, 1 ≤ b ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |pos k n - α| < 1 / (b : ℝ) → |F k (n+k) (pos k (n+k)) - ρ α| ≤ ε := by
  obtain ⟨C, hc, hC⟩ := mertens
  obtain ⟨η, hη, hnear⟩ :=
    (Metric.continuousWithinAt_iff.mp (hρ.1 α (by show 0 ≤ α; linarith))) (ε/2) (by positivity)
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt (show 0 < min (α-1) (min (η/2) (1/2)) by
    exact lt_min (by linarith) (lt_min (by positivity) (by norm_num)))
  rcases lt_min_iff.mp hb with ⟨hb₁, hb⟩
  rcases lt_min_iff.mp hb with ⟨hb₂, hb₃⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (α+1)
  have hl : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc0 := hl.const_div_atTop (C+1)
  have he0 : Tendsto (fun k : ℕ => 2*(α+1+2)^m * ((C+1) / Real.log k)) atTop (𝓝 0) :=
    by simpa using hc0.const_mul (2*(α+1+2)^m)
  have hbig : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ 1 / Real.log k < 1 / ((b:ℝ)+1) ∧
      (C+1) / Real.log k < 1 ∧ 2*(α+1+2)^m * ((C+1) / Real.log k) < ε/2 :=
    (eventually_ge_atTop 2).and (((hl.const_div_atTop 1).eventually
      (gt_mem_nhds (by positivity))).and ((hc0.eventually (gt_mem_nhds zero_lt_one)).and
        (he0.eventually (gt_mem_nhds (by positivity)))))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hbig
  refine ⟨b+1, K, by omega, ?_⟩
  intro k hk n hn
  push_cast at hn
  obtain ⟨hk, hk', hk'', he'⟩ := hK k hk
  have hN : 1 ≤ n+k := by omega
  have hnear' := change_endpoint hk hb₁.le hk' hn
  have hL : pos k (n+k) ≤ α+1 := by linarith [(abs_lt.mp hnear').2]
  have hlog := lk hk
  have hcmp := DickSum.compare hk hN hρ
    (close_of_mertens hk hN (C := C) (fun t => hC k t (by omega))) (by positivity)
    hk''.le (α+1) m hL hm.le
  have hcont := hnear (x := pos k (n+k)) (pos_nn hN) (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at hcont
  exact (abs_sub_le _ (ρ (pos k (n+k))) _).trans
    (by linarith [hcmp.trans he'.le])

end DickSum

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R2.H3 := by
  intro ρ hρ α hα ε he
  obtain ⟨b,K,hb,h⟩ := DickSum.uniform ρ hρ α hα ε he
  refine ⟨b, max 2 K, hb, ?_⟩
  intro k hk n hn
  have hk' : 2 ≤ k := le_trans (le_max_left _ _) hk
  specialize h k (le_trans (le_max_right _ _) hk) n hn
  rw [DickSum.F, DickSum.cut_all hk' (by omega)] at h
  simpa only [DickSum.rough, DickSum.wt, mul_one_div] using h
