import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2_H2_R3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ba07051be9809f9229468a3ae8e373870174ee7/proofs/Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379674

/-!
The finite orthogonal sieve machinery here adapts our own
Erdos141.erdos_141.variants.infinite_general_case.R1.H2.R1.H3
(ThatServerGuy/open-math-agents, e225b3ab400ad0cb58fadb4b95a16e04f4c64f1a).
We need a two-sided incomplete-period estimate, also with a single
divisibility constraint, and a weight varying smoothly with the modulus.
-/

namespace Lower854

open Finset
noncomputable section

def den (s : Finset ℕ) := ∏ p ∈ s, p

lemma den_pos {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) : 0 < den s :=
  prod_pos (fun p h => (hp p h).pos)

lemma period_sum (p q : ℕ) (pc : Nat.Coprime p q) (hp : 0 < p) (hq : 0 < q)
    (f g : ℕ → ℝ) :
    (∑ x ∈ range (p*q), f (x%p) * g (x%q)) =
      (∑ x ∈ range p, f x) * ∑ x ∈ range q, g x := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply sum_bij (fun a _ => (a%p,a%q))
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
  · intro a ha b hb he
    have eq : a ≡ b [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul pc).mp (Prod.mk.inj he)
    exact eq.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    let x := Nat.chineseRemainder pc u v
    refine ⟨x,mem_range.mpr (Nat.chineseRemainder_lt_mul pc u v hp.ne' hq.ne'), ?_⟩
    exact Prod.ext (Eq.trans x.property.1 (Nat.mod_eq_of_lt (mem_range.mp hu)))
      (Eq.trans x.property.2 (Nat.mod_eq_of_lt (mem_range.mp hv)))
  · exact fun _ _ => rfl

def fn (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) := ∏ p ∈ s, F p (x % p)

lemma fn_mod (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) :
    fn F s (x % den s) = fn F s x := by
  exact prod_congr rfl fun p h =>
    congrArg (F p) (Nat.mod_mod_of_dvd x (dvd_prod_of_mem (fun a : ℕ => a) h))

lemma fn_add (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) :
    fn F s (den s + x) = fn F s x := by
  rw [← fn_mod, Nat.add_mod_left, fn_mod]

lemma fn_sum (F : ℕ → ℕ → ℝ) {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    ∑ x ∈ range (den s), fn F s x = ∏ p ∈ s, ∑ a ∈ range p, F p a := by
  induction s using Finset.induction_on with
  | empty => simp [den,fn]
  | @insert p s hn ih =>
    have h : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have pp := hp p (mem_insert_self p s)
    have co : Nat.Coprime p (den s) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes pp (h q hq)).mpr (fun e => hn (e ▸ hq))
    have de : den (insert p s) = p * den s := prod_insert hn
    rw [de, prod_insert hn, ← ih h, ← period_sum p (den s) co pp.pos (den_pos h)]
    apply sum_congr rfl
    intro x _
    rw [fn_mod]
    exact prod_insert hn


def pair (F : ℕ → ℕ → ℝ) (s t : Finset ℕ) (p x : ℕ) :=
  (if p ∈ s then F p x else 1) * (if p ∈ t then F p x else 1)

lemma fn_pair (F : ℕ → ℕ → ℝ) (s t : Finset ℕ) (x : ℕ) :
    fn (pair F s t) (s ∪ t) x = fn F s x * fn F t x := by
  have same (u v : Finset ℕ) (h : u ⊆ v) :
      (∏ p ∈ v, if p ∈ u then F p (x % p) else 1) = fn F u x := by
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
    rfl
  simp only [fn, pair,prod_mul_distrib]
  rw [same s _ subset_union_left, same t _ subset_union_right]
  rfl

lemma pair_sum {P s t : Finset ℕ} (hs : s ⊆ P) (ht : t ⊆ P)
    (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ P, (∑ a ∈ range p, F p a) = 0)
    (hf2 : ∀ p ∈ P, (∑ a ∈ range p, F p a * F p a) = p * w p) :
    (∏ p ∈ s ∪ t, ∑ a ∈ range p, pair F s t p a) =
      (den (s ∪ t) : ℝ) * (if s = t then ∏ p ∈ s, w p else 0) := by
  by_cases h : s = t
  · subst t
    simp only [union_idempotent, ↓reduceIte, den, Nat.cast_prod, ←prod_mul_distrib]
    exact prod_congr rfl fun p hp => by simpa [pair,hp] using hf2 p (hs hp)
  · rw [if_neg h, mul_zero]
    have ex : ∃ p, (p ∈ s ∧ p ∉ t) ∨ (p ∈ t ∧ p ∉ s) := by
      by_contra! hn
      exact h (Subset.antisymm (fun p hp => (hn p).1 hp) (fun p hp => (hn p).2 hp))
    obtain ⟨p,hp⟩ := ex
    apply prod_eq_zero (i := p)
    · rcases hp with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
    · rcases hp with ⟨a,b⟩|⟨a,b⟩
      · simpa [pair,a,b] using hf p (hs a)
      · simpa [pair,a,b] using hf p (ht a)


open Real

abbrev PF (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def wt (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
def mass (s : Finset ℕ) := ∏ p ∈ s, wt p
def len (s : Finset ℕ) := log (den s)
def cut (P : Finset ℕ) (T : ℝ) := P.powerset.filter fun s => len s ≤ T
def test (a p x : ℕ) : ℝ := if p ∣ a+x then -1 else wt p
def hit (a q x : ℕ) : ℝ := if q ∣ a+x then 1 else 0
def sqSum (a : ℕ) (P : Finset ℕ) (b : Finset ℕ → ℝ) (x : ℕ) :=
  ∑ s ∈ P.powerset, b s * fn (test a) s x
def cost (P : Finset ℕ) (b : Finset ℕ → ℝ) :=
  ∑ s ∈ P.powerset, mass s * (b s)^2
def err (T : ℝ) := 2 * (exp T * (1+T))^2
def Valid (P : Finset ℕ) (T : ℝ) (b : Finset ℕ → ℝ) :=
  ∀ s ∈ P.powerset, 0 ≤ b s ∧ b s ≤ 1 ∧ (T < len s → b s = 0)
lemma mem_cut {s P : Finset ℕ} {T : ℝ} : s ∈ cut P T ↔ s ⊆ P ∧ len s ≤ T := by
  simp only [cut,mem_filter,mem_powerset]
lemma pf_sub {P s : Finset ℕ} (hp : PF P) (hs : s ⊆ P) : PF s :=
  fun p h => hp p (hs h)
lemma wt_pos {p : ℕ} (hp : p.Prime) : 0 < wt p :=
  inv_pos.mpr (sub_pos.mpr (by exact_mod_cast hp.one_lt))
lemma mass_pos {s : Finset ℕ} (hp : PF s) : 0 < mass s :=
  prod_pos fun p h => wt_pos (hp p h)
lemma len_nn {s : Finset ℕ} (hp : PF s) : 0 ≤ len s :=
  log_nonneg (by exact_mod_cast den_pos hp)
lemma lp_nn {p : ℕ} (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)
lemma len_ins {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hs : PF s) (hn : p ∉ s) :
    len (insert p s) = log p + len s := by
  rw [len,show den (insert p s) = p * den s from prod_insert hn,Nat.cast_mul,
    log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast (den_pos hs).ne')]
  rfl
lemma len_eq {s : Finset ℕ} (hs : PF s) : len s = ∑ p ∈ s, log p := by
  rw [len,den,Nat.cast_prod,log_prod]
  exact fun p h => by exact_mod_cast (hs p h).ne_zero
lemma den_inj {s t : Finset ℕ} (hs : PF s) (ht : PF t) (he : den s = den t) : s = t := by
  have h1 : (den s).primeFactors = s := Nat.primeFactors_prod hs
  have h2 : (den t).primeFactors = t := Nat.primeFactors_prod ht
  rw [← h1,he,h2]
lemma den_mono {s t : Finset ℕ} (ht : PF t) (hs : s ⊆ t) : den s ≤ den t :=
  Nat.le_of_dvd (den_pos ht) (prod_dvd_prod_of_subset s t (fun p => p) hs)
lemma len_mono {s t : Finset ℕ} (ht : PF t) (hs : s ⊆ t) : len s ≤ len t :=
  log_le_log (by exact_mod_cast den_pos (pf_sub ht hs)) (by exact_mod_cast den_mono ht hs)

lemma cut_count {P : Finset ℕ} (hp : PF P) {T : ℝ} (hT : 0 ≤ T) :
    (∑ s ∈ cut P T, (2:ℝ)^s.card) ≤ exp T * (1+T) := by
  let M := ⌊exp T⌋₊
  let D := cut P T
  have pf (s) (h : s ∈ D) := pf_sub hp (mem_cut.mp h).1
  have hi (s) (h : s ∈ D) : den s ≤ M :=
    Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast den_pos (pf s h))).mp
      (mem_cut.mp h).2)
  have sub (s) (h : s ∈ D) : s.powerset ⊆ D := by
    intro t ht
    exact mem_cut.mpr ⟨(mem_powerset.mp ht).trans (mem_cut.mp h).1,
      (len_mono (pf s h) (mem_powerset.mp ht)).trans (mem_cut.mp h).2⟩
  have hc (t) (h : t ∈ D) : ((D.filter (t ⊆ ·)).card:ℝ) ≤ exp T * (den t:ℝ)⁻¹ := by
    have hb : (D.filter (t ⊆ ·)).card ≤ M / den t := by
      rw [← Nat.card_multiples]
      apply card_le_card_of_injOn fun s => den s-1
      · intro s hs
        obtain ⟨hs,ht⟩ := mem_filter.mp hs
        have hd := den_pos (pf s hs)
        exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;have := hi s hs;omega),
          by rw [Nat.sub_add_cancel hd];exact prod_dvd_prod_of_subset _ _ _ ht⟩
      · intro u hu v hv e
        have pu := pf u (mem_filter.mp hu).1
        have pv := pf v (mem_filter.mp hv).1
        exact den_inj pu pv (by dsimp at e;have := den_pos pu;have := den_pos pv;omega)
    calc
      _ ≤ (M:ℝ) / den t := (Nat.cast_le.mpr hb).trans Nat.cast_div_le
      _ ≤ _ := by rw [div_eq_mul_inv];gcongr;exact Nat.floor_le (exp_pos T).le
  have ha : ∑ t ∈ D, (den t:ℝ)⁻¹ ≤ 1+T := by
    have hb := harmonic_floor_le_one_add_log (exp T) (one_le_exp_iff.mpr hT)
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,log_exp] at hb
    simp only [Rat.cast_inv,Rat.cast_natCast] at hb
    have he : Set.InjOn den (D:Set (Finset ℕ)) := fun s hs t ht => den_inj (pf s hs) (pf t ht)
    have hs : D.image den ⊆ Icc 1 M := by
      intro d hd
      obtain ⟨s,h,rfl⟩ := mem_image.mp hd
      exact mem_Icc.mpr ⟨den_pos (pf s h),hi s h⟩
    rw [← sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) he]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hb
  calc
    _ = ∑ s ∈ D, ∑ t ∈ D, if t ⊆ s then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro s h
      have he : D.filter (· ⊆ s) = s.powerset :=
        Subset.antisymm (fun _ ht => mem_powerset.mpr (mem_filter.mp ht).2)
          (fun _ ht => mem_filter.mpr ⟨sub s h ht,mem_powerset.mp ht⟩)
      rw [sum_boole,he,card_powerset]
      simp
    _ ≤ ∑ t ∈ D, exp T * (den t:ℝ)⁻¹ := by
      rw [sum_comm]
      simp_rw [sum_boole]
      exact sum_le_sum hc
    _ ≤ _ := by rw [← mul_sum];exact mul_le_mul_of_nonneg_left ha (exp_pos _).le

lemma mod_hit (a q x : ℕ) : q ∣ a+x%q ↔ q ∣ a+x := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod_mod]
lemma hit_sum (a q : ℕ) (h : 0 < q) :
    ∑ x ∈ range q, hit a q x = 1 := by
  let v := (q - a % q) % q
  have hv : q ∣ a+v := (mod_hit _ _ _).mp <| by
    rw [show v % q = (q-a%q)%q from Nat.mod_mod _ _]
    apply (mod_hit _ _ _).mpr
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le (Nat.mod_lt a h).le,Nat.mod_self]
  rw [sum_eq_single_of_mem v (mem_range.mpr (Nat.mod_lt _ h))]
  · simp [hit,hv]
  intro x hx ne
  refine if_neg fun he => ne ?_
  exact ((Nat.modEq_zero_iff_dvd.mpr he).trans
    (Nat.modEq_zero_iff_dvd.mpr hv).symm).add_left_cancel' a |>.eq_of_lt_of_lt
      (mem_range.mp hx) (Nat.mod_lt _ h)

end
end Lower854

/- CRT and incomplete-period discrepancies. -/

namespace Lower854
open Finset Real
noncomputable section


lemma test_sum (a p : ℕ) (h : p.Prime) :
    (∑ x ∈ range p, test a p x) = 0 ∧
    (∑ x ∈ range p, test a p x * test a p x) = p*wt p ∧
    (∑ x ∈ range p, |test a p x|) = 2 := by
  have general (f : ℝ → ℝ) :
      (∑ x ∈ range p, f (test a p x)) = f (-1) + ((p:ℝ)-1)*f (wt p) := by
    have he (x) : f (test a p x) =
        (f (-1)-f (wt p))*hit a p x + f (wt p) := by
      unfold test hit
      split <;> ring
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,hit_sum a p h.pos,sum_const,card_range,nsmul_eq_mul]
    ring
  have h1 : (p:ℝ)-1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast h.one_lt)).ne'
  constructor
  · rw [general (fun y => y)]
    norm_num [wt,h1]
  constructor
  · rw [general (fun y => y*y)]
    unfold wt
    field_simp
    ring
  · rw [general (fun y => |y|),abs_of_pos (wt_pos h)]
    norm_num [wt,h1]

lemma per_error (d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) (hf : ∀ x, f (d+x) = f x)
    (c B : ℝ) (he : ∑ x ∈ range d, f x = d*c)
    (hb : ∑ x ∈ range d, |f x| ≤ B) (L : ℕ) :
    |(∑ x ∈ range L, f x) - L*c| ≤ 2*B := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hL : L < d
    · have h1 := (abs_sum_le_sum_abs f (range L)).trans
        ((sum_le_sum_of_subset_of_nonneg (range_mono hL.le) (by intros;positivity)).trans hb)
      have h2 := (abs_sum_le_sum_abs f (range d)).trans hb
      rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h2
      have h3 : (L:ℝ)*|c| ≤ B :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hL.le : (L:ℝ) ≤ d) (abs_nonneg c)).trans h2
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L)]
      linarith
    · let Y := L-d
      have hY : L = d+Y := (Nat.add_sub_of_le (le_of_not_gt hL)).symm
      have hlt : Y < L := by omega
      conv_lhs => rw [hY,sum_range_add,he,Nat.cast_add]
      simp_rw [hf]
      ring_nf
      convert ih Y hlt using 1 <;> ring_nf

lemma crt_aux {s : Finset ℕ} (hs : PF s) (F : ℕ → ℕ → ℝ)
    {a q : ℕ} (hq : 0 < q) (hc : Nat.Coprime q (den s)) :
    ∑ x ∈ range (q*den s), hit a q x * fn F s x =
      ∏ p ∈ s, ∑ x ∈ range p, F p x := by
  rw [← fn_sum F hs,← one_mul (∑ x ∈ range (den s), fn F s x),
    ← hit_sum a q hq,← period_sum _ _ hc hq (den_pos hs)]
  exact sum_congr rfl fun x _ => by simp only [fn_mod,hit,mod_hit]

lemma residue_bound {s t : Finset ℕ} (hs : PF s) (ht : PF t) (a : ℕ) :
    ∏ p ∈ s ∪ t, ∑ x ∈ range p, |pair (test a) s t p x| ≤
      (2:ℝ)^s.card * 2^t.card := by
  have hu : PF (s ∪ t) := fun p h => (mem_union.mp h).elim (hs p) (ht p)
  have bound (p) (h : p ∈ s ∪ t) :
      ∑ x ∈ range p, |pair (test a) s t p x| ≤ 2 := by
    have pp := hu p h
    have h1 : ∀ x, |test a p x| ≤ 1 := by
      intro x
      unfold test
      split
      · norm_num
      rw [abs_of_pos (wt_pos pp),wt]
      apply inv_le_one_of_one_le₀
      linarith [show (2:ℝ) ≤ p by exact_mod_cast pp.two_le]
    rw [← (test_sum a p pp).2.2]
    apply sum_le_sum
    intro x _
    unfold pair
    rw [abs_mul]
    rcases mem_union.mp h with h|h
    · rw [if_pos h]
      apply mul_le_of_le_one_right (abs_nonneg _)
      split
      · exact h1 x
      simp
    · rw [if_pos h]
      apply mul_le_of_le_one_left (abs_nonneg _)
      split
      · exact h1 x
      simp
  calc
    _ ≤ ∏ _p ∈ s ∪ t, (2:ℝ) := prod_le_prod (fun _ _ => by positivity) bound
    _ ≤ _ := by
      rw [prod_const,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)

lemma pair_error {P s t : Finset ℕ} (hp : PF P) (hs : s ⊆ P) (ht : t ⊆ P)
    {q : ℕ} (hq : 0 < q) (hc : ∀ p ∈ P, Nat.Coprime q p) (a L : ℕ) :
    |(∑ x ∈ range L, hit a q x * (fn (test a) s x * fn (test a) t x)) -
      (L:ℝ)/q * (if s=t then mass s else 0)| ≤
        2*((2:ℝ)^s.card * 2^t.card) := by
  have hu := union_subset hs ht
  have hpf := pf_sub hp hu
  have hd := den_pos hpf
  have hj : Nat.Coprime q (den (s ∪ t)) :=
    Nat.Coprime.prod_right fun p h => hc p (hu h)
  let F := pair (test a) s t
  have hq' : (q:ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, mul_div_assoc]
  simp_rw [← fn_pair]
  apply per_error (q*den (s ∪ t)) (Nat.mul_pos hq hd)
  · intro x
    have h2 : (q*den (s ∪ t)+x) % den (s ∪ t) = x % den (s ∪ t) := by
      rw [Nat.mul_comm,Nat.mul_add_mod]
    rw [← fn_mod _ _ (_+x),h2,fn_mod]
    simp only [hit, Nat.dvd_iff_mod_eq_zero]
    congr 2
    rw [← add_assoc, add_comm a,add_assoc,Nat.mul_add_mod]
  · rw [crt_aux hpf F hq hj,pair_sum hs ht _ wt
      (fun p h => (test_sum a p (hp p h)).1)
      (fun p h => (test_sum a p (hp p h)).2.1),Nat.cast_mul]
    unfold mass
    field_simp
  · have he (x) : |hit a q x * fn F (s ∪ t) x| =
        hit a q x * fn (fun p y => |F p y|) (s ∪ t) x := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ hit a q x by unfold hit;split <;> norm_num),
        fn,abs_prod]
      rfl
    unfold F at he
    simp_rw [he]
    rw [crt_aux hpf _ hq hj]
    exact residue_bound (pf_sub hp hs) (pf_sub hp ht) a

end
end Lower854

/- The square and its restriction to one divisibility class. -/

namespace Lower854
open Finset Real
noncomputable section


lemma energy {P : Finset ℕ} (hp : PF P) {q : ℕ} (hq : 0 < q)
    (hc : ∀ p ∈ P, Nat.Coprime q p) (a L : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {b : Finset ℕ → ℝ} (hb : Valid P T b) :
    |(∑ x ∈ range L, hit a q x * (sqSum a P b x)^2) -
      (L:ℝ)/q * cost P b| ≤ err T := by
  let D := cut P T
  let H := fun (s t : Finset ℕ) => ∑ x ∈ range L,
    hit a q x * (fn (test a) s x * fn (test a) t x)
  have hD : D ⊆ P.powerset := filter_subset _ _
  have he : ∀ s ∈ P.powerset, s ∉ D → b s = 0 := by
    intro s h hn
    exact (hb s h).2.2 (lt_of_not_ge fun ht => hn (mem_filter.mpr ⟨h,ht⟩))
  have hsq (x) : sqSum a P b x = ∑ s ∈ D, b s * fn (test a) s x :=
    (sum_subset hD fun s h hn => by rw [he s h hn,zero_mul]).symm
  have hsum : (∑ x ∈ range L, hit a q x * (sqSum a P b x)^2) =
      ∑ s ∈ D, ∑ t ∈ D, (b s*b t)*H s t := by
    simp_rw [hsq,sq,sum_mul_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    unfold H
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hcost : (L:ℝ)/q * cost P b = ∑ s ∈ D, ∑ t ∈ D,
      (b s*b t)*((L:ℝ)/q * (if s=t then mass s else 0)) := by
    have hz : cost P b = ∑ s ∈ D, mass s * (b s)^2 :=
      (sum_subset hD fun s h hn => by simp [he s h hn]).symm
    rw [hz,mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [sum_eq_single_of_mem s hs]
    · rw [if_pos rfl];ring
    · intro t _ ht
      simp [Ne.symm ht]
  rw [hsum,hcost,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ D, ∑ t ∈ D, 2*((2:ℝ)^s.card * 2^t.card) := by
      apply sum_le_sum
      intro s hs
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro t ht
      rw [abs_mul]
      have hs' := hb s (hD hs)
      have ht' := hb t (hD ht)
      have hw : |b s * b t| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hs'.1 ht'.1)]
        exact (mul_le_of_le_one_right hs'.1 ht'.2.1).trans hs'.2.1
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans
        (pair_error hp (mem_cut.mp hs).1 (mem_cut.mp ht).1 hq hc a L)
    _ = 2 * (∑ s ∈ D, (2:ℝ)^s.card)^2 := by
      simp_rw [← mul_sum]
      rw [← sum_mul,sq]
    _ ≤ _ := by
      unfold err
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (cut_count hp hT) _) (by norm_num)

def drop (p : ℕ) (b : Finset ℕ → ℝ) (s : Finset ℕ) := b s - b (insert p s)

lemma eval_drop {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) {a x : ℕ} (hx : p ∣ a+x)
    (b : Finset ℕ → ℝ) :
    sqSum a P b x = sqSum a (P.erase p) (drop p b) x := by
  let Q := P.erase p
  have hn : p ∉ Q := notMem_erase _ _
  change _ = sqSum a Q _ _
  have he : P = insert p Q := (insert_erase hp).symm
  conv_lhs => rw [he,sqSum,sum_powerset_insert hn,← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have ht : test a p (x%p) = -1 := if_pos ((mod_hit _ _ _).mpr hx)
  have hr : p ∉ s := fun h => hn (mem_powerset.mp hs h)
  unfold fn drop
  rw [prod_insert hr,ht]
  ring

def clean (P : Finset ℕ) (a L : ℕ) :=
  (range L).filter fun x => ∀ p ∈ P, ¬ p ∣ a+x

def score (P : Finset ℕ) (b : Finset ℕ → ℝ) :=
  ∑ s ∈ P.powerset, mass s * b s

lemma eval_clean {P : Finset ℕ} {a x : ℕ} (hx : ∀ p ∈ P, ¬ p ∣ a+x)
    (b : Finset ℕ → ℝ) : sqSum a P b x = score P b := by
  apply sum_congr rfl
  intro s hs
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun p h => if_neg fun hp =>
    hx p (mem_powerset.mp hs h) ((mod_hit _ _ _).mp hp)

lemma energy_lower {P : Finset ℕ} (hp : PF P) (a L : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {b : Finset ℕ → ℝ} (hb : Valid P T b)
    (hd : ∀ p ∈ P, Valid (P.erase p) T (drop p b)) :
    L * (cost P b - ∑ p ∈ P, (p:ℝ)⁻¹ * cost (P.erase p) (drop p b)) ≤
      (clean P a L).card * (score P b)^2 + (1+(P.card:ℝ))*err T := by
  let Z := sqSum a P b
  have h0 := (abs_le.mp (energy hp (q:=1) (by decide)
    (fun p _ => Nat.coprime_one_left _) a L hT hb)).1
  simp only [hit,one_dvd,if_true,one_mul,Nat.cast_one,div_one] at h0
  have hm : ∑ x ∈ range L, (Z x)^2 ≤
      (clean P a L).card * (score P b)^2 +
      ∑ p ∈ P, ∑ x ∈ range L, hit a p x * (Z x)^2 := by
    have hi : (clean P a L).card * (score P b)^2 =
        ∑ x ∈ range L, if (∀ p ∈ P, ¬ p ∣ a+x) then (score P b)^2 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul];rfl
    rw [hi,sum_comm,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · rename_i h
      change (Z x)^2 ≤ _
      rw [show Z x = _ from eval_clean h b]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ =>
        mul_nonneg (by unfold hit;split <;> norm_num) (sq_nonneg _))
    · rename_i h
      push Not at h
      obtain ⟨p,hp,h⟩ := h
      rw [zero_add]
      refine le_trans ?_ (single_le_sum (f:=fun q => hit a q x*(Z x)^2)
        (fun q _ => mul_nonneg (by unfold hit;split <;> norm_num) (sq_nonneg _)) hp)
      rw [hit,if_pos h,one_mul]
  have hd' (p) (h : p ∈ P) :
      ∑ x ∈ range L, hit a p x * (Z x)^2 ≤
        (L:ℝ)*((p:ℝ)⁻¹ * cost (P.erase p) (drop p b)) + err T := by
    have he (x) : hit a p x * (Z x)^2 =
        hit a p x * (sqSum a (P.erase p) (drop p b) x)^2 := by
      unfold hit Z
      split
      · rw [eval_drop h (by assumption)]
      · simp
    have co : ∀ q ∈ P.erase p, Nat.Coprime p q := fun q hq =>
      (Nat.coprime_primes (hp p h) (hp q (mem_erase.mp hq).2)).mpr (mem_erase.mp hq).1.symm
    simp_rw [he]
    have hi := (abs_le.mp (energy (pf_sub hp (erase_subset p P)) (hp p h).pos co
      a L hT (hd p h))).2
    rw [div_eq_mul_inv,mul_assoc] at hi
    linarith
  have hk := sum_le_sum hd'
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hk
  change -err T ≤ (∑ x ∈ range L, (Z x)^2) - L * cost P b at h0
  linarith

lemma energy_upper {P : Finset ℕ} (hp : PF P) (a L : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {b : Finset ℕ → ℝ} (hb : Valid P T b) {q : ℕ} (hq : q.Prime) (hn : q ∉ P) :
    (((clean P a L).filter (fun x => q ∣ a+x)).card:ℝ) * (score P b)^2 ≤
      (L:ℝ)/q * cost P b + err T := by
  have hc : ∀ p ∈ P, Nat.Coprime q p :=
    fun p h => (Nat.coprime_primes hq (hp p h)).mpr (fun e => hn (e ▸ h))
  have hi := (abs_le.mp (energy hp hq.pos hc a L hT hb)).2
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sub_le_iff_le_add'.mp hi)
  rw [sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show clean P a L ⊆ range L from filter_subset _ _)
    (fun x _ _ => mul_nonneg (by unfold hit;split <;> norm_num) (sq_nonneg _)))
  apply sum_le_sum
  intro x hx
  rw [eval_clean (mem_filter.mp hx).2,hit]
  split <;> simp

end
end Lower854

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
namespace Lower854
open Finset Real
noncomputable section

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
end Lower854

/- A cumulative sum compared across its atoms. -/

namespace Lower854
open Finset Real
noncomputable section


lemma steps {α : Type} (D : Finset α) (a : α → ℝ) (f : ℝ → ℝ)
    {u v : ℝ} (huv : u ≤ v)
    (step : ∀ s t : ℝ, u ≤ s → s ≤ t → t ≤ v →
      (∀ i ∈ D, s < a i → t ≤ a i) → f s ≤ f t) : f u ≤ f v := by
  suffices gen : ∀ (n : ℕ) (s t : ℝ), u ≤ s → s ≤ t → t ≤ v →
      (D.filter (fun i => s < a i ∧ a i < t)).card = n → f s ≤ f t from
    gen _ _ _ le_rfl huv le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t ls st rt eq
    by_cases h : ∀ i ∈ D, s < a i → t ≤ a i
    · exact step s t ls st rt h
    push Not at h
    obtain ⟨i,hi,h1,h2⟩ := h
    have l : (D.filter fun j => s < a j ∧ a j < a i) ⊂
        (D.filter fun j => s < a j ∧ a j < t) := by
      constructor
      · intro j hj
        obtain ⟨hj,l,r⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,l,r.trans h2⟩
      · intro sub
        have := mem_filter.mp (sub (mem_filter.mpr ⟨hi,h1,h2⟩))
        exact (lt_irrefl _) this.2.2
    have r : (D.filter fun j => a i < a j ∧ a j < t) ⊂
        (D.filter fun j => s < a j ∧ a j < t) := by
      constructor
      · intro j hj
        obtain ⟨hj,l,r⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,h1.trans l,r⟩
      · intro sub
        have := mem_filter.mp (sub (mem_filter.mpr ⟨hi,h1,h2⟩))
        exact (lt_irrefl _) this.2.1
    subst n
    exact (ih _ (card_lt_card l) _ _ ls h1.le (h2.le.trans rt) rfl).trans
      (ih _ (card_lt_card r) _ _ (ls.trans h1.le) h2.le rt rfl)

def W (P : Finset ℕ) (t : ℝ) := ∑ s ∈ cut P t, mass s
def U (P : Finset ℕ) (t : ℝ) := ∑ s ∈ cut P t, mass s * (t - len s)
def V (P : Finset ℕ) (t : ℝ) := ∑ s ∈ cut P t, mass s * (t - len s)^2

lemma cut_mono {P : Finset ℕ} {s t : ℝ} (h : s ≤ t) : cut P s ⊆ cut P t :=
  fun _ hu => mem_cut.mpr ⟨(mem_cut.mp hu).1,(mem_cut.mp hu).2.trans h⟩

lemma mass_nn {P s : Finset ℕ} (hp : PF P) {T : ℝ} (hs : s ∈ cut P T) :
    0 ≤ mass s := (mass_pos (pf_sub hp (mem_cut.mp hs).1)).le

lemma W_nn {P : Finset ℕ} (hp : PF P) (t : ℝ) : 0 ≤ W P t :=
  sum_nonneg fun _ h => mass_nn hp h

lemma W_one {P : Finset ℕ} (hp : PF P) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ W P t := by
  have h : ∅ ∈ cut P t := mem_cut.mpr ⟨empty_subset _,by simpa [len,den]⟩
  simpa [mass,W] using single_le_sum (f:=mass) (fun _ h => mass_nn hp h) h

lemma W_mono {P : Finset ℕ} (hp : PF P) {s t : ℝ} (h : s ≤ t) : W P s ≤ W P t :=
  sum_le_sum_of_subset_of_nonneg (cut_mono h) fun _ h _ => mass_nn hp h

lemma moment_step (P : Finset ℕ) {s t : ℝ} (h : s ≤ t)
    (hj : ∀ i ∈ P.powerset, s < len i → t ≤ len i) :
    U P t = U P s + (t-s)*W P s ∧
    V P t = V P s + 2*(t-s)*U P s + (t-s)^2 * W P s := by
  have hz (i) (hi : i ∈ cut P t) (hn : i ∉ cut P s) : t = len i := by
    obtain ⟨hip,ht⟩ := mem_filter.mp hi
    exact le_antisymm (hj i hip (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hip,h⟩))) ht
  unfold U V W
  constructor
  · rw [← sum_subset (cut_mono (P:=P) h)
      (show ∀ i ∈ cut P t, i ∉ cut P s → mass i * (t-len i) = 0 from
        fun i hi hn => by rw [hz i hi hn,sub_self,mul_zero]),mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · rw [← sum_subset (cut_mono (P:=P) h)
      (show ∀ i ∈ cut P t, i ∉ cut P s → mass i * (t-len i)^2 = 0 from
        fun i hi hn => by rw [hz i hi hn,sub_self];ring),
        mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

structure Shape (P : Finset ℕ) (T C : ℝ) : Prop where
  prime : PF P
  pos : 1 ≤ C
  lo : ∀ u, 0 ≤ u → u ≤ T → (u-C)*W P u ≤ 2*U P u
  hi : ∀ u, 0 ≤ u → u ≤ T → 2*U P u ≤ (u+C)*W P u

lemma Shape.moment {P : Finset ℕ} {T C : ℝ} (hs : Shape P T C) (hT : 0 ≤ T) :
    2*(T-C)*U P T ≤ 3*V P T := by
  have he : U P 0 = 0 := by
    apply sum_eq_zero
    intro s h
    obtain ⟨h1,h2⟩ := mem_cut.mp h
    rw [le_antisymm h2 (len_nn (pf_sub hs.prime h1)),sub_zero,mul_zero]
  have hv : 0 ≤ V P 0 := sum_nonneg fun _ h => mul_nonneg (mass_nn hs.prime h) (sq_nonneg _)
  have m : 3*V P 0 - 2*(0-C)*U P 0 ≤ 3*V P T - 2*(T-C)*U P T := by
    apply steps P.powerset len (fun x => 3*V P x - 2*(x-C)*U P x) hT
    intro s t h ht h' hj
    obtain ⟨hu,hv⟩ := moment_step P ht hj
    rw [hu,hv]
    linarith only [mul_le_mul_of_nonneg_left (hs.lo s h (ht.trans h')) (sub_nonneg.mpr ht),
      mul_nonneg (sq_nonneg (t-s)) (W_nn hs.prime s)]
  rw [he] at m
  linarith

lemma Shape.compare {P : Finset ℕ} {T C : ℝ} (hs : Shape P T C) {u : ℝ}
    (hu : 0 ≤ u) (h : u ≤ T) : (u-3*C)*W P T ≤ T*W P u := by
  by_cases hw : u ≤ 3*C
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (W_nn hs.prime T)).trans
      (mul_nonneg (hu.trans h) (W_nn hs.prime u))
  have hc : 0 < C := by linarith [hs.pos]
  have hu' : C < u := by linarith
  have hT : C < T := hu'.trans_le h
  have m : -(U P u / (u-C)^2) ≤ -(U P T / (T-C)^2) := by
    apply steps P.powerset len (fun x => -(U P x / (x-C)^2)) h
    intro s t hu' ht h' hj
    have ls : 0 < s-C := by linarith
    have lt : 0 < t-C := by linarith
    have hlo := hs.lo s (hu.trans hu') (ht.trans h')
    have hs0 : 0 ≤ U P s := by linarith [mul_nonneg ls.le (W_nn hs.prime s)]
    rw [neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity),(moment_step P ht hj).1]
    linarith only [mul_le_mul_of_nonneg_left hlo (mul_nonneg ls.le (sub_nonneg.mpr ht)),
      mul_nonneg (sq_nonneg (t-s)) hs0]
  rw [neg_le_neg_iff,div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hT))
    (sq_pos_of_pos (sub_pos.mpr hu'))] at m
  have h1 := mul_le_mul_of_nonneg_right (hs.lo T (hu.trans h) le_rfl) (sq_nonneg (u-C))
  have h2 := mul_le_mul_of_nonneg_right (hs.hi u hu h) (sq_nonneg (T-C))
  have ha : (u-C)^2 * W P T ≤ (u+C)*(T-C)*W P u := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hT)
    linarith only [m,h1,h2]
  apply le_of_mul_le_mul_left _ (show 0 < u+C by positivity)
  linarith only [ha,mul_nonneg (sq_nonneg C) (W_nn hs.prime T),
    mul_nonneg (mul_nonneg (show 0 ≤ u+C by positivity) hc.le) (W_nn hs.prime u)]

end
end Lower854

/- The mass of a cutoff and its first logarithmic moment. -/

namespace Lower854
open Finset Real
noncomputable section


lemma sum_atom {P : Finset ℕ} (hp : PF P) {p : ℕ} (h : p ∈ P)
    (t a b : ℝ) :
    ∑ s ∈ cut P t, mass s * (if p ∈ s then b else a) =
      W (P.erase p) t * a + wt p * W (P.erase p) (t-log p) * b := by
  let Q := P.erase p
  have hn : p ∉ Q := notMem_erase _ _
  have he : P = insert p Q := (insert_erase h).symm
  unfold cut
  conv_lhs => rw [sum_filter, he, sum_powerset_insert hn]
  change _ = W Q t * a + wt p * W Q (t-log p) * b
  unfold W cut
  rw [sum_mul, mul_sum, sum_mul,sum_filter,sum_filter]
  congr 1
  · apply sum_congr rfl
    intro s hs
    simp [show p ∉ s from fun h => hn (mem_powerset.mp hs h)]
  · apply sum_congr rfl
    intro s hs
    have hr := pf_sub (pf_sub hp (erase_subset p P)) (mem_powerset.mp hs)
    have hd : p ∉ s := fun h => hn (mem_powerset.mp hs h)
    simp only [len_ins (hp p h) hr hd,show log p + len s ≤ t ↔ len s ≤ t-log p by constructor <;> intro <;> linarith]
    simp [mass,prod_insert hd]

lemma W_decomp {P : Finset ℕ} (hp : PF P) {p : ℕ} (h : p ∈ P) (u : ℝ) :
    W P u = W (P.erase p) u + wt p * W (P.erase p) (u-log p) := by
  simpa [W] using sum_atom hp h u 1 1

lemma W_erase {P : Finset ℕ} (hp : PF P) {p : ℕ} (h : p ∈ P) (u : ℝ) :
    W (P.erase p) u ≤ W P u := by
  rw [W_decomp hp h]
  exact le_add_of_nonneg_right (mul_nonneg (wt_pos (hp p h)).le
    (W_nn (pf_sub hp (erase_subset p P)) _))

lemma log_mass {P : Finset ℕ} (hp : PF P) (u : ℝ) :
    u * W P u - U P u =
      ∑ p ∈ P, wt p * log p * W (P.erase p) (u-log p) := by
  calc
    _ = ∑ s ∈ cut P u, ∑ p ∈ P, mass s * (if p ∈ s then log p else 0) := by
      unfold W U
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro s h
      have hs := (mem_cut.mp h).1
      rw [← mul_sum,← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs,
        len_eq (pf_sub hp hs)]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p h
      rw [sum_atom hp h]
      ring

def wide (P : Finset ℕ) (u : ℝ) :=
  ∑ p ∈ P, wt p * log p * W P (u-log p)

lemma wide_eq {T u : ℝ} (h : u ≤ T) :
    wide (primes T) u = ∑ s ∈ cut (primes T) u, mass s * B (u-len s) := by
  let P := primes T
  have hp := pf T
  calc
    _ = ∑ p ∈ P, ∑ s ∈ cut P u,
        mass s * (if log p ≤ u-len s then wt p * log p else 0) := by
      apply sum_congr rfl
      intro p hh
      have hset : cut P (u-log p) = (cut P u).filter (fun s => log p ≤ u-len s) := by
        ext s
        simp only [mem_filter,mem_cut]
        have := lp_nn (hp p hh)
        constructor
        · rintro ⟨h1,h2⟩;exact ⟨⟨h1,by linarith⟩,by linarith⟩
        · rintro ⟨⟨h1,_⟩,h2⟩;exact ⟨h1,by linarith⟩
      unfold W
      rw [hset,mul_sum,sum_filter]
      exact sum_congr rfl fun s _ => by split <;> ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have ht : u-len s ≤ T := by
        linarith [len_nn (pf_sub hp (mem_cut.mp hs).1)]
      have he : P.filter (fun p : ℕ => log p ≤ u-len s) = primes (u-len s) := by
        ext p
        simp only [P,mem_filter,mem_pr]
        exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,b.trans ht⟩,b⟩⟩
      rw [← mul_sum,← sum_filter,he]
      rfl

lemma discrepancy {T : ℝ} (u : ℝ) :
    wide (primes T) u - (u * W (primes T) u - U (primes T) u) ∈
      Set.Icc (0:ℝ) (K T * W (primes T) u) := by
  rw [log_mass (pf T),wide,K,← sum_sub_distrib,sum_mul]
  let P := primes T
  have hp := pf T
  constructor
  · refine sum_nonneg fun p h => sub_nonneg.mpr ?_
    exact mul_le_mul_of_nonneg_left (W_erase hp h _)
      (mul_nonneg (wt_pos (hp p h)).le (lp_nn (hp p h)))
  · apply sum_le_sum
    intro p h
    have hl := lp_nn (hp p h)
    have hm := (W_erase hp h (u-log p-log p)).trans
      (W_mono hp (by linarith : u-log p-log p ≤ u))
    rw [W_decomp hp h (u-log p)]
    linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg (wt p)) hl)]

lemma shape {C : ℝ} (m : Mertens C) (T : ℝ) : Shape (primes T) T (2*C) := by
  let P := primes T
  have hp := pf T
  have high (u) (hu : u ≤ T) : wide P u ≤ U P u + C * W P u := by
    rw [wide_eq hu,U,W,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro s hs
    have he := m.high (u-len s) (sub_nonneg.mpr (mem_cut.mp hs).2)
    linarith only [mul_le_mul_of_nonneg_left he (mass_nn hp hs)]
  have low (u) (hu : u ≤ T) : U P u - C * W P u ≤ wide P u := by
    rw [wide_eq hu,U,W,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro s hs
    have he := m.low (u-len s) (sub_nonneg.mpr (mem_cut.mp hs).2)
    linarith only [mul_le_mul_of_nonneg_left he (mass_nn hp hs)]
  refine ⟨hp,by linarith [m.pos],?_,?_⟩
  · intro u _ hu
    have hh := high u hu
    have h := (discrepancy (T:=T) u).1
    dsimp [P] at hh
    linarith only [hh,h,mul_nonneg (show 0 ≤ C by linarith [m.pos]) (W_nn hp u)]
  · intro u _ hu
    have hh := low u hu
    have h := (discrepancy (T:=T) u).2
    dsimp [P] at hh
    linarith only [hh,h,mul_le_mul_of_nonneg_right (m.corr T) (W_nn hp u)]

end
end Lower854

/- First, second and third logarithmic moments of primes. -/

namespace Lower854
open Finset Real
noncomputable section

open Filter

def M2 (T : ℝ) := ∑ p ∈ primes T, (log p / p) * log p
def M3 (T : ℝ) := ∑ p ∈ primes T, (log p / p) * (log p)^2
def R (T : ℝ) := ∑ p ∈ primes T, (p:ℝ)⁻¹

lemma primes_zero : primes 0 = ∅ := by
  ext p
  simp only [mem_pr,notMem_empty,iff_false]
  exact fun h => (not_lt_of_ge h.2) (log_pos (by exact_mod_cast h.1.one_lt))

lemma prime_step {s t : ℝ} (h : s ≤ t)
    (hj : ∀ p ∈ primes t, s < log p → t ≤ log p) (f : ℝ → ℝ) :
    f t * A t - (∑ p ∈ primes t, log p / p * f (log p)) =
    f t * A s - (∑ p ∈ primes s, log p / p * f (log p)) := by
  unfold A
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  symm
  apply sum_subset (primes_sub h)
  intro p hp hn
  have he := le_antisymm (mem_pr.mp hp).2
    (hj p hp (lt_of_not_ge fun h => hn (mem_pr.mpr ⟨pf _ _ hp,h⟩)))
  rw [he]
  ring

lemma Mertens.second {C T : ℝ} (m : Mertens C) (hT : 0 ≤ T) :
    M2 T ≤ T^2/2 + (2*C+1)*T := by
  let f := fun t => t*A t - M2 t - t^2/2 + (C+1)*t
  -- Inside each interval the cumulative sum is constant up to the next prime.
  have hstep (s t) (hs : 0 ≤ s) (ht : s ≤ t) (ht' : t ≤ T)
      (h : ∀ p ∈ primes T, s < log p → t ≤ log p) :
      f s ≤ f t := by
    have hh (u : ℝ) (hu : s ≤ u) (hu' : u < t) : A s = A u := by
      unfold A
      apply sum_subset (primes_sub hu)
      intro p hp hn
      exact False.elim ((not_lt_of_ge (h p (primes_sub (hu'.le.trans ht') hp)
        (lt_of_not_ge fun e => hn (mem_pr.mpr ⟨pf _ _ hp,e⟩))))
        ((mem_pr.mp hp).2.trans_lt hu'))
    have he : t*A t - M2 t = t*A s - M2 s :=
      prime_step ht (fun p hp => h p (primes_sub ht' hp)) id
    have hm : (s+t)/2 - C ≤ A s := by
      rcases ht.eq_or_lt with he|he
      · rw [← he];linarith [m.small _ hs]
      rw [hh ((s+t)/2) (by linarith) (by linarith)]
      exact m.small _ (by linarith)
    unfold f
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht),ht]
  have hf := steps (primes T) (fun p : ℕ => log p) f hT hstep
  have h0 : M2 0 = 0 := by simp [M2,primes_zero]
  unfold f at hf
  linarith only [hf,h0,mul_le_mul_of_nonneg_left (m.large T hT) hT]

lemma Mertens.third {C T : ℝ} (m : Mertens C) (hT : 0 ≤ T) :
    T^3/3 - 2*C*T^2 ≤ M3 T := by
  let f := fun t => 2*t^3/3 + C*t^2 - (t^2*A t - M3 t)
  have hf : f 0 ≤ f T := by
    apply steps (primes T) (fun p : ℕ => log p) f hT
    intro s t hs ht ht' h
    have he : t^2*A t - M3 t = t^2*A s - M3 s :=
      prime_step ht (fun p hp => h p (primes_sub ht' hp)) (fun u => u^2)
    unfold f
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (m.large s hs)
      (sub_nonneg.mpr (pow_le_pow_left₀ hs ht 2)),
      mul_nonneg (sq_nonneg (t-s)) (show 0 ≤ 2*t+s by linarith)]
  have h0 : M3 0 = 0 := by simp [M3,primes_zero]
  unfold f at hf
  linarith only [hf,h0,mul_le_mul_of_nonneg_left (m.small T hT) (sq_nonneg T)]

lemma small_recip {C : ℝ} (m : Mertens C) :
    ∀ᶠ T : ℝ in Filter.atTop, 100000*C*R T ≤ T := by
  let D := 200000*C
  have hd : 0 < D := by unfold D;linarith [m.pos]
  have hr : 0 ≤ R D := sum_nonneg fun _ _ => by positivity
  filter_upwards [Filter.eventually_ge_atTop (D*R D + C)] with T hT
  have ht : 0 ≤ T := by linarith [mul_nonneg hd.le hr,m.pos]
  have hbig : D * R T ≤ D * R D + A T := by
    let P := primes T
    have sub : P.filter (fun p : ℕ => log p ≤ D) ⊆ primes D :=
      fun p hp => mem_pr.mpr ⟨pf T p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    calc
      _ ≤ ∑ p ∈ P, (D * (if log p ≤ D then (p:ℝ)⁻¹ else 0) + log p / p) := by
        unfold R
        rw [mul_sum]
        apply sum_le_sum
        intro p hp
        split
        · exact le_add_of_nonneg_right (div_nonneg (lp_nn (pf T p hp)) (by positivity))
        · rename_i h
          rw [mul_zero,zero_add,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← sum_filter]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)) hd.le) le_rfl
  unfold D at hT hbig
  linarith only [hT,hbig,m.large T ht]

end
end Lower854

/- The linear weight for the lower estimate and the flat weight for removing large primes. -/

namespace Lower854
open Finset Real
noncomputable section


def ramp (T : ℝ) (s : Finset ℕ) : ℝ :=
  if len s ≤ T then (2*T + 3*(T-len s))/(5*T) else 0

def flat (T : ℝ) (s : Finset ℕ) : ℝ := if len s ≤ T then 1 else 0

lemma ramp_between {s : Finset ℕ} (hs : PF s) {T : ℝ} (hT : 0 < T) :
    0 ≤ ramp T s ∧ ramp T s ≤ 1 := by
  unfold ramp
  split
  · exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [len_nn hs])⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma ramp_valid {P : Finset ℕ} (hp : PF P) {T : ℝ} (hT : 0 < T) :
    Valid P T (ramp T) := by
  intro s h
  obtain ⟨h1,h2⟩ := ramp_between (pf_sub hp (mem_powerset.mp h)) hT
  exact ⟨h1,h2,fun hn => if_neg (not_le.mpr hn)⟩

lemma drop_valid {P : Finset ℕ} (hp : PF P) {T : ℝ} (hT : 0 < T) {p : ℕ}
    (h : p ∈ P) : Valid (P.erase p) T (drop p (ramp T)) := by
  intro s hs
  have h0 := mem_powerset.mp hs
  have hs' := h0.trans (erase_subset p P)
  have hi := insert_subset h hs'
  have h1 := pf_sub hp hi
  have h2 := len_mono h1 (subset_insert p s)
  have hz : ramp T (insert p s) ≤ ramp T s := by
    by_cases hu : len (insert p s) ≤ T
    · rw [ramp,if_pos hu,ramp,if_pos (h2.trans hu)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [ramp,if_neg hu]
      exact (ramp_between (pf_sub hp hs') hT).1
  unfold drop
  refine ⟨sub_nonneg.mpr hz,sub_le_iff_le_add.mpr ?_,?_⟩
  · exact (ramp_between (pf_sub hp hs') hT).2.trans
      (le_add_of_nonneg_right (ramp_between h1 hT).1)
  · intro hn
    rw [ramp,if_neg (not_le.mpr hn),ramp,if_neg (not_le.mpr (hn.trans_le h2)),sub_zero]

lemma flat_valid (P : Finset ℕ) (T : ℝ) : Valid P T (flat T) := by
  intro s _
  unfold flat
  split <;> simp_all only [le_refl,zero_le_one,true_and,not_lt_of_ge,IsEmpty.forall_iff,implies_true]

lemma flat_eval (P : Finset ℕ) (T : ℝ) :
    score P (flat T) = W P T ∧ cost P (flat T) = W P T := by
  unfold score cost W cut
  rw [sum_filter]
  constructor <;> apply sum_congr rfl <;> intro s _ <;> unfold flat <;> split <;> simp

lemma score_eval {T : ℝ} (hT : 0 < T) (P : Finset ℕ) :
    5*T * score P (ramp T) = 2*T * W P T + 3 * U P T := by
  unfold score W U cut
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro s _
  unfold ramp
  split
  · field_simp
  · ring

lemma cost_eval {T : ℝ} (hT : 0 < T) (P : Finset ℕ) :
    25*T^2 * cost P (ramp T) = 4*T^2 * W P T + 12*T * U P T + 9 * V P T := by
  unfold cost W U V cut
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro s _
  unfold ramp
  split
  · field_simp;ring
  · ring

lemma score_le {P : Finset ℕ} {T D : ℝ} (hs : Shape P T D) (h : 10000*D ≤ T) :
    0 ≤ score P (ramp T) ∧ score P (ramp T) ≤ 701/1000 * W P T := by
  have ht : 0 < T := by linarith [hs.pos]
  constructor
  · exact sum_nonneg fun s h => mul_nonneg
      (mass_pos (pf_sub hs.prime (mem_powerset.mp h))).le
      (ramp_valid hs.prime ht s h).1
  apply le_of_mul_le_mul_left _ (show 0 < 5*T by positivity)
  rw [score_eval ht]
  linarith only [hs.hi T ht.le le_rfl,mul_le_mul_of_nonneg_right h (W_nn hs.prime T),
    mul_nonneg ht.le (W_nn hs.prime T)]

lemma cost_ge {P : Finset ℕ} {T D : ℝ} (hs : Shape P T D) (h : 10000*D ≤ T) :
    519/1000 * W P T ≤ cost P (ramp T) := by
  have ht : 0 < T := by linarith [hs.pos]
  apply le_of_mul_le_mul_left _ (show 0 < 25*T^2 by positivity)
  rw [cost_eval ht]
  have h0 := hs.lo T ht.le le_rfl
  have hw := W_nn hs.prime T
  linarith only [mul_le_mul_of_nonneg_left h0 ht.le,
    mul_le_mul_of_nonneg_left h0 (show 0 ≤ T-D by linarith [hs.pos]),
    mul_le_mul_of_nonneg_right h (mul_nonneg ht.le hw),hs.moment ht.le,
    mul_nonneg (sq_nonneg D) hw,mul_nonneg (sq_nonneg T) hw]

end
end Lower854

/- Cost of a divisibility class, using a secant upper bound on the square of the linear weight. -/

namespace Lower854
open Finset Real
noncomputable section


def term (T u v : ℝ) := 4*T^2 + (12*T+9*u)*(v+u)

lemma loss_single {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : p.Prime)
    {s : Finset ℕ} (hs : PF s) (h : len s ≤ T) :
    25*T^2 * (drop p (ramp T) s)^2 ≤
      term T (log p) (T-len s-log p)
      - (if len s ≤ T-log p then term T (log p) (T-log p-len s) - 9*(log p)^2 else 0) := by
  have hl := lp_nn hp
  by_cases hm : p ∈ s
  · rw [drop,insert_eq_of_mem hm,sub_self]
    split
    · unfold term;linarith only [sq_nonneg (log p)]
    · unfold term
      linarith only [mul_nonneg (show 0 ≤ 12*T+9*log p by positivity) (sub_nonneg.mpr h),
        sq_nonneg T]
  rw [drop,ramp,if_pos h,ramp,len_ins hp hs hm]
  by_cases hw : len s ≤ T-log p
  · rw [if_pos (by linarith : log p + len s ≤ T),if_pos hw]
    unfold term
    apply le_of_eq
    field_simp
    ring
  · rw [if_neg (show ¬ log p + len s ≤ T by linarith),if_neg hw,sub_zero,sub_zero]
    have he : 25*T^2 * ((2*T+3*(T-len s))/(5*T))^2 =
        (2*T+3*(T-len s))^2 := by field_simp;ring
    rw [he]
    unfold term
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ log p-(T-len s) by linarith)]

lemma loss_first {P : Finset ℕ} (hp : PF P) {T : ℝ} (hT : 0 < T)
    {p : ℕ} (h : p ∈ P) :
    25*T^2 * cost (P.erase p) (drop p (ramp T)) ≤
      4*T^2 * W P T + (12*T+9*log p) * U P T -
        ((4*T^2+12*T*log p) * W P (T-log p) + (12*T+9*log p) * U P (T-log p)) := by
  let b := drop p (ramp T)
  have hc : cost (P.erase p) b ≤ ∑ s ∈ cut P T, mass s * (b s)^2 := by
    have hb := drop_valid hp hT h
    have he : cost (P.erase p) b =
        ∑ s ∈ cut (P.erase p) T, mass s * (b s)^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro s hs hn
      have he : b s = 0 := (hb s hs).2.2
        (lt_of_not_ge fun hl => hn (mem_filter.mpr ⟨hs,hl⟩))
      simp [he]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hs => mem_cut.mpr ⟨(mem_cut.mp hs).1.trans (erase_subset _ _),(mem_cut.mp hs).2⟩)
      fun _ hs _ => mul_nonneg (mass_nn hp hs) (sq_nonneg _)
  have hs : cut P (T-log p) = (cut P T).filter (fun s => len s ≤ T-log p) := by
    ext s
    simp only [mem_filter,mem_cut]
    have h1 := lp_nn (hp p h)
    exact ⟨fun ⟨l,r⟩ => ⟨⟨l,by linarith⟩,r⟩,fun ⟨⟨l,_⟩,r⟩ => ⟨l,r⟩⟩
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ 25*T^2 by positivity)).trans ?_
  unfold W U
  rw [hs,mul_sum,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro s hh
  have he := mul_le_mul_of_nonneg_left
    (loss_single hT (hp p h) (pf_sub hp (mem_cut.mp hh).1) (mem_cut.mp hh).2)
    (mass_nn hp hh)
  unfold term at he
  unfold b
  by_cases h1 : len s ≤ T-log p <;> simp only [h1,↓reduceIte] at he ⊢ <;> linarith only [he]

def Q (T D u : ℝ) := 4*u*T^2 + 15*u^2*T - (9/2)*u^3 + 100*D*T^2

lemma local_calc {T D u W J U H c : ℝ} (hT : 0 < T) (hd : 0 ≤ D)
    (hu : 0 ≤ u) (ht : u ≤ T) (hw : 0 ≤ W) (hj : J ≤ W)
    (h1 : 2*U ≤ (T+D)*W) (h2 : (T-u-D)*J ≤ 2*H)
    (h3 : (T-u-3*D)*W ≤ T*J)
    (h4 : 25*T^2 * c ≤ 4*T^2 * W + (12*T+9*u) * U -
      ((4*T^2+12*T*u) * J + (12*T+9*u) * H)) :
    25*T^3 * c ≤ Q T D u * W := by
  let Z := 10*T^2 + (21/2)*T*u - (9/2)*u^2
  have hZ : 0 ≤ Z := by
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right ht hu, mul_nonneg hT.le hu,sq_nonneg T,sq_nonneg u]
  have ha : 25*T^2*c ≤
      (4*T^2 + (12*T+9*u)*(T+2*D)/2)*W - Z*J := by
    have he : 2*(U-H) ≤ (T+2*D)*W - (T-u)*J := by
      linarith only [h1,h2,mul_le_mul_of_nonneg_left hj hd]
    unfold Z
    linarith only [h4,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 12*T+9*u)]
  have hb : (12*T+9*u)*T*D + 3*D*Z ≤ 100*D*T^2 := by
    unfold Z
    linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hT.le hd),
      mul_nonneg (sq_nonneg u) hd,mul_nonneg (sq_nonneg T) hd]
  unfold Q
  unfold Z at *
  linarith only [mul_le_mul_of_nonneg_left ha hT.le,mul_le_mul_of_nonneg_left h3 hZ,
    mul_le_mul_of_nonneg_right hb hw]

lemma loss {P : Finset ℕ} {T D : ℝ} (hs : Shape P T D) (ht : 0 < T)
    {p : ℕ} (hp : p ∈ P) (h : log p ≤ T) :
    25*T^3 * cost (P.erase p) (drop p (ramp T)) ≤ Q T D (log p) * W P T := by
  have hu := lp_nn (hs.prime p hp)
  have he : T-log p ≤ T := by linarith
  exact local_calc ht (by linarith [hs.pos]) hu h (W_nn hs.prime _) (W_mono hs.prime he)
    (hs.hi T ht.le le_rfl) (hs.lo _ (sub_nonneg.mpr h) he) (hs.compare (sub_nonneg.mpr h) he)
    (loss_first hs.prime ht hp)

end
end Lower854

/- Total cost of the small primes. -/

namespace Lower854
open Finset Real
noncomputable section


lemma sum_Q_eq (C T : ℝ) :
    ∑ p ∈ primes T, (p:ℝ)⁻¹ * Q T (2*C) (log p) =
      4*T^2*A T + 15*T*M2 T - (9/2)*M3 T + 200*C*T^2*R T := by
  unfold A M2 M3 R
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold Q
  ring

lemma sum_Q_bound {C T : ℝ} (m : Mertens C) (ht : 100000*C ≤ T)
    (hr : 100000*C*R T ≤ T) :
    ∑ p ∈ primes T, (p:ℝ)⁻¹ * Q T (2*C) (log p) ≤ 25*T^3*(401/1000) := by
  have hT : 0 ≤ T := by linarith [m.pos]
  rw [sum_Q_eq]
  linarith only [mul_le_mul_of_nonneg_right (m.large T hT) (sq_nonneg T),
    mul_le_mul_of_nonneg_right (m.second hT) hT,m.third hT,
    mul_le_mul_of_nonneg_right ht (sq_nonneg T),
    mul_le_mul_of_nonneg_right hr (sq_nonneg T),
    mul_le_mul_of_nonneg_right m.pos (sq_nonneg T),pow_nonneg hT 3]

lemma collect {C T : ℝ} (m : Mertens C) (ht : 100000*C ≤ T)
    (hr : 100000*C*R T ≤ T) :
    ∑ p ∈ primes T, (p:ℝ)⁻¹ * cost ((primes T).erase p) (drop p (ramp T)) ≤
      401/1000 * W (primes T) T := by
  have hs := shape m T
  have hT : 0 < T := by linarith [m.pos]
  apply le_of_mul_le_mul_left _ (show 0 < 25*T^3 by positivity)
  calc
    _ ≤ (∑ p ∈ primes T, (p:ℝ)⁻¹ * Q T (2*C) (log p)) * W (primes T) T := by
      rw [mul_sum,sum_mul]
      apply sum_le_sum
      intro p h
      rw [mul_left_comm (25*T^3),mul_assoc (p:ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_left (loss hs hT h (mem_pr.mp h).2) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc (25*T^3)]
      exact mul_le_mul_of_nonneg_right (sum_Q_bound m ht hr) (W_nn (pf T) _)

lemma lower_calc {L w s c m e : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 701/1000*w)
    (hw : 1 ≤ w) (hl : 0 ≤ L) (hc : 0 ≤ c)
    (hm : 118/1000*w ≤ m) (he : 10000*e ≤ L) (h : L*m ≤ c*s^2 + e) :
    239/1000*L ≤ c*w := by
  have hw0 : 0 < w := by linarith
  have h0 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs' 2) hc
  apply le_of_mul_le_mul_left _ hw0
  linarith only [h,h0,he,mul_le_mul_of_nonneg_left hm hl,mul_le_mul_of_nonneg_left hw hl,
    mul_nonneg hc (sq_nonneg w),hl]

lemma lower_count {C T : ℝ} (m : Mertens C) (ht : 100000*C ≤ T)
    (hr : 100000*C*R T ≤ T) (a L : ℕ)
    (he : 10000*((1+((primes T).card:ℝ))*err T) ≤ L) :
    239/1000*(L:ℝ) ≤ (clean (primes T) a L).card * W (primes T) T := by
  have hs := shape m T
  have hT : 0 < T := by linarith [m.pos]
  have h1 : 10000*(2*C) ≤ T := by linarith [m.pos]
  obtain ⟨h2,h3⟩ := score_le hs h1
  have h0 := energy_lower hs.prime a L hT.le (ramp_valid hs.prime hT)
    (fun _ h => drop_valid hs.prime hT h)
  exact lower_calc h2 h3 (W_one hs.prime hT.le) (by positivity) (by positivity)
    (by linarith only [cost_ge hs h1,collect m ht hr]) he h0

end
end Lower854

/- Remove the remaining primes individually. -/

namespace Lower854
open Finset Real
noncomputable section


lemma big_primes {C T Y : ℝ} (m : Mertens C) (ht : 100000*C ≤ T)
    (hy : 33*Y = 40*T) : (∑ p ∈ primes Y \ primes T, (p:ℝ)⁻¹) ≤ 213/1000 := by
  have hT : 0 < T := by linarith [m.pos]
  have ht' : T ≤ Y := by linarith
  have hm : T * (∑ p ∈ primes Y \ primes T, (p:ℝ)⁻¹) + A T ≤ A Y := by
    have hh : T * (∑ p ∈ primes Y \ primes T, (p:ℝ)⁻¹) ≤
        ∑ p ∈ primes Y \ primes T, log p / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hn⟩ := mem_sdiff.mp h
      have hl : T < log p := lt_of_not_ge fun h => hn (mem_pr.mpr ⟨pf Y _ hp,h⟩)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hl.le (by positivity)
    unfold A
    rw [← sum_sdiff (primes_sub ht')]
    exact add_le_add hh le_rfl
  apply le_of_mul_le_mul_left _ hT
  linarith only [m.large Y (by linarith),m.small T hT.le,hm,ht,hy,hT]

def excluded (P : Finset ℕ) (a L p : ℕ) := (clean P a L).filter fun x => p ∣ a+x

lemma removed {P Q : Finset ℕ} (a L : ℕ) :
    (clean P a L).card ≤ (clean Q a L).card + ∑ p ∈ Q \ P, (excluded P a L p).card := by
  have sub : clean P a L ⊆ clean Q a L ∪ (Q \ P).biUnion (excluded P a L) := by
    intro x h
    obtain ⟨hn,hs⟩ := mem_filter.mp h
    apply mem_union.mpr
    by_cases hm : ∀ p ∈ Q, ¬ p ∣ a+x
    · exact Or.inl (mem_filter.mpr ⟨hn,hm⟩)
    push Not at hm
    obtain ⟨p,hp,hd⟩ := hm
    have hne : p ∉ P := fun h => hs p h hd
    exact Or.inr (mem_biUnion.mpr
      ⟨p,mem_sdiff.mpr ⟨hp,hne⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hn,hs⟩,hd⟩⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

lemma sum_removed {T H Y : ℝ} (hh : 0 ≤ H) (a L : ℕ) :
    (∑ p ∈ primes Y \ primes T, ((excluded (primes T) a L p).card:ℝ)) *
      (W (primes T) H)^2 ≤
    L * (∑ p ∈ primes Y \ primes T, (p:ℝ)⁻¹)* W (primes T) H +
      (primes Y).card * err H := by
  let P := primes T
  let D := primes Y \ primes T
  have hb (p) (hp : p ∈ D) : ((excluded P a L p).card:ℝ) * (W P H)^2 ≤
      L * (p:ℝ)⁻¹ * W P H + err H := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    have h := energy_upper (pf T) a L hh (flat_valid P _) (pf Y p hp) hn
    rw [(flat_eval P H).1,(flat_eval P H).2,div_eq_mul_inv] at h
    exact h
  have he := sum_le_sum hb
  rw [← sum_mul,sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at he
  have hc : (D.card:ℝ) ≤ (primes Y).card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by unfold err;positivity)))

lemma total_calc {L w j d x y e : ℝ} (hl : 0 ≤ L) (hw : 0 ≤ w) (hj : 1 ≤ j)
    (hj' : 899/1000*w ≤ j)
    (h1 : 239/1000*L ≤ x*w) (h2 : x ≤ y+d) (h3 : 0 ≤ d)
    (h4 : d*j^2 ≤ L*(213/1000)*j + e) (h5 : 10000*e ≤ L) :
    L/1000 ≤ y*w := by
  have ha : d*j ≤ 2131/10000 * L := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < j)
    linarith only [h4,h5,mul_le_mul_of_nonneg_left hj hl]
  have hd : d*w ≤ 238/1000 * L := by
    linarith only [ha,mul_le_mul_of_nonneg_left hj' h3,hl]
  linarith only [mul_le_mul_of_nonneg_right h2 hw,h1,hd]

lemma final_count {C T H Y : ℝ} (m : Mertens C) (ht : 100000*C ≤ T)
    (hr : 100000*C*R T ≤ T) (hh : 10*H = 9*T) (hy : 33*Y = 40*T) (a L : ℕ)
    (he : 10000*((1+((primes T).card:ℝ))*err T) ≤ L)
    (he' : 10000*(((primes Y).card:ℝ)*err H) ≤ L) :
    (L:ℝ)/1000 ≤ (clean (primes Y) a L).card * W (primes T) T := by
  have hT : 0 < T := by linarith [m.pos]
  have hH : 0 ≤ H := by linarith
  have hw := W_nn (pf T) T
  have hj := W_one (pf T) hH
  have hj' : 899/1000 * W (primes T) T ≤ W (primes T) H := by
    apply le_of_mul_le_mul_left _ hT
    exact le_trans (by rw [← mul_assoc];exact
      mul_le_mul_of_nonneg_right (by linarith : T*(899/1000) ≤ H-3*(2*C)) hw)
      ((shape m T).compare hH (by linarith))
  have h2 : ((clean (primes T) a L).card:ℝ) ≤ (clean (primes Y) a L).card +
      (∑ p ∈ primes Y \ primes T, ((excluded (primes T) a L p).card:ℝ)) := by
    exact_mod_cast (removed (P:=primes T) (Q:=primes Y) a L)
  have h4 := (sum_removed (T:=T) (Y:=Y) hH a L).trans
    (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (big_primes m ht hy) (by positivity : (0:ℝ) ≤ L))
        (zero_le_one.trans hj)) le_rfl)
  exact total_calc (by positivity) hw hj hj' (lower_count m ht hr a L he) h2
    (by positivity) h4 he'

end
end Lower854

/- Choice of scales. The two error terms contain powers r^9.9 and r^9.94 up to logarithms. -/

namespace Lower854
open Finset Real
noncomputable section


open Filter

lemma W_bound {P : Finset ℕ} (hp : PF P) {T : ℝ} (ht : 0 ≤ T) :
    W P T ≤ exp T * (1+T) := by
  refine le_trans ?_ (cut_count hp ht)
  apply sum_le_sum
  intro s hs
  have hf := pf_sub hp (mem_cut.mp hs).1
  calc
    mass s ≤ 1 := by
      apply prod_le_one (fun p h => (wt_pos (hf p h)).le)
      intro p h
      exact inv_le_one_of_one_le₀
        (by linarith [show (2:ℝ) ≤ p by exact_mod_cast (hf p h).two_le])
    _ ≤ (2:ℝ)^s.card := one_le_pow₀ (by norm_num)

def linearConst (C : ℝ) := exp (6*C+1) * (1+(6*C+1))

lemma W_linear {C T : ℝ} (m : Mertens C) (ht : 100000*C ≤ T) :
    W (primes T) T ≤ T * linearConst C := by
  have hu : 0 ≤ 6*C+1 := by linarith [m.pos]
  have hs := (shape m T).compare hu (by linarith [m.pos])
  exact le_trans (by linarith only [hs] : W (primes T) T ≤ T * W (primes T) (6*C+1))
    (mul_le_mul_of_nonneg_left (W_bound (pf T) hu) (by linarith [m.pos]))

lemma prime_card (t : ℝ) : ((primes t).card:ℝ) ≤ exp t := by
  have sub : primes t ⊆ Icc 1 ⌊exp t⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(pf t p hp).one_le,(Nat.mem_primesLE.mp hp).1⟩
  have h : (primes t).card ≤ ⌊exp t⌋₊ := by simpa using card_le_card sub
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos t).le)

lemma error_scale {s t x : ℝ} (hx : 125000000000 ≤ x) (ht : 0 ≤ t)
    (ht' : t ≤ 4*x) (hs : 0 ≤ s) (he : s + 2*t ≤ 994/100*x) :
    10000*((1+((primes s).card:ℝ))*err t) ≤ exp (10*x) := by
  have hx' : 0 < x := by linarith
  have h0 : 1 + ((primes s).card:ℝ) ≤ 2*exp s := by
    linarith [prime_card s,one_le_exp_iff.mpr hs]
  have h1 : 1+t ≤ 5*x := by linarith
  have h2 : x ≤ 50*exp (x/50) := by linarith [add_one_le_exp (x/50)]
  have h3 : (2500000000:ℝ) ≤ exp (x/50) := by linarith [add_one_le_exp (x/50)]
  calc
    _ ≤ 10000*((2*exp s)*(2 * (exp t * (5*(50*exp (x/50))))^2)) := by
      unfold err
      have h : 1+t ≤ 5*(50*exp (x/50)) := by linarith
      gcongr
    _ = 2500000000 * (exp s * exp t * exp t * exp (x/50) * exp (x/50)) := by ring
    _ ≤ exp (x/50) * (exp s * exp t * exp t * exp (x/50) * exp (x/50)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ _ := by
      simp_rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)

lemma log_scales {r : ℕ} (hr : 2 ≤ r) :
    (Nat.log 2 r : ℝ) ≤ 2*log r ∧ log r ≤ 2*(Nat.log 2 r : ℝ) := by
  have hp := Nat.pow_log_le_self 2 (show r ≠ 0 by omega)
  have h := log_le_log (by positivity) (Nat.cast_le.mpr hp)
  have h1 : (1:ℝ) ≤ Nat.log 2 r :=
    by exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (by simpa using hr : 2^1 ≤ r))
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h3 := log_le_log (show (0:ℝ) < r by exact_mod_cast (show 0 < r by omega))
    (Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) r).le)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add_one] at h3
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 r))]
  · have h4 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left h4 (add_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 r))
      zero_le_one)]

lemma prime_small {r : ℕ} (hr : 2 ≤ r) (A : ℕ) (h : 32*(A:ℝ) ≤ log r) :
    4 * (A * Nat.log 2 r) ≤ r := by
  have h0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h1 : 0 ≤ log r := log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have h2 : (log r)^2 ≤ 4*(r:ℝ) := by
    have h3 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ log r/2)
      (show log r/2 ≤ exp (log r/2) by linarith [add_one_le_exp (log r/2)]) 2
    rw [sq, sq (exp _),← exp_add,add_halves,exp_log h0] at h3
    linarith
  have h3 := (log_scales hr).1
  exact_mod_cast (show 4 * ((A:ℝ) * Nat.log 2 r) ≤ r by
    linarith only [h2,mul_le_mul_of_nonneg_right h h1,
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) A)])

lemma estimate {C : ℝ} (m : Mertens C) (a L r : ℕ)
    (hr : 2 ≤ r) (hL : r^10 ≤ L) (hx : 125000000000 ≤ log r)
    (ht : 100000*C ≤ 33/10*log r)
    (hv : 100000*C*R (33/10*log r) ≤ 33/10*log r) :
    (L:ℝ) ≤ 1000 * ((clean (primes (4*log r)) a L).card:ℝ) *
      ((33/10*log r)*linearConst C) := by
  let x := log r
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hl : exp (10*x) ≤ L := by
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, exp_nat_mul,exp_log hr']
    exact_mod_cast hL
  have he := (error_scale (s:=33/10*x) (t:=33/10*x) hx (by unfold x;linarith)
    (by linarith) (by unfold x;linarith) (by linarith)).trans hl
  have he' := (error_scale (s:=4*x) (t:=297/100*x) hx (by unfold x;linarith)
    (by linarith) (by unfold x;linarith) (by linarith)).trans hl
  have h2 : 10000*(((primes (4*x)).card:ℝ)*err (297/100*x)) ≤ L := by
    exact le_trans (by unfold err;gcongr;linarith) he'
  have hs := final_count m ht hv (H:=297/100*x) (Y:=4*x)
    (by unfold x;ring) (by unfold x;ring) a L he h2
  have hm := hs.trans (mul_le_mul_of_nonneg_left (W_linear m ht) (Nat.cast_nonneg _))
  unfold x at hm
  linarith only [hm]

lemma convert_bound {C : ℝ} (m : Mertens C) {A : ℕ}
    (ha : 7000 * linearConst C ≤ A) (a L r : ℕ)
    (hr : 2 ≤ r) (hL : r^10 ≤ L) (hx : 125000000000 ≤ log r)
    (ht : 100000*C ≤ 33/10*log r)
    (hv : 100000*C*R (33/10*log r) ≤ 33/10*log r) :
    L ≤ A * Nat.log 2 r * (clean (primes (4*log r)) a L).card := by
  have hcc : 0 ≤ linearConst C := by
    have := m.pos
    unfold linearConst
    exact mul_nonneg (exp_pos _).le (by linarith)
  have h1 := (log_scales hr).2
  have h2 : 1000 * ((33/10*log r)*linearConst C) ≤ (A:ℝ) * Nat.log 2 r := by
    linarith only [mul_le_mul_of_nonneg_right h1 hcc,
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 r)),
      mul_nonneg hcc (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 r))]
  have h3 := mul_le_mul_of_nonneg_right h2
    (Nat.cast_nonneg (α:=ℝ) (clean (primes (4*log r)) a L).card)
  rw [show L ≤ _ ↔ (L:ℝ) ≤ _ from (Nat.cast_le (α:=ℝ)).symm]
  push_cast
  linarith only [h3,estimate m a L r hr hL hx ht hv]

end
end Lower854

open Lower854 Real Finset Filter in
theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R3.H2 := by
  classical
  obtain ⟨C,m⟩ := mertens
  have hc : 0 < C := by linarith [m.pos]
  obtain ⟨D,hD⟩ := exists_nat_ge (7000*linearConst C)
  have hd : 0 < D := by
    have hp : 0 < 7000 * linearConst C := by unfold linearConst;positivity
    exact_mod_cast hp.trans_le hD
  obtain ⟨t,ht⟩ := eventually_atTop.1 (small_recip m)
  have hlog : Tendsto (fun r : ℕ => log r) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ev : ∀ᶠ r : ℕ in atTop, 2 ≤ r ∧ 125000000000 ≤ log r ∧
      32*(D:ℝ) ≤ log r ∧ 100000*C ≤ log r ∧ t ≤ log r := by
    filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 125000000000),
      hlog.eventually (eventually_ge_atTop (32*(D:ℝ))),
      hlog.eventually (eventually_ge_atTop (100000*C)),hlog.eventually (eventually_ge_atTop t)]
      with r h0 h1 h2 h3 h4 using ⟨h0,h1,h2,h3,h4⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨D,N,hd,?_⟩
  intro a L r hr hL S
  obtain ⟨hr,hx,h1,h2,h3⟩ := hN r hr
  have hv := ht (33/10*log r) (by linarith)
  refine ⟨prime_small hr D h1,?_⟩
  have hS : clean (primes (4*log r)) a L ⊆ S := by
    intro x hx
    obtain ⟨hl,hs⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hl,fun p hp hpr => hs p (mem_pr.mpr ⟨hp,?_⟩)⟩
    have h := log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr hpr)
    rw [Nat.cast_pow,log_pow] at h
    simpa using h
  exact (convert_bound m hD a L r hr hL hx (by linarith) hv).trans
    (Nat.mul_le_mul_left _ (card_le_card hS))
