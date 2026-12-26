import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# An order bound for triangle-free graphs with small independence number

We prove the bound needed here directly by counting edges in the graph left
by deleting each closed neighborhood, using a table of degree-sum inequalities.
These are the usual Ramsey deficiency inequalities. All numbers below are
checked in the kernel. No Ramsey bound from outside Lean is assumed.
-/
namespace RamseyWeight151
open Finset SimpleGraph

/- Each 32-bit slot stores the degree-sum lower bound L in its high half,
and two 8-bit multipliers a,b in its low half. A zero a rules out the order. -/
def slot (t n : ℕ) := t >>> (32 * n)
def lb (t n : ℕ) := (slot t n / 65536) % 65536
def mulA (t n : ℕ) := (slot t n / 256) % 256
def mulB (t n : ℕ) := slot t n % 256

def verify (k r t s u : ℕ) : Bool :=
  decide (0 < s) && decide (lb u 0 = 0) &&
  (List.range (r + k + 1)).all fun n =>
    (decide (n < s) || decide (mulA u n = 0)) &&
    (List.range (k + 1)).all fun d =>
      decide (n ≤ d) || decide (r + d < n) ||
        decide (mulA u n * lb u n + mulB u n * (n*d) <
          mulA u n * (n*d+1) + mulB u n * (2*d*d + lb t (n-d-1)))

private lemma verify_spec {k r t s u n : ℕ} (h : verify k r t s u = true)
    (hn : n < r + k + 1) :
    (n < s ∨ mulA u n = 0) ∧
    ∀ d, d < k+1 → d < n → n ≤ r+d →
      mulA u n * lb u n + mulB u n * (n*d) <
        mulA u n * (n*d+1) + mulB u n * (2*d*d + lb t (n-d-1)) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨left, right⟩ := h.2 n hn
  refine ⟨left, fun d hd hd' hr => ?_⟩
  exact (right d hd).resolve_left (not_or.mpr ⟨not_le.mpr hd', not_lt.mpr hr⟩)

private lemma verified_bound {V : Type} (A : Finset V) (d : V → ℕ)
    (k r t s u n W : ℕ) (check : verify k r t s u = true)
    (hn : A.card = n) (hw : (∑ x ∈ A, d x) = W)
    (hd : ∀ x ∈ A, d x < k+1 ∧ d x < n ∧ n ≤ r + d x)
    (havg : (∑ x ∈ A, (2*d x*d x + lb t (n-d x-1))) ≤ n * W) :
    n < s ∧ lb u n ≤ W := by
  by_cases hp : n = 0
  · rw [hp]
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
    exact ⟨check.1.1, by rw [check.1.2]; exact Nat.zero_le _⟩
  have he : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := he
  have hi := hd x hx
  obtain ⟨left,right⟩ := verify_spec check (show n < r+k+1 by omega)
  have each (v : V) (hv : v ∈ A) :=
    right (d v) (hd v hv).1 (hd v hv).2.1 (hd v hv).2.2
  have hsum := Finset.sum_lt_sum_of_nonempty (show A.Nonempty from ⟨x,hx⟩) each
  rw [sum_add_distrib] at havg
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hw, hn, mul_one] at hsum
  have hstrict : mulA u n * lb u n < mulA u n * (W+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
    linarith only [hsum, Nat.mul_le_mul_left (mulB u n) havg]
  refine ⟨left.resolve_right ?_, Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_left hstrict (Nat.zero_le _))⟩
  intro ha
  simp [ha] at hstrict

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

def Avoid (k : ℕ) : Prop :=
  ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card < k

def deg (x : V) := (S.filter (G.Adj x)).card

def total := ∑ x ∈ S, deg G S x

def rest (x : V) := S.filter (fun y => y ≠ x ∧ ¬G.Adj x y)

omit [DecidableEq V] in
lemma deg_sum (x : V) :
    deg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]

omit [DecidableEq V] in
private lemma degree_lt {k : ℕ} (tri : G.CliqueFree 3) (avo : Avoid G S k) (x : V) :
    deg G S x < k := by
  apply avo _ (filter_subset _ _)
  exact (G.isIndepSet_neighborSet_of_triangleFree tri x).mono
    (fun _ h => (mem_filter.mp h).2)

private lemma rest_size (x : V) (hx : x ∈ S) :
    (rest G S x).card + deg G S x + 1 = S.card := by
  have h : rest G S x = (S.filter (fun y => ¬G.Adj x y)).erase x := by
    ext y
    simp [rest, and_left_comm]
  have hmem : x ∈ S.filter (fun y => ¬G.Adj x y) := by simp [hx]
  have he := card_erase_add_one hmem
  have ht := card_filter_add_card_filter_not (s := S) (G.Adj x)
  rw [h, deg]
  omega

private lemma rest_avoid {k : ℕ} (avo : Avoid G S (k+1)) (x : V) (hx : x ∈ S) :
    Avoid G (rest G S x) k := by
  intro I hI hi
  have hmem (y : V) (hy : y ∈ I) : y ∈ S ∧ y ≠ x ∧ ¬ G.Adj x y :=
    mem_filter.mp (hI hy)
  have hxI : x ∉ I := fun h => (hmem x h).2.1 rfl
  have hind : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with hyx|hyi <;> rcases mem_insert.mp hz with hzx|hzi
    · exact (hne (hyx.trans hzx.symm)).elim
    · rw [hyx]
      exact (hmem _ hzi).2.2
    · rw [hzx]
      exact fun h => (hmem _ hyi).2.2 h.symm
    · exact hi hyi hzi hne
  have h := avo (insert x I) (insert_subset hx (fun _ hy => (hmem _ hy).1)) hind
  rw [card_insert_of_notMem hxI] at h
  omega

/-- In a triangle-free graph the edges removed with the closed neighborhood
of x are counted exactly once by summing degrees over its neighbors. -/
private lemma rest_total (tri : G.CliqueFree 3) (x : V) :
    total G (rest G S x) +
      2 * (∑ y ∈ S, if G.Adj x y then deg G S y else 0) = total G S := by
  let b := fun y z => if G.Adj y z then (1:ℕ) else 0
  let p := fun y => y ≠ x ∧ ¬G.Adj x y
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if p y then (if p z then b y z else 0) else 0) +
      (if G.Adj x y then b y z else 0) + (if G.Adj x z then b z y else 0) = b y z := by
    rw [bsym z y]
    by_cases h : G.Adj y z
    · have hind : ¬(G.Adj x y ∧ G.Adj x z) := fun h' =>
        (G.isIndepSet_neighborSet_of_triangleFree tri x) h'.1 h'.2 h.ne h
      by_cases hxy : G.Adj x y
      · have hxz : ¬G.Adj x z := fun hz => hind ⟨hxy,hz⟩
        simp [p, hxy, hxz]
      by_cases hxz : G.Adj x z
      · simp [p, hxy, hxz]
      have hx : y ≠ x := fun hy => hxz (hy ▸ h)
      have hx' : z ≠ x := fun hz => hxy (hz ▸ h.symm)
      simp [p, hx, hx', hxy, hxz]
    simp [b, h]
  have summed := sum_congr (s₁ := S) rfl (fun y _ =>
    sum_congr (s₁ := S) rfl (fun z _ => point y z))
  have swap : (∑ y ∈ S, ∑ z ∈ S, if G.Adj x z then b z y else 0) =
      (∑ y ∈ S, ∑ z ∈ S, if G.Adj x y then b y z else 0) := sum_comm
  simp only [sum_add_distrib, swap, sum_ite_irrel, sum_const_zero, add_assoc, ← two_mul] at summed
  simp only [total, rest, deg_sum, sum_filter]
  exact summed

private lemma sum_rest_total (tri : G.CliqueFree 3) :
    (∑ x ∈ S, (2*deg G S x*deg G S x + total G (rest G S x))) = S.card * total G S := by
  have hs := sum_congr (s₁ := S) rfl (fun x _ => rest_total G S tri x)
  have hz : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then deg G S y else 0) =
      ∑ y ∈ S, deg G S y * deg G S y := by
    have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
        (if G.Adj y x then 1 else 0) * deg G S y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    rw [sum_comm]
    simp only [hcond, ← sum_mul, ← deg_sum]
  simp only [sum_add_distrib, ← mul_sum, hz, sum_const, smul_eq_mul] at hs
  rw [sum_add_distrib, add_comm]
  simp only [mul_assoc, ← mul_sum]
  exact hs

def Valid (k r t : ℕ) : Prop :=
  ∀ S : Finset V, Avoid G S k → S.card < r ∧ lb t S.card ≤ total G S

private lemma base_case : Valid G 1 1 256 := by
  intro S h
  have he : S = ∅ := by
    by_contra hc
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hc
    have h0 := h {x} (singleton_subset_iff.mpr hx) (by
      intro y hy z hz ne
      simp only [SetLike.mem_coe, mem_singleton] at hy hz
      exact (ne (hy.trans hz.symm)).elim)
    simp at h0
  subst S
  exact ⟨by simp, by rw [card_empty]; exact Nat.zero_le _⟩

private lemma cert_next {k r t s u : ℕ} (tri : G.CliqueFree 3)
    (prev : Valid G k r t) (check : verify k r t s u = true) : Valid G (k+1) s u := by
  intro S avo
  have ih (x : V) (hx : x ∈ S) := prev _ (rest_avoid G S avo x hx)
  refine verified_bound S (deg G S) k r t s u S.card (total G S) check rfl rfl ?_ ?_
  · intro x hx
    have hs := rest_size G S x hx
    have hr := (ih x hx).1
    exact ⟨degree_lt G S tri avo x, by omega, by omega⟩
  · rw [← sum_rest_total G S tri]
    apply sum_le_sum
    intro x hx
    apply Nat.add_le_add_left
    rw [show S.card - deg G S x - 1 = (rest G S x).card by
      have hs := rest_size G S x hx
      omega]
    exact (ih x hx).2
private def tab1 : ℕ := 256
private def tab2 : ℕ := 0x201000000010000000100
private def tab3 : ℕ := 0xa01000004010000020101000001000000010000000100
private def tab4 : ℕ := 0x100140102000c010100060101000401010002010100000100000001000000010000000100
private def tab5 : ℕ := 0x34010000280102001e040500140101000e0101000801010006010100040101000201010000010000000100000001000000010000000100
private def tab6 : ℕ := 0x1005a0102004c0509003e030400320b0f00260101001d02030016010100100101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100
private def tab7 : ℕ := 0x100000001008402030072030500620203005303040046070800390304002f05060027090b001e01010018010100120101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100
private def tab8 : ℕ := 0x10000000100c1090e00ac05080099030400870203007703040068040500590405004d0405004203040039040500300a0b0027040500200101001a010100140101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100
private def tab9 : ℕ := 0x1000000010116020300ff131d00e8030400d3050700bf020300ae1116009c0709008b0708007c0405006e03040062070800570405004c04050042040500390a0b003005060028010100220101001c01010016010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100
private def tab10 : ℕ := 0x100000001018a0304016f050701550203013d192101260b100110030400fb040500e6030400d3060700c1040500b0070900a006070092090b0084040500770405006c11130060050600550405004b050600420a0b0039080900310506002a010100240101001e0101001801010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab11 : ℕ := 0x100000001000000010204020301e8070a01cb050701b0030401960304017d080b01640405014d10150136030401210405010d040500f9030400e7050600d6040500c6040500b6040500a80607009a0405008d0506008005060074060700690607005e050600540506004b0a0b00420809003a070800320101002c01010026010100200101001a0101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab12 : ℕ := 0x100000001000000010000000102840507026505070246030402280304020c0b0f01ef030401d5040501bb030401a20304018b040501740405015d0709014804050134040501210405010e040500fd060700ec040500dc040500cc040500be050600b0060700a205060094040500890809007d08090072070800670607005d060700540a0b004b080900430a0b003b060700340101002e01010028010100220101001c010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab13 : ℕ := 0x100000001000000010348010203270b0f0304030402e1030402c3131902a4161d02850e1302670405024c2f3e023003040215040501fb090b01e1040501c8030401b2090b019c04050186040501700405015d090b014a0e110136040501240405011307080102050600f3131700e3050600d4090a00c5090a00b7050600aa0607009d050600920b0c0086090a007b08090070060700660607005d0a0b00550f10004c0a0b00440809003c01010036010100300101002a010100240101001e01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab14 : ℕ := 0x10000000100000001000000010000000103f2030403ce3b4e03a91117038507090364030403441319032203040303070902e4070902c6111602a80e11028b0d10026f070902550405023c04050223090b020a090b01f0030401db040501c61f2601b0272f019904050185050601720506015f0506014c0405013b0506012a0708011906070108060700f8050600e9080900db080900cd080900bf050600b3070800a60708009a0708008f0b0c0084090a00790708006f06070067090a005e0f1000550a0b004d0d0e00450708003e01010038010100320101002c01010026010100200101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab15 : ℕ := 0x100000001000000010000000104ec010204c73445049f070904780e1304530709042f0709040b0d1103e7040503c51d2403a30f13038104050361090b0343171d032507090308070902eb040502cf0e1102b2050602960d11027d040502650405024d0e1102341519021a040502041c2101ee050601d9131701c3050601ae0506019b050601880506017505060162050601500708013f191c012e0708011e0607010e060700ff060700f0080900e30f1100d5080900c7070800ba060700af0a0b00a3090a00980c0d008d272b00820607007907080070090a00670f10005e0a0b00560d0e004e0a0b0046010100400101003a010100340101002e01010028010100220101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab16 : ℕ := 0x1000000010000000100000001000000010000000105c90709059f07090576161d054d030405260b0e04ff0f1304d7040504b20405048f0709046c0709044904050428151a0406040503e60f1303c5040503a404050384050603671318034a0405032e04050313040502f7050602db0b0d02be040502a50405028d05060275090b025d050602440506022d0607021810130202050601ed050601d8050601c3060701b02b31019c0607018a0607017706070166090a01540708014407080134161901230506011506070107191b00f80b0c00e9080900dc060700d0080900c3070800b80d0e00ac0a0b00a10e0f00960809008c0809008207080079090a00700f1000682729005f0d0e00570f10004f090a0048010100420101003c01010036010100300101002a010100240101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab17 : ℕ := 0x10000000100000001000000010000000106ff020306d1040506a50709067a030406510709062807090600121705d7070905b00405058a191f05640709053f2a350518040504f3090b04ce090b04ab070904890405046804050448040504290405040a151a03e9040503ca050603ab4c59038c0d10036f04050354040503390506031e05060303060702e7050602ce060702b60506029e060702860506026f404d0257050602411619022b060702163f490200050601ec060701d8090a01c4060701b10708019e0607018c0607017b0708016a0b0c01590607014a0708013b1f23012a0708011b0d0e010d151700ff070800f2090a00e5303700d8070800cc090a00c1101100b50c0d00aa0a0b009f090a00950809008b08090082090a007a0e0f0071141500680d0e00600f1000580c0d00500101004a010100440101003e01010038010100320101002c01010026010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private theorem row2 : verify 1 1 tab1 3 tab2 = true := by decide +kernel
private theorem row3 : verify 2 3 tab2 6 tab3 = true := by decide +kernel
private theorem row4 : verify 3 6 tab3 9 tab4 = true := by decide +kernel
private theorem row5 : verify 4 9 tab4 14 tab5 = true := by decide +kernel
private theorem row6 : verify 5 14 tab5 19 tab6 = true := by decide +kernel
private theorem row7 : verify 6 19 tab6 24 tab7 = true := by decide +kernel
private theorem row8 : verify 7 24 tab7 30 tab8 = true := by decide +kernel
private theorem row9 : verify 8 30 tab8 37 tab9 = true := by decide +kernel
private theorem row10 : verify 9 37 tab9 45 tab10 = true := by decide +kernel
private theorem row11 : verify 10 45 tab10 53 tab11 = true := by decide +kernel
private theorem row12 : verify 11 53 tab11 61 tab12 = true := by decide +kernel
private theorem row13 : verify 12 61 tab12 71 tab13 = true := by decide +kernel
private theorem row14 : verify 13 71 tab13 80 tab14 = true := by decide +kernel
private theorem row15 : verify 14 80 tab14 91 tab15 = true := by decide +kernel
private theorem row16 : verify 15 91 tab15 101 tab16 = true := by decide +kernel
private theorem row17 : verify 16 101 tab16 113 tab17 = true := by decide +kernel

/-- A threshold dominating the triangle-free order bound which also
supports the two-vertex recurrence for the uncolorable case. -/
def limit (k : ℕ) : ℕ :=
  ([0,1,3,6,9,14,19,24,30,37,45,53,61,71,80,92,103,117][k]?).getD 0

theorem limit_step {k : ℕ} (h : k ≤ 17) : limit (k - 2) + 2*k ≤ limit k + 9 := by
  interval_cases k <;> decide +kernel

private theorem cap (tri : G.CliqueFree 3) (k : ℕ) (h : k ≤ 17)
    (avo : Avoid G S k) : S.card < limit k := by
  have h1 := base_case G
  have h2 := cert_next G tri h1 row2
  have h3 := cert_next G tri h2 row3
  have h4 := cert_next G tri h3 row4
  have h5 := cert_next G tri h4 row5
  have h6 := cert_next G tri h5 row6
  have h7 := cert_next G tri h6 row7
  have h8 := cert_next G tri h7 row8
  have h9 := cert_next G tri h8 row9
  have h10 := cert_next G tri h9 row10
  have h11 := cert_next G tri h10 row11
  have h12 := cert_next G tri h11 row12
  have h13 := cert_next G tri h12 row13
  have h14 := cert_next G tri h13 row14
  have h15 := cert_next G tri h14 row15
  have h16 := cert_next G tri h15 row16
  have h17 := cert_next G tri h16 row17
  interval_cases k
  · have hz := avo ∅ (empty_subset _) (by simp [SimpleGraph.IsIndepSet])
    omega
  · exact lt_of_lt_of_le (h1 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h2 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h3 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h4 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h5 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h6 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h7 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h8 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h9 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h10 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h11 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h12 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h13 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h14 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h15 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h16 S avo).1 (by decide +kernel)
  · exact lt_of_lt_of_le (h17 S avo).1 (by decide +kernel)

theorem indep_at (tri : G.CliqueFree 3) (k : ℕ) (h : k ≤ 17) (hl : limit k ≤ S.card) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ k ≤ I.card := by
  by_contra! bad
  exact (not_lt_of_ge hl) (cap G S tri k h bad)

end RamseyWeight151

/-
## Two adjacent anchors in a K₄-free graph

Call a set safe if it induces no triangle and every edge inside it belongs
to a triangle in the ambient graph. Its complement meets every nontrivial
maximal clique. If the edges can be two-colored without a monochromatic
triangle, the ordinary triangle-free bound gives a safe set. Otherwise,
take a minimal obstruction to such a coloring and remove one of its vertices.
Every possible extension of the remaining coloring must fail.
-/

namespace TwoAnchors151
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def SafeSet (I : Finset (Fin n)) : Prop :=
  (∀ a ∈ I, ∀ b ∈ I, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) ∧
  (∀ a ∈ I, ∀ b ∈ I, ∀ d ∈ I, G.Adj a b → G.Adj a d → ¬G.Adj b d)

def Wins (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ I ⊆ S, SafeSet G I ∧ k ≤ I.card

def Painted (S : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → Fin n → Bool, (∀ a b, c a b = c b a) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj a d → G.Adj b d →
      c a b = c b d → c a d = c b d → False

def Active (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  y ∈ S ∧ G.Adj x y ∧ ∃ z, G.Adj z x ∧ G.Adj z y

def Rich (S : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ c : Fin n → Fin n → Bool, (∀ a b, c a b = c b a) ∧
  ∀ f : Fin n → Bool, ∃ a b, Active G S x a ∧ Active G S x b ∧ G.Adj a b ∧
     f a = c a b ∧ f b = c a b

variable {G} {S U : Finset (Fin n)} {x y : Fin n}

private lemma no_four (four : G.CliqueFree 4) {a b d v : Fin n}
    (va : G.Adj v a) (vb : G.Adj v b) (vd : G.Adj v d) (ab : G.Adj a b)
    (ad : G.Adj a d) (bd : G.Adj b d) : False := by
  have tri : G.IsNClique 3 {a,b,d} := is3Clique_triple_iff.mpr ⟨ab,ad,bd⟩
  apply four _ (tri.insert (a := v) ?_)
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

private lemma rich_of_minimal (bad : ¬ Painted G U)
    (safe : Painted G (U.erase x)) : Rich G U x := by
  obtain ⟨c,hc,ok⟩ := safe
  refine ⟨c,hc,?_⟩
  intro f
  by_contra h
  apply bad
  let d := fun a b => if a = x then f b else if b = x then f a else c a b
  have ds (a b) : d a b = d b a := by
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [d,ha,hb,hc a b]
  refine ⟨d,ds,?_⟩
  have atx {a b : Fin n} (aU : a ∈ U) (bU : b ∈ U)
      (xa : G.Adj x a) (xb : G.Adj x b) (ab : G.Adj a b)
      (e : d x a = d a b) (e' : d x b = d a b) : False := by
    apply h
    simp only [d, if_true, if_neg xa.ne.symm, if_neg xb.ne.symm] at e e'
    exact ⟨a,b,⟨aU,xa,b,xb.symm,ab.symm⟩,⟨bU,xb,a,xa.symm,ab⟩,ab,e,e'⟩
  intro a aU b bU t tU ab at' bt e e'
  by_cases ha : a = x
  · subst a
    exact atx bU tU ab at' bt e e'
  by_cases hb : b = x
  · subst b
    exact atx aU tU ab.symm bt at' ((ds x a).trans (e.trans e'.symm)) e'.symm
  by_cases ht : t = x
  · subst t
    exact atx aU bU at'.symm bt.symm ab
      ((ds x a).trans (e'.trans e.symm)) ((ds x b).trans e.symm)
  simp only [d, if_neg ha, if_neg hb, if_neg ht] at e e'
  exact ok a (mem_erase.mpr ⟨ha,aU⟩) b (mem_erase.mpr ⟨hb,bU⟩)
    t (mem_erase.mpr ⟨ht,tU⟩) ab at' bt e e'

private lemma minimal_bad (bad : ¬ Painted G S) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ x ∈ U, Rich G U x := by
  let F := S.powerset.filter (fun A => ¬ Painted G A)
  have hn : F.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image F Finset.card hn
  obtain ⟨hu,badU⟩ := mem_filter.mp hU
  have us := mem_powerset.mp hu
  refine ⟨U,us,?_,?_⟩
  · by_contra he
    apply badU
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ _ => false, by simp⟩
  · intro x hx
    apply rich_of_minimal badU
    by_contra hno
    exact not_le.mpr (card_lt_card (erase_ssubset hx))
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans us),hno⟩))

/-- In the link of an obstructed vertex, some vertex has degree at least
three. Otherwise Hall assigns each link edge its own endpoint. Painting
that endpoint opposite to the link edge would extend the coloring. -/
private lemma common_three (h : Rich G U x) :
    ∃ y, Active G U x y ∧ 3 ≤ (U.filter (fun z => G.Adj x z ∧ G.Adj y z)).card := by
  obtain ⟨c,hc,bad⟩ := h
  let E := {p : Fin n × Fin n //
    p.1 < p.2 ∧ Active G U x p.1 ∧ Active G U x p.2 ∧ G.Adj p.1 p.2}
  let ends := fun e : E => ({e.val.1, e.val.2} : Finset (Fin n))
  have fail : ¬ ∀ B : Finset E, B.card ≤ (B.biUnion ends).card := by
    intro hall
    obtain ⟨r,inj,hr⟩ := (all_card_le_biUnion_card_iff_existsInjective' ends).mp hall
    let f := fun v => decide (∃ e : E, r e = v ∧ c e.val.1 e.val.2 = false)
    have avoid (e : E) : f (r e) ≠ c e.val.1 e.val.2 := by
      cases he : c e.val.1 e.val.2
      · have ht : f (r e) = true := decide_eq_true ⟨e,rfl,he⟩
        rw [ht]; simp
      intro ht
      obtain ⟨d,hd,hc'⟩ := of_decide_eq_true ht
      have eq := inj hd
      rw [eq,he] at hc'
      contradiction
    have ordered {a b : Fin n} (ha : Active G U x a) (hb : Active G U x b)
        (ab : G.Adj a b) (lt : a < b) (ea : f a = c a b) (eb : f b = c a b) : False := by
      let e : E := ⟨(a,b),lt,ha,hb,ab⟩
      have hm : r e = a ∨ r e = b := by simpa [ends,e] using hr e
      apply avoid e
      rcases hm with h|h
      · rw [h]; exact ea
      · rw [h]; exact eb
    obtain ⟨a,b,ha,hb,ab,ea,eb⟩ := bad f
    rcases lt_or_gt_of_ne ab.ne with lt|lt
    · exact ordered ha hb ab lt ea eb
    · exact ordered hb ha ab.symm lt (eb.trans (hc a b)) (ea.trans (hc a b))
  push Not at fail
  obtain ⟨B,hB⟩ := fail
  let W := B.biUnion ends
  have sumDeg : (∑ v ∈ W, (B.filter (fun e => v ∈ ends e)).card) = B.card * 2 := by
    calc
      _ = ∑ v ∈ W, ∑ e ∈ B, if v ∈ ends e then 1 else 0 := by simp
      _ = ∑ e ∈ B, ∑ v ∈ W, if v ∈ ends e then 1 else 0 := sum_comm
      _ = ∑ _ ∈ B, 2 := by
        apply sum_congr rfl
        intro e he
        have sub : ends e ⊆ W := fun v hv => mem_biUnion.mpr ⟨e,he,hv⟩
        have eq : W.filter (fun v => v ∈ ends e) = ends e := by
          ext v
          simp only [mem_filter]
          exact and_iff_right_of_imp (fun h => sub h)
        rw [sum_boole, eq]
        exact card_pair (ne_of_lt e.property.1)
      _ = _ := by simp
  have large : ∃ y ∈ W, 3 ≤ (B.filter (fun e => y ∈ ends e)).card := by
    by_contra! no
    have ub := sum_le_sum (s := W) (f := fun y => (B.filter (fun e => y ∈ ends e)).card)
      (g := fun _ => 2) (fun y hy => Nat.le_of_lt_succ (no y hy))
    rw [sumDeg, sum_const, smul_eq_mul] at ub
    change W.card < B.card at hB
    omega
  obtain ⟨y,hy,hm⟩ := large
  refine ⟨y,?_,hm.trans ?_⟩
  · obtain ⟨e,_,hmem⟩ := mem_biUnion.mp hy
    simp only [ends, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl|rfl
    · exact e.property.2.1
    · exact e.property.2.2.1
  let other := fun e : E => if y = e.val.1 then e.val.2 else e.val.1
  have form (e : E) (he : y ∈ ends e) :
      (e.val = (y,other e) ∧ y < other e) ∨ (e.val = (other e,y) ∧ other e < y) := by
    simp only [ends, mem_insert, mem_singleton] at he
    rcases he with l|r
    · left
      unfold other
      rw [if_pos l, l]
      exact ⟨rfl,e.property.1⟩
    · right
      unfold other
      rw [if_neg (by rw [r]; exact (ne_of_lt e.property.1).symm), r]
      exact ⟨rfl,e.property.1⟩
  apply card_le_card_of_injOn other
  · intro e he
    have ht := e.property
    rcases form e (mem_filter.mp he).2 with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at ht
    · exact mem_filter.mpr ⟨ht.2.2.1.1, ht.2.2.1.2.1, ht.2.2.2⟩
    · exact mem_filter.mpr ⟨ht.2.1.1, ht.2.1.2.1, ht.2.2.2.symm⟩
  · intro e he f hf eq
    apply Subtype.ext
    have eft := form e (mem_filter.mp he).2
    rw [eq] at eft
    rcases eft with ⟨l,lt⟩|⟨l,lt⟩ <;> rcases form f (mem_filter.mp hf).2 with ⟨r,rt⟩|⟨r,rt⟩
    · exact l.trans r.symm
    · exact (lt_asymm lt rt).elim
    · exact (lt_asymm lt rt).elim
    · exact l.trans r.symm

/-- The link edges outside the closed link neighborhood of y cannot
all have the same color. Two different edges supply three vertices,
among which there is a nonadjacent pair by K₄-freeness. -/
private lemma spare_pair (h : Rich G U x) (four : G.CliqueFree 4) (xy : G.Adj x y) :
    ∃ a b, Active G U x a ∧ Active G U x b ∧ a ≠ b ∧ y ≠ a ∧ y ≠ b ∧
      ¬ G.Adj y a ∧ ¬ G.Adj y b ∧ ¬ G.Adj a b := by
  obtain ⟨c,hc,bad⟩ := h
  let free := fun t => Active G U x t ∧ y ≠ t ∧ ¬G.Adj y t
  have both (k : Bool) : ∃ a b, free a ∧ free b ∧ G.Adj a b ∧ c a b = k := by
    obtain ⟨a,b,ha,hb,ab,ea,eb⟩ := bad (fun v => if G.Adj y v then !k else k)
    have ay : ¬ G.Adj y a := by
      intro ya
      by_cases yb : G.Adj y b
      · exact no_four four xy ha.2.1 hb.2.1 ya yb ab
      rw [if_pos ya] at ea
      rw [if_neg yb] at eb
      have hk := ea.trans eb.symm
      cases k <;> contradiction
    rw [if_neg ay] at ea
    have by' : ¬ G.Adj y b := by
      intro yb
      rw [if_pos yb] at eb
      have hk := eb.trans ea.symm
      cases k <;> contradiction
    exact ⟨a,b,⟨ha,fun e => by' (e.symm ▸ ab),ay⟩,
      ⟨hb,fun e => ay (e.symm ▸ ab.symm),by'⟩,ab,ea.symm⟩
  obtain ⟨a,b,ha,hb,ab,col⟩ := both true
  obtain ⟨u,v,hu,hv,uv,col'⟩ := both false
  have extra : ∃ z, free z ∧ a ≠ z ∧ b ≠ z := by
    by_cases ua : a = u
    · subst u
      refine ⟨v,hv,uv.ne,?_⟩
      intro h
      rw [← h,col] at col'
      contradiction
    by_cases ub : b = u
    · subst u
      refine ⟨v,hv,?_,uv.ne⟩
      intro h
      rw [← h,hc b a,col] at col'
      contradiction
    exact ⟨u,hu,ua,ub⟩
  obtain ⟨z,hz,az,bz⟩ := extra
  by_cases adj : G.Adj a z
  · exact ⟨b,z,hb.1,hz.1,bz,hb.2.1,hz.2.1,hb.2.2,hz.2.2,
      no_four four ha.1.2.1 hb.1.2.1 hz.1.2.1 ab adj⟩
  exact ⟨a,z,ha.1,hz.1,az,ha.2.1,hz.2.1,ha.2.2,hz.2.2,adj⟩

/-- Three permissible neighbors of x, including y. They are mutually
nonadjacent and the three edges to x each extend to a triangle. -/
structure Door (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) where
  keep : Finset (Fin n)
  size : keep.card = 3
  has : y ∈ keep
  good : ∀ z ∈ keep, Active G S x z
  ind : ∀ a ∈ keep, ∀ b ∈ keep, ¬G.Adj a b

private lemma door_exists (us : U ⊆ S) (h : Rich G U x)
    (four : G.CliqueFree 4) (hy : Active G U x y) : Nonempty (Door G S x y) := by
  obtain ⟨a,b,ha,hb,ne,ya,yb,na,nb,nab⟩ := spare_pair h four hy.2.1
  refine ⟨⟨{y,a,b}, by simp [ya,yb,ne], by simp, ?_, ?_⟩⟩
  · intro z hz
    have hu : Active G U x z := by
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    exact ⟨us hu.1,hu.2⟩
  intro p hp q hq
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
    first | exact na | exact nb | exact nab | exact fun h => na h.symm |
      exact fun h => nb h.symm | exact fun h => nab h.symm | simp

private noncomputable def Door.cuts (A : Door G S x y) :=
  insert x ((S.filter (G.Adj x)) \ A.keep)

private lemma Door.contains (A : Door G S x y) : x ∈ A.cuts := mem_insert_self _ _

private lemma Door.deletion (A : Door G S x y) :
    A.cuts.card + 2 = (S.filter (G.Adj x)).card := by
  have h : A.keep ⊆ S.filter (G.Adj x) := fun v hv =>
    mem_filter.mpr ⟨(A.good _ hv).1,(A.good _ hv).2.1⟩
  have hn : x ∉ S.filter (G.Adj x) \ A.keep := by simp
  rw [Door.cuts,card_insert_of_notMem hn]
  have := card_sdiff_add_card_eq_card h
  rw [A.size] at this
  omega

private lemma Door.overlap (A : Door G S x y) {z : Fin n} (hz : z ∈ S)
    (xz : G.Adj x z) (yz : G.Adj y z) : z ∈ A.cuts :=
  mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hz,xz⟩,fun h => A.ind y A.has z h yz⟩)

private lemma Door.extend (A : Door G S x y) {I : Finset (Fin n)}
    (old : SafeSet G I) (ok : ∀ v ∈ I, v = y ∨ v ∈ S \ A.cuts) :
    SafeSet G (insert x I) := by
  have kept (v : Fin n) (hv : v ∈ I) (xv : G.Adj x v) : v ∈ A.keep := by
    rcases ok v hv with rfl | hs
    · exact A.has
    by_contra h
    exact (mem_sdiff.mp hs).2 (mem_insert_of_mem
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hs).1,xv⟩,h⟩))
  constructor
  · intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|aa <;> rcases mem_insert.mp hb with rfl|bb
    · exact (ab.ne rfl).elim
    · exact (A.good b (kept b bb ab)).2.2
    · obtain ⟨w,wb,wa⟩ := (A.good a (kept a aa ab.symm)).2.2
      exact ⟨w,wa,wb⟩
    · exact old.1 a aa b bb ab
  · intro a ha b hb d hd ab ad bd
    rcases mem_insert.mp ha with ax|aa
    · subst a
      have bb := (mem_insert.mp hb).resolve_left ab.ne.symm
      have dd := (mem_insert.mp hd).resolve_left ad.ne.symm
      exact A.ind b (kept b bb ab) d (kept d dd ad) bd
    rcases mem_insert.mp hb with bx|bb
    · subst b
      have dd := (mem_insert.mp hd).resolve_left bd.ne.symm
      exact A.ind a (kept a aa ab.symm) d (kept d dd bd) ad
    rcases mem_insert.mp hd with dx|dd
    · subst d
      exact A.ind a (kept a aa ad.symm) b (kept b bb bd.symm) ab
    exact old.2 a aa b bb d dd ab ad bd

/-- An uncolorable instance without a safe k-set gives a smaller such
instance at parameter k−2, losing at most 2k−9 vertices. -/
private lemma double_cut {k : ℕ} (four : G.CliqueFree 4) (bad : ¬ Painted G S)
    (no : ¬ Wins G S k) :
    ∃ R : Finset (Fin n), S.card + 9 ≤ R.card + 2*k ∧ ¬ Wins G R (k - 2) := by
  have deg (a : Fin n) : (S.filter (G.Adj a)).card < k := by
    by_contra! h
    apply no
    refine ⟨_,filter_subset _ _,⟨?_,?_⟩,h⟩
    · intro b hb c hc _
      exact ⟨a,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩
    · intro b hb c hc d hd
      exact no_four four (mem_filter.mp hb).2 (mem_filter.mp hc).2 (mem_filter.mp hd).2
  obtain ⟨U,us,⟨x,hx⟩,rich⟩ := minimal_bad bad
  obtain ⟨y,hy,common⟩ := common_three (rich x hx)
  obtain ⟨A⟩ := door_exists us (rich x hx) four hy
  have hx' : Active G U y x := by
    obtain ⟨z,za,zb⟩ := hy.2.2
    exact ⟨hx,hy.2.1.symm,z,zb,za⟩
  obtain ⟨B⟩ := door_exists us (rich y hy.1) four hx'
  let R := S \ (A.cuts ∪ B.cuts)
  refine ⟨R,?_,?_⟩
  · have overlap : 3 ≤ (A.cuts ∩ B.cuts).card := by
      apply common.trans
      apply card_le_card
      intro z hz
      obtain ⟨zu,xz,yz⟩ := mem_filter.mp hz
      exact mem_inter.mpr ⟨A.overlap (us zu) xz yz,B.overlap (us zu) yz xz⟩
    have hcap := card_union_add_card_inter A.cuts B.cuts
    have hl : S.card ≤ R.card + (A.cuts ∪ B.cuts).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro v hv
      by_cases h : v ∈ A.cuts ∪ B.cuts
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
    have da := A.deletion
    have db := B.deletion
    have ax := deg x
    have ay := deg y
    omega
  intro win
  obtain ⟨I,hI,hi,hsize⟩ := win
  have ok (v : Fin n) (hv : v ∈ I) : v ∈ S ∧ v ∉ A.cuts ∧ v ∉ B.cuts := by
    simpa only [R,mem_sdiff,mem_union,not_or] using hI hv
  have hj := B.extend hi (fun v hv => Or.inr (mem_sdiff.mpr ⟨(ok v hv).1,(ok v hv).2.2⟩))
  have hk := A.extend hj (by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (mem_sdiff.mpr ⟨(ok v hv).1,(ok v hv).2.1⟩))
  apply no
  refine ⟨insert x (insert y I), insert_subset (us hx)
    (insert_subset (us hy.1) (hI.trans sdiff_subset)), hk, ?_⟩
  have nox : x ∉ insert y I := fun h =>
    (ok x ((mem_insert.mp h).resolve_left hy.2.1.ne)).2.1 A.contains
  have noy : y ∉ I := fun h => (ok y h).2.2 B.contains
  rw [card_insert_of_notMem nox,card_insert_of_notMem noy]
  omega

open RamseyWeight151

/-- Keep one color and all lone edges. The retained graph is triangle-free,
and each of its independent sets in S is safe in the original graph. -/
private lemma painted_win (paint : Painted G S) (k : ℕ) (hk : k ≤ 17)
    (hn : limit k ≤ S.card) : Wins G S k := by
  obtain ⟨c,hc,ok⟩ := paint
  let J : SimpleGraph (Fin n) := {
    Adj a b := a ∈ S ∧ b ∈ S ∧ G.Adj a b ∧
      (c a b = true ∨ ¬ ∃ z, G.Adj z a ∧ G.Adj z b)
    symm := by
      constructor
      intro a b h
      refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
      rcases h.2.2.2 with col|lone
      · exact Or.inl ((hc b a).trans col)
      · right
        rintro ⟨z,zb,za⟩
        exact lone ⟨z,za,zb⟩
    loopless := ⟨fun _ h => h.2.2.1.ne rfl⟩ }
  have tri : J.CliqueFree 3 := by
    intro T ht
    obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := is3Clique_iff.mp ht
    have e := ab.2.2.1
    have f := ad.2.2.1
    have g := bd.2.2.1
    have l := ab.2.2.2.resolve_right (fun h => h ⟨d,f.symm,g.symm⟩)
    have m := ad.2.2.2.resolve_right (fun h => h ⟨b,e.symm,g⟩)
    have t := bd.2.2.2.resolve_right (fun h => h ⟨a,e,f⟩)
    exact ok a ab.1 b bd.1 d bd.2.1 e f g (l.trans t.symm) (m.trans t.symm)
  obtain ⟨I,hI,hi,sz⟩ := indep_at J S tri k hk hn
  refine ⟨I,hI,⟨?_,?_⟩,sz⟩
  · intro a ha b hb ab
    by_contra h
    exact hi ha hb ab.ne ⟨hI ha,hI hb,ab,Or.inr h⟩
  · have col (a) (ha : a ∈ I) (b) (hb : b ∈ I) (ab : G.Adj a b) : c a b = false := by
      exact Bool.eq_false_iff.mpr (fun e => hi ha hb ab.ne ⟨hI ha,hI hb,ab,Or.inl e⟩)
    intro a ha b hb d hd ab ad bd
    have t := col b hb d hd bd
    exact ok a (hI ha) b (hI hb) d (hI hd) ab ad bd
      ((col a ha b hb ab).trans t.symm) ((col a ha d hd ad).trans t.symm)

private theorem safe_bound (four : G.CliqueFree 4) (S : Finset (Fin n)) (k : ℕ)
    (hk : k ≤ 17) (hn : limit k ≤ S.card) : Wins G S k := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases zero : k = 0
    · subst k
      exact ⟨∅,empty_subset _,by simp [SafeSet]⟩
    by_cases color : Painted G S
    · exact painted_win color k hk hn
    by_contra no
    obtain ⟨R,hR,hbad⟩ := double_cut four color no
    have := limit_step hk
    exact hbad (ih (k - 2) (by omega) R (by omega) (by omega))

/-- A safe set contains no maximal clique of size at least two. This
reformulates the transversal observation of the order-121 reduction. -/
private lemma transversal_of_safe {I : Finset (Fin n)} (safe : SafeSet G I) :
    cliqueTransversalNumber G ≤ n - I.card := by
  have hit : G.IsCliqueTransversal Iᶜ := by
    intro K h
    by_contra hnone
    push Not at hnone
    have ks : K ⊆ I := fun v hv => by simpa using hnone v hv
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < K.card by have := h.2; omega)
    have ab := h.1.prop ha hb ne
    obtain ⟨z,za,zb⟩ := safe.1 a (ks ha) b (ks hb) ab
    have hn : z ∉ K := fun hz => safe.2 z (ks hz) a (ks ha) b (ks hb) za zb ab
    have adj (v) (hv : v ∈ K) : G.Adj z v := by
      by_cases av : a = v
      · exact av ▸ za
      by_cases bv : b = v
      · exact bv ▸ zb
      exact (safe.2 a (ks ha) b (ks hb) v (ks hv) ab
        (h.1.prop ha hv av) (h.1.prop hb hv bv)).elim
    have cl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert]
      exact h.1.prop.insert (fun v hv _ => adj v hv)
    exact hn (h.1.le_of_ge cl (subset_insert z K) (mem_insert_self _ _))
  refine Nat.sInf_le ⟨Iᶜ,hit,?_⟩
  rw [Finset.card_compl,Fintype.card_fin]

theorem transversal (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4) (k : ℕ)
    (hk : k ≤ 17) (hn : limit k ≤ n) : cliqueTransversalNumber G ≤ n - k := by
  obtain ⟨I,_,safe,sz⟩ := safe_bound four univ k hk (by simpa using hn)
  exact (transversal_of_safe safe).trans (Nat.sub_le_sub_left sz _)

end TwoAnchors151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n _ order G four _ _ _ _ _ _ _
  exact TwoAnchors151.transversal G four 17 (by decide) (by rw [order]; decide +kernel)
