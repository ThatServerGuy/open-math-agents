import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1

/-! A verifier for the six dominating vertices argument.
The nonedge tests use simple paths, as in @longvvy's MarkedExtension1.
Here the verifier also tests two-edge extensions to an unused vertex.
It computes all required short paths and reads only branching decisions.
-/

namespace DomSix
open SimpleGraph

def bit (i : ℕ) := 1 <<< i
def row (g i : ℕ) := (g >>> (32*i)) &&& 0xffffffff
def put (g i j : ℕ) := g ||| bit (32*i+j) ||| bit (32*j+i)
def cut (a b : ℕ) := a ^^^ (a &&& b)

/-- Choice of a bit index. All uses affecting soundness explicitly check membership. -/
def pick (m : ℕ) :=
  let low := m - (m &&& (m-1))
  let token := ((low * 0x077cb531) >>> 27) &&& 31
  (0x4a8ab3499a3c275bb77f412397d2de1e1dd17020 >>> (5*token)) &&& 31

def pack (p d : ℕ) :=
  if d = 1 ∨ d = 5 then p <<< 32 else if d = 2 ∨ d = 6 then p else 0

def fast (g : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0) (fun _ ih d seen m =>
    if Nat.beq m 0 then 0 else
      let j := pick m
      let b := bit j
      if Nat.beq (Nat.land m b) 0 then 0 else
      let w := Nat.lor seen b
      let p := cut (row g j) w
      let present := if Nat.beq (Nat.land d 3) 1 then Nat.shiftLeft p 32 else
        if Nat.beq (Nat.land d 3) 2 then p else 0
      let later := if Nat.ble 6 d then 0 else ih (Nat.add d 1) w p
      Nat.lor (Nat.lor present later) (ih d seen (Nat.xor m b))
)

def blocked (g x : ℕ) := fast g 32 1 (bit x) (row g x)

def enable (u j : ℕ) := if j < 6 then max u (j+1) else u

def spare (p : ℕ) :=
  let b := bit (pick p)
  b ||| bit (pick (cut p b))

def todo (n u g x : ℕ) :=
  let roots := (bit (u+1)-1) &&& 63
  let old := cut ((bit n-1) ^^^ 63 ||| roots) (bit x ||| spare (row g x))
  let old := if u < 6 then old ||| bit u else old
  let fresh := if x < 6 then bit x else roots
  cut (old ||| (fresh <<< 32)) (blocked g x)

def order (n k : ℕ) := if k < 32 then n else n+1
def label (k : ℕ) := if k < 32 then k else k-32
def add (n g x k : ℕ) := if k < 32 then put g x k else put (put g x n) n (k-32)
def Active (n u g x : ℕ) :=
  todo n (enable u x) g x

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_,_,_ => 0
  | f+1,n,u,g,x,h,w =>
    if h = 0 then w else
      let k := Nat.log2 h
      let y := w &&& 31
      let m := order n k
      let v := enable u (label k)
      let p := add n g x k
      if y < m ∧ m ≤ 32 then
        let z := check f m (enable v y) p y (Active m v p y) (w >>> 5)
        check f n u g x (cut h (bit k)) z
      else 0

def start (f n u g w : ℕ) :=
  let x := w &&& 31
  if x < n then check f n (enable u x) g x (Active n u g x) (w >>> 5) else 0

end DomSix

/- Valid partial embeddings and their extensions. -/
namespace DomSix
open SimpleGraph

theorem single (x y : ℕ) : (bit x).testBit y = true ↔ x = y := by
  simp [bit, Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

theorem testcut (a b i : ℕ) : (cut a b).testBit i = true ↔
    a.testBit i = true ∧ b.testBit i = false := by
  simp only [cut,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem testrow (g i j : ℕ) : (row g i).testBit j = true ↔
    j < 32 ∧ g.testBit (32*i+j) = true := by
  rw [row,Nat.testBit_and, Bool.and_eq_true,Nat.testBit_shiftRight]
  rw [show (0xffffffff : ℕ)=2^32-1 by decide,Nat.testBit_two_pow_sub_one]
  simp [and_comm]

def Hit (g i j : ℕ) := (row g i).testBit j = true

theorem placed {g i j x y : ℕ} (hi : i < 32) (hj : j < 32) :
    Hit (put g i j) x y ↔ Hit g x y ∨ x = i ∧ y = j ∨ x = j ∧ y = i := by
  simp only [Hit, testrow, put, Nat.testBit_or, Bool.or_eq_true, single]
  by_cases hy : y < 32
  · have e : ∀ a b : ℕ, b < 32 → (32*a+b = 32*x+y ↔ x = a ∧ y = b) := by
      intros; omega
    rw [e _ _ hj,e _ _ hi]
    simp [hy,or_assoc]
  · simp [hy,show y ≠ i by omega,show y ≠ j by omega]

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g : ℕ}

def Goal (G : SimpleGraph V) :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

structure State (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (n u g : ℕ) : Prop where
  lo : 6 ≤ n
  hi : n ≤ 32
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  deg : ∀ x, 3 ≤ G.degree x
  cover : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i)
  pos : ∀ i < 32, ∀ j, Hit g i j → i < n ∧ j < n ∧
    (i < 6 → i < u) ∧ (j < 6 → j < u) ∧ G.Adj (f i) (f j)
  avoid : ¬ Goal G

def Dead (n u g : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → False

theorem en (u x : ℕ) : u ≤ enable u x ∧ (x < 6 → x < enable u x) := by
  unfold enable; split <;> omega

theorem State.more (s : State G f n u g) (x : ℕ) :
    State G f n (enable u x) g := by
  refine {s with pos := ?_}
  intro i hi j h
  obtain ⟨a,b,c,d,e⟩ := s.pos _ hi _ h
  exact ⟨a,b,fun r => (c r).trans_le (en _ _).1,fun r => (d r).trans_le (en _ _).1,e⟩

theorem State.add (s : State G f n u g) {i j : ℕ} (a : i < n) (b : j < n)
    (c : i < 6 → i < u) (d : j < 6 → j < u) (e : G.Adj (f i) (f j)) :
    State G f n u (put g i j) := by
  refine {s with pos := ?_}
  intro x hx y h
  rw [placed (a.trans_le s.hi) (b.trans_le s.hi)] at h
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s.pos _ hx _ h
  · exact ⟨a,b,c,d,e⟩
  · exact ⟨b,a,d,c,e.symm⟩

theorem State.grow (s : State G f n u g) {v : V} (fresh : ∀ j < n, f j ≠ v)
    (room : n < 32) : State G (Function.update f n v) (n+1) u g := by
  have lo := s.lo
  refine ⟨by omega,by omega,?_,s.deg,?_,?_,s.avoid⟩
  · intro i hi j hj e
    by_cases h : i = n <;> by_cases k : j = n
    · exact h.trans k.symm
    · simp [h,Function.update_of_ne k] at e
      exact (fresh j (by omega) e.symm).elim
    · simp [k,Function.update_of_ne h] at e
      exact (fresh i (by omega) e).elim
    · rw [Function.update_of_ne h,Function.update_of_ne k] at e
      exact s.inj _ (by omega) _ (by omega) e
  · intro z
    obtain ⟨i,a,b⟩ := s.cover z
    exact ⟨i,a,by rwa [Function.update_of_ne (by omega : i ≠ n)]⟩
  · intro i hi j h
    obtain ⟨a,b,c,d,e⟩ := s.pos _ hi _ h
    exact ⟨by omega,by omega,c,d,by rwa [Function.update_of_ne a.ne, Function.update_of_ne b.ne]⟩

theorem State.rename (s : State G f n u g) {i j : ℕ} (a : i < 6) (b : j < 6)
    (c : u ≤ i) (d : u ≤ j) :
    State G (f ∘ Equiv.swap i j) n u g := by
  let σ := Equiv.swap i j
  have lo := s.lo
  have bound (x m : ℕ) (hm : 6 ≤ m) (hx : x < m) : σ x < m := by
    simp only [σ,Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨lo,s.hi,?_,s.deg,?_,?_,s.avoid⟩
  · intro x hx y hy e
    exact σ.injective (s.inj _ (bound _ _ lo hx) _ (bound _ _ lo hy) e)
  · intro z
    obtain ⟨x,hx,e⟩ := s.cover z
    exact ⟨σ x,bound _ _ le_rfl hx,by simpa [σ]⟩
  · intro x hx y h
    obtain ⟨l,m,p,q,t⟩ := s.pos _ hx _ h
    refine ⟨l,m,p,q,?_⟩
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by omega : x ≠ i)
      (by omega : x ≠ j),Equiv.swap_apply_of_ne_of_ne (by omega : y ≠ i) (by omega : y ≠ j)]
    exact t

end DomSix

/- Path scan equations. -/
namespace DomSix

theorem fast_step (g f d seen m : ℕ) (hd : 1 ≤ d) (dh : d ≤ 6) :
    fast g (f+1) d seen m =
    if m = 0 then 0 else if m.testBit (pick m) then
      let b := bit (pick m)
      let w := seen ||| b
      let p := cut (row g (pick m)) w
      let later := if 6 ≤ d then 0 else fast g f (d+1) w p
      pack p d ||| later ||| fast g f d seen (m ^^^ b)
    else 0 := by
  have matchbit : (Nat.beq (Nat.land m (bit (pick m))) 0 = true) ↔ ¬ m.testBit (pick m) = true := by
    rw [Nat.beq_eq]
    change m &&& bit (pick m) = 0 ↔ _
    constructor
    · intro h hm
      have := congrArg (fun a : ℕ => a.testBit (pick m)) h
      simp [bit,Nat.testBit_and,Nat.shiftLeft_eq,hm] at this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : i = pick m
      · subst i; simp [Nat.testBit_and,h]
      · simp [bit,Nat.testBit_and,Nat.shiftLeft_eq,Ne.symm e]
  have present (p : ℕ) : (if Nat.beq (Nat.land d 3) 1 then Nat.shiftLeft p 32
      else if Nat.beq (Nat.land d 3) 2 then p else 0) = pack p d := by
    interval_cases d <;> simp [pack]
  have step : fast g (f+1) d seen m =
      if Nat.beq m 0 then 0 else
      if Nat.beq (Nat.land m (bit (pick m))) 0 then 0 else
      let w := Nat.lor seen (bit (pick m))
      let p := cut (row g (pick m)) w
      let mark := if Nat.beq (Nat.land d 3) 1 then Nat.shiftLeft p 32 else
        if Nat.beq (Nat.land d 3) 2 then p else 0
      let later := if Nat.ble 6 d then 0 else fast g f (Nat.add d 1) w p
      Nat.lor (Nat.lor mark later) (fast g f d seen (Nat.xor m (bit (pick m)))) := by rfl
  rw [step]
  simp only [matchbit,present,ite_not]
  simp only [Nat.beq_eq,Nat.ble_eq]
  rfl

end DomSix

/- The path search can only exclude impossible extensions. -/
namespace DomSix
open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g : ℕ}

theorem State.ring (s : State G f n u g) (l : List V) (v : V)
    (head : l.head? = some v) (nd : l.Nodup) (adj : (l++[v]).IsChain G.Adj)
    (len : l.length = 4 ∨ l.length = 8 ∨ l.length = 16) : False := by
  obtain ⟨a,p,c,e⟩ := OMA.E64Domination.cycle_of_ring_list l v (by omega) nd head adj
  apply s.avoid
  rcases len with z|z|z
  · exact ⟨2,a,p,by decide,c,e.trans z⟩
  · exact ⟨3,a,p,by decide,c,e.trans z⟩
  · exact ⟨4,a,p,by decide,c,e.trans z⟩

/-- A way to close a path. Indices above 31 add an unseen vertex. -/
def Close (G : SimpleGraph V) (f : ℕ → V) (n x k : ℕ) :=
  if k < 32 then G.Adj (f x) (f k) else
    ∃ v, (∀ j < n, f j ≠ v) ∧ G.Adj (f x) v ∧ G.Adj v (f (k-32))

theorem testshift (p z : ℕ) : (p <<< 32).testBit z = true ↔
    32 ≤ z ∧ p.testBit (z-32) = true := by
  simp [Nat.testBit_shiftLeft]

structure Path (G : SimpleGraph V) (f : ℕ → V)
    (n x d seen : ℕ) (l : List V) : Prop where
  last : l.getLast? = some (f x)
  nd : l.Nodup
  adj : l.IsChain G.Adj
  size : l.length = d
  mem : ∀ v ∈ l, ∃ i < n, f i = v ∧ seen.testBit i = true

def Next (G : SimpleGraph V) (f : ℕ → V) (n seen m : ℕ) (l : List V) :=
  ∀ j, m.testBit j = true → j < n ∧ seen.testBit j = false ∧ (f j::l).IsChain G.Adj

variable {x d seen m : ℕ} {l : List V}

theorem Path.add (p : Path G f n x d seen l) (s : State G f n u g)
    (e : Next G f n seen m l) {j : ℕ} (hj : m.testBit j = true) :
    Path G f n x (d+1) (seen ||| bit j) (f j::l) ∧
      Next G f n (seen ||| bit j) (cut (row g j) (seen ||| bit j)) (f j::l) := by
  obtain ⟨jn,fr,ad⟩ := e j hj
  have nd : f j ∉ l := by
    intro h
    obtain ⟨k,hk,eq,hk'⟩ := p.mem _ h
    have t := s.inj _ hk _ jn eq
    subst k
    simp [fr] at hk'
  constructor
  · refine ⟨by have hv := p.last; cases l <;> simp_all only [List.getLast?_nil, reduceCtorEq, List.getLast?_cons_cons],List.nodup_cons.mpr ⟨nd,p.nd⟩,ad,by simp [p.size],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact ⟨j,jn,rfl,by simp [Nat.testBit_or,single]⟩
    · obtain ⟨k,hk,a,b⟩ := p.mem v h
      exact ⟨k,hk,a,by simp [Nat.testBit_or,b]⟩
  · intro i hi
    obtain ⟨a,b⟩ := (testcut _ _ _).mp hi
    obtain ⟨_,t,_,_,edge⟩ := s.pos _ (jn.trans_le s.hi) _ a
    exact ⟨t,b,List.isChain_cons_cons.mpr ⟨edge.symm,ad⟩⟩

theorem Path.finish (p : Path G f n x d seen l) (s : State G f n u g)
    {k : ℕ} (edge : Close G f n x k)
    (len : (k < 32 ∧ (d=4 ∨ d=8 ∨ d=16)) ∨ (32 ≤ k ∧ (d+1=4 ∨ d+1=8 ∨ d+1=16)))
    (head : l.head? = some (f (label k))) : False := by
  rcases len with ⟨a,b⟩|⟨a,b⟩
  · rw [label,if_pos a] at head
    rw [Close,if_pos a] at edge
    apply s.ring _ _ head p.nd (p.adj.append (by simp) ?_) (by rw [p.size]; exact b)
    simpa [p.last] using edge
  · rw [label,if_neg a.not_gt] at head
    rw [Close,if_neg a.not_gt] at edge
    obtain ⟨v,fresh,e,h⟩ := edge
    have nd : v ∉ l := by
      intro hv
      obtain ⟨j,hj,q,_⟩ := p.mem v hv
      exact fresh _ hj q
    apply s.ring (v::l) v rfl (List.nodup_cons.mpr ⟨nd,p.nd⟩) _ (by rw [List.length_cons,p.size]; exact b)
    rw [List.cons_append]
    apply List.isChain_cons.mpr
    refine ⟨by simpa [head],p.adj.append (by simp) ?_⟩
    simpa [p.last] using e


omit [Fintype V] [DecidableRel G.Adj] in
theorem next_small {j : ℕ} (e : Next G f n seen m l) (h : m.testBit j = true) :
    Next G f n seen (m ^^^ bit j) l := by
  intro i t
  rw [Nat.testBit_xor] at t
  by_cases ne : j=i
  · subst j
    rw [h,(single _ _).mpr rfl] at t
    contradiction
  have b : (bit j).testBit i = false := Bool.eq_false_iff.mpr (mt (single _ _).mp ne)
  simp only [b,Bool.xor_false] at t
  exact e _ t

theorem State.fast_sound (s : State G f n u g)
    {k : ℕ} (edge : Close G f n x k) (fuel : ℕ)
    (p : Path G f n x d seen l) (e : Next G f n seen m l)
    (hd : 1 ≤ d) (dh : d ≤ 6)
    (hit : (fast g fuel d seen m).testBit k = true) : False := by
  induction fuel generalizing d seen m l with
  | zero => change Nat.testBit 0 k = true at hit; simp at hit
  | succ f' ih =>
    rw [fast_step _ _ _ _ _ hd dh] at hit
    split at hit
    · simp at hit
    split at hit
    · rename_i hj
      obtain ⟨p',e'⟩ := p.add s e hj
      simp only [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with (a|a)|a
      · unfold pack at a
        split at a
        · rename_i size
          obtain ⟨le,z⟩ := (testshift _ _).mp a
          obtain ⟨p'',_⟩ := p'.add s e' z
          exact p''.finish s edge (.inr ⟨le,by omega⟩) (by rw [label,if_neg le.not_gt];rfl)
        split at a
        · rename_i size
          obtain ⟨p'',_⟩ := p'.add s e' a
          have lt := ((e' k a).1.trans_le s.hi)
          exact p''.finish s edge (.inl ⟨lt,by omega⟩) (by rw [label,if_pos lt];rfl)
        · simp at a
      · split at a
        · simp at a
        exact ih p' e' (by omega) (by omega) a
      · exact ih p (next_small e hj) hd dh a
    · simp at hit

theorem State.no_block (s : State G f n u g) (hx : x < n)
    {k : ℕ} (edge : Close G f n x k) : (blocked g x).testBit k = false := by
  apply Bool.eq_false_iff.mpr
  have p : Path G f n x 1 (bit x) [f x] :=
    ⟨rfl,by simp,by simp,rfl,by
      intro v hv; exact ⟨x,hx,(List.mem_singleton.mp hv).symm,(single _ _).mpr rfl⟩⟩
  refine s.fast_sound edge 32 p ?_ le_rfl (by decide)
  intro j h
  obtain ⟨_,jn,_,_,e⟩ := s.pos _ (hx.trans_le s.hi) _ h
  have ne : x ≠ j := fun eq => e.ne (congrArg f eq)
  exact ⟨jn,Bool.eq_false_iff.mpr (mt (single _ _).mp ne),List.isChain_pair.mpr e.symm⟩

end DomSix

/- Coverage of possible next vertices by the mask of branches. -/
namespace DomSix
open SimpleGraph Finset

def Closed (n u g x h : ℕ) :=
  ∀ k, h.testBit k = true → order n k ≤ 32 ∧
    Dead (order n k) (enable u (label k)) (add n g x k)

lemma below (i n : ℕ) : (bit n - 1).testBit i = true ↔ i < n := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

lemma rootbit (i : ℕ) : (63 : ℕ).testBit i = true ↔ i < 6 := below i 6

lemma oldbit {n u i : ℕ} (le : i < n) (lt : i < 6 → i ≤ u) :
    ((bit n - 1) ^^^ 63 ||| ((bit (u+1)-1) &&& 63)).testBit i = true := by
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,
    Nat.testBit_and,Bool.and_eq_true,(below _ _).mpr le]
  by_cases e : i < 6
  · exact Or.inr ⟨(below _ _).mpr (by omega),(rootbit _).mpr e⟩
  · left
    rw [Bool.eq_false_iff.mpr (mt (rootbit i).mp e)]
    rfl

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x : ℕ}

lemma State.old (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Closed n u g x (todo n u g x))
    {i : ℕ} (le : i < n) (lt : i < 6 → i ≤ u)
    (e : G.Adj (f x) (f i)) (free : (spare (row g x)).testBit i = false ∨ (i = u ∧ u < 6)) :
    False := by
  have ld := le.trans_le s.hi
  have rel : Close G f n x i := by rwa [Close,if_pos ld]
  have q : (todo n u g x).testBit i = true := by
    unfold todo
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_block xn rel⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    left
    rcases free with h|⟨rfl,lt⟩
    · have ne : x ≠ i := fun eq => e.ne (congrArg f eq)
      have ok := (testcut _ (bit x ||| spare (row g x)) i).mpr
        ⟨oldbit le lt,by rw [Nat.testBit_or,h,Bool.eq_false_iff.mpr (mt (single x i).mp ne)];rfl⟩
      split
      · rw [Nat.testBit_or,Bool.or_eq_true]; exact Or.inl ok
      · exact ok
    · simp [lt,Nat.testBit_or,single]
  obtain ⟨_,dead⟩ := closed _ q
  rw [order,label,DomSix.add,if_pos ld,if_pos ld,if_pos ld] at dead
  exact dead G f ((s.more i).add xn le (fun p => (xa p).trans_le (en _ _).1) (en _ _).2 e)

lemma State.fresh (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Closed n u g x (todo n u g x))
    {v : V} (fresh : ∀ i < n, f i ≠ v) (e : G.Adj (f x) v)
    {i : ℕ} (root : i < 6) (available : i ≤ u) (via : G.Adj v (f i))
    (self : x < 6 → i = x) : False := by
  have req : Close G f n x (i+32) := by
    rw [Close,if_neg (by omega),Nat.add_sub_cancel]
    exact ⟨v,fresh,e,via⟩
  have q : (todo n u g x).testBit (i+32) = true := by
    unfold todo
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_block xn req⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    rw [testshift,Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    split
    · exact (single _ _).mpr (self (by assumption)).symm
    · rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(below _ _).mpr (by omega),(rootbit _).mpr root⟩
  obtain ⟨room,dead⟩ := closed _ q
  have k : ¬ i+32 < 32 := by omega
  simp only [order,label,DomSix.add,if_neg k,Nat.add_sub_cancel] at room dead
  have le := s.lo
  let t := (s.more i).grow fresh (by omega)
  have a : G.Adj (Function.update f n v x) (Function.update f n v n) := by
    simpa [Function.update_of_ne xn.ne]
  have b : G.Adj (Function.update f n v n) (Function.update f n v i) := by
    simpa [Function.update_of_ne (show i ≠ n by omega)]
  exact dead G _ ((t.add (i:=x) (j:=n) (by omega) (by omega)
    (fun h => (xa h).trans_le (en _ _).1) (by omega) a).add
    (i:=n) (j:=i) (by omega) (by omega) (by omega) (en _ _).2 b)

lemma State.next (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Closed n u g x (todo n u g x)) : False := by
  classical
  let a := pick (row g x)
  let b := pick (cut (row g x) (bit a))
  have ex : ∃ v, G.Adj (f x) v ∧ v ≠ f a ∧ v ≠ f b := by
    by_contra! bad
    have sub : G.neighborFinset (f x) ⊆ {f a,f b} := by
      intro y hy
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (bad y (G.mem_neighborFinset _ _ |>.mp hy))
    have le := card_le_card sub
    have d := s.deg (f x)
    rw [G.card_neighborFinset_eq_degree] at le
    have := card_insert_le (f a) ({f b} : Finset V)
    simp only [card_singleton] at this
    omega
  obtain ⟨v,e,ne,nf⟩ := ex
  have lo := s.lo
  by_cases old : ∃ i < n, f i = v
  · obtain ⟨i,le,rfl⟩ := old
    by_cases idle : i < 6 ∧ u ≤ i
    · have un : u < 6 := by omega
      have fix : Equiv.swap u i x = x :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      apply (s.rename un idle.1 le_rfl idle.2).old xn xa closed (i:=u)
        (by omega) (by omega) _ (Or.inr ⟨rfl,un⟩)
      simpa [fix]
    · apply s.old xn xa closed le (by omega) e
      left
      apply Bool.eq_false_iff.mpr
      change ¬ (bit a ||| bit b).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true,single,single]
      rintro (rfl|rfl)
      · exact ne rfl
      · exact nf rfl
  push Not at old
  by_cases xr : x < 6
  · exact s.fresh xn xa closed old e xr (xa xr).le e.symm (fun _ => rfl)
  obtain ⟨i,root,k⟩ := s.cover v
  have via := k.resolve_left (Ne.symm (old i (by omega)))
  by_cases idle : u ≤ i
  · have un : u < 6 := by omega
    have fix : Equiv.swap u i x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    refine (s.rename un root le_rfl idle).fresh xn xa closed (v:=v) ?_
      (by simpa [fix]) un le_rfl (by simpa) (fun h => (xr h).elim)
    intro j hj
    apply old
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  exact s.fresh xn xa closed old e root (by omega) via (fun h => (xr h).elim)

end DomSix

/- Correctness of the stream of choices. -/
namespace DomSix
open SimpleGraph

lemma visit {n u g x : ℕ} (xn : x < n)
    (kids : Closed n (enable u x) g x (Active n u g x)) : Dead n u g := by
  intro V _ G _ f s
  exact (s.more x).next xn (en _ _).2 kids

lemma done_zero (n u g x : ℕ) : Closed n u g x 0 := by
  intro k h
  simp at h

lemma gather {n u g x m k : ℕ} (room : order n k ≤ 32)
    (child : Dead (order n k) (enable u (label k)) (add n g x k))
    (rest : Closed n u g x (cut m (bit k))) : Closed n u g x m := by
  intro j h
  by_cases e : k = j
  · subst j; exact ⟨room,child⟩
  exact rest j ((testcut _ _ _).mpr ⟨h,Bool.eq_false_iff.mpr (mt (single _ _).mp e)⟩)

theorem verify {fuel n u g x m w : ℕ} (ok : 0 < check fuel n u g x m w) :
    0 < w ∧ Closed n u g x m := by
  induction fuel generalizing n u g x m w with
  | zero => simp [check] at ok
  | succ f ih =>
    rw [check] at ok
    split at ok
    · rename_i h
      subst m
      exact ⟨ok,done_zero _ _ _ _⟩
    simp only at ok
    split at ok
    · rename_i h
      obtain ⟨pass,rest⟩ := ih ok
      obtain ⟨pos,kids⟩ := ih pass
      have p : 0 < w := by
        by_contra! bad
        simp [Nat.eq_zero_of_le_zero bad] at pos
      exact ⟨p,gather h.2 (visit h.1 kids) rest⟩
    · simp at ok

theorem sound {fuel n u g w : ℕ} (ok : 0 < start fuel n u g w) : Dead n u g := by
  simp only [start] at ok
  split at ok
  · rename_i lt
    exact visit lt (verify ok).2
  · simp at ok

lemma close {n u g x m : ℕ} (e : m = 0) : Closed n u g x m := by
  subst m; exact done_zero _ _ _ _

end DomSix

/- Simultaneous propagation of all possible last three steps. -/
namespace DomSix

def shl (m d : ℕ) := m ||| (m <<< d)
def shr (m d : ℕ) := m ||| (m >>> d)
def spreadLeft (m : ℕ) :=
  shl (shl (shl (shl (shl m 32) 64) 128) 256) 512
def spreadRight (m d : ℕ) :=
  shr (shr (shr (shr (shr m d) (2*d)) (4*d)) (8*d)) (16*d)
def spread (g m : ℕ) :=
  let a := g &&& spreadLeft m
  let b := spreadRight a 1 &&& spreadLeft 1
  spreadRight b 31 &&& 0xffffffff

lemma fold_left {m p d : ℕ}
    (h : ∀ z, p.testBit z = true → ∃ k < d, ∃ i, m.testBit i = true ∧ z = i+32*k)
    (z : ℕ) (t : (shl p (d*32)).testBit z = true) :
    ∃ k < d+d, ∃ i, m.testBit i = true ∧ z = i+32*k := by
  simp only [shl,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at t
  rcases t with a|⟨a,b⟩
  · obtain ⟨k,lt,i,b,e⟩ := h _ a
    exact ⟨k,by omega,i,b,e⟩
  · obtain ⟨k,lt,i,b,e⟩ := h _ b
    exact ⟨k+d,by omega,i,b,by omega⟩

theorem spread_left {m z : ℕ} (h : (spreadLeft m).testBit z = true) :
    ∃ k < 32, ∃ i, m.testBit i = true ∧ z = i+32*k := by
  have h0 (a : ℕ) (e : m.testBit a = true) : ∃ k < 1, ∃ i, m.testBit i = true ∧ a = i+32*k :=
    ⟨0,by decide,a,e,by simp⟩
  exact fold_left (fold_left (fold_left (fold_left (fold_left h0)))) z h

lemma fold_right {m p d s : ℕ}
    (h : ∀ z, p.testBit z = true → ∃ k < d, m.testBit (z+k*s) = true)
    (z : ℕ) (t : (shr p (d*s)).testBit z = true) :
    ∃ k < d+d, m.testBit (z+k*s) = true := by
  simp only [shr,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at t
  rcases t with a|a
  · obtain ⟨k,lt,b⟩ := h _ a
    exact ⟨k,by omega,b⟩
  · obtain ⟨k,lt,b⟩ := h _ a
    exact ⟨d+k,by omega,by rw [add_mul];convert b using 2;omega⟩

theorem spread_right {m z s : ℕ} (h : (spreadRight m s).testBit z = true) :
    ∃ k < 32, m.testBit (z+k*s) = true := by
  have h0 (a : ℕ) (e : m.testBit a = true) : ∃ k < 1, m.testBit (a+k*s) = true :=
    ⟨0,by decide,by simpa⟩
  have q := fold_right (fold_right (fold_right (fold_right (fold_right h0)))) z
  rw [one_mul] at q
  exact q h

theorem spread_hit {g m z : ℕ} (small : ∀ j, m.testBit j = true → j < 32)
    (t : (spread g m).testBit z = true) :
    z < 32 ∧ ∃ i, m.testBit i = true ∧ Hit g z i := by
  unfold spread at t
  rw [Nat.testBit_and,Bool.and_eq_true] at t
  obtain ⟨h,b⟩ := t
  have z32 : z < 32 := (below z 32).mp b
  obtain ⟨k,lt,h⟩ := spread_right h
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨j,jl,i,q,e⟩ := spread_left h.2
  rw [show (1:ℕ) = bit 0 by rfl,single] at q
  have eq : z + k*31 = 32*z := by omega
  obtain ⟨l,ll,h⟩ := spread_right h.1
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨k',_,x,b,eb⟩ := spread_left h.2
  have sl := small x b
  exact ⟨z32,x,b,(testrow _ _ _).mpr ⟨sl,by rw [show 32*z+x=z+k*31+l*1 by omega];exact h.1⟩⟩

end DomSix

/- The last three steps of the search can be checked in parallel. -/
namespace DomSix
open SimpleGraph

def reach (g seen m : ℕ) :=
  let p := cut (spread g m) seen
  let q := cut (spread g p) (seen ||| m)
  (p <<< 32) ||| q

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x d seen m k : ℕ} {l : List V}

theorem Path.more (p : Path G f n x d seen l) (s : State G f n u g)
    (e : Next G f n seen m l) {j z : ℕ} (hj : m.testBit j = true)
    (hz : z < 32) (ne : seen.testBit z = false) (a : Hit g z j) :
    Path G f n x (d+1) (seen ||| bit j) (f j::l) ∧
    Next G f n (seen ||| bit j) (bit z) (f j::l) := by
  refine ⟨(p.add s e hj).1,?_⟩
  intro i hi
  rw [single] at hi
  subst i
  obtain ⟨zn,_,_,_,edge⟩ := s.pos _ hz _ a
  have dj : j ≠ z := fun eq => edge.ne (congrArg f eq.symm)
  exact ⟨zn,by rw [Nat.testBit_or,ne,Bool.eq_false_iff.mpr (mt (single j z).mp dj)];rfl,
    List.isChain_cons_cons.mpr ⟨edge,(e _ hj).2.2⟩⟩

theorem Path.two (p : Path G f n x d seen l) (s : State G f n u g)
    (e : Next G f n seen m l) {z : ℕ}
    (hz : (cut (spread g m) seen).testBit z = true) :
    ∃ j, m.testBit j = true ∧ Path G f n x (d+2) ((seen ||| bit j) ||| bit z) (f z::f j::l) := by
  obtain ⟨h,b⟩ := (testcut _ _ _).mp hz
  obtain ⟨zn,j,hj,a⟩ := spread_hit (fun _ h => (e _ h).1.trans_le s.hi) h
  obtain ⟨p',e'⟩ := p.more s e hj zn b a
  exact ⟨j,hj,(p'.add s e' ((single _ _).mpr rfl)).1⟩

theorem State.reached (s : State G f n u g) (edge : Close G f n x k)
    (p : Path G f n x d seen l) (e : Next G f n seen m l)
    (len : d = 1 ∨ d = 5) (hit : (reach g seen m).testBit k = true) : False := by
  unfold reach at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with a|a
  · obtain ⟨le,ha⟩ := (testshift _ _).mp a
    obtain ⟨j,_,p'⟩ := p.two s e ha
    exact p'.finish s edge (.inr ⟨le,by omega⟩) (by rw [label,if_neg le.not_gt];rfl)
  obtain ⟨hk,fre⟩ := (testcut _ _ _).mp a
  have small : ∀ z, (cut (spread g m) seen).testBit z = true → z < 32 := by
    intro z h
    exact (spread_hit (fun _ h => (e _ h).1.trans_le s.hi) ((testcut _ _ _).mp h).1).1
  obtain ⟨kn,z,hz,adj⟩ := spread_hit small hk
  obtain ⟨j,hj,p'⟩ := p.two s e hz
  obtain ⟨idx,_,_,_,edge'⟩ := s.pos _ kn _ adj
  have q : Next G f n ((seen ||| bit j) ||| bit z) (bit k) (f z::f j::l) := by
    intro t ht
    rw [single] at ht
    subst t
    refine ⟨idx,?_,List.isChain_cons_cons.mpr ⟨edge',p'.adj⟩⟩
    have nz : z ≠ k := fun eq => edge'.ne (congrArg f eq.symm)
    have nj : j ≠ k := by
      intro eq
      subst k
      simp [Nat.testBit_or,hj] at fre
    have fr : seen.testBit k = false := by
      rw [Nat.testBit_or] at fre
      cases t : seen.testBit k <;> simp [t] at fre ⊢
    rw [Nat.testBit_or,Nat.testBit_or,fr,Bool.eq_false_iff.mpr (mt (single z k).mp nz),
      Bool.eq_false_iff.mpr (mt (single j k).mp nj)]
    rfl
  exact (p'.add s q ((single _ _).mpr rfl)).1.finish s edge
    (.inl ⟨kn,by omega⟩) (by rw [label,if_pos kn];rfl)

end DomSix

/- A shorter traversal using parallel final steps. -/
namespace DomSix
open SimpleGraph

def run (g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 0) (fun _ ih d seen m =>
    if Nat.beq m 0 then 0 else
    if Nat.beq d 0 then reach g seen m else
    let j := pick m
    let b := bit j
    if Nat.beq (Nat.land m b) 0 then 0 else
    let w := Nat.lor seen b
    let p := cut (row g j) w
    Nat.lor (ih (Nat.sub d 1) w p) (ih d seen (Nat.xor m b)))

def forbid (g x : ℕ) :=
  Nat.lor (reach g (bit x) (row g x)) (run g 32 4 (bit x) (row g x))

lemma run_step (g f d seen m : ℕ) :
    run g (f+1) d seen m =
    if m = 0 then 0 else if d = 0 then reach g seen m else
    if m.testBit (pick m) then
      let w := seen ||| bit (pick m)
      let p := cut (row g (pick m)) w
      run g f (d-1) w p ||| run g f d seen (m ^^^ bit (pick m))
    else 0 := by
  have matchbit : (Nat.beq (Nat.land m (bit (pick m))) 0 = true) ↔ ¬ m.testBit (pick m) = true := by
    rw [Nat.beq_eq]
    change m &&& bit (pick m) = 0 ↔ _
    constructor
    · intro h hm
      have := congrArg (fun a : ℕ => a.testBit (pick m)) h
      simp [bit,Nat.testBit_and,Nat.shiftLeft_eq,hm] at this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : i = pick m
      · subst i; simp [Nat.testBit_and,h]
      · simp [bit,Nat.testBit_and,Nat.shiftLeft_eq,Ne.symm e]
  have step : run g (f+1) d seen m =
      if Nat.beq m 0 then 0 else
      if Nat.beq d 0 then reach g seen m else
      if Nat.beq (Nat.land m (bit (pick m))) 0 then 0 else
      let w := Nat.lor seen (bit (pick m))
      let p := cut (row g (pick m)) w
      Nat.lor (run g f (Nat.sub d 1) w p) (run g f d seen (Nat.xor m (bit (pick m)))) := by rfl
  rw [step]
  simp only [matchbit,ite_not]
  simp only [Nat.beq_eq]
  rfl

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x d seen m k : ℕ} {l : List V}

theorem State.run_sound (s : State G f n u g)
    (edge : Close G f n x k) (fuel a : ℕ)
    (p : Path G f n x d seen l) (e : Next G f n seen m l)
    (hd : d+a=5)
    (hit : (run g fuel a seen m).testBit k = true) : False := by
  induction fuel generalizing d seen m l a with
  | zero => change Nat.testBit 0 k = true at hit; simp at hit
  | succ f' ih =>
    rw [run_step] at hit
    split at hit
    · simp at hit
    split at hit
    · exact s.reached edge p e (by omega) hit
    split at hit
    · rename_i hj
      obtain ⟨p',e'⟩ := p.add s e hj
      rw [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with b|b
      · exact ih (a-1) p' e' (by omega) b
      · exact ih _ p (next_small e hj) hd b
    · simp at hit

theorem State.no_forbid (s : State G f n u g) (hx : x < n)
    (edge : Close G f n x k) : (forbid g x).testBit k = false := by
  apply Bool.eq_false_iff.mpr
  have p : Path G f n x 1 (bit x) [f x] :=
    ⟨rfl,by simp,by simp,rfl,by
      intro v hv; exact ⟨x,hx,(List.mem_singleton.mp hv).symm,(single _ _).mpr rfl⟩⟩
  have ne : Next G f n (bit x) (row g x) [f x] := by
    intro j h
    obtain ⟨_,jn,_,_,e⟩ := s.pos _ (hx.trans_le s.hi) _ h
    have ne : x ≠ j := fun eq => e.ne (congrArg f eq)
    exact ⟨jn,Bool.eq_false_iff.mpr (mt (single _ _).mp ne),List.isChain_pair.mpr e.symm⟩
  intro hit
  change ((reach g (bit x) (row g x)) ||| (run g 32 4 (bit x) (row g x))).testBit k = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (s.reached edge p ne (Or.inl rfl)) (s.run_sound edge 32 4 p ne rfl)

end DomSix

/- Branch on the first possible extra neighbour, retaining the
failed choices when querying the same vertex again. -/
namespace DomSix

open SimpleGraph Finset

def Alias (u i j : ℕ) := i = j ∨ u ≤ i ∧ i < 6 ∧ u ≤ j ∧ j < 6

def Missing {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n u x b : ℕ) :=
  ∀ i < n, ∀ j < n, Alias u i j → b.testBit i = true → ¬ G.Adj (f x) (f j)

def Invalid (n u g x b : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → Missing G f n u x b → False

def Rule (n u g x b k : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → x < n → (x < 6 → x < u) → Missing G f n u x b →
    label k < n → Close G f n x k → False

def Rules (n u g x b m : ℕ) := ∀ k, m.testBit k = true → Rule n u g x b k

def keep (n x y b : ℕ) := if x = y then b &&& (bit n - 1) else 0

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x b k m y : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.rename (h : Missing G f n u x b) {i j : ℕ}
    (lo : 6 ≤ n) (a : i < 6) (c : j < 6) (d : u ≤ i) (e : u ≤ j)
    (active : x < 6 → x < u) : Missing G (f ∘ Equiv.swap i j) n u x b := by
  intro z zn w wn al t
  have fix : Equiv.swap i j x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [Function.comp_apply,fix]
  refine h z zn _ ?_ ?_ t
  · simp only [Equiv.swap_apply_def];split_ifs <;> omega
  · unfold Alias at *
    simp only [Equiv.swap_apply_def];split_ifs <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.extend (h : Missing G f n u x b) (lo : 6 ≤ n) (xn : x < n)
    {v : ℕ} (uv : u ≤ v) {p : ℕ} {q : ℕ → V}
    (eq : ∀ i < n, q i = f i) : Missing G q p v y (keep n x y b) := by
  intro i _ j _ al t
  unfold keep at t
  split at t
  · rename_i hxy
    subst y
    rw [Nat.testBit_and,Bool.and_eq_true,below] at t
    unfold Alias at al
    have jn : j < n := by omega
    rw [eq _ xn,eq _ jn]
    exact h i t.2 j jn (by unfold Alias; omega) t.1
  · simp at t

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.enable (h : Missing G f n u x b) (lo : u ≤ k) : Missing G f n k x b :=
  fun i hi j hj a t => h _ hi _ hj (by unfold Alias at *;omega) t

lemma rule (room : order n k ≤ 32)
    (child : Invalid (order n k) (enable u (label k)) (add n g x k) y (keep n x y b)) :
    Rule n u g x b k := by
  intro V _ G _ f s xn active miss kn e
  have lo := s.lo
  by_cases old : k < 32
  · simp only [order,label,add,Close,if_pos old] at child kn e
    exact child G f ((s.more k).add xn kn (fun h => (active h).trans_le (en _ _).1)
      (en _ _).2 e) (miss.extend lo xn (en _ _).1 fun _ _ => rfl)
  simp only [order,label,add,Close,if_neg old] at child room kn e
  obtain ⟨v,fresh,ed,via⟩ := e
  let t := (s.more (k-32)).grow fresh (by omega)
  have a : G.Adj (Function.update f n v x) (Function.update f n v n) := by
    simpa [Function.update_of_ne xn.ne]
  have c : G.Adj (Function.update f n v n) (Function.update f n v (k-32)) := by
    simpa [Function.update_of_ne kn.ne]
  exact child G _ ((t.add (i:=x) (j:=n) (by omega) (by omega)
    (fun h => (active h).trans_le (en _ _).1) (by omega) a).add
    (i:=n) (j:=k-32) (by omega) (by omega) (by omega) (en _ _).2 c)
    (miss.extend lo xn (en _ _).1 (fun _ h => Function.update_of_ne h.ne _ _))

lemma combine (first : Rule n u g x b k)
    (rest : Rules n u g x (b ||| bit k) (cut m (bit k))) : Rules n u g x b m := by
  intro j t V _ G _ f s xn xa miss jn e
  by_cases eq : k = j
  · subst j; exact first G f s xn xa miss jn e
  have lo := s.lo
  apply rest j ((testcut _ _ _).mpr ⟨t,Bool.eq_false_iff.mpr (mt (single _ _).mp eq)⟩)
    G f s xn xa _ jn e
  intro a an z zn al h edge
  rw [Nat.testBit_or,Bool.or_eq_true,single] at h
  rcases h with h|rfl
  · exact miss a an z zn al h edge
  have lt := an.trans_le s.hi
  rcases al with same|⟨uk,kr,uz,zr⟩
  · subst z
    exact first G f s xn xa miss (by rwa [label,if_pos lt]) (by rwa [Close,if_pos lt])
  let p := s.rename kr zr uk uz
  have fix : Equiv.swap k z x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  apply first G _ p xn xa (miss.rename lo kr zr uk uz xa) (by rwa [label,if_pos lt])
  simpa [Close,lt,fix] using edge

end DomSix

/- Eligible choices for the search with ordered branches. -/
namespace DomSix
open SimpleGraph Finset

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x b₀ : ℕ}

def poss (n u g x : ℕ) :=
  let roots := (bit (u+1)-1) &&& 63
  let old := cut ((bit n-1) ^^^ 63 ||| roots) (bit x ||| spare (row g x))
  let old := if u < 6 then old ||| bit u else old
  let fresh := if x < 6 then bit x else roots
  cut (old ||| (fresh <<< 32)) (forbid g x)

def options (n u g x b : ℕ) := cut (poss n u g x) (b &&& 0xffffffff)

lemma State.earlier (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Rules n u g x b₀ (options n u g x b₀)) (miss : Missing G f n u x b₀)
    {i : ℕ} (le : i < n) (lt : i < 6 → i ≤ u)
    (e : G.Adj (f x) (f i)) (free : (spare (row g x)).testBit i = false ∨ (i = u ∧ u < 6)) :
    False := by
  have ld := le.trans_le s.hi
  have rel : Close G f n x i := by rwa [Close,if_pos ld]
  have q : (poss n u g x).testBit i = true := by
    unfold poss
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_forbid xn rel⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    left
    rcases free with h|⟨rfl,lt⟩
    · have ne : x ≠ i := fun eq => e.ne (congrArg f eq)
      have ok := (testcut _ (bit x ||| spare (row g x)) i).mpr
        ⟨oldbit le lt,by rw [Nat.testBit_or,h,Bool.eq_false_iff.mpr (mt (single x i).mp ne)];rfl⟩
      split
      · rw [Nat.testBit_or,Bool.or_eq_true]; exact Or.inl ok
      · exact ok
    · simp [lt,Nat.testBit_or,single]

  have ok : (b₀ &&& 0xffffffff).testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro h;rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact miss i le i le (Or.inl rfl) h.1 e
  exact closed _ ((testcut _ _ _).mpr ⟨q,ok⟩) G f s xn xa miss (by rwa [label,if_pos ld]) rel

lemma State.later (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Rules n u g x b₀ (options n u g x b₀)) (miss : Missing G f n u x b₀)
    {v : V} (fresh : ∀ i < n, f i ≠ v) (e : G.Adj (f x) v)
    {i : ℕ} (root : i < 6) (available : i ≤ u) (via : G.Adj v (f i))
    (self : x < 6 → i = x) : False := by
  have req : Close G f n x (i+32) := by
    rw [Close,if_neg (by omega),Nat.add_sub_cancel]
    exact ⟨v,fresh,e,via⟩
  have q : (poss n u g x).testBit (i+32) = true := by
    unfold poss
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_forbid xn req⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    rw [testshift,Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    split
    · exact (single _ _).mpr (self (by assumption)).symm
    · rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(below _ _).mpr (by omega),(rootbit _).mpr root⟩

  have ok : (b₀ &&& 0xffffffff).testBit (i+32) = false := by
    apply Bool.eq_false_iff.mpr
    intro h;rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact (by have := (below (i+32) 32).mp h.2;omega)
  exact closed _ ((testcut _ _ _).mpr ⟨q,ok⟩) G f s xn xa miss
    (by rw [label,if_neg (by omega),Nat.add_sub_cancel];have := s.lo;omega) req

lemma State.choose (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Rules n u g x b₀ (options n u g x b₀)) (miss : Missing G f n u x b₀) : False := by
  classical
  let a := pick (row g x)
  let b := pick (cut (row g x) (bit a))
  have ex : ∃ v, G.Adj (f x) v ∧ v ≠ f a ∧ v ≠ f b := by
    by_contra! bad
    have sub : G.neighborFinset (f x) ⊆ {f a,f b} := by
      intro y hy
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (bad y (G.mem_neighborFinset _ _ |>.mp hy))
    have le := card_le_card sub
    have d := s.deg (f x)
    rw [G.card_neighborFinset_eq_degree] at le
    have := card_insert_le (f a) ({f b} : Finset V)
    simp only [card_singleton] at this
    omega
  obtain ⟨v,e,ne,nf⟩ := ex
  have lo := s.lo
  by_cases old : ∃ i < n, f i = v
  · obtain ⟨i,le,rfl⟩ := old
    by_cases idle : i < 6 ∧ u ≤ i
    · have un : u < 6 := by omega
      have fix : Equiv.swap u i x = x :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      apply (s.rename un idle.1 le_rfl idle.2).earlier xn xa closed (miss.rename lo un idle.1 le_rfl idle.2 xa) (i:=u)
        (by omega) (by omega) _ (Or.inr ⟨rfl,un⟩)
      simpa [fix]
    · apply s.earlier xn xa closed miss le (by omega) e
      left
      apply Bool.eq_false_iff.mpr
      change ¬ (bit a ||| bit b).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true,single,single]
      rintro (rfl|rfl)
      · exact ne rfl
      · exact nf rfl
  push Not at old
  by_cases xr : x < 6
  · exact s.later xn xa closed miss old e xr (xa xr).le e.symm (fun _ => rfl)
  obtain ⟨i,root,k⟩ := s.cover v
  have via := k.resolve_left (Ne.symm (old i (by omega)))
  by_cases idle : u ≤ i
  · have un : u < 6 := by omega
    have fix : Equiv.swap u i x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    refine (s.rename un root le_rfl idle).later xn xa closed (miss.rename lo un root le_rfl idle xa) (v:=v) ?_
      (by simpa [fix]) un le_rfl (by simpa) (fun h => (xr h).elim)
    intro j hj
    apply old
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  exact s.later xn xa closed miss old e root (by omega) via (fun h => (xr h).elim)

theorem branch {b : ℕ} (xn : x < n)
    (all : Rules n (enable u x) g x b (options n (enable u x) g x b)) : Invalid n u g x b := by
  intro V _ G _ f s miss
  exact (s.more x).choose xn (en _ _).2 all (miss.enable (en _ _).1)

theorem all_zero {x : ℕ} (empty : Invalid n u g x 0) : Dead n u g := by
  intro V _ G _ f s
  exact empty G f s (by intro i _ j _ _ h; simp at h)

end DomSix

/- Stream checker for ordered branches. -/
namespace DomSix

def first (m : ℕ) :=
  if m &&& 0xffffffff = 0 then 32 + pick (m >>> 32) else pick m

def readNode (n w : ℕ) := if w &&& 1 = 0 then n-1 else (w >>> 1) &&& 31
def remaining (w : ℕ) := if w &&& 1 = 0 then w >>> 1 else w >>> 6

def verifyList : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_,_,_,_ => 0
  | f+1,n,u,g,x,b,h,w =>
    if h = 0 then w else
      let k := first h
      let m := order n k
      let y := readNode m w
      let v := enable (enable u (label k)) y
      let p := add n g x k
      let a := keep n x y b
      if y < m ∧ m ≤ 32 then
        let z := verifyList f m v p y a (options m v p y a) (remaining w)
        verifyList f n u g x (b ||| bit k) (cut h (bit k)) z
      else 0

def launch (f n u g x b w : ℕ) :=
  let v := enable u x
  if x < n then verifyList f n v g x b (options n v g x b) w else 0

theorem verifyRules {fuel n u g x b h w : ℕ} (ok : 0 < verifyList fuel n u g x b h w) :
    0 < w ∧ Rules n u g x b h := by
  induction fuel generalizing n u g x b h w with
  | zero => simp [verifyList] at ok
  | succ f ih =>
    rw [verifyList] at ok
    split at ok
    · rename_i e
      subst h
      exact ⟨ok,by intro k t; simp at t⟩
    simp only at ok
    split at ok
    · rename_i cond
      obtain ⟨pass,rest⟩ := ih ok
      obtain ⟨pos,children⟩ := ih pass
      have p : 0 < w := by
        by_contra! bad
        simp [remaining,Nat.eq_zero_of_le_zero bad] at pos
      exact ⟨p,combine (rule cond.2 (branch cond.1 children)) rest⟩
    · simp at ok

theorem launch_sound {fuel n u g x b w : ℕ} (ok : 0 < launch fuel n u g x b w) :
    Invalid n u g x b := by
  simp only [launch] at ok
  split at ok
  · rename_i pos
    exact branch pos (verifyRules ok).2
  · simp at ok

theorem endRules {n u g x b h : ℕ} (e : h=0) : Rules n u g x b h := by
  subst h;intro k t;simp at t

end DomSix

/- Reduction-efficient presentation of the checker. -/
namespace DomSix.Direct
def bit (i : Nat) := Nat.shiftLeft 1 i
def row (g i : Nat) := Nat.land (Nat.shiftRight g (Nat.mul 32 i)) 0xffffffff
def put (g i j : Nat) := Nat.lor (Nat.lor g (bit (Nat.add (Nat.mul 32 i) j)))
  (bit (Nat.add (Nat.mul 32 j) i))
def cut (a b : Nat) := Nat.xor a (Nat.land a b)
def pick (m : Nat) :=
  let low := Nat.sub m (Nat.land m (Nat.sub m 1))
  let token := Nat.land (Nat.shiftRight (Nat.mul low 0x077cb531) 27) 31
  Nat.land (Nat.shiftRight 0x4a8ab3499a3c275bb77f412397d2de1e1dd17020 (Nat.mul 5 token)) 31
def enable (u j : Nat) := if j < 6 then max u (j+1) else u

def spare (p : Nat) :=
  let b := bit (pick p)
  b ||| bit (pick (cut p b))

def order (n k : Nat) := if k < 32 then n else n+1
def label (k : Nat) := if k < 32 then k else k-32
def add (n g x k : Nat) := if k < 32 then put g x k else put (put g x n) n (k-32)
def shl (m d : Nat) := Nat.lor m (Nat.shiftLeft m d)
def shr (m d : Nat) := Nat.lor m (Nat.shiftRight m d)
def spreadLeft (m : Nat) :=
  shl (shl (shl (shl (shl m 32) 64) 128) 256) 512
def spreadRight (m d : Nat) :=
  shr (shr (shr (shr (shr m d) (2*d)) (4*d)) (8*d)) (16*d)
def spread (g m : Nat) :=
  let a := Nat.land g (spreadLeft m)
  let b := Nat.land (spreadRight a 1) (spreadLeft 1)
  Nat.land (spreadRight b 31) 0xffffffff

def reach (g seen m : Nat) :=
  let p := cut (spread g m) seen
  let q := cut (spread g p) (Nat.lor seen m)
  Nat.lor (Nat.shiftLeft p 32) q

def run (g : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0) (fun _ ih d seen m =>
    if Nat.beq m 0 then 0 else
    if Nat.beq d 0 then reach g seen m else
    let j := pick m
    let b := bit j
    if Nat.beq (Nat.land m b) 0 then 0 else
    let w := Nat.lor seen b
    let p := cut (row g j) w
    Nat.lor (ih (Nat.sub d 1) w p) (ih d seen (Nat.xor m b)))

def forbid (g x : Nat) :=
  Nat.lor (reach g (bit x) (row g x)) (run g 32 4 (bit x) (row g x))

def keep (n x y b : Nat) := if x = y then Nat.land b (Nat.sub (bit n) 1) else 0
def poss (n u g x : Nat) :=
  let roots := Nat.land (Nat.sub (bit (Nat.add u 1)) 1) 63
  let old := cut (Nat.lor (Nat.xor (Nat.sub (bit n) 1) 63) roots)
    (Nat.lor (bit x) (spare (row g x)))
  let old := if u < 6 then Nat.lor old (bit u) else old
  let fresh := if x < 6 then bit x else roots
  cut (Nat.lor old (Nat.shiftLeft fresh 32)) (forbid g x)
def options (n u g x b : Nat) := cut (poss n u g x) (Nat.land b 0xffffffff)
def first (m : Nat) :=
  if Nat.land m 0xffffffff = 0 then Nat.add 32 (pick (Nat.shiftRight m 32)) else pick m
def readNode (n w : Nat) := if Nat.land w 1 = 0 then Nat.sub n 1 else Nat.land (Nat.shiftRight w 1) 31
def remaining (w : Nat) := if Nat.land w 1 = 0 then Nat.shiftRight w 1 else Nat.shiftRight w 6

def verifyList : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_,_,_,_ => 0
  | f+1,n,u,g,x,b,h,w =>
    if h = 0 then w else
      let k := first h
      let m := order n k
      let y := readNode m w
      let v := enable (enable u (label k)) y
      let p := add n g x k
      let a := keep n x y b
      if y < m ∧ m ≤ 32 then
        let z := verifyList f m v p y a (options m v p y a) (remaining w)
        verifyList f n u g x (b ||| bit k) (cut h (bit k)) z
      else 0

def launch (f n u g x b w : Nat) :=
  let v := enable u x
  if x < n then verifyList f n v g x b (options n v g x b) w else 0



lemma bit_eq : bit = DomSix.bit := by
  unfold bit DomSix.bit
  rfl

lemma row_eq : row = DomSix.row := by
  unfold row DomSix.row
  rfl

lemma put_eq : put = DomSix.put := by
  unfold put DomSix.put
  simp only [bit_eq] <;> rfl

lemma cut_eq : cut = DomSix.cut := by
  unfold cut DomSix.cut
  rfl

lemma pick_eq : pick = DomSix.pick := by
  unfold pick DomSix.pick
  rfl

lemma enable_eq : enable = DomSix.enable := by
  unfold enable DomSix.enable
  rfl

lemma spare_eq : spare = DomSix.spare := by
  unfold spare DomSix.spare
  simp only [bit_eq,cut_eq,pick_eq] <;> rfl

lemma order_eq : order = DomSix.order := by
  unfold order DomSix.order
  rfl

lemma label_eq : label = DomSix.label := by
  unfold label DomSix.label
  rfl

lemma add_eq : add = DomSix.add := by
  unfold add DomSix.add
  simp only [put_eq] <;> rfl

lemma shl_eq : shl = DomSix.shl := by
  unfold shl DomSix.shl
  rfl

lemma shr_eq : shr = DomSix.shr := by
  unfold shr DomSix.shr
  rfl

lemma spreadLeft_eq : spreadLeft = DomSix.spreadLeft := by
  unfold spreadLeft DomSix.spreadLeft
  simp only [shl_eq] <;> rfl

lemma spreadRight_eq : spreadRight = DomSix.spreadRight := by
  unfold spreadRight DomSix.spreadRight
  simp only [shr_eq] <;> rfl

lemma spread_eq : spread = DomSix.spread := by
  unfold spread DomSix.spread
  simp only [spreadLeft_eq,spreadRight_eq] <;> rfl

lemma reach_eq : reach = DomSix.reach := by
  unfold reach DomSix.reach
  simp only [cut_eq,spread_eq] <;> rfl

lemma run_eq : run = DomSix.run := by
  unfold run DomSix.run
  simp only [bit_eq,row_eq,cut_eq,pick_eq,reach_eq] <;> rfl

lemma forbid_eq : forbid = DomSix.forbid := by
  unfold forbid DomSix.forbid
  simp only [bit_eq,row_eq,reach_eq,run_eq] <;> rfl

lemma keep_eq : keep = DomSix.keep := by
  unfold keep DomSix.keep
  simp only [bit_eq] <;> rfl

lemma poss_eq : poss = DomSix.poss := by
  unfold poss DomSix.poss
  simp only [bit_eq,row_eq,cut_eq,spare_eq,add_eq,forbid_eq] <;> rfl

lemma options_eq : options = DomSix.options := by
  unfold options DomSix.options
  simp only [cut_eq,poss_eq] <;> rfl

lemma first_eq : first = DomSix.first := by
  unfold first DomSix.first
  simp only [pick_eq,add_eq] <;> rfl

lemma readNode_eq : readNode = DomSix.readNode := by
  unfold readNode DomSix.readNode
  rfl

lemma remaining_eq : remaining = DomSix.remaining := by
  unfold remaining DomSix.remaining
  rfl


lemma eqv (f n u g x b h w : ℕ) :
    verifyList f n u g x b h w = DomSix.verifyList f n u g x b h w := by
  induction f generalizing n u g x b h w with
  | zero => rfl
  | succ f ih =>
    rw [verifyList,DomSix.verifyList]
    simp only [ih,first_eq,order_eq,readNode_eq,enable_eq,label_eq,add_eq,
      keep_eq,options_eq,remaining_eq,bit_eq,cut_eq]

lemma speed (f n u g x b w : ℕ) :
    launch f n u g x b w = DomSix.launch f n u g x b w := by
  unfold launch DomSix.launch
  simp only [eqv,enable_eq,options_eq]

theorem sound {fuel n u g x b w : ℕ} (ok : 0 < launch fuel n u g x b w) :
    Invalid n u g x b := by
  rw [speed] at ok
  exact launch_sound ok

end DomSix.Direct

/- Checked search. -/
namespace DomSix.D2
/- size 130117 274127 -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part0 : Invalid 13 6 0x8080000142000000a200000051000000288000001440000008300000c000000020000001100000000800000004100000042 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x80010006000200063a7400740e8000c000c00001804db600f8f8080f8f8081f1f010001241d00e9b03601d6c07c3e0607c3e060007c3e0601 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part1 : Invalid 12 6 0x42000000a200000051000000288000001440000008300000c000000020000000100000000800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0xb2c80303203 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x200db001b664019b6400cdb20060003000300c0180180018003 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 7 _ _ _ 0 _ 0x1659003 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x5964003 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part0) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x9b6c0041d00e9b03601d6c07c3e0607c3e060007c3e0601 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part2 : Invalid 12 6 0x40800000a2000000510000002880000014400000083000004000000020000000900000000800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x200c832064 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x200db001b664019b6400cdb20060003000300c0180180018003 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 5 _ _ _ 0 _ 0x164 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x4003ae8fba00100db6075b00101b0360106db0eb6001 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x174e800e81d00018001800003009b36003606c0006000601800060000601 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x40100100300306db005b36003606c000600060180006000060106db0eb6001 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part3 : Invalid 12 6 0x40400000a2000000510000002880000014400000083000004000000020000000100000008800000004100000042 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x1003e0e9d0fba002741b361d6c004120036d81d6c00401b06c0d8080ba0d9b0eb60031ba746db8df3e6c04098dd3a36dc6f9f36026cd865974e8c80400c165900606406080320c81901 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part4 : Invalid 11 6 0x32000000510000006880000014400000083000004000000020000000100000000800000004100000042 3 0 :=
  (@Direct.sound 24 _ _ _ 3 _ 0x15d700995c02c80cbb60212d809b01096c046c05b0100c02010046db004db60603001805b6c01190136d8180c006016db004db6008c80b2c8180c00c0300804d80b60264059010180401008bae000aeb8020080107 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part5 : Invalid 11 6 0x23000000510000002880000014400000083000004000000060000000100000000800000004100000042 0 0 :=
  (@Direct.sound 20 _ _ _ 0 _ 0x800364c800364b800332bb6000ccae0061b0053a36f9b033a36f9b033200a746df36066c65d320480019d1b7cd818066c64e9903195c5c259176cb9709 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part6 : Invalid 11 6 0x22000000510000002880000014400000083000004000000020000000100000000800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 3 (by decide) (@Direct.sound 16 _ _ _ 3 _ 0x5702eb86465764c971932b80018019018b805 (by decide +kernel))) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 3 (by decide) (@Direct.sound 18 _ _ _ 3 _ 0x132641719195d9325c64cae0000002c804007 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0xae000603 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part5) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x575c00c5c0051700b (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 3 (by decide) part4) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part3) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part2) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part1) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part7 : Invalid 13 6 0x8080000142000000a1000000510000002880000014400000083000008000000060000001100000000800000004100000042 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x10040100300c00019d3a006e9b0006e9b3e00675b108fa342f803211f4685f006000c03000c000c847d1a17c0180c0209 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part8 : Invalid 12 6 0x42000000a1000000510000002880000014400000083000008000000060000000100000000800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0x596401803203 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x86c0d990d99032000180018000c01800018 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 9 _ _ _ 0 _ 0xb2cb20003 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x165900 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part7) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x8004008ecae8007dd7c07ceba000041400600c76574003eebe03e75d0000c1409 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part9 : Invalid 13 6 0x8200000140800000a1000000510000002880000014400000083000010000000060000000900000000800000004100000042 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x800801000c018e9d001d03a000300030000060100033a7400dd36000dd367c00ceb6211f4685f006423e8d0be00c0018060018001908fa342f80301805b6c004366c003600d83e3e030f8f80c0007c7c0601 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part10 : Invalid 13 5 0x8080000140800000a1000000510000002880000014400000083000000000000060000001900000000800000004100000042 12 0 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x400200c00200400400600c00c74e800e81d00018001800003008366c003600d83e3e030f8f80c0007c7c0601 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part11 : Invalid 12 5 0x40800000a1000000510000002880000014400000083000000000000060000000900000000800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x4074d885b06c6406c6442e83a6d9000300d8cb2e9903 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x86c0d990d99032000180018000c01800018 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x80e9b6c6406c65d36c8036cb203 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part10) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part9) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part12 : Invalid 12 5 0x40400000a1000000510000002880000014400000083000000000000060000000100000008800000004100000042 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x10080c0100c360175d1b36f9d6c0040001d747dd00083ee8e83a361d363e0f9d6c00601d1b6df36060bae8d9b7ceb60021b06c64741d36c800c00d8060063632e9900c165900600c80c101d36216c1b1901b1910ba0e9b64000c03632cba640c1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part13 : Invalid 11 6 0x23000000510000002880000014400000083000004000000060000000100000000800000004100000042 0 0 :=
  (@Direct.sound 20 _ _ _ 0 _ 0x800364c800364b800332bb6000ccae0061b0053a36f9b033a36f9b033200a746df36066c65d320480019d1b7cd818066c64e9903195c5c259176cb9709 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part14 : Invalid 11 5 0x21000000510000002880000014400000083000000000000060000000100000000800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x86cc8c8322e19171b06ccae00c01801801900319175db2e03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) part13) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x86ccb22e19176ccae0000c6575c03 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part12) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part11) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part8) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part15 : Invalid 12 5 0x40800000a0400000510000002880000014400000083000000000000020000000900000004800000004100000042 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x8006db1b016db005d1b6df36020001f7c75d2184fba000800021006100c210042100c1f7c75d2184fba0009d1b6df36026c326464043a6c6d09b190d8c8ea13a6d900180183632cba640c1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part16 : Invalid 12 5 0x40400000a040000051000000288000001440000008300000000000002000000010000000c800000004100000042 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x20d805d1b6df360200003ee8e83a361d363e0f9d6c00601d1b6df36060ba36dbe6c04c803043a6c6d09b190d8c8ea13a6d900180183632cba640c1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part17 : Invalid 11 5 0x20400000510000002880000014400000083000000000000020000000100000004800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0x8645c64bb665700005 (by decide +kernel))) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x8645c64bb665700005 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x86cc8c8322e19171b06ccae00c01801801900319175db2e03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0xae000603 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part16) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part15) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x10002000c0004000c36016c008006db1b0174366c6c04d9b0cb2e9d1900b202d864c8c80b200c1 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part18 : Invalid 12 6 0x42000000a0200000510000002880000014400000083000008000000020000000100000000800000044100000042 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x4023b2ba001f75f01f3ae800010506e36c06c0361b3a03a6db000004140026e36c06c0361b3a03a6db000004140101 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part19 : Invalid 11 5 0x20200000510000002880000014400000083000000000000020000000100000000800000044100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x8645c64bb665700005 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) (@Direct.sound 18 _ _ _ 3 _ 0x132641719195d9325c64cae0000002c804007 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x20c8c991f1d84e804c990b836366c7c7613a0164d80cae323232064b80000800400b6cb2050020b8005 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x40004040043a3a01000e8e804026c65d36c8014101 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part18) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part20 : Invalid 12 6 0x42000000a0100000510000002880000014400000083000008000000020000000100000000800000004100000442 11 0 :=
  (@Direct.sound 23 _ _ _ 11 _ 0x80c76574003eebe03e75d0000c141b8db01b00d86ce80e9b6c000060a003371b603601b0d9d01d36d80000c140303 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part21 : Invalid 11 5 0x20100000510000002880000014400000083000000000000020000000100000000800000004100000442 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0x8645c64bb665700005 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) (@Direct.sound 16 _ _ _ 3 _ 0x5702eb86465764c971932b80018019018b805 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x83232647c7613a0332640b836366c7c7613a0364d80cae323232064b80001800c01b6cb2050305c005 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x4000c0c00c3a3a03000e8e80c066c65d36c8014303 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part20) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part22 : Invalid 12 6 0x4200000080400000190000002880000034400000083000008000000020000000100000004800000004100000042 10 186 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x8040600806064d80424d8080b6012e010180201819360202d804d8041cb80406c8020364190481c02065c02008c8042e0300c6406170300c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part23 : Invalid 11 5 0x1400000190000002880000034400000083000000000000060000000100000004800000004100000042 10 10 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x4c80b20201464074c804090000a6c65d36c81900c100a0036016c01074db6321b1974db20180196590182d8cba6d903201823203a64020090125c0180c1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part24 : Invalid 11 5 0xc00000190000002880000034400000083000000000000020000000500000004800000004100000042 10 2 :=
  (@Direct.sound 23 _ _ _ 10 _ 0x9901640464074c8040280e0036016c01074db6321b1974db20180196590182d8cba6d903201823203a640200014d8cba6d9032018201400e01cb8018182d99645d9176ccae0180180baeb80c1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part25 : Invalid 11 5 0x400000190000002880000034400000083000000000000020000000100000004800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x10100402008020040100200201004004020040100200975c01 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) part24) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part23) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x2014028040140596400081200a02cb2000407012038040601010080c0c06175c0381575c03 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x8040280a01018016c0402b632e9b6403000c1964030400b602015b1974db20180060cb20182002006 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x406018b80d72e5c5c0180180c030030180300c01806 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x2010045c02b972e2e (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x10080d700406b82e095c1d701035c0300c01806 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x804060080605cd8080b6015db0083ae (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x804060080605cd8042576c0405b00ae (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part22) (endRules (by decide +kernel))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part26 : Invalid 10 5 0x190000002880000034400000083000000000000020000000100000000800000004100000042 2 0 :=
  (@branch _ _ _ 2 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 17 _ _ _ 2 _ 0x5554a95150703800c02640202012640202010075c020022a01 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 2 (by decide) (@Direct.sound 15 _ _ _ 2 _ 0x20542a54a8a9500c80970119012e02322e2ed995c032bae0304 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part25) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part27 : Invalid 11 6 0x10800000130000006880000014400000083000002000000020000000500000000800000004100000042 10 118 :=
  (@Direct.sound 16 _ _ _ 10 _ 0x2db600825b6c016db001005b6c004c80b202096db005b6c004db600802db600264059013602026c0404d8099016404c9764bae00060180300605 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part28 : Invalid 11 6 0x800000130000002880000014400000083000002000000020000000500000000800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x10001325d92eb80008020040080a01 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0xb20202c8099010164040264059016404b80ae0203 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x99640165900c060180300c02cb20026590059640165900136d80603001804cb20180c0300601804db600200b2c800b2c8009701 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0xb2c802cb200b2c8008cb200b2c8060300c018060165900136d80603001804cb20180c0300601804db600200b2c800b2c8009701 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x1004c80b20202004c80b2020201008020202 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) part27) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 9 _ _ _ 10 _ 0xae5c015c0006 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x9936d80603001804b9936d80603001804b8b80aebae (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x20b8d8936d8060300180576db00576db00c0600300ae2e6db00c0600300ae (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x20b8d8936d8060300180576db00576db00c0600300ae2e6db00c0600300ae (by decide +kernel))) (endRules (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part29 : Invalid 10 6 0x130000002880000014400000083000002000000020000000100000000800000004100000042 3 0 :=
  (@branch _ _ _ 3 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 3 (by decide) (@Direct.sound 15 _ _ _ 3 _ 0x11b008d8040002004000801 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 3 (by decide) (@Direct.sound 15 _ _ _ 3 _ 0xae5572ab950a996400132c800232c800232c80020 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 3 (by decide) (@Direct.sound 15 _ _ _ 3 _ 0x412150485572e5550100802003 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part28) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part30 : Invalid 11 5 0x100000118000002880000014400000083000000000000020000000300000000800000004100000442 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x800300c0603000300601806000c03003006003000180d0b66c66174e9b6400014301975c03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x101b6c018030000c060180c2e009 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x103003030180385b36330ba74db20000a180300e16cd8cc2e9d36c8000286 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x17593200c00180600600c00600030197 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x200035c006b80035c0035c0006b806c06c00065c06b81ae (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x4b805c02e00035c00300c00c01800c0006035ceae5c01ae00180600600c006000301ae (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part31 : Invalid 10 5 0x118000002880000014400000083000000000000020000000300000000800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x15c5592ea8005005 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 13 _ _ _ 1 _ 0x57155592ea828140285403805 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x21517540028a807 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part30) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part32 : Invalid 10 5 0x112000002880000014400000083000000000000020000000100000000800000024100000042 0 0 :=
  (@Direct.sound 17 _ _ _ 0 _ 0x570b952eb82a32015900a0c8050640285c2e014b00c8b992e032028028a00002c151700a02c00514b2aa95150540028140052c7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part33 : Invalid 10 5 0x111000002880000014400000083000000000000020000000100000000800000004100000242 1 0 :=
  (@Direct.sound 17 _ _ _ 1 _ 0xae172a5d70546402b20141900a0c8050b85c029201917325c0640500514000058557542e0145401400e292150a80050014005247 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part34 : Invalid 10 5 0x110000002880000014400000083000000000000020000000100000000800000004100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part33) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part32) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) part31) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) part29) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 2 (by decide) part26) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part21) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part19) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part17) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part14) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part6) (endRules (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part35 : Invalid 14 6 0x1010000028200000142000000a1000000508000002880000014400000083000018000000240000000300000000800000004100000042 13 0 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x800010000100001800018004013ef80014001400050080300cfbe000500050001406 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part36 : Invalid 13 6 0x8200000142000000a1000000508000002880000014400000083000018000000040000000300000000800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 4 (by decide) (@Direct.sound 15 _ _ _ 4 _ 0x2f9f1b7cf8d8360d81b06c0 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 5 (by decide) (@Direct.sound 5 _ _ _ 5 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x103ef8001400140005018000180006 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x103ef8001400140005008000080002 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part35) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part37 : Invalid 13 6 0x100000062000000a1000000d08000002880000014400000083000008000000140000000300000000800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x17cf8dbe7c6c1b06c0d83609 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x40100200600c00200400c0180040100300c09 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 12 (by decide) (@Direct.sound 5 _ _ _ 12 _ 0x10 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x200802006018 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 13 _ _ _ 13 _ 0x147180a0030180300d932640060300601b2 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 13 _ _ _ 13 _ 0x147180a00100801005932640020100200b2 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x16c00b60016c6c01b60036c (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x18e301400402d8002016c8e301400c06d8006036c (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part38 : Invalid 12 6 0x62000000a1000000d08000002880000014400000083000008000000040000000300000000800000004100000042 4 0 :=
  (@branch _ _ _ 4 _ (by decide) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 14 _ _ _ 0 _ 0x5932000640c80 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part37) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part39 : Invalid 14 6 0x1020000020100000043000000a10000005080000028800000144000000830000280000001c0000000300000000800000004100000042 12 264 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x41b1b1b6db0f8000400011b1f0001800063603ae9f7c119182846460a046460a016c0eba7df046460a119182811918280db (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part40 : Invalid 13 6 0x100000043000000a10000005080000028800000144000000830000080000001c0000000300000000800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) (@Direct.sound 2 _ _ _ 12 _ 0x1 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 12 (by decide) (@Direct.sound 5 _ _ _ 12 _ 0x10 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x206db3ef823230508c8c1408c8c14061b0001800066cd9b0d8 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x206db3ef823230508c8c1408c8c14021b0000800026cd9b0d8 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x83a3a3aeba1f0000800023a3e00030000c7591d00008000274e9d191d00018000674e9d19 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part39) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part41 : Invalid 12 6 0x43000000a10000005080000028800000144000000830000080000000c0000000300000000800000004100000042 4 0 :=
  (@branch _ _ _ 4 _ (by decide) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x265b6590 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part40) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part42 : Invalid 12 6 0x42000000a1000000508000002880000014400000083000008000000040000000300000000800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x86e16c64db276174db200 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 4 (by decide) part41) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 9 _ _ _ 0 _ 0xb2cb20003 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x5964003 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 4 (by decide) part38) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x30a11d8508e83a0e81d074128508ec284741d0740e83a093e7c6df3e360d83606c1b009 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part36) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part43 : Invalid 14 6 0x1020000028200000141000000a10000005080000028800000144000000830000300000000c0000000300000000800000004100000042 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x2eba05028028 (by decide +kernel))) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x2eba05028028 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 4 (by decide) (@Direct.sound 13 _ _ _ 4 _ 0xc284761423a0e83a0741d0 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 14 (by decide) (@Direct.sound 14 _ _ _ 14 _ 0x100006000600019f3e00f83e003 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 14 (by decide) (@Direct.sound 14 _ _ _ 14 _ 0x100002000200009f3e00f83e001 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 14 (by decide) (@Direct.sound 17 _ _ _ 14 _ 0x2109080442420302121008109080c109f0fbe042f80017cf803e0f8005f3e00f83e003 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 14 (by decide) (@Direct.sound 10 _ _ _ 14 _ 0x10040100300c (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part44 : Invalid 13 6 0x8200000141000000a10000005080000028800000144000000830000100000000c0000000300000000800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 4 (by decide) (@Direct.sound 13 _ _ _ 4 _ 0xbe7c6df3e360d83606c1b0 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 4 (by decide) (@Direct.sound 14 _ _ _ 4 _ 0x5f3e36f9f1b06c0d81b036001b6c01 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 21 _ _ _ 13 _ 0xc30800500050001406861000a000a000280c43080a861014030033ae8140a00a03 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 21 _ _ _ 13 _ 0xc30800500050001402861000a000a000280443080a861014010013ae8140a00a01 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part43) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part45 : Invalid 14 6 0x1020000020100000043000000a10000005080000028800000144000000830000280000001c0000000300000000800000004100000042 12 264 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x41b1b1b6db0f8000400011b1f0001800063603ae9f7c119182846460a046460a016c0eba7df046460a119182811918280db (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part46 : Invalid 13 6 0x100000043000000a10000005080000028800000144000000830000080000001c0000000300000000800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) (@Direct.sound 2 _ _ _ 12 _ 0x1 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 12 (by decide) (@Direct.sound 5 _ _ _ 12 _ 0x10 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x206db3ef823230508c8c1408c8c14061b0001800066cd9b0d8 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x206db3ef823230508c8c1408c8c14021b0000800026cd9b0d8 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x83a3a3aeba1f0000800023a3e00030000c7591d00008000274e9d191d00018000674e9d19 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part45) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part47 : Invalid 12 6 0x43000000a10000005080000028800000144000000830000080000000c0000000300000000800000004100000042 4 0 :=
  (@branch _ _ _ 4 _ (by decide) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x265b6590 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part46) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part48 : Invalid 12 5 0x41000000a10000005080000028800000144000000830000000000000c0000000300000000800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 4 (by decide) part47) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 19 _ _ _ 0 _ 0x26cd8d8001b66c0006d99001b3606d997400066d900c00c06018060180c01806000300cdb601832cb66403 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x2011918041191804008c8c0608c8c060f9f1b7cf8d8360d81b06c09 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part44) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part49 : Invalid 13 6 0x8200000140400000a1000000508000002880000014400000083000010000000040000000300000008800000004100000042 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x200109f0fbe042f8001000080018000400063e1f3a7c75d1f084fba000401f074e87dd0017c3e74f8eba3e109f740009d0d9b1b016c6c6c6c0d801b001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part50 : Invalid 13 5 0x8080000140400000a1000000508000002880000014400000083000000000000040000001300000008800000004100000042 12 0 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x200000f8e803a84f8f9d000080002184001861000c086100040861000c03e3a00ea13e3e7400026c6c6c6c0d801b001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part51 : Invalid 14 6 0x1020000020010000060400000a1000000d08000002880000014400000083000020000000040000000300000008800000004100001042 12 32 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x2210847e123033e210300a6db4607181b64606d88c0d081b6000050056c1f01f0141d6c426c2303368c0cd88c0db8c0c8c0c0000a46066c (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part52 : Invalid 14 5 0x1010000020010000060400000a1000000d08000002880000014400000083000000000000240000000300000008800000004100001042 12 32 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x1108423f091819f10818053aea3038c0dd2303744606840dd00002802ba0f80f80ad9181c606f91818000148c0c6d1819b6db4606361081805210300536 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part53 : Invalid 13 5 0x10000060400000a1000000d08000002880000014400000083000000000000040000000300000008800000004100001042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x1003e01803a3a03740323032303000a00a3a0180840c0290818028 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x4427423033a8c0ce88c0e303748c0c0000a460674d9181c606f91818000148c0c751819d75d46063a108180521030051b (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 7 _ _ _ 12 _ 0x436 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part52) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part51) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part54 : Invalid 12 5 0x60400000a1000000d08000002880000014400000083000000000000040000000300000008800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x20056db6c1b320050d832cbae83ac8e864 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part53) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part55 : Invalid 12 5 0x40400000a1000000508000002880000014400000083000000000000040000000300000008800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x86e16c64db276174db200 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x46c1b191d074db2003000c6c65d3203 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) part54) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part50) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part49) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part56 : Invalid 12 6 0x10000023000000508000002880000014400000083000004000000040000000300000000800000004100000842 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 11 (by decide) (@Direct.sound 14 _ _ _ 11 _ 0x400030e8e80c00600e8e80c0005002803e6df3606 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x1000300018000a005007cdbe6c0c0005002803e6df3606 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x5b0000c3a3a0332d800c01d1d0199 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x400030e8e80cc800c01d1d0199 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 14 _ _ _ 11 _ 0x4075d0140a01406001803a3a0364c800c01d1d01b2 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 14 _ _ _ 11 _ 0x4075d0140a014060000c3a3a0364c800061d1d01b2 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part57 : Invalid 11 6 0x23000000508000002880000014400000083000004000000040000000300000000800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 5 _ _ _ 1 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 5 _ _ _ 1 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part56) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part58 : Invalid 11 5 0x21000000508000002880000014400000083000000000000040000000300000000800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 3 (by decide) (@Direct.sound 19 _ _ _ 3 _ 0x4000db200036cae00064b8000c973a36dbe6c04e8db6f9b010e8db6f9b016c04000746db7cd8080d8099011700c1 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) part57) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 18 _ _ _ 0 _ 0x21b321b32c8b8645c322ed995c000b80585c65700143 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part55) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part48) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part42) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part59 : Invalid 13 5 0x8100000141000000a0400000508000002880000014400000083000000000000180000000300000004800000004100000042 12 0 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x2001f7c077c017c0300001f0fbe3e3e028c051808a40548081f005181a3031481a90303e0181f74741d1b0e9b1f07ceb600300e8db6f9b0305b6c07 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part60 : Invalid 14 6 0x1020000020010000061000000a0400000d08000002880000014400000083000020000000080000000300000004800000004100001042 12 32 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x2210847e123033e210300a6db4607181b64606d88c0d081b6000050056c1f01f0141d6c426c2303368c0cd88c0db8c0c8c0c0000a46066c (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part61 : Invalid 14 5 0x1010000020010000061000000a0400000d08000002880000014400000083000000000000280000000300000004800000004100001042 12 32 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x1108423f091819f10818053aea3038c0dd2303744606840dd00002802ba0f80f80ad9181c606f91818000148c0c6d1819b6db4606361081805210300536 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part62 : Invalid 13 5 0x10000061000000a0400000d08000002880000014400000083000000000000080000000300000004800000004100001042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x1003e01803a3a03740323032303000a00a3a0180840c0290818028 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x4427423033a8c0ce88c0e303748c0c0000a460674d9181c606f91818000148c0c751819d75d46063a108180521030051b (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 7 _ _ _ 12 _ 0x436 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part61) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part60) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part63 : Invalid 12 5 0x61000000a0400000d08000002880000014400000083000000000000080000000300000004800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x20056db6c1b320050d832cbae83ac8e864 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part62) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part64 : Invalid 12 5 0x41000000a0400000508000002880000014400000083000000000000080000000300000004800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x20361b06c640321d074db2001800d8cb2e9903 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) (@Direct.sound 6 _ _ _ 3 _ 0x16590 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x80e9b6c6406c65d36c8036cb203 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) part63) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part59) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x20108024201803e1f7c7c7c041080201080606db01c01b06c0d80b6005b6c07 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part65 : Invalid 14 6 0x1020000028100000140400000a040000050800000288000001440000008300002000000010000000030000000c800000004100000042 13 0 :=
  (@Direct.sound 19 _ _ _ 13 _ 0x1008c012300c023004008c0300f87df1f1f010fbe3e0146430ca8405190c32a10101f7c7c027cf875f3e1d761423b0a11d010f918067df1d1091806fbe3aec309f84fba0001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part66 : Invalid 14 5 0x1010000028100000140400000a040000050800000288000001440000008300000000000030000000030000000c800000004100000042 13 0 :=
  (@Direct.sound 21 _ _ _ 13 _ 0x100004221848484061006100c4a02940401080225034a0600840307c3ef8f8f8081c2323014200c20180420080420180e0f918067df1d1091806fbe3aec309f84fba0001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part67 : Invalid 13 5 0x8100000140400000a040000050800000288000001440000008300000000000010000000030000000c800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x102100ce8d810806746db7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x21f74741d1b0e9b1f07ceb600300e8db6f9b03 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part66) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part65) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part68 : Invalid 12 4 0x40400000a040000050800000288000001440000008300000000000000000000030000000c800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x20361b06c640321d074db2001800d8cb2e9903 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part67) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part69 : Invalid 11 4 0x20400000508000002880000014400000083000000000000000000000300000004800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 3 (by decide) (@Direct.sound 19 _ _ _ 3 _ 0x4000db200036cae00064b8000c973a36dbe6c04e8db6f9b010e8db6f9b016c04000746db7cd8080d8099011700c1 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part68) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part64) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part70 : Invalid 11 5 0x100000118000002880000014400000083000000000000020000000300000000800000004100000442 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x800300c0603000300601806000c03003006003000180d0b66c66174e9b6400014301975c03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x101b6c018030000c060180c2e009 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x103003030180385b36330ba74db20000a180300e16cd8cc2e9d36c8000286 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x17593200c00180600600c00600030197 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x200035c006b80035c0035c0006b806c06c00065c06b81ae (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x4b805c02e00035c00300c00c01800c0006035ceae5c01ae00180600600c006000301ae (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part71 : Invalid 10 5 0x118000002880000014400000083000000000000020000000300000000800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x15c5592ea8005005 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 13 _ _ _ 1 _ 0x57155592ea828140285403805 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x21517540028a807 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part70) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part72 : Invalid 13 6 0x42000000410000018010000010a000002880000014400000083000010000000080000000300000000800000024100000442 12 0 :=
  (@Direct.sound 24 _ _ _ 12 _ 0x1000000280000a5c0002ae2e0000015717006c0363601b000a00028000a5df0f8000285c00055ce9d0dba7436f9f1b7cf8d805001400050001400014000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part73 : Invalid 13 5 0x40100000410000018010000010a000002880000014400000083000000000000080000000300000000800000024100001442 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x10000014000001570000029f0f80002800000a2e0000014baeb800000a2e001400050001400014000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part74 : Invalid 12 5 0x410000008010000010a000002880000014400000083000000000000080000000300000000800000024100000442 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 21 _ _ _ 11 _ 0x10000a0000a0028050000a00014014d8cba6402805 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part73) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part72) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part75 : Invalid 12 4 0x401000008010000010a000002880000014400000083000000000000000000000300000000800000024100000c42 10 272 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x20000028000002800001593e1f00005000001464000002996590000014640028000a0002800028000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part76 : Invalid 11 5 0x110000010a000002880000014400000083000000000000040000000300000000800000024100000442 10 0 :=
  (@Direct.sound 26 _ _ _ 10 _ 0x2000140001400500a0001400028029b1974c80500a000140029b6c00500a0014d8cba64028000280050001400050000a005322e64b80c80a00a2805 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part77 : Invalid 11 4 0x10000010a000002880000014400000083000000000000000000000300000000800000024100000442 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part76) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10015d1b7cd81400503a36f9b0280a (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part75) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part74) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part78 : Invalid 10 4 0x10a000002880000014400000083000000000000000000000300000000800000024100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 13 _ _ _ 2 _ 0x57152e54000ab80a014005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part77) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part79 : Invalid 13 6 0x420000004100000180200000109000002880000014400000083000010000000080000000300000000800000044100000242 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x2000000a000052e0002ae2e000002ae2e00d806c6c03600280014000a5df0f800050b8001573a7436e9d0dbe7c6df3e36028014000a00050000a000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part80 : Invalid 13 5 0x402000004100000180200000109000002880000014400000083000000000000080000000300000000800000144100000242 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x100000280000055c000014f87c000280000145c0000052ebae000005170014000a00050000a000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part81 : Invalid 12 5 0x4100000080200000109000002880000014400000083000000000000080000000300000000800000044100000242 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x8000a0001400a028000a00028053632e9901405 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) part80) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part79) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part82 : Invalid 12 4 0x40200000802000001090000028800000144000000830000000000000000000003000000008000000c4100000242 10 272 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x2000005000000a00000ac9f0f800050000028c800000a6596400000a3200280014000a00014000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part83 : Invalid 11 5 0x1200000109000002880000014400000083000000000000040000000300000000800000044100000242 10 0 :=
  (@Direct.sound 25 _ _ _ 10 _ 0x8000a0001400a028000a00028053632e99014050001400536d8014050014d8cba64050000a00280014000a00028029917325c064050051405 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part84 : Invalid 11 4 0x200000109000002880000014400000083000000000000000000000300000000800000044100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part83) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10015d1b7cd81400503a36f9b0280a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part82) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part81) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part85 : Invalid 10 4 0x109000002880000014400000083000000000000000000000300000000800000004100000242 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 16 _ _ _ 2 _ 0x80aaa2e54000ab80a0a005 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part84) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part86 : Invalid 10 4 0x108000002880000014400000083000000000000000000000300000000800000004100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part85) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part78) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part71) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part69) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part58) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part87 : Invalid 11 5 0x21200000502000002880000014400000083000000000000040000000100000000800000064100000042 3 0 :=
  (@Direct.sound 22 _ _ _ 3 _ 0x1640c80003a6465903a3a012e320641d074c8192e0003a6c6db03a3a01643a0e9b0195c000400080200100141 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part88 : Invalid 11 5 0x21000000502000002880000014400000083000000000000040000000100000000800000024100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 3 (by decide) part87) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x1645db32b80000a009 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 9 _ _ _ 0 _ 0x15c02807 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x20c8c991f1d84e804c990b836366c7c7613a0164d80cae323232064b80000800400b6cb2050020b8005 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x4000048001d0e800a1b1d360100000041b1d36013632e9b640c80282c8e8dbe6c0a01c1 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x80e83a8474e8005360101d0087402016c026402807040202c8e8dbe6c0a01c1 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part89 : Invalid 12 5 0x41000000a0400000502000002880000014400000083000000000000080000000100000004800000024100000042 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x8001005d1b7cd800010e83a361f07cd8080848e100202801401000746df36000040848e100200087c85f00207c85f0020741d1b0f83e6c0401 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part90 : Invalid 14 6 0x82000000810000030010000020600000502000002880000014400000083000020000000100000000100000004800000064100000842 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x4000a001414000140a (by decide +kernel))) (@combine _ _ _ _ _ 12 _ (@rule _ _ _ _ _ 12 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0x17cf875f3e1d8508ec28474 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 14 (by decide) (@Direct.sound 9 _ _ _ 14 _ 0x414064159 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x40002800053a000ae8000a00014000a741d0e8000a00014000a740005000a0a (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x21f0f8000a00014000a3a00000143a1d0e9d074000a000280050001400140000a (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part91 : Invalid 14 5 0x80100000810000030010000020600000502000002880000014400000083000000000000100000000100000004800000064100002842 13 0 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x10c800000a3e0f800005000005320a0000050327c000000a66107c190000050320002800505000050299 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part92 : Invalid 13 5 0x810000010010000020600000502000002880000014400000083000000000000100000000100000004800000064100000842 11 16 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x10000500050000a0001402828140a053a36f9b0505 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part91) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part90) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part93 : Invalid 13 4 0x801000010010000020600000502000002880000014400000083000000000000000000000100000004800000064100001842 11 16 :=
  (@Direct.sound 18 _ _ _ 11 _ 0x21b00000147c1f00000a00000a6c1400000a06cf80000014dc20f83600000a06c0005000a0a0000a0519 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part94 : Invalid 12 5 0x110000020600000502000002880000014400000083000000000000080000000100000004800000064100000842 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x10000500050000a0001402828140a053a36f9b05050014014140014001400a00140a0a00a746df360a0000a00028005050280a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part95 : Invalid 12 4 0x10000020600000502000002880000014400000083000000000000000000000100000004800000064100000842 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 11 (by decide) part94) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part93) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part92) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part96 : Invalid 11 4 0x20600000502000002880000014400000083000000000000000000000100000004800000064100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x2c8b992e007 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part95) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part97 : Invalid 11 4 0x20400000502000002880000014400000083000000000000000000000100000004800000024100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part96) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x1645db32b80000a009 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part89) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part98 : Invalid 13 6 0x8200000141000000a0200000502000002880000014400000083000010000000080000000100000000800000064100000042 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x40010801408400a00003a1d001403a1d001404a7c0207c00a307cf87c0028094f8040f801460f9f0f800500743a0028013e009f36004e802746c0ee9d0109d00026df3e0dc21f3ef9f36213e0005d843a75d3a3607 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part99 : Invalid 13 5 0x8100000141000000a0200000502000002880000014400000083000000000000180000000100000000800000064100000042 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x4000000080000021080a03e01f038fa37c002a3002a30028001002008003e8df000a1d07508e9d000a01d0e800a003a1d0014e9d0109d00026df3e0dc21f3ef9f36213e0005d843a75d3a3607 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part100 : Invalid 12 5 0x41000000a0200000502000002880000014400000083000000000000080000000100000000800000064100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) (@Direct.sound 11 _ _ _ 3 _ 0xbae9936d8c8 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0x16c65d36c81932005 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part99) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part98) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part101 : Invalid 11 5 0x21200000502000002880000014400000083000000000000040000000100000000800000064100000042 3 0 :=
  (@Direct.sound 22 _ _ _ 3 _ 0x1640c80003a6465903a3a012e320641d074c8192e0003a6c6db03a3a01643a0e9b0195c000400080200100141 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part102 : Invalid 14 6 0x82000000810000030010000020600000502000002880000014400000083000020000000100000000100000004800000064100000842 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x4000a001414000140a (by decide +kernel))) (@combine _ _ _ _ _ 12 _ (@rule _ _ _ _ _ 12 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0x17cf875f3e1d8508ec28474 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 14 (by decide) (@Direct.sound 9 _ _ _ 14 _ 0x414064159 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x40002800053a000ae8000a00014000a741d0e8000a00014000a740005000a0a (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x21f0f8000a00014000a3a00000143a1d0e9d074000a000280050001400140000a (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part103 : Invalid 14 5 0x80100000810000030010000020600000502000002880000014400000083000000000000100000000100000004800000064100002842 13 0 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x10c800000a3e0f800005000005320a0000050327c000000a66107c190000050320002800505000050299 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part104 : Invalid 13 5 0x810000010010000020600000502000002880000014400000083000000000000100000000100000004800000064100000842 11 16 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x10000500050000a0001402828140a053a36f9b0505 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part103) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part102) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part105 : Invalid 13 4 0x801000010010000020600000502000002880000014400000083000000000000000000000100000004800000064100001842 11 16 :=
  (@Direct.sound 18 _ _ _ 11 _ 0x21b00000147c1f00000a00000a6c1400000a06cf80000014dc20f83600000a06c0005000a0a0000a0519 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part106 : Invalid 12 5 0x110000020600000502000002880000014400000083000000000000080000000100000004800000064100000842 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x10000500050000a0001402828140a053a36f9b05050014014140014001400a00140a0a00a746df360a0000a00028005050280a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part107 : Invalid 12 4 0x10000020600000502000002880000014400000083000000000000000000000100000004800000064100000842 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 11 (by decide) part106) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part105) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part104) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part108 : Invalid 11 4 0x20600000502000002880000014400000083000000000000000000000100000004800000064100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x2c8b992e007 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part107) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part109 : Invalid 11 4 0x20200000502000002880000014400000083000000000000000000000100000000800000064100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part108) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 3 (by decide) part101) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part100) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part110 : Invalid 10 5 0x112000002880000014400000083000000000000020000000100000000800000024100000042 0 0 :=
  (@Direct.sound 17 _ _ _ 0 _ 0x570b952eb82a32015900a0c8050640285c2e014b00c8b992e032028028a00002c151700a02c00514b2aa95150540028140052c7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part111 : Invalid 13 6 0x42000000410000018010000010a000002880000014400000083000010000000080000000300000000800000024100000442 12 0 :=
  (@Direct.sound 24 _ _ _ 12 _ 0x1000000280000a5c0002ae2e0000015717006c0363601b000a00028000a5df0f8000285c00055ce9d0dba7436f9f1b7cf8d805001400050001400014000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part112 : Invalid 13 5 0x40100000410000018010000010a000002880000014400000083000000000000080000000300000000800000024100001442 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x10000014000001570000029f0f80002800000a2e0000014baeb800000a2e001400050001400014000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part113 : Invalid 12 5 0x410000008010000010a000002880000014400000083000000000000080000000300000000800000024100000442 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 21 _ _ _ 11 _ 0x10000a0000a0028050000a00014014d8cba6402805 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part112) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part111) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part114 : Invalid 12 4 0x401000008010000010a000002880000014400000083000000000000000000000300000000800000024100000c42 10 272 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x20000028000002800001593e1f00005000001464000002996590000014640028000a0002800028000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part115 : Invalid 11 5 0x110000010a000002880000014400000083000000000000040000000300000000800000024100000442 10 0 :=
  (@Direct.sound 26 _ _ _ 10 _ 0x2000140001400500a0001400028029b1974c80500a000140029b6c00500a0014d8cba64028000280050001400050000a005322e64b80c80a00a2805 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part116 : Invalid 11 4 0x10000010a000002880000014400000083000000000000000000000300000000800000024100000442 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part115) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10015d1b7cd81400503a36f9b0280a (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part114) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part113) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part117 : Invalid 10 4 0x10a000002880000014400000083000000000000000000000300000000800000024100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 13 _ _ _ 2 _ 0x57152e54000ab80a014005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part116) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part118 : Invalid 10 4 0x102000002880000014400000083000000000000000000000100000000800000024100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) part117) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part110) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part109) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part97) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part88) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part119 : Invalid 11 5 0x21000000501000002880000014400000083000000000000040000000100000000800000004100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x2c8bb665700c805170028afb2645df6cd995c0006c640140145 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 13 _ _ _ 1 _ 0x1645db32b80000a009 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 9 _ _ _ 1 _ 0x2b805007 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x83232647c7613a0332640b836366c7c7613a0364d80cae323232064b80001800c01b6cb2050305c005 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x4000048001d0e8014363a6c060000018363a6c066c65d36c8190050d91d1b7cd81401c3 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 21 _ _ _ 11 _ 0x101d07508e9d0014d80c074061d0180db019900a00e180c0d91d1b7cd81401c3 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part120 : Invalid 12 5 0x41000000a0400000501000002880000014400000083000000000000080000000100000004800000004100000242 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x800300dd1b7cd800030e83a361f07cd8180848e100602801403000746df360000c0848e100600187c85f00607c85f0060741d1b0f83e6c0c03 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part121 : Invalid 14 6 0x82000000810000030020000020500000501000002880000014400000083000020000000100000000100000004800000084100000642 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x4000a001414000140a (by decide +kernel))) (@combine _ _ _ _ _ 12 _ (@rule _ _ _ _ _ 12 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0x17cf875f3e1d8508ec28474 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 14 (by decide) (@Direct.sound 9 _ _ _ 14 _ 0x414064159 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x40002800053a000ae8000a00014000a741d0e8000a00014000a740005000a0a (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x21f0f8000a00014000a3a00000143a1d0e9d074000a000280050001400140000a (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part122 : Invalid 14 5 0x80200000810000030020000020500000501000002880000014400000083000000000000100000000100000004800000284100000642 13 0 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x10c800000a3e0f800005000005320a0000050327c000000a66107c190000050320002800505000050299 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part123 : Invalid 13 5 0x810000010020000020500000501000002880000014400000083000000000000100000000100000004800000084100000642 11 16 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x10000500050000a0001402828140a053a36f9b0505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) part122) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part121) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part124 : Invalid 13 4 0x802000010020000020500000501000002880000014400000083000000000000000000000100000004800000184100000642 11 16 :=
  (@Direct.sound 18 _ _ _ 11 _ 0x21b00000147c1f00000a00000a6c1400000a06cf80000014dc20f83600000a06c0005000a0a0000a0519 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part125 : Invalid 12 5 0x120000020500000501000002880000014400000083000000000000080000000100000004800000084100000642 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x10000500050000a0001402828140a053a36f9b05050014014140014001400a00140a0a00a746df360a0000a00028005050280a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part126 : Invalid 12 4 0x20000020500000501000002880000014400000083000000000000000000000100000004800000084100000642 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 11 (by decide) part125) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part124) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part123) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part127 : Invalid 11 4 0x20500000501000002880000014400000083000000000000000000000100000004800000004100000642 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x2c8b992e007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part126) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part128 : Invalid 11 4 0x20400000501000002880000014400000083000000000000000000000100000004800000004100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part127) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 13 _ _ _ 1 _ 0x1645db32b80000a009 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part120) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part129 : Invalid 13 6 0x8200000141000000a0100000501000002880000014400000083000010000000080000000100000000800000004100000642 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 4 (by decide) (@Direct.sound 16 _ _ _ 4 _ 0x11d1d74007408400aeb63e3ef800fb600f80d810801400e806c (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 4 (by decide) (@Direct.sound 18 _ _ _ 4 _ 0x40600dba00d8060d9b0000000007402ba014 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 17 _ _ _ 13 _ 0x8129f0181f0068c1f3e1f001404a7c0607c01a307cf87c00500743a005 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x40010801408400a00003a1d00280743a005 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part130 : Invalid 14 6 0x1020000028100000141000000a0100000501000002880000014400000083000020000000180000000100000000800000004100000642 13 0 :=
  (@Direct.sound 20 _ _ _ 13 _ 0x4000000180000061080a03e01f091f46f80054600546005000600c030007d1be00143a0ea11d3a00280743a005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part131 : Invalid 13 5 0x8100000141000000a0100000501000002880000014400000083000000000000180000000100000000800000004100000642 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 4 (by decide) (@Direct.sound 16 _ _ _ 4 _ 0x11d1d74007408400aeb63e3ef800fb600f80d810801400e806c (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 13 _ _ _ 13 _ 0x200743a005 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part130) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part132 : Invalid 12 5 0x41000000a0100000501000002880000014400000083000000000000080000000100000000800000004100000642 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x1000014002803a65d3205 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0xb632e9b640c99005 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part131) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part129) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part133 : Invalid 14 6 0x82000000810000030020000020500000501000002880000014400000083000020000000100000000100000004800000084100000642 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x4000a001414000140a (by decide +kernel))) (@combine _ _ _ _ _ 12 _ (@rule _ _ _ _ _ 12 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0x17cf875f3e1d8508ec28474 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 14 (by decide) (@Direct.sound 9 _ _ _ 14 _ 0x414064159 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x40002800053a000ae8000a00014000a741d0e8000a00014000a740005000a0a (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x21f0f8000a00014000a3a00000143a1d0e9d074000a000280050001400140000a (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part134 : Invalid 14 5 0x80200000810000030020000020500000501000002880000014400000083000000000000100000000100000004800000284100000642 13 0 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x10c800000a3e0f800005000005320a0000050327c000000a66107c190000050320002800505000050299 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part135 : Invalid 13 5 0x810000010020000020500000501000002880000014400000083000000000000100000000100000004800000084100000642 11 16 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x10000500050000a0001402828140a053a36f9b0505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) part134) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part133) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part136 : Invalid 13 4 0x802000010020000020500000501000002880000014400000083000000000000000000000100000004800000184100000642 11 16 :=
  (@Direct.sound 18 _ _ _ 11 _ 0x21b00000147c1f00000a00000a6c1400000a06cf80000014dc20f83600000a06c0005000a0a0000a0519 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part137 : Invalid 12 5 0x120000020500000501000002880000014400000083000000000000080000000100000004800000084100000642 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x10000500050000a0001402828140a053a36f9b05050014014140014001400a00140a0a00a746df360a0000a00028005050280a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part138 : Invalid 12 4 0x20000020500000501000002880000014400000083000000000000000000000100000004800000084100000642 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 11 (by decide) part137) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part136) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part135) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part139 : Invalid 11 4 0x20500000501000002880000014400000083000000000000000000000100000004800000004100000642 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x2c8b992e007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part138) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part140 : Invalid 11 4 0x20100000501000002880000014400000083000000000000000000000100000000800000004100000642 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) part139) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x2c8bb665700c805170028afb2645df6cd995c0006c640140145 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part132) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part141 : Invalid 10 5 0x111000002880000014400000083000000000000020000000100000000800000004100000242 1 0 :=
  (@Direct.sound 17 _ _ _ 1 _ 0xae172a5d70546402b20141900a0c8050b85c029201917325c0640500514000058557542e0145401400e292150a80050014005247 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part142 : Invalid 13 6 0x420000004100000180200000109000002880000014400000083000010000000080000000300000000800000044100000242 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x2000000a000052e0002ae2e000002ae2e00d806c6c03600280014000a5df0f800050b8001573a7436e9d0dbe7c6df3e36028014000a00050000a000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part143 : Invalid 13 5 0x402000004100000180200000109000002880000014400000083000000000000080000000300000000800000144100000242 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x100000280000055c000014f87c000280000145c0000052ebae000005170014000a00050000a000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part144 : Invalid 12 5 0x4100000080200000109000002880000014400000083000000000000080000000300000000800000044100000242 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x8000a0001400a028000a00028053632e9901405 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) part143) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part142) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part145 : Invalid 12 4 0x40200000802000001090000028800000144000000830000000000000000000003000000008000000c4100000242 10 272 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x2000005000000a00000ac9f0f800050000028c800000a6596400000a3200280014000a00014000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part146 : Invalid 11 5 0x1200000109000002880000014400000083000000000000040000000300000000800000044100000242 10 0 :=
  (@Direct.sound 25 _ _ _ 10 _ 0x8000a0001400a028000a00028053632e99014050001400536d8014050014d8cba64050000a00280014000a00028029917325c064050051405 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part147 : Invalid 11 4 0x200000109000002880000014400000083000000000000000000000300000000800000044100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part146) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10015d1b7cd81400503a36f9b0280a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part145) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part144) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part148 : Invalid 10 4 0x109000002880000014400000083000000000000000000000300000000800000004100000242 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 16 _ _ _ 2 _ 0x80aaa2e54000ab80a0a005 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part147) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part149 : Invalid 10 4 0x101000002880000014400000083000000000000000000000100000000800000004100000242 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) part148) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part141) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part140) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part128) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part119) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part150 : Invalid 13 6 0x820000012200000021000000c01000000c80000014400000183000018000000040000000100000000800000004100000242 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x800600c030065400300c018032a540000140c000a06a800050354540600c0c0600c0c03018000140d515 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part151 : Invalid 13 6 0x810000012200000021000000c01000000c80000014400000183000008000000140000000100000000800000004100000242 10 0 :=
  (@Direct.sound 16 _ _ _ 10 _ 0x2030060603006060180c640600c0c0600c0c03018c8c80c018180c0181806031900140c000a06d9b006c1b0000140a0a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part152 : Invalid 13 6 0x40000062000000a1000000c01000000c80000014400000183000008000000040000000100000010800000004100000242 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) (@Direct.sound 12 _ _ _ 12 _ 0x5d3a1b74e86df3e36f9f1b05 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x100c0180600c0180600c01801800c0300600300c00c01800c0060180300180600600c05 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x80600c0300600c0300600c (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x5d3a00300180600cdba7400300c00c019b (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x400300db0d80601b600601b600c036c3601806d801806d800300db00601b6 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 16 _ _ _ 13 _ 0x2646400c0300600d900300c00c01b264c800601801803640180600c0180d9 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x2c99000c03003006c8c8c80180600c01b200601801803640180600c0180d9 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part153 : Invalid 12 6 0x62000000a1000000c01000000c80000014400000183000008000000040000000100000000800000004100000242 2 0 :=
  (@branch _ _ _ 2 _ (by decide) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 5 _ _ _ 1 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) part152) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part154 : Invalid 12 6 0x2200000021000000c01000000c80000014400000183000008000000040000000100000000800000004100000242 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80140c000a06d9b006c1b0000140a0a000140cd9b006c1b0000140a0a (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 5 _ _ _ 10 _ 0x403 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 5 _ _ _ 10 _ 0x403 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 2 (by decide) part153) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x653b29d129d94e87c1f075f07c1d000000050282855b3600d83600002814155 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part151) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part150) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part155 : Invalid 13 6 0x820000012010000021000000c01000000c80000014400000183000010000000040000000100000000800000004100000a42 12 0 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x80000140c00000281aa00000a0694eca744a7653a1f07c1d7c1f074000000140a0a0000050315 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part156 : Invalid 12 5 0x2010000021000000c01000000c80000014400000183000000000000040000000100000000800000004100000a42 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80140c000a06d9b006c1b0000140a0a000140cd9b006c1b0000140a0a (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x2000005032aaaa0000050315 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part155) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part157 : Invalid 11 6 0x21000000421000000c80000014400000183000002000000040000000100000000800000004100000242 10 0 :=
  (@Direct.sound 23 _ _ _ 10 _ 0x40005030000a0600281b2c80281414d9b006c1b0000140a0a6cd80360d80000a050532c80281414b8bae00eb972e00a36365d7064645c5c1632c802814140503 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part158 : Invalid 11 5 0x21000000401000000c80000014400000183000000000000040000000100000000800000004100000242 9 28 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) part157) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part156) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part154) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part159 : Invalid 13 6 0x420000002100000120100000c01000000c80000014400000183000010000000080000000100000000800000004100000642 12 0 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x80000140c0000028180000281ae94eca744a7653a1f07c1d7c1f074000000140a0a0000050317 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part160 : Invalid 12 5 0x2100000020100000c01000000c80000014400000183000000000000080000000100000000800000004100000642 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80140c000a06d9b006c1b0000140a0a000140cd9b006c1b0000140a0a (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x2000005032ebae0000050317 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part159) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part161 : Invalid 11 4 0x20100000401000000c80000014400000183000000000000000000000100000000800000004100000642 9 28 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part160) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part162 : Invalid 11 6 0x22000000411000000c80000014400000183000004000000020000000100000000800000004100000242 10 0 :=
  (@Direct.sound 23 _ _ _ 10 _ 0x40005030000a0600281b2c80281414d9b006c1b0000140a0a6cd80360d80000a050532c80281414b8bae00eb972e00a32322e36365d705c1232c802814140503 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part163 : Invalid 10 5 0x11000000c80000014400000183000000000000020000000100000000800000004100000242 9 12 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 16 _ _ _ 1 _ 0x972a5caaa32c80281414cb200a050519640140a0a19640140a0a014 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x2000281800a060005036cd80360d80000a0505366c01b06c000050282832c802814140503 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x100300180600c0060180180300a060028180281b2c8028141419640140a0a1919171b1b2eb82e09 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part162) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part164 : Invalid 13 6 0x42000000410000018020000000d000000c80000014400000183000010000000080000000300000002800000044100000242 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x8e80000a00014b8002ae2e00000ab8b803601b1b00d8028005052e0a17055ce9d0dba7436f9f1b7cf8d82805000a0a00050297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part165 : Invalid 12 5 0x410000008020000000d000000c80000014400000183000000000000080000000300000002800000044100000242 10 16 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80028001402828140a053632e990505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x400002800001570000140a0000145c000014baeb80000517005000a0a00050297 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part164) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part166 : Invalid 11 4 0x20000000d000000c80000014400000183000000000000000000000300000002800000044100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x10005000280505028140a6c65d320a0a000a00a05050053632e990500028028005050280a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80000500000280000ac814000028c8000029965900000a3200a001414000a0517 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part165) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part167 : Invalid 10 4 0xd000000c80000014400000183000000000000000000000300000002800000004100000242 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x15c54b95007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part166) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part168 : Invalid 10 4 0x5000000c80000014400000183000000000000000000000100000002800000004100000242 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) part167) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x42a2ea8007001c5 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x80060030000c0c06000c03018000c00060018000cc8bb66570028603 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part169 : Invalid 10 4 0x1000000c80000014400000183000000000000000000000100000000800000004100000242 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) part168) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 9 (by decide) (@Direct.sound 24 _ _ _ 9 _ 0x1000c00180018180c00180603000030001800600199176ccae05c0286030545d5000a005143 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part163) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part161) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part158) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part170 : Invalid 9 5 0xc80000014400000183000000000000000100000100000000800000004100000052 1 0 :=
  (@Direct.sound 27 _ _ _ 1 _ 0x23264019064000000a05052a54098c99006419000000281414152e2a9854a95265d7005028285d70055d70055d7005028281700a00a280a00e2ae2a5ca8038a26980281405007145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part171 : Invalid 9 4 0xc80000014400000183000000000000000000000100000000800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part170) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part169) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part172 : Invalid 10 5 0x11000000980000014400000083000000000000030000000100000000800000004100000242 9 12 :=
  (@Direct.sound 23 _ _ _ 9 _ 0x400060600199176ccae0050c0c0b8b9703636030b81506464c81b1b01ae6405d55cb85c5c0b95000030018036575c0a060a800a2aa000143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part173 : Invalid 10 5 0x9000000980000014400000083000000000000010000000300000000800000004100000242 9 4 :=
  (@Direct.sound 23 _ _ _ 9 _ 0x400060600199176ccae0050c0c0b8b9703636030b81506464c81b1b01ae6405d55cb85c5c0b95000030018036575c0a060a800a2aa000143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part174 : Invalid 10 5 0x1000000980000014400000083000000000000010000000100000000800000004100000242 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x81806030180300600300c0003000c0006645db32b80143019554030b8a8b9564baa0001430b8a8b9564baa000143 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 9 (by decide) part173) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part172) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x100c00c0600600c0006280ca8b8052e014002920051c3 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x201801803000500c0180300018a000d9176ccae0050c0180180300018ac8bb665700286 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) (@Direct.sound 15 _ _ _ 9 _ 0x200018a800c02a2a0181aa (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) (@Direct.sound 15 _ _ _ 9 _ 0x80001aa00035400006a81aa (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) (@Direct.sound 16 _ _ _ 9 _ 0x1000035c0006b80000c06555006a8000c0030001aa (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part175 : Invalid 9 5 0x980000014400000083000000000000010000000100000000800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x2a85499554131700ab80505c0282e01400a3800a972a02e028028a0140140147269931304c0028140247 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x2a85499554131700ab80505c0282e01400a4800a972a02e028028a01401401490984c002800a0247 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 16 _ _ _ 1 _ 0x44d354982814052a005029500280a002801400a005240280147 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part174) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part176 : Invalid 12 6 0x2200000021000000c040000008c0000014400000083000008000000040000000100000003800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x8424202000004824000048000024c808646401 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x2000d8d80200d806c0001366c32d9b0cba7465d3a32008646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 9 _ _ _ 10 _ 0x136026405901 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x5b36196cd865d3a32e9d1900601801b66c32d9b0cba7465d3a3203 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0xaa000e8747474010743a3a3a008a80001b00d80002a83a3a020f8f8080e8e8095 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x100c806464032001d0e8e8e802c83a3a02c82121010121212 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x2542a0a80000484aa2a04aa06c6c0154d80aa000e8747474010e8e808255 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part177 : Invalid 13 6 0x820000012080000021000000c040000008c0000014400000083000010000000040000000900000003800000004100000042 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x590c8000e87474740164019001d0e8e8e802c800019003e743a03ee800080003e743a03ee800081b1b0080002 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part178 : Invalid 14 6 0x1020000020010000060800000a1000000c040000008c0000014400000083000020000000040000000900000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039b6c01806d801b6003006d9288d3a58e30070003b6007c1c8e13684019b0066d080300cd8032511a74b1c600e0066c (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part179 : Invalid 14 5 0x1010000020010000060800000a1000000c040000008c0000014400000083000000000000240000000900000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039d7401806e801ba003006e9288d3a58e30070003ba007c1db84018067c019288d3a58e30070031b0066db6c018d8006000e006000736 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part180 : Invalid 14 5 0x1001000020010000060800000a1000000c040000008c0000014400000083000000000000040000000900000003800000004100003042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x51c27508033a00cea1006019d0064a234e9638c01c00ce9b84018067c019288d3a58e30070031d00675d74018e8006000e00600071b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part181 : Invalid 13 5 0x10000060800000a1000000c040000008c0000014400000083000000000000040000000900000003800000004100001042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) (@Direct.sound 10 _ _ _ 12 _ 0x40003 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x100000c01d1d01801801801800038001c003000c001c00c000e0363603 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x200 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part180) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part179) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part178) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part182 : Invalid 12 5 0x60800000a1000000c040000008c0000014400000083000000000000040000000900000003800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x201db6db06cc8070d832eba0eb23a190 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part181) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part183 : Invalid 12 5 0x2080000021000000c040000008c0000014400000083000000000000040000000900000003800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x2000d8d80200d806c0001366c32d9b0cba7465d3a32008646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80f8f80802e8dbe6c04000407c7c04746df36026c65d36c81900c10185b36330ba74db2006c6400c1 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 0 (by decide) part182) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x454a82a15 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part177) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part184 : Invalid 14 6 0x42000000848000012040000221000000c040000008c000001440000108300002000000004000000110000000b800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part185 : Invalid 13 5 0x848000012040000021000000c040000008c000001440000108300000000000004000000110000000b800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part184) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part186 : Invalid 13 5 0x808000012040000021000000c040000008c000001440000008300000000000004000000110000000b800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x400d806c0001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) part185) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x40000 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part187 : Invalid 12 5 0x2040000021000000c040000008c000001440000008300000000000004000000010000000b800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x8424202000004824000048000024c808646401 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part186) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x2000024aaaa80000915 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x8000012000009540000486db01540000915003601b000055 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part188 : Invalid 11 5 0x210000004040000008c0000014400000083000000000000040000000100000003800000004100000042 9 18 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x100006060603000600000c03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x80000900000907c7c04024121b361974e8c80203206401012e01645db2e000d9176cb80c101702e00800c1 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part187) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part183) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part176) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part189 : Invalid 13 6 0x420000002100000120800000c040000008c0000014400000083000010000000080000000500000003800000004100000042 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x590c8000e87474740164019001d0e8e8e802c800019003e743a03ee800080003e743a03ee800081b1b0080002 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part190 : Invalid 14 6 0x1020000020010000061000000a0800000c040000008c0000014400000083000020000000080000000500000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039b6c01806d801b6003006d9288d3a58e30070003b6007c1c8e13684019b0066d080300cd8032511a74b1c600e0066c (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part191 : Invalid 14 5 0x1010000020010000061000000a0800000c040000008c0000014400000083000000000000280000000500000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039d7401806e801ba003006e9288d3a58e30070003ba007c1db84018067c019288d3a58e30070031b0066db6c018d8006000e006000736 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part192 : Invalid 14 5 0x1001000020010000061000000a0800000c040000008c0000014400000083000000000000080000000500000003800000004100003042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x51c27508033a00cea1006019d0064a234e9638c01c00ce9b84018067c019288d3a58e30070031d00675d74018e8006000e00600071b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part193 : Invalid 13 5 0x10000061000000a0800000c040000008c0000014400000083000000000000080000000500000003800000004100001042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) (@Direct.sound 10 _ _ _ 12 _ 0x40003 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x100000c01d1d01801801801800038001c003000c001c00c000e0363603 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x200 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part192) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part191) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part190) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part194 : Invalid 12 5 0x61000000a0800000c040000008c0000014400000083000000000000080000000500000003800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x201db6db06cc8070d832eba0eb23a190 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part193) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part195 : Invalid 12 5 0x2100000020800000c040000008c0000014400000083000000000000080000000500000003800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x2000d8d80200d806c0001366c32d9b0cba7465d3a32008646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80f8f80802e8dbe6c04000407c7c04746df36026c65d36c81900c10185b36330ba74db2006c6400c1 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 0 (by decide) part194) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x45cb82e17 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part189) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part196 : Invalid 14 6 0x102000002810000012040000024800000c040000008c000001440000048300002000000010000000050000000b800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part197 : Invalid 13 5 0x810000012040000024800000c040000008c000001440000048300000000000010000000050000000b800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part196) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part198 : Invalid 13 5 0x810000012040000020800000c040000008c000001440000008300000000000010000000050000000b800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x400d806c0001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 12 (by decide) part197) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x40000 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part199 : Invalid 12 4 0x2040000020800000c040000008c000001440000008300000000000000000000050000000b800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x2000142d9b1985d3a6d900363200608646401 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x194f80002fa53e0001be36000054000003601b000055 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part198) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part200 : Invalid 11 4 0x208000004040000008c0000014400000083000000000000000000000500000003800000004100000042 9 18 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part199) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part195) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part201 : Invalid 14 6 0x82000000448000022100000120400000c040000008c0000014400001083000020000000080000001100000007800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part202 : Invalid 13 5 0x448000002100000120400000c040000008c0000014400001083000000000000080000001100000007800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part201) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part203 : Invalid 13 5 0x408000002100000120400000c040000008c0000014400000083000000000000080000001100000007800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 14 _ _ _ 11 _ 0x400d806c0001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 11 (by decide) part202) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x40000 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part204 : Invalid 12 5 0x2100000020400000c040000008c0000014400000083000000000000080000000100000007800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x8424202000004824000048000024c808646401 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part203) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x2000024baeb80000917 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x8000012000004800012b86db015c0000917003601b000057 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part205 : Invalid 14 6 0x102000002410000002480000120400000c040000008c0000014400000883000020000000100000000900000007800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part206 : Invalid 13 5 0x410000002480000120400000c040000008c0000014400000883000000000000100000000900000007800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part205) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part207 : Invalid 12 4 0x2480000020400000c040000008c0000014400000883000000000000000000000900000007800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x616cd8cc2e9d36c801b19003 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part206) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part208 : Invalid 12 4 0x2080000020400000c040000008c0000014400000083000000000000000000000900000007800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x801b00d80002000000d806c00010646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) part207) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x100003294f80002fa53e0001be320000c80002 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part209 : Invalid 11 4 0x204000004040000008c0000014400000083000000000000000000000100000007800000004100000042 9 18 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part208) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part204) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part210 : Invalid 11 5 0x208000004140000008c0000014400000083000000000000020000000500000003800000004100000042 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x400d9b0cba74640100b2c802d8cba6401000020013632e99004c8bb665702e018202e05c017d9322efb66ccae0003006006322ed9700c1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part211 : Invalid 10 5 0x140000008c0000014400000083000000000000020000000100000003800000004100000042 9 2 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0xae2ac97540170382a07 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x400603 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 21 _ _ _ 10 _ 0x824109080809090932021919004000142d9b1985d3a6d900363200608646401000c1 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part210) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x1000901f1f0101219016016645db32b81700c1645db2e000d9176cb80c17d9322efb66ccae0003006006322ed9700c1 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x8240907c7c0402c161b361974e8c80203206401012e01645db2e000d9176cb80c101702e00800c1 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part212 : Invalid 10 4 0x40000008c0000014400000083000000000000000000000100000003800000004100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x1000020202010002000004012e2ac97540170380241 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part211) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part209) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part200) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part188) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part213 : Invalid 10 5 0x80000008c0000014400000083000000000000000400000300000001900000004100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x40002bae00b22ed970059176cb80200004c8bb65c0100002001322ed970041517540a80608545401 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x20701c02c8bb65c010b8b80200b22ed9700400e1717004baa2a0083aa01 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x2010040404040040402c8bb665702e018200402004040e8e8081d1d0100402c8bb665702e0182 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x82e0217170040002645db32b81700c10b8b802 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x401c000254bae5d7008025400095 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x5500a8055002a8000aa (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x2002a0100aa0200aa2aa95540200aa (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x16db2a00202a80002a8000552e01700800950070000aa (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part214 : Invalid 9 5 0x8c0000014400000083000000000000000400000100000001900000004100000042 3 0 :=
  (@branch _ _ _ 3 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x2a89ae553001c07 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) (@Direct.sound 13 _ _ _ 3 _ 0x2262654aa6020080100200200803 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part213) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part215 : Invalid 9 4 0x8c0000014400000083000000000000000000000100000001800000004100000042 2 0 :=
  (@branch _ _ _ 2 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 3 (by decide) part214) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part212) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part216 : Invalid 9 4 0x880000014400000083000000000000000000000100000000800000004100000042 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 2 (by decide) part215) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part175) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) part171) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part149) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part118) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part86) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part34) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part217 : Invalid 13 6 0x8080000142000000a1000000508000002840000014400000083000008000000040000001200000001800000004100000042 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x402184000c30800310c200044308003001f0f80400f87c06740a007c0a740a01b036016c0584e8006006e13a001801b00d806c01 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part218 : Invalid 13 6 0x8040000142000000a1000000508000002840000014400000083000008000000040000000200000011800000004100000042 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x200467c00300ec67c00300e81d03a009d3a1b1d0740dbe7c6c7c1f06c0184e8006006e13a001801b00d806c01 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part219 : Invalid 12 6 0x42000000a1000000508000002840000014400000083000008000000040000000200000001800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x200640190 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 19 _ _ _ 0 _ 0x136d800336d8c80019b1b6c32eba6ceba36c80003003 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 7 _ _ _ 0 _ 0x1659003 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 7 _ _ _ 0 _ 0x1003 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x2db66cd9b36196cd9b6c6db0cbae9d3a74e8cba74eba3ae8c803006003 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) part218) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part217) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x1000001000c0e87401740a007c0a00ae8140002257cf8ecb0a13a010001895f3e3b2c284e80c03606c016c05 (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part220 : Invalid 13 6 0x8200000141000000a10000005080000028400000144000000830000100000000c0000000200000001800000004100000042 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x2001d74028008018000803000800c074e8e80501400801000400401803000c00c1b1b00200d80d9b360d9b00009 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part221 : Invalid 13 5 0x8080000141000000a10000005080000028400000144000000830000000000000c0000001200000001800000004100000042 12 0 :=
  (@Direct.sound 25 _ _ _ 12 _ 0x407c0b0a10fc68c7c0061421f8d18f801842843f1a31f001085087e3463e006074e8e8050743a00ba0504646020000424200221210030109080080848400cf814e81400d80d9b360d9b00009 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part222 : Invalid 12 5 0x41000000a10000005080000028400000144000000830000000000000c0000000200000001800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x41b363619074e8e8db2030060000c01801803206403 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 19 _ _ _ 0 _ 0x136d800336d8c80019b1b6c32eba6ceba36c80003003 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x46c1b191d074db2003000c6c65d3203 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part221) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part220) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part223 : Invalid 15 6 0x2020000040010000080c0000140400000a1000000508000002840000014400000083000040000000040000001200000019800000004100002042 13 292 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x22308c8400684006001ceba00c037400dd001803749c954a794070007751a310ca94841c230e80019d3a00674001ba018019392a94f280e00674 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part224 : Invalid 15 5 0x2010000040010000080c0000140400000a1000000508000002840000014400000083000000000000440000001200000019800000004100002042 13 292 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x88c2321001a100180073ef80300df0037c00600df2725529e501c001df468c432a521077400c00e10032725529e501c00c74019d75d0063a001800700300073a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part225 : Invalid 15 5 0x2001000040010000080c0000140400000a1000000508000002840000014400000083000000000000040000001200000019800000004100006042 13 292 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x11187c000cf9f0033e0030037c00c9c954a794070033e7400c00e10032725529e501c00c7c019f7df0063e001800700300071d (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part226 : Invalid 14 5 0x10000080c0000140400000a1000000508000002840000014400000083000000000000040000001200000019800000004100002042 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 13 (by decide) (@Direct.sound 10 _ _ _ 13 _ 0x40003 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x1000018007c7c060060060060001c001c003000c003801800380003 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 13 (by decide) (@Direct.sound 4 _ _ _ 13 _ 0x4 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part225) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part224) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part223) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part227 : Invalid 13 5 0x80c0000140400000a1000000508000002840000014400000083000000000000040000001200000019800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x8042420ee8e8e8746c021210703a0d8f8f87cd83e1b0 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part226) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part228 : Invalid 13 5 0x8080000140400000a1000000508000002840000014400000083000000000000040000001200000009800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part227) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 14 _ _ _ 0 _ 0x11d01d360e83a363e03ed83e0f9b0 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 14 _ _ _ 13 _ 0x100040200030180010020010018030018 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part229 : Invalid 15 6 0x2020000040010000080c0000140400000a1000000508000002840000014400000083000040000000040000001200000019800000004100002042 13 292 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x22308c8400684006001ceba00c037400dd001803749c954a794070007751a310ca94841c230e80019d3a00674001ba018019392a94f280e00674 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part230 : Invalid 15 5 0x2010000040010000080c0000140400000a1000000508000002840000014400000083000000000000440000001200000019800000004100002042 13 292 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x88c2321001a100180073ef80300df0037c00600df2725529e501c001df468c432a521077400c00e10032725529e501c00c74019d75d0063a001800700300073a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part231 : Invalid 15 5 0x2001000040010000080c0000140400000a1000000508000002840000014400000083000000000000040000001200000019800000004100006042 13 292 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x11187c000cf9f0033e0030037c00c9c954a794070033e7400c00e10032725529e501c00c7c019f7df0063e001800700300071d (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part232 : Invalid 14 5 0x10000080c0000140400000a1000000508000002840000014400000083000000000000040000001200000019800000004100002042 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 13 (by decide) (@Direct.sound 10 _ _ _ 13 _ 0x40003 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x1000018007c7c060060060060001c001c003000c003801800380003 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 13 (by decide) (@Direct.sound 4 _ _ _ 13 _ 0x4 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part231) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part230) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part229) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part233 : Invalid 13 5 0x80c0000140400000a1000000508000002840000014400000083000000000000040000001200000019800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x8042420ee8e8e8746c021210703a0d8f8f87cd83e1b0 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part232) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part234 : Invalid 13 5 0x8040000140400000a1000000508000002840000014400000083000000000000040000000200000019800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) part233) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x80d81b0 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 16 _ _ _ 13 _ 0x40000e800074000740007401 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part235 : Invalid 12 5 0x40400000a1000000508000002840000014400000083000000000000040000000200000009800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x41b363619074e8e8db2030060000c01801803206403 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x200640190 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) part234) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part228) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x400000e81d004e9d0d8e83a06df3e363e0f836008e80e9b0741d1b1f01f6c1f07cd80203606c01 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part236 : Invalid 11 5 0x31000000508000006840000014400000083000000000000040000000200000001800000004100000042 0 0 :=
  (@Direct.sound 23 _ _ _ 0 _ 0x10f87d900066400199170f87db00066c0019b32b80601800180030030018003003000c00600c01801832322e36365c03 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part237 : Invalid 11 6 0x23000000508000002840000014400000083000004000000040000000200000001800000004100000042 0 0 :=
  (@Direct.sound 19 _ _ _ 0 _ 0x219190c800183ec8322e321903200183ec8322e1f6c1b2e1f6c1b2e000300c030180006030060180c000600c000c003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part238 : Invalid 13 6 0x820000010010000021800000508000002840000014400000083000010000000040000000600000001800000004100000842 11 292 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x4e9d0740f8019d00600300a65900601b200364003006c80033200001401590000a7df3200cc99006647c0300cc8018640000a00664 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part239 : Invalid 13 5 0x810000010010000021800000508000002840000014400000083000000000000140000000600000001800000004100000842 11 292 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x27c03a00374e874000cc83a006e9d000dd320000a0190000a00c0060140060060014c80018001b2018000140320186400664f8c80619003001805001801800532 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part240 : Invalid 13 5 0x801000010010000021800000508000002840000014400000083000000000000040000000600000001800000004100001842 11 292 :=
  (@Direct.sound 19 _ _ _ 11 _ 0xbef9b0066cd803363e018066c00c360000500336640018001806d8000140360186c0066cf8d8061b003001805001801800519 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part241 : Invalid 12 6 0x210000021800000508000002840000014400000083000008000000040000000600000001800000004100000842 11 4 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x2000300018000c003000e8dbe6c060060060030001401400300300180500180180050d8cba6407 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part242 : Invalid 12 5 0x10000021800000508000002840000014400000083000000000000040000000600000001800000004100000842 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x40006c65d3203 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) part241) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x200c003001806 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part240) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part239) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part238) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part243 : Invalid 11 5 0x21800000508000002840000014400000083000000000000040000000600000001800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x400acb2cb200c970028064c8bb6db600dae0366cb8005 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0xb22ed995c001405 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part242) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part244 : Invalid 11 5 0x21000000508000002840000014400000083000000000000040000000200000001800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) part243) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) part237) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x86ccb22e19176ccae0000c6575c03 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) part236) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part235) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part222) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part219) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part245 : Invalid 13 6 0x8200000141000000a0800000508000002840000014400000083000010000000080000000600000001800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 13 _ _ _ 2 _ 0x2e8036f9b0003a36f9b001 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x80d81b0 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 2 (by decide) (@Direct.sound 7 _ _ _ 2 _ 0x20 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 17 _ _ _ 13 _ 0x80300c00c00180300600600c0180600c03003 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 17 _ _ _ 13 _ 0x8010040040008010020020040080200401001 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) (@Direct.sound 16 _ _ _ 13 _ 0x8000f87c00a07c3e005005 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 23 _ _ _ 13 _ 0x80040030008018010008008030018019f005f00c00020087c0100018061f00c02805001003 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part246 : Invalid 14 6 0x1020000028100000141000000a0800000508000002840000014400000083000020000000180000000600000001800000004100000042 13 0 :=
  (@Direct.sound 25 _ _ _ 13 _ 0x20004018000100030010010001003003000300500100100300200400800400014004018030060030000a00600a015d74028028002802eba014014001403 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part247 : Invalid 14 5 0x1002000028100000141000000a0800000508000002840000014400000083000000000000180000000600000001800000204100000042 13 0 :=
  (@Direct.sound 21 _ _ _ 13 _ 0x10010020080500200400800014014000140050080010000280184050040004002804eba014014001401 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part248 : Invalid 14 5 0x1001000028100000141000000a0800000508000002840000014400000083000000000000180000000600000001800000004100002042 13 0 :=
  (@Direct.sound 21 _ _ _ 13 _ 0x80180300c0280300600c0000a00a0001400501800300002803840500c000c00280ceba014014001403 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part249 : Invalid 13 5 0x8100000141000000a0800000508000002840000014400000083000000000000180000000600000001800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 13 _ _ _ 2 _ 0x2e8036f9b0003a36f9b001 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x41d3a3a1b07cf8f8eb60000c01801803606c03 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part248) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) part247) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x80000040001800001000006005 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part246) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part250 : Invalid 12 6 0x43000000a0800000508000002840000014400000083000008000000080000000600000001800000004100000042 0 0 :=
  (@Direct.sound 22 _ _ _ 0 _ 0x10000c006d801b61b84db60036cc800060036c00db0dc26db001b6647613ae800cd8ec275d0019b640001800c018060018000600c03003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part251 : Invalid 12 5 0x41000000a0800000508000002840000014400000083000000000000080000000600000001800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x41b363619074e8e8db20000c0180600c01803206403 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) part250) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x46c1b191d074db20030036018018d8cba6403 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part249) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part245) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part252 : Invalid 14 6 0x1020000028100000140400000a0800000508000002840000014400000083000020000000100000000600000009800000004100000042 13 0 :=
  (@Direct.sound 20 _ _ _ 13 _ 0x100001000c000080018000400008000c00018f9f0ebe7c3b0a11d8508e80300c0319f000c03b19f000c03a0740e80203a074013e0019f7c7508006fbe3b0c27e13ee8000301 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part253 : Invalid 14 5 0x1010000028100000140400000a0800000508000002840000014400000083000000000000300000000600000009800000004100000042 13 0 :=
  (@Direct.sound 20 _ _ _ 13 _ 0x10000211090908020020060020300200400001008030060000180c3e0019f7c7508006fbe3b0c27e13ee8000301 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part254 : Invalid 13 5 0x8100000140400000a0800000508000002840000014400000083000000000000100000000600000009800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x10000ce8d80006746df36f9b0030060 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part253) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part252) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part255 : Invalid 12 4 0x40400000a0800000508000002840000014400000083000000000000000000000600000009800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x41b363619074e8e8db20000c0180600c01803206403 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part254) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part256 : Invalid 14 6 0x82000000810000030010000024800000508000002840000014400000483000020000000100000000600000001800000004100000842 13 0 :=
  (@Direct.sound 17 _ _ _ 13 _ 0x20060066406c8c8000d919007403a3a01d00303000533088400050c8002b27cf875f3e1d8508ec284740a00c0c001403000299 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part257 : Invalid 13 5 0x810000010010000024800000508000002840000014400000483000000000000100000000600000001800000004100000842 11 16 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x10180600605000280014053a36f9b0280503 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 16 _ _ _ 13 _ 0x203006c81a1108000a031900ccb2c80c6400c0c001403000299 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part256) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part258 : Invalid 12 5 0x110000024800000508000002840000014400000483000000000000080000000600000001800000004100000842 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x20300c00c0a0005000280a746df360500a0600060060181400a746df360500c00c0c0014000a005031b326ccb20140500a00a03 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part259 : Invalid 12 4 0x10000024800000508000002840000014400000483000000000000000000000600000001800000004100000842 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 11 (by decide) part258) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x40600c0db4221000140636019b6db018d801818002806000519 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part257) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part260 : Invalid 11 4 0x24800000508000002840000014400000483000000000000000000000600000001800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x1000140b8000ac9b195c3264c97014014005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part259) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part261 : Invalid 13 6 0x820000010010000021800000508000002840000014400000083000010000000040000000600000001800000004100000842 11 292 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x4e9d0740f8019d00600300a65900601b200364003006c80033200001401590000a7df3200cc99006647c0300cc8018640000a00664 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part262 : Invalid 13 5 0x810000010010000021800000508000002840000014400000083000000000000140000000600000001800000004100000842 11 292 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x27c03a00374e874000cc83a006e9d000dd320000a0190000a00c0060140060060014c80018001b2018000140320186400664f8c80619003001805001801800532 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part263 : Invalid 13 5 0x801000010010000021800000508000002840000014400000083000000000000040000000600000001800000004100001842 11 292 :=
  (@Direct.sound 19 _ _ _ 11 _ 0xbef9b0066cd803363e018066c00c360000500336640018001806d8000140360186c0066cf8d8061b003001805001801800519 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part264 : Invalid 12 6 0x210000021800000508000002840000014400000083000008000000040000000600000001800000004100000842 11 4 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x2000300018000c003000e8dbe6c060060060030001401400300300180500180180050d8cba6407 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part265 : Invalid 12 5 0x10000021800000508000002840000014400000083000000000000040000000600000001800000004100000842 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x40006c65d3203 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) part264) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x200c003001806 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part263) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part262) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part261) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part266 : Invalid 11 5 0x21800000508000002840000014400000083000000000000040000000600000001800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x400acb2cb200c970028064c8bb6db600dae0366cb8005 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0xb22ed995c001405 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part265) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part267 : Invalid 11 4 0x20800000508000002840000014400000083000000000000000000000600000001800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part266) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) part260) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part255) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part251) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part268 : Invalid 11 5 0x1400000118000002840000014400000083000000000000060000000200000005800000004100000042 10 10 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x1004d8cba6401064320080200004d8cba64010003219006185b366c66185d3a74db20000c018018db632eba64030400d81b00400c30b66cd8cc30ba74e9b6400018030031b6c65d74c8060801 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part269 : Invalid 11 5 0xc00000118000002840000014400000083000000000000020000000600000005800000004100000042 10 2 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x10040c864016c65d3200802000643200c30b66cd8cc30ba74e9b6400018030031b6c65d74c8060800013632e9900400d81b00400c30b66cd8cc30ba74e9b6400018030031b6c65d74c8060801 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part270 : Invalid 11 5 0x400000118000002840000014400000083000000000000020000000200000005800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 10 (by decide) (@Direct.sound 6 _ _ _ 10 _ 0x801 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) part269) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part268) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x802020040401002020080100403 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x800d81b00406c0d802bae (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x2006c0d802b8363600ae00bae000d8d802b8363600ae (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x2006c0d802b8363600ae00bae000d8d802b8363600ae (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x801b0360081b1b004b801b0360081b1b004b800d81b0057006c0d802b8 (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part271 : Invalid 10 5 0x118000002840000014400000083000000000000020000000200000001800000004100000042 2 0 :=
  (@branch _ _ _ 2 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x400603 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part270) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part272 : Invalid 13 6 0x42000000410000018010000010a000002840000014400000083000010000000080000000200000001800000024100000442 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x400000280002970002ae2e0000055c5c01b00d8d806c00a000a000a5df0f8000a1700055ce9d0dba7436f9f1b7cf8d814014001400140005000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part273 : Invalid 13 5 0x40100000410000018010000010a000002840000014400000083000000000000080000000200000001800000024100001442 12 0 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x10000050000015700000a7c3e00028000028b8000014baeb8000028b8014001400140005000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part274 : Invalid 12 5 0x410000008010000010a000002840000014400000083000000000000080000000200000001800000024100000442 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x4000a0002802814000a0005014d8cba640a05 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part273) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part272) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part275 : Invalid 12 4 0x401000008010000010a000002840000014400000083000000000000000000000200000001800000024100000c42 10 272 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x200000a00000280000564f87c0005000005190000029965900000519002800280028000a000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part276 : Invalid 11 5 0x110000010a000002840000014400000083000000000000040000000200000001800000024100000442 10 0 :=
  (@Direct.sound 24 _ _ _ 10 _ 0x8001400050050280014000a029b1974c8140a000500280a05014028029b1974c814000500280028002800140282e170038a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part277 : Invalid 11 4 0x10000010a000002840000014400000083000000000000000000000200000001800000024100000442 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part276) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x20050500280140a (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part275) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part274) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part278 : Invalid 10 4 0x10a000002840000014400000083000000000000000000000200000001800000024100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0xae2a5ca800e007 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part277) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part279 : Invalid 13 6 0x420000004100000180200000109000002840000014400000083000010000000080000000200000001800000044100000242 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x800000a00014b8002ae2e00000ab8b803601b1b00d8028005000a5df0f800142e001573a7436e9d0dbe7c6df3e360a01400280050002800297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part280 : Invalid 13 5 0x402000004100000180200000109000002840000014400000083000000000000080000000200000001800000144100000242 12 0 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x100000a0000055c000053e1f0002800005170000052ebae0000145c01400280050002800297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part281 : Invalid 12 5 0x4100000080200000109000002840000014400000083000000000000080000000200000001800000044100000242 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x2000a000500a0a000a000a053632e990505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) part280) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part279) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part282 : Invalid 12 4 0x40200000802000001090000028400000144000000830000000000000000000002000000018000000c4100000242 10 272 :=
  (@Direct.sound 18 _ _ _ 10 _ 0x200001400000a00002b27c3e000500000a3200000a65964000028c8028005000a0005000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part283 : Invalid 11 5 0x1200000109000002840000014400000083000000000000040000000200000001800000044100000242 10 0 :=
  (@Direct.sound 23 _ _ _ 10 _ 0x800280014028280028002814d8cba64141400140140a0a05014029b1974c828001401400280050005014170b801c505 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part284 : Invalid 11 4 0x200000109000002840000014400000083000000000000000000000200000001800000044100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part283) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x20050500280140a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part282) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part281) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part285 : Invalid 10 4 0x109000002840000014400000083000000000000000000000200000001800000004100000242 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x42aa8b9500e007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part284) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part286 : Invalid 10 4 0x108000002840000014400000083000000000000000000000200000001800000004100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part285) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part278) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) part271) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part267) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part244) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part287 : Invalid 13 6 0x8200000141000000a0800000502000002840000014400000083000010000000080000000400000001800000024100000042 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x40107c3e0100002000107c3e01004020002010000f87c020002010000800040008020100008000802010008040100401746df3601 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part288 : Invalid 13 5 0x8100000141000000a0800000502000002840000014400000083000000000000180000000400000001800000024100000042 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x1000100847d1a17c0010001004020002eba002000004847d1a17c001008f8f80200000043e3e0080004014028020001004eba002746df3601 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part289 : Invalid 12 5 0x41000000a0800000502000002840000014400000083000000000000080000000400000001800000024100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x30b66c66174e9b6400000a01402805 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 5 _ _ _ 0 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0x5b1974db2005 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0x5b1974db2005 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x5b1974db200a02802805 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part288) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part287) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part290 : Invalid 14 6 0x1020000028100000140800000a0800000502000002840000014400000083000020000000100000000c00000001800000024100000042 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 7 _ _ _ 0 _ 0x5d740 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 19 _ _ _ 0 _ 0x5f08c464646053ef8e8008c464646050e8e82184fc27dd0000 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x13f2be3a86584e8 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 5 _ _ _ 0 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x2f9f0ebe7c3b0a11d8508e8 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 16 _ _ _ 14 _ 0x28c8412a310800246420951884001000001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 18 _ _ _ 14 _ 0x8008c4646460104623232302808c4646460100462323230280000800001 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part291 : Invalid 15 6 0x202000005010000028100000140800000a0800000502000002840000014400000083000040000000300000000c00000001800000024100000042 14 0 :=
  (@Direct.sound 22 _ _ _ 14 _ 0x10000040040008000a000002000200400040014250250010940940040000200000a00000a000050000800001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part292 : Invalid 14 5 0x1010000028100000140800000a0800000502000002840000014400000083000000000000300000000c00000001800000024100000042 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 19 _ _ _ 0 _ 0x5f08c464646053ef8e8008c464646050e8e82184fc27dd0000 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x5f1d84fba002805 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 11 _ _ _ 14 _ 0x80000001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) part291) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part293 : Invalid 13 5 0x8100000140800000a0800000502000002840000014400000083000000000000100000000c00000001800000024100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x236000361b01088484840a00d86c0422121210286c00f9b7cd8 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x4002002000a00080400050040002000200040080275d001 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part292) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part290) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part294 : Invalid 12 4 0x40800000a0800000502000002840000014400000083000000000000000000000c00000001800000024100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x30b66c66174e9b6400000a01402805 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part293) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part295 : Invalid 11 4 0x20800000502000002840000014400000083000000000000000000000400000001800000024100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x59176ccae00500a002805 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part294) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part289) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part296 : Invalid 13 6 0x42000000410000018010000010a000002840000014400000083000010000000080000000200000001800000024100000442 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x400000280002970002ae2e0000055c5c01b00d8d806c00a000a000a5df0f8000a1700055ce9d0dba7436f9f1b7cf8d814014001400140005000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part297 : Invalid 13 5 0x40100000410000018010000010a000002840000014400000083000000000000080000000200000001800000024100001442 12 0 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x10000050000015700000a7c3e00028000028b8000014baeb8000028b8014001400140005000297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part298 : Invalid 12 5 0x410000008010000010a000002840000014400000083000000000000080000000200000001800000024100000442 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x4000a0002802814000a0005014d8cba640a05 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part297) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part296) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part299 : Invalid 12 4 0x401000008010000010a000002840000014400000083000000000000000000000200000001800000024100000c42 10 272 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x200000a00000280000564f87c0005000005190000029965900000519002800280028000a000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part300 : Invalid 11 5 0x110000010a000002840000014400000083000000000000040000000200000001800000024100000442 10 0 :=
  (@Direct.sound 24 _ _ _ 10 _ 0x8001400050050280014000a029b1974c8140a000500280a05014028029b1974c814000500280028002800140282e170038a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part301 : Invalid 11 4 0x10000010a000002840000014400000083000000000000000000000200000001800000024100000442 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part300) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x20050500280140a (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part299) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part298) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part302 : Invalid 10 4 0x10a000002840000014400000083000000000000000000000200000001800000024100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0xae2a5ca800e007 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part301) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part303 : Invalid 10 3 0x102000002840000014400000083000000000000000000000000000001800000024100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) part302) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part295) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part304 : Invalid 13 6 0x8200000141000000a0800000501000002840000014400000083000010000000080000000400000001800000004100000242 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x40307c3e0300006000307c3e0300c060006030000f87c0600060300018000c00180603000180018060300180c0300c03746df3603 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part305 : Invalid 13 5 0x8100000141000000a0800000501000002840000014400000083000000000000180000000400000001800000004100000242 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x4000c0211f4685f000c000c03018001bae801800003211f4685f000c063e3e0180000030f8f806000300a02806000300ceba006746df3603 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part306 : Invalid 12 5 0x41000000a0800000501000002840000014400000083000000000000080000000400000001800000004100000242 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x616cd8cc2e9d36c80000280a01405 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 5 _ _ _ 1 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0x5b1974db2005 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0x5b1974db2005 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0xb632e9b640281401405 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part305) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part304) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part307 : Invalid 14 6 0x1020000028100000140800000a0800000501000002840000014400000083000020000000100000000c00000001800000004100000242 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 7 _ _ _ 1 _ 0x5d740 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x17c23119191829f7c740046232323050e8e82184fc27dd0000 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x13f2be3a86584e8 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 5 _ _ _ 1 _ 0x8 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0x2f9f0ebe7c3b0a11d8508e8 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 16 _ _ _ 14 _ 0x28c8412a310800646420951884003000003 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 18 _ _ _ 14 _ 0x2002311919180c1188c8c8c140462323230180231191918280001800003 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part308 : Invalid 15 6 0x202000005010000028100000140800000a0800000501000002840000014400000083000040000000300000000c00000001800000004100000242 14 0 :=
  (@Direct.sound 22 _ _ _ 14 _ 0x100000c00050030006000006000600c000c00284a04a0061281280180000c00002800005000050001800003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part309 : Invalid 14 5 0x1010000028100000140800000a0800000501000002840000014400000083000000000000300000000c00000001800000004100000242 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x17c23119191829f7c740046232323050e8e82184fc27dd0000 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x2f8ec27dd001405 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 11 _ _ _ 14 _ 0x80000003 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) part308) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part310 : Invalid 13 5 0x8100000140800000a0800000501000002840000014400000083000000000000100000000c00000001800000004100000242 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x8d8000d86c04221212105006c360211090908286c00f9b7cd8 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x10018018005000c06000500c00060006000c0180675d003 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part309) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part307) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part311 : Invalid 12 4 0x40800000a0800000501000002840000014400000083000000000000000000000c00000001800000004100000242 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x616cd8cc2e9d36c80000280a01405 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part310) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part312 : Invalid 11 4 0x20800000501000002840000014400000083000000000000000000000400000001800000004100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0xb22ed995c01405001405 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part311) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part306) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part313 : Invalid 13 6 0x420000004100000180200000109000002840000014400000083000010000000080000000200000001800000044100000242 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x800000a00014b8002ae2e00000ab8b803601b1b00d8028005000a5df0f800142e001573a7436e9d0dbe7c6df3e360a01400280050002800297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part314 : Invalid 13 5 0x402000004100000180200000109000002840000014400000083000000000000080000000200000001800000144100000242 12 0 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x100000a0000055c000053e1f0002800005170000052ebae0000145c01400280050002800297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part315 : Invalid 12 5 0x4100000080200000109000002840000014400000083000000000000080000000200000001800000044100000242 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x2000a000500a0a000a000a053632e990505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) part314) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part313) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part316 : Invalid 12 4 0x40200000802000001090000028400000144000000830000000000000000000002000000018000000c4100000242 10 272 :=
  (@Direct.sound 18 _ _ _ 10 _ 0x200001400000a00002b27c3e000500000a3200000a65964000028c8028005000a0005000517 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part317 : Invalid 11 5 0x1200000109000002840000014400000083000000000000040000000200000001800000044100000242 10 0 :=
  (@Direct.sound 23 _ _ _ 10 _ 0x800280014028280028002814d8cba64141400140140a0a05014029b1974c828001401400280050005014170b801c505 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part318 : Invalid 11 4 0x200000109000002840000014400000083000000000000000000000200000001800000044100000242 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part317) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x20050500280140a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part316) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part315) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part319 : Invalid 10 4 0x109000002840000014400000083000000000000000000000200000001800000004100000242 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x42aa8b9500e007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part318) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part320 : Invalid 10 3 0x101000002840000014400000083000000000000000000000000000001800000004100000242 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) part319) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part312) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part321 : Invalid 12 6 0x2200000021000000c040000008c0000014400000083000008000000040000000100000003800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x8424202000004824000048000024c808646401 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x2000d8d80200d806c0001366c32d9b0cba7465d3a32008646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 9 _ _ _ 10 _ 0x136026405901 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x5b36196cd865d3a32e9d1900601801b66c32d9b0cba7465d3a3203 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0xaa000e8747474010743a3a3a008a80001b00d80002a83a3a020f8f8080e8e8095 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x100c806464032001d0e8e8e802c83a3a02c82121010121212 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x2542a0a80000484aa2a04aa06c6c0154d80aa000e8747474010e8e808255 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part322 : Invalid 13 6 0x820000012080000021000000c040000008c0000014400000083000010000000040000000900000003800000004100000042 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x590c8000e87474740164019001d0e8e8e802c800019003e743a03ee800080003e743a03ee800081b1b0080002 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part323 : Invalid 14 6 0x1020000020010000060800000a1000000c040000008c0000014400000083000020000000040000000900000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039b6c01806d801b6003006d9288d3a58e30070003b6007c1c8e13684019b0066d080300cd8032511a74b1c600e0066c (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part324 : Invalid 14 5 0x1010000020010000060800000a1000000c040000008c0000014400000083000000000000240000000900000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039d7401806e801ba003006e9288d3a58e30070003ba007c1db84018067c019288d3a58e30070031b0066db6c018d8006000e006000736 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part325 : Invalid 14 5 0x1001000020010000060800000a1000000c040000008c0000014400000083000000000000040000000900000003800000004100003042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x51c27508033a00cea1006019d0064a234e9638c01c00ce9b84018067c019288d3a58e30070031d00675d74018e8006000e00600071b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part326 : Invalid 13 5 0x10000060800000a1000000c040000008c0000014400000083000000000000040000000900000003800000004100001042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) (@Direct.sound 10 _ _ _ 12 _ 0x40003 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x100000c01d1d01801801801800038001c003000c001c00c000e0363603 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x200 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part325) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part324) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part323) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part327 : Invalid 12 5 0x60800000a1000000c040000008c0000014400000083000000000000040000000900000003800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x201db6db06cc8070d832eba0eb23a190 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part326) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part328 : Invalid 12 5 0x2080000021000000c040000008c0000014400000083000000000000040000000900000003800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x2000d8d80200d806c0001366c32d9b0cba7465d3a32008646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80f8f80802e8dbe6c04000407c7c04746df36026c65d36c81900c10185b36330ba74db2006c6400c1 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 0 (by decide) part327) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x454a82a15 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part322) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part329 : Invalid 14 6 0x42000000848000012040000221000000c040000008c000001440000108300002000000004000000110000000b800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part330 : Invalid 13 5 0x848000012040000021000000c040000008c000001440000108300000000000004000000110000000b800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part329) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part331 : Invalid 13 5 0x808000012040000021000000c040000008c000001440000008300000000000004000000110000000b800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x400d806c0001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) part330) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x40000 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part332 : Invalid 12 5 0x2040000021000000c040000008c000001440000008300000000000004000000010000000b800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x8424202000004824000048000024c808646401 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part331) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x2000024aaaa80000915 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x8000012000009540000486db01540000915003601b000055 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part333 : Invalid 11 5 0x210000004040000008c0000014400000083000000000000040000000100000003800000004100000042 9 18 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x100006060603000600000c03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x80000900000907c7c04024121b361974e8c80203206401012e01645db2e000d9176cb80c101702e00800c1 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part332) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part328) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part321) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part334 : Invalid 13 6 0x420000002100000120800000c040000008c0000014400000083000010000000080000000500000003800000004100000042 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x590c8000e87474740164019001d0e8e8e802c800019003e743a03ee800080003e743a03ee800081b1b0080002 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part335 : Invalid 14 6 0x1020000020010000061000000a0800000c040000008c0000014400000083000020000000080000000500000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039b6c01806d801b6003006d9288d3a58e30070003b6007c1c8e13684019b0066d080300cd8032511a74b1c600e0066c (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part336 : Invalid 14 5 0x1010000020010000061000000a0800000c040000008c0000014400000083000000000000280000000500000003800000004100001042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x4210423f08019f00180039d7401806e801ba003006e9288d3a58e30070003ba007c1db84018067c019288d3a58e30070031b0066db6c018d8006000e006000736 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part337 : Invalid 14 5 0x1001000020010000061000000a0800000c040000008c0000014400000083000000000000080000000500000003800000004100003042 12 292 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x51c27508033a00cea1006019d0064a234e9638c01c00ce9b84018067c019288d3a58e30070031d00675d74018e8006000e00600071b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part338 : Invalid 13 5 0x10000061000000a0800000c040000008c0000014400000083000000000000080000000500000003800000004100001042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) (@Direct.sound 10 _ _ _ 12 _ 0x40003 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x100000c01d1d01801801801800038001c003000c001c00c000e0363603 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x200 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part337) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part336) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part335) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part339 : Invalid 12 5 0x61000000a0800000c040000008c0000014400000083000000000000080000000500000003800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x201db6db06cc8070d832eba0eb23a190 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part338) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part340 : Invalid 12 5 0x2100000020800000c040000008c0000014400000083000000000000080000000500000003800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x2000d8d80200d806c0001366c32d9b0cba7465d3a32008646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80f8f80802e8dbe6c04000407c7c04746df36026c65d36c81900c10185b36330ba74db2006c6400c1 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 0 (by decide) part339) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x45cb82e17 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part334) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part341 : Invalid 14 6 0x102000002810000012040000024800000c040000008c000001440000048300002000000010000000050000000b800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part342 : Invalid 13 5 0x810000012040000024800000c040000008c000001440000048300000000000010000000050000000b800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part341) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part343 : Invalid 13 5 0x810000012040000020800000c040000008c000001440000008300000000000010000000050000000b800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x400d806c0001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 12 (by decide) part342) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x40000 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part344 : Invalid 12 4 0x2040000020800000c040000008c000001440000008300000000000000000000050000000b800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x2000142d9b1985d3a6d900363200608646401 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x194f80002fa53e0001be36000054000003601b000055 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part343) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part345 : Invalid 11 4 0x208000004040000008c0000014400000083000000000000000000000500000003800000004100000042 9 18 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part344) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part340) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part346 : Invalid 14 6 0x82000000448000022100000120400000c040000008c0000014400001083000020000000080000001100000007800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part347 : Invalid 13 5 0x448000002100000120400000c040000008c0000014400001083000000000000080000001100000007800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part346) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part348 : Invalid 13 5 0x408000002100000120400000c040000008c0000014400000083000000000000080000001100000007800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 14 _ _ _ 11 _ 0x400d806c0001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 11 (by decide) part347) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x40000 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part349 : Invalid 12 5 0x2100000020400000c040000008c0000014400000083000000000000080000000100000007800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x8424202000004824000048000024c808646401 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part348) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x2000024baeb80000917 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x8000012000004800012b86db015c0000917003601b000057 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part350 : Invalid 14 6 0x102000002410000002480000120400000c040000008c0000014400000883000020000000100000000900000007800000004100000042 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x8000200600020001807c7c043e3e0210908084242020f8f809f3e1d7cf8761423b0a11d017c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part351 : Invalid 13 5 0x410000002480000120400000c040000008c0000014400000883000000000000100000000900000007800000004100000042 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x4000ce8d80019d1b7cdbe6c (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x4000108848484040100c020100020301800307c7c043e3e0203e3e027c0067df1d84006fbe3b0c27e13ee8001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part350) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part352 : Invalid 12 4 0x2480000020400000c040000008c0000014400000883000000000000000000000900000007800000004100000042 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x616cd8cc2e9d36c801b19003 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part351) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part353 : Invalid 12 4 0x2080000020400000c040000008c0000014400000083000000000000000000000900000007800000004100000042 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x801b00d80002000000d806c00010646401 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) part352) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x100003294f80002fa53e0001be320000c80002 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part354 : Invalid 11 4 0x204000004040000008c0000014400000083000000000000000000000100000007800000004100000042 9 18 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part353) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part349) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part355 : Invalid 11 5 0x208000004140000008c0000014400000083000000000000020000000500000003800000004100000042 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x400d9b0cba74640100b2c802d8cba6401000020013632e99004c8bb665702e018202e05c017d9322efb66ccae0003006006322ed9700c1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part356 : Invalid 10 5 0x140000008c0000014400000083000000000000020000000100000003800000004100000042 9 2 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0xae2ac97540170382a07 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x400603 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 21 _ _ _ 10 _ 0x824109080809090932021919004000142d9b1985d3a6d900363200608646401000c1 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part355) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x1000901f1f0101219016016645db32b81700c1645db2e000d9176cb80c17d9322efb66ccae0003006006322ed9700c1 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x8240907c7c0402c161b361974e8c80203206401012e01645db2e000d9176cb80c101702e00800c1 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part357 : Invalid 10 4 0x40000008c0000014400000083000000000000000000000100000003800000004100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x1000020202010002000004012e2ac97540170380241 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part356) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part354) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part345) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part333) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part358 : Invalid 10 5 0x80000008c0000014400000083000000000000000400000300000001900000004100000042 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x40002bae00b22ed970059176cb80200004c8bb65c0100002001322ed970041517540a80608545401 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x20701c02c8bb65c010b8b80200b22ed9700400e1717004baa2a0083aa01 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x2010040404040040402c8bb665702e018200402004040e8e8081d1d0100402c8bb665702e0182 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x82e0217170040002645db32b81700c10b8b802 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x401c000254bae5d7008025400095 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x5500a8055002a8000aa (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x2002a0100aa0200aa2aa95540200aa (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x16db2a00202a80002a8000552e01700800950070000aa (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part359 : Invalid 9 5 0x8c0000014400000083000000000000000400000100000001900000004100000042 3 0 :=
  (@branch _ _ _ 3 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x2a89ae553001c07 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) (@Direct.sound 13 _ _ _ 3 _ 0x2262654aa6020080100200200803 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part358) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part360 : Invalid 9 4 0x8c0000014400000083000000000000000000000100000001800000004100000042 2 0 :=
  (@branch _ _ _ 2 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 3 (by decide) part359) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part357) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part361 : Invalid 9 3 0x840000014400000083000000000000000000000000000001800000004100000042 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 2 (by decide) part360) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part320) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part303) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part286) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part362 : Invalid 13 6 0x810000014200000092000000110000006010000004c0000008300000c000000120000000080000000800000004100000142 12 0 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x8000fbe01a6006069a6007df00d30000c0d34c1374dba6db00000a00001400001400001406e9b74db6000a000a0005000280d3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part363 : Invalid 12 6 0x4200000092000000110000006010000004c0000008300000c000000020000000080000000800000004100000142 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 9 (by decide) (@Direct.sound 4 _ _ _ 9 _ 0x4 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 18 _ _ _ 9 _ 0x40043081821840c00000c01b665b32c8002800280014000a03 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 9 (by decide) (@Direct.sound 5 _ _ _ 9 _ 0x203 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x12626264ce9b74db6000a000a0005000280d3 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part362) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part364 : Invalid 12 6 0x4100000092000000110000006010000004c000000830000040000000a0000000080000000800000004100000142 11 0 :=
  (@Direct.sound 22 _ _ _ 11 _ 0x10010c2066c0021840cd9310c206006c21840c00d93264c64c80300c03018980601b665b32c8140a0280a034c0043081821840c00000c01b665b32c8002800280014000a034c253 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part365 : Invalid 11 6 0x12100000110000006010000004c00000083000004000000020000000080000000800000004100000542 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x80601806031b32d99640a050140501b665b32c8002800280014000a0374cba64007c00281f000a00120d996ccb2000a000a0005000280ce9974c800f800503e001400240243 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part366 : Invalid 11 6 0x12000000110000006010000004c00000083000004000000020000000080000000800000004100000142 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 9 (by decide) part365) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x80300603003000c0303 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x80300603003000c0303 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 9 (by decide) (@Direct.sound 10 _ _ _ 9 _ 0x101802430180c0b8243 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 19 _ _ _ 1 _ 0x2c9764bae1d3a1b74e86df3e36f9f1b053a7436e9d0dbe7c6df3e360a3a7436e9d0dbe7c6df3e360a3a7436e9d0dbe7c6df3e360a01609 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0x5f36f9b03e00f9b006c3601082100000a00361b00841080000503e00f9b0484c253 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part364) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part363) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part367 : Invalid 12 6 0x2200000010800000910000006010000004c00000083000008000000020000000480000000800000004100000142 10 0 :=
  (@Direct.sound 25 _ _ _ 10 _ 0x57000180c00c2e0030035c01ae7403006b8006b802e7c0d80042000140008400029f0366c0036036000a00b8003030301801803000600300180c0300c0300c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part368 : Invalid 11 5 0x10800000110000006010000004c00000083000000000000020000000480000000800000004100000142 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 12 _ _ _ 10 _ 0x40181803006645db32b8014303 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x8006643200028006321900014c86400056432000280603 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x2006c8bb665702e0143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x1000a802a006a80301aa006a8018000c00060019505401806a85555401aa001800c0180d5 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part367) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part369 : Invalid 12 6 0x2200000010400000910000006010000004c00000083000008000000020000000080000004800000004100000142 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x15c0006030030b800c00d7006b9d00c01ae001ae00b86c6c0a00b8003030301801803000600300180c0300c0300c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part370 : Invalid 11 5 0x10400000110000006010000004c00000083000000000000020000000080000004800000004100000142 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) (@Direct.sound 12 _ _ _ 10 _ 0x40181803006645db32b8014303 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x800619190280060c8c81432320519190280603 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x1003645db32b80143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x10000542a006a80301aa006a8018000c00060019505401806a85555401aa001800c0180d5 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part369) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part371 : Invalid 13 6 0x810000014200000090100000110000006010000004c00000083000008000000120000000080000000800000004100000542 12 0 :=
  (@Direct.sound 18 _ _ _ 12 _ 0x21374dba6db00000a000014000014000014069ba6dd36d80000500000a00000a00000a03 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part372 : Invalid 12 6 0x4200000090100000110000006010000004c00000083000008000000020000000080000000800000004100000542 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 18 _ _ _ 9 _ 0x2e9b74db60000140000280000280000280c (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 9 (by decide) (@Direct.sound 5 _ _ _ 9 _ 0x403 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 21 _ _ _ 12 _ 0xbe6df3607c01f3600d86c021042000014006c3601082100000a07c01f3609 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part371) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x43a6dd36d80000500000a00000a00000a03 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part373 : Invalid 12 5 0x4100000090100000110000006010000004c000000830000000000000a0000000080000000800000004100000542 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x9d36e9b6c0000280000500000500000501934d33a6dd36d80000500000a00000a00000a0313 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part374 : Invalid 11 6 0x12100000110000006010000004c00000083000004000000020000000080000000800000004100000542 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x80601806031b32d99640a050140501b665b32c8002800280014000a0374cba64007c00281f000a00120d996ccb2000a000a0005000280ce9974c800f800503e001400240243 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part375 : Invalid 11 5 0x10100000110000006010000004c00000083000000000000020000000080000000800000004100000542 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) (@Direct.sound 24 _ _ _ 9 _ 0x2001800c0060300c0300c0301800300c060003000180060180600300cc8bb66570028603 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 9 (by decide) (@Direct.sound 24 _ _ _ 9 _ 0x4003001800c0601806018060300060180c00060003000c0300c0060199176ccae05c028603 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) part374) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part373) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part372) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part376 : Invalid 11 6 0x21000000510000002210000004c00000083000001000000060000000080000000800000004100000142 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x10e9b74db6000a000a0005000280c74dba6db000500050002800140600c0180300c64bb25d70140a0280a0309 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part377 : Invalid 10 6 0x110000002210000004c00000083000001000000020000000080000000800000004100000142 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0xae5572aa824050280a028 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0x55000007 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0x55000005 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x15caae5550d8cba6414d8cba64146c65d320a3632e9905009 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 1 (by decide) (@Direct.sound 8 _ _ _ 1 _ 0x15409009 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x174cba64007c00281f000a001274cba64007c00281f000a001209 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part376) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part378 : Invalid 10 5 0x110000002010000004c00000083000000000000020000000080000000800000004100000142 8 28 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) part377) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part375) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part370) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part368) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part366) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part379 : Invalid 12 6 0x4200000091000000108000006010000004c00000083000008000000040000000280000000800000004100000142 9 0 :=
  (@Direct.sound 25 _ _ _ 9 _ 0x57000180c00c2e0030035c01ae7403006b8006b802e7c0d80042000140008400029f0366c0036036000a00b8003030301801803000600300180c0300c0300c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part380 : Invalid 11 5 0x11000000108000006010000004c00000083000000000000040000000280000000800000004100000142 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x40181803006645db32b8014303 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 16 _ _ _ 9 _ 0x8006643200028006321900014c86400056432000280603 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 9 (by decide) (@Direct.sound 11 _ _ _ 9 _ 0x2006c8bb665702e0143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x100098026006980301a600698018000c00060019304c01806984d34c01a6001800c0180d3 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part379) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part381 : Invalid 11 4 0x10400000108000006010000004c00000083000000000000000000000280000004800000004100000142 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x403001ba36f9b0300613000604cd89ba36f9b034c0069818181a6001ba36f9b03000303a36f9b030199176ccae0050d30060600c0199176ccae0050c0d3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part382 : Invalid 10 4 0x108000002010000004c00000083000000000000000000000280000000800000004100000142 8 28 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part381) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part380) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part383 : Invalid 12 6 0x4200000091000000104000006010000004c00000083000008000000040000000080000002800000004100000142 9 0 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x15c0006030030b800c00d7006b9d00c01ae001ae00b86c6c0a00b8003030301801803000600300180c0300c0300c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part384 : Invalid 11 5 0x11000000104000006010000004c00000083000000000000040000000080000002800000004100000142 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x40181803006645db32b8014303 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 14 _ _ _ 9 _ 0x800619190280060c8c81432320519190280603 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 9 (by decide) (@Direct.sound 11 _ _ _ 9 _ 0x1003645db32b80143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x100004c26006980301a600698018000c00060019304c01806984d34c01a6001800c0180d3 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part383) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part385 : Invalid 11 4 0x10800000104000006010000004c00000083000000000000000000000480000002800000004100000142 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x403001ba36f9b0300613000604cd89ba36f9b034c0069818181a6001ba36f9b03000303a36f9b030199176ccae0050d30060600c0199176ccae0050c0d3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part386 : Invalid 10 4 0x104000002010000004c00000083000000000000000000000080000002800000004100000142 8 28 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part385) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part384) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part387 : Invalid 13 6 0x220000004200000091000001101000006010000004c00000083000018000000040000000080000000800000004100000342 12 0 :=
  (@Direct.sound 17 _ _ _ 12 _ 0xae74dba6db00000a00001400001400001406e9b74db60000140000280000280000280d7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part388 : Invalid 12 6 0x4200000091000000101000006010000004c00000083000008000000040000000080000000800000004100000342 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x4003001800c06018060180603 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x4003001800c06018060180603 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x40300c03018d996ccb2050280a0280db32d996400140014000a000501ba65d32003e00140f80050009 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x4e9b74db60000140000280000280000280d7 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part387) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part389 : Invalid 12 5 0x4100000091000000101000006010000004c000000830000000000000c0000000080000000800000004100000342 11 0 :=
  (@Direct.sound 23 _ _ _ 11 _ 0x274dba6db00000a000014000014000014060018060300018000c00300c0300060180c00060003000c0300c98269a64d300601a63665b32c8002800280014000a030180d3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part390 : Invalid 12 5 0x4020000091000000101000006010000004c00000083000000000000040000000080000000800000084100000342 11 0 :=
  (@Direct.sound 23 _ _ _ 11 _ 0x5f36f9b03e00f9b006c3601082100000a00361b00841080000503e00f9b04a6e9974c800f800503e001400253 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part391 : Invalid 11 6 0x13000000101000006010000004c00000083000004000000040000000080000000800000004100000342 9 0 :=
  (@Direct.sound 21 _ _ _ 9 _ 0x4e9b74db60000140000280000280000280c74dba6db00000a0000140000140000140600603 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part392 : Invalid 11 5 0x11000000101000006010000004c00000083000000000000040000000080000000800000004100000342 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) part391) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x20180486c8bb665702e0143645db32b80143 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part390) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part389) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part388) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part393 : Invalid 10 4 0x101000002010000004c00000083000000000000000000000080000000800000004100000342 8 28 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part392) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part394 : Invalid 11 6 0x22000000520000002110000004c00000083000006000000010000000080000000800000004100000142 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x874dba6db00050005000280014063a6dd36d8002800280014000a0300600c01806325d92eb80a050140501809 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part395 : Invalid 10 6 0x120000002110000004c00000083000002000000010000000080000000800000004100000142 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0xae5572aa824050280a028 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0x55000007 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0x55000005 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x15caae5550d8cba6414d8cba64146c65d320a3632e9905009 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 1 (by decide) (@Direct.sound 9 _ _ _ 1 _ 0x2a80900b (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 8 _ _ _ 10 _ 0x21209009 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part394) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part396 : Invalid 10 5 0x110000002110000004c00000083000000000000030000000080000000800000004100000142 9 0 :=
  (@Direct.sound 22 _ _ _ 9 _ 0x801d7403003075d00c00066ccb665902814050140600601806033665b32c8140a0280a03325d92eb80a0501405018240120a8baa0048090d72ab95543632e99053632e99051b1974c828d8cba64140243 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part397 : Invalid 10 5 0x108000002110000004c00000083000000000000010000000280000000800000004100000142 9 0 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x40180006006006006000a32190001400643200028001415175405c0282a0e1aa00000a18545d5000a005143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part398 : Invalid 10 5 0x104000002110000004c00000083000000000000010000000080000002800000004100000142 9 0 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x8030000c00c00c00c001c191902800323205000382a2ea80b80a2a0286a800003861517540038007143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part399 : Invalid 10 5 0x101000002110000004c00000083000000000000010000000080000000800000004100000342 9 0 :=
  (@Direct.sound 23 _ _ _ 9 _ 0x10d996ccb2000a000a0005000280c018060180c6ccb6659028140501406d996ccb2000a000a0005000280c241202e090cb955caaa090140a0280a030a8baa001400a2861517540038007143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part400 : Invalid 9 5 0x110000004c00000083000000000000010000000080000000800000004100000142 8 12 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x95152a995152a9aa54a9354a9526981209024048050280a028 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part399) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part398) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part397) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part396) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part395) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part401 : Invalid 10 5 0x110000002090000004c00000083000000000000020000000180000000800000004100000142 9 0 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x20060062eb80603035d700c0db601801800302e32b80050d75c032aa806b8ab25d5000a00a185c545cab25d50000e18545d5000a005143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part402 : Invalid 13 6 0x420000004100000180200000105000002090000004c00000083000010000000080000000180000002800000044100000342 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x8e80000a00014b8002ae2e00000ab8b803601b1b00d8028005052e0a17055ce9d0dba7436f9f1b7cf8d82805000a0a00050297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part403 : Invalid 12 5 0x4100000080200000105000002090000004c00000083000000000000080000000180000002800000044100000342 10 16 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80028001402828140a053632e990505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x400002800001570000140a0000145c000014baeb80000517005000a0a00050297 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part402) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part404 : Invalid 11 4 0x200000105000002090000004c00000083000000000000000000000180000002800000044100000342 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x10005000280505028140a6c65d320a0a000a00a05050053632e990500028028005050280a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80000500000280000ac814000028c8000029965900000a3200a001414000a0517 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part403) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part405 : Invalid 10 4 0x105000002090000004c00000083000000000000000000000180000002800000004100000342 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x15c54b95007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part404) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part406 : Invalid 10 4 0x104000002090000004c00000083000000000000000000000180000002800000004100000142 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part405) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0x42e2a2e5592ea80007 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x800300c0074c818000c0003a640c03 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part407 : Invalid 13 6 0x420000004100000180200000105000002090000004c00000083000010000000080000000180000002800000044100000342 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x8e80000a00014b8002ae2e00000ab8b803601b1b00d8028005052e0a17055ce9d0dba7436f9f1b7cf8d82805000a0a00050297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part408 : Invalid 12 5 0x4100000080200000105000002090000004c00000083000000000000080000000180000002800000044100000342 10 16 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80028001402828140a053632e990505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x400002800001570000140a0000145c000014baeb80000517005000a0a00050297 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part407) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part409 : Invalid 11 4 0x200000105000002090000004c00000083000000000000000000000180000002800000044100000342 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x10005000280505028140a6c65d320a0a000a00a05050053632e990500028028005050280a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80000500000280000ac814000028c8000029965900000a3200a001414000a0517 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part408) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part410 : Invalid 10 4 0x105000002090000004c00000083000000000000000000000180000002800000004100000342 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x15c54b95007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part409) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part411 : Invalid 10 4 0x101000002090000004c00000083000000000000000000000180000000800000004100000342 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) part410) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x215175400280145 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 24 _ _ _ 10 _ 0x4003001800c0601806018060300060180c00060003000c0300c0060199176ccae05c028603 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part412 : Invalid 9 4 0x90000004c00000083000000000000000000000180000000800000004100000142 8 4 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x8541526098130050140140a0050028014904c01402cb (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part411) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part406) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) (@Direct.sound 22 _ _ _ 9 _ 0x803018000c000601806d8cba6406000300c06018030066c65d320305c6570014301971564baa00140143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part401) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part413 : Invalid 10 5 0x110000002050000004c00000083000000000000020000000080000001800000004100000142 9 0 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x20060062eb80603035d700c0db601801800302e32b801435d700caaa0185c545cab25d50000a1ae2ac9754003803861517540038007143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part414 : Invalid 13 6 0x420000004100000180200000109000002050000004c00000083000010000000080000000280000001800000044100000342 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x8e80000a00014b8002ae2e00000ab8b803601b1b00d8028005052e0a17055ce9d0dba7436f9f1b7cf8d82805000a0a00050297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part415 : Invalid 12 5 0x4100000080200000109000002050000004c00000083000000000000080000000280000001800000044100000342 10 16 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80028001402828140a053632e990505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x400002800001570000140a0000145c000014baeb80000517005000a0a00050297 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part414) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part416 : Invalid 11 4 0x200000109000002050000004c00000083000000000000000000000280000001800000044100000342 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x10005000280505028140a6c65d320a0a000a00a05050053632e990500028028005050280a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80000500000280000ac814000028c8000029965900000a3200a001414000a0517 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part415) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part417 : Invalid 10 4 0x109000002050000004c00000083000000000000000000000280000001800000004100000342 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x15c54b95007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part416) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part418 : Invalid 10 4 0x108000002050000004c00000083000000000000000000000280000001800000004100000142 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part417) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0x42e2a2e5592ea80005 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x800300c0074c818000c0003a640c03 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part419 : Invalid 13 6 0x420000004100000180200000109000002050000004c00000083000010000000080000000280000001800000044100000342 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x8e80000a00014b8002ae2e00000ab8b803601b1b00d8028005052e0a17055ce9d0dba7436f9f1b7cf8d82805000a0a00050297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part420 : Invalid 12 5 0x4100000080200000109000002050000004c00000083000000000000080000000280000001800000044100000342 10 16 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x80028001402828140a053632e990505 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x400002800001570000140a0000145c000014baeb80000517005000a0a00050297 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part419) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part421 : Invalid 11 4 0x200000109000002050000004c00000083000000000000000000000280000001800000044100000342 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x10005000280505028140a6c65d320a0a000a00a05050053632e990500028028005050280a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x80000500000280000ac814000028c8000029965900000a3200a001414000a0517 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part420) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part422 : Invalid 10 4 0x109000002050000004c00000083000000000000000000000280000001800000004100000342 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 10 _ _ _ 2 _ 0x15c54b95007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part421) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part423 : Invalid 10 4 0x101000002050000004c00000083000000000000000000000080000001800000004100000342 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) part422) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x8545d5000e001c5 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 24 _ _ _ 10 _ 0x2001800c0060300c0300c0301800300c060003000180060180600300cc8bb66570028603 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part424 : Invalid 9 4 0x50000004c00000083000000000000000000000080000001800000004100000142 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x85415260981300701c01c0e007003801c904c01c02cb (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part423) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) (@Direct.sound 22 _ _ _ 9 _ 0x803018000c000601806d8cba6406000300c06018030066c65d320305c657001c301971564baa001c01c3 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part418) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part413) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part425 : Invalid 9 4 0x10000004c00000083000000000000000000000080000000800000004100000142 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 8 (by decide) part424) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) part412) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) part400) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 8 (by decide) part393) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) part386) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part382) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part378) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part426 : Invalid 9 5 0x20000004c00000083000000000000000100000080000000800000014100000052 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x41400500e00e28002ae2a5ca8038a00e00e01400e2ae2a5ca8038a1300e0249 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) (@Direct.sound 16 _ _ _ 8 _ 0x4050050038028a00a00a000eb8a972a00e285c01400a2ae2a5ca8038a1300a0249 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x8160900904800280038150380028028a1500a000e00e282400a28038a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 8 (by decide) (@Direct.sound 14 _ _ _ 8 _ 0x205c0141532626025326 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) (@Direct.sound 10 _ _ _ 8 _ 0xa626054c0a99326015302a6 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) (@Direct.sound 13 _ _ _ 8 _ 0x2989970054c0a99326015302a6 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) (@Direct.sound 10 _ _ _ 8 _ 0xa64c2609094c134d304a6 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) (@Direct.sound 14 _ _ _ 8 _ 0x8090484a626265454b80280a4d5150280a4c130b802a602a6 (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part427 : Invalid 8 5 0x4c00000083000000000000000100000080000000800000004100000052 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 4 (by decide) (@Direct.sound 16 _ _ _ 4 _ 0x1024891025102404800913005000500a28980a000e00714014240a09 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 8 (by decide) part426) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part428 : Invalid 8 4 0x4c00000083000000000000000000000080000000800000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part427) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 8 (by decide) part425) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part429 : Invalid 8 3 0x4400000083000000000000000000000000000000800000004100000042 7 0 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) part428) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) part361) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part216) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part430 : Invalid 12 6 0x120000002200000049000000888000003010000000700000c0000000200000001000000004000000041000000c2 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x551b00d50a81b360355d1b7cd80dd1b7cd81aaa8db60354641b00c6db01956c65d32018d8061b36031b6c061b00c6db01812326406a9d1b7cd81864c80d53632e990181d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part431 : Invalid 12 6 0x11000000220000004900000088800000301000000070000040000000a00000001000000004000000041000000c2 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x100aba36f9b01ba36f9b01ba36f9b03546db01aa001506c03746df3606a806db01aa1b00dd1b7cd81aa006a9d1b7cd81864c80d500e8dbe6c0c03b632e99036c65d3206190642aa15 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part432 : Invalid 12 6 0x10800000220000004900000088800000301000000070000040000000200000009000000004000000041000000c2 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x254005400746df36061b06c2aa5406db01953632e9901932050c0c806c80364036c64c806a9b1974c80c0ea80746df360601db1974c81b632e99030c832155000c99028383864c8155 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part433 : Invalid 11 6 0x220000005900000028800000301000000070000040000000200000001000000004000000041000000c2 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x8071900ce8dbe6c03746df3606746df360180e8dbe6c0dd1b7cd8180e320186c031b00c36018d80606c030c806320182e5c0b645cb8d8cba640c245c0b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part434 : Invalid 11 6 0x220000004900000008900000301000000070000040000000200000001000000004000000041000001c2 10 0 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x1064018c8031b1974c81b632e99030d80303600c3200c2e00d705c05645db2e00db20032640a06001700b85c5c1705c00a172e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part435 : Invalid 11 6 0x220000004900000008800000301000000070000040000000200000001000000004000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) part434) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x100532030d80cd80c06c80cb80a00a181ae028028603 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x100d8061900c00d8061932030d80601900cb803172e02e5c0a1807 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 10 (by decide) part433) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x1003ad800d9b02aa6401215000c99028383864c8155 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x8a855502a0018060300c0c06030354006000c0300c05036c65d3264255 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part432) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part431) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part430) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part436 : Invalid 12 6 0x42000000a10000004900000008800000301000000070000080000000600000001000000004000000041000000c2 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x204400060061103a00c1c0060501c091b006880006c03440d8060544d8cba64064c8143006c6c030d8cba640c1b01406c64d80a1b36d8c8643a75d32018c8d9901a2d8d806191900c65901b23200d1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part437 : Invalid 12 5 0x50800000a10000004900000088800000301000000070000000000000600000009000000004000000041000000c2 1 0 :=
  (@Direct.sound 19 _ _ _ 1 _ 0x4074e80a0536d800d8c80d9b0140ad800db66db015b32e800e9b003ae9d740536c80e050050140a028140500c8c805640159001401402800a028140505 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part438 : Invalid 12 5 0x40800000a10000004900000008800000301000000070000000000000600000009000000004000000041000000c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 8 (by decide) (@Direct.sound 16 _ _ _ 8 _ 0x8005360c8015b36db63665d0d9b6db1b3202800a006464320000a18cb203 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 16 _ _ _ 8 _ 0x200d8d8061b1974c818360280d8c9b014366db190c874eba6403191b3203 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 1 (by decide) part437) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 8 (by decide) (@Direct.sound 10 _ _ _ 8 _ 0x200640d8d80600d806 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x1000054401f003440050148802a200fba3a006881b000fba3a006441b360345b1b00d1 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part439 : Invalid 12 5 0x40100000a10000004900000008800000301000000070000000000000600000001000000004000000041000008c2 11 0 :=
  (@Direct.sound 17 _ _ _ 11 _ 0x84401b00d11b6c0611044e888222222089b1b00c3232018cb203646401a20014d8320056cdb6d8d9974366db6c6cc80a0028019190c800028632c80d1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part440 : Invalid 11 6 0x230000004900000008800000301000000070000040000000600000001000000004000000041000000c2 8 0 :=
  (@Direct.sound 22 _ _ _ 8 _ 0x13632e9901824e8dbe6c0ce8dbe6c0cd8cba640c0d8cba640db193201b632e990307001b632e99321201d6c006cd8140e645cb8d8cba640c245cb80b970286b80a00a1b22ed97006d90019320503 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part441 : Invalid 12 5 0x11000000218000004900000088800000301000000070000000000000e00000005000000004000000041000000c2 11 0 :=
  (@Direct.sound 18 _ _ _ 11 _ 0x400e8dbe6c0c0e80a740e8d8e80a0e9d746c1b07cfbe6c0c000a1080600a02805085f1f00c0085f1f00c03a029d03a363a0283a75d1b06c1f3ef9b033632e9903 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part442 : Invalid 11 5 0x218000004900000008800000301000000070000000000000600000005000000004000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x86cd80a32c82e1932029919659192ed864cb2c8c9701400a0a05002e2e170000050505 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 10 _ _ _ 1 _ 0x8b970172e05 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x80c00280029b1974db20028050c320c85 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x400063a36f9b033632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part441) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x100e8dbe6c0c076c65d3206d8cba640c320c85 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part443 : Invalid 11 5 0x210000004900000008800000301000000070000000000000600000001000000004000000041000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x80064c815965900076c65d32643864c8140003803632e99321c032640a09 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) part442) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) part440) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x2064036401b201b6326403003a00c0d8c9900cb803645db32b80143 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part439) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part438) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part436) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part444 : Invalid 12 6 0x12000000208000004900000088800000301000000070000080000000200000005000000004000000041000000c2 11 0 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x15401d1b7cd80dd1b7cd80d5152ae8dbe6c0dd1b7cd81aa54a8a86cd80c6db0186c030db6031b00c3264060eaba36f9b03000d8cba640d5746df3606746df36066c65d3206a8030c832155 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part445 : Invalid 12 5 0x11800000208000004900000088800000301000000070000000000000a0000000d000000004000000041000000c2 10 0 :=
  (@Direct.sound 18 _ _ _ 10 _ 0x400e8dbe6c0c0e80a740e8d8e80a0e9d746c1b07cfbe6c0c000a1080600a02805085f1f00c0085f1f00c03a029d03a363a0283a75d1b06c1f3ef9b033632e9903 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part446 : Invalid 12 5 0x11000000208000004900000088800000301000000070000000000000a00000005000000004000000041000000c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) part445) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 12 _ _ _ 10 _ 0x2e8dbe6c0c003632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 18 _ _ _ 12 _ 0x400142100c0140500a10be3e018010be3e018a801c2d800540e80a740e8d8e80a0e9d746c1b07cfbe6c0d5 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x8018c8e8dbe6c0c00746df3606074053a0746c7405074eba360d83e7df3606 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part447 : Invalid 12 5 0x1080000020800000490000008880000030100000007000000000000020000000d000000004000000041000000c2 11 0 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x800006a8746df3606a9515001d1b7cd81aa54e8dbe6c0ce8dbe6c0cd8cba640d5003a36f9b0303a029d03a363a0283a75d1b06c1f3ef9b0300028420180280a014217c7c0300217c7c0300e80a740e8d8e80a0e9d746c1b07cfbe6c0cd8cba640d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part448 : Invalid 11 5 0x208000004900000008900000301000000070000000000000200000005000000004000000041000001c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x46419000a00a5c6c1b0c99323264b80564d8cae01593632b80000502800500536320cb21400b8b805 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x86cd80a32c82e1932029919659192ed864cb2c8c9701400a0a05002e2e170000050505 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 18 _ _ _ 2 _ 0x4002e0170b8b82e0b80 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x100a642e01593632bb63264c9701401402e5c5c005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x1036018d803002800a00280a1b006646403 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x10006c033632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x1000036019b1974c81b632e9903646403 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part449 : Invalid 11 5 0x208000004900000008800000301000000070000000000000200000005000000004000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) part448) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x1006c030c9901803601864030d80601900cb803172e02e5c0a180b (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x200d5000554000aa8018d8d806000c363601806d8cba6d900140286a8030c832155 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part447) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part446) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part444) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part450 : Invalid 11 5 0x204000004900000008800000301000000070000000000000200000001000000044000000041000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 16 _ _ _ 8 _ 0x10061906428360d850190642800c03 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 8 (by decide) (@Direct.sound 18 _ _ _ 8 _ 0x1001806000c030140db1974c9907001406c6c03001b1b00cd8cba64c8380286c8bb6657001c3 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 8 (by decide) (@Direct.sound 18 _ _ _ 8 _ 0x40060180c03030180c0c00c6c6c0300061b1b00c036c65d36c800a014300600300db1974db20028050c00c03 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 10 _ _ _ 11 _ 0x4089911008811 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x400140280291 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x1172e2e006c8002975c00c01802ae0060015705c5c0 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part451 : Invalid 12 5 0x40200000a02000004900000008800000301000000070000000000000200000001000000004000000c41000000c2 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x400881b0d836000a00a641d0e83a0d9b36366cc8056ce8db2015b3a36c800000140a001401403606cdb61400c8c80514064c8151 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part452 : Invalid 11 5 0x202000004900000008800000301000000070000000000000200000001000000004000000441000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) (@Direct.sound 22 _ _ _ 8 _ 0x800b19064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x80064c815965900076c65d32643864c8140003803632e99321c032640a09 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x20c990281932050c990285c0b00e172e0145 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part451) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x10440888822c801c064c8151 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part453 : Invalid 12 5 0x40400000802000001900000028800000301000000070000000000000200000001000000084000000441000000c2 10 800 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x100501570014055c0280ab80280ab800a02ae014055c00a02ae00a02ae5cb80a0a050157001d001d00a014140a01414050285d72eb8140a02ae (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part454 : Invalid 11 5 0x2000001900000028800000301000000070000000000000200000001000000004000000441000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x10380e32cb2000e0500282805050282814028140a050141702c5c0b (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 6 _ _ _ 10 _ 0x10 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 10 (by decide) (@Direct.sound 6 _ _ _ 10 _ 0x10 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x2c800f800f9d640a014140a014140502864b801d001d00a014140a014140502865932c8140a0297 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part453) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x200ad802b6056c056c015b02b6015b015b0140a028145c0a05055cb800f800f9d5c0a014140a01414050285c (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part455 : Invalid 10 5 0x1900000028800000301000000070000000000000200000001000000004000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 3 (by decide) (@Direct.sound 12 _ _ _ 3 _ 0x4150aaea800b (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 4 (by decide) (@Direct.sound 12 _ _ _ 4 _ 0x4150aaea800b (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 19 _ _ _ 2 _ 0x402ae02ae2a2e2e2a02814055405640564bae5c5c0502972a050050140a0280050500a0a05050280500a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part454) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part456 : Invalid 10 6 0xb00000008800000301000000070000020000000200000001000000004000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x45550172e0502a54028a152a0145 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 8 _ _ _ 1 _ 0x15405005 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 2 (by decide) (@Direct.sound 17 _ _ _ 2 _ 0x264c99642ea85cb975c5c2a000a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10c990280480b07 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 9 _ _ _ 10 _ 0x200060143 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x201b00c32640632c80c01b00c32640632c80c0659018cb2032e00c5cb80b9702862e5c05cb814307 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x1006c030c9901803601864030d80601900cb803172e02e5c0a180b (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x100d8061900c00d8061932030d80601900cb803172e02e5c0a1809 (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part457 : Invalid 10 5 0x940000008800000301000000070000000000000200000001000000024000000041000000c2 8 0 :=
  (@Direct.sound 21 _ _ _ 8 _ 0x200a64066c061b0180d901970140143035c050050c0601c014323664060032366406645db32b801435c050050c0645db32b800e180c0a8baabaa00a8162aa0280286b8ab25d5000a0038ab8a972a02a07143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part458 : Invalid 11 6 0x120000000910000048800000301000000070000040000000200000001000000004000000041000002c2 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x1064018c8031b1974c81b632e99030d80303600c3200c2e00d705c05000b805c2e2e0b82e005645db2e00db20032640a06172e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part459 : Invalid 11 5 0x110000000910000048800000301000000070000000000000600000001000000004000000041000002c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x46419000a00a5c6c1b0c99323264b80564d8cae01593632b80000502800500536320cb21400b8b805 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x86cd80a32c82e1932029919659192ed864cb2c8c9701400a0a05002e2e170000050505 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 18 _ _ _ 2 _ 0x4002e0170b8b82e0b80 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x100a642e01593632bb63264c9701401402e5c5c005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x1036018d803002800a00280a1b006646403 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x10006c033632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x1000036019b1974c81b632e9903646403 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part460 : Invalid 11 5 0x108000000910000048800000301000000070000000000000200000005000000004000000041000002c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x1000d8030c80364640181919006645db2e00db20032640a061b36028cb20b864c80a646596464bb61932cb2325c050028281400b8b85c00001414143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part461 : Invalid 11 5 0x102000000910000048800000301000000070000000000000200000001000000004000000441000002c2 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x4064c814172e014519064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part462 : Invalid 10 5 0x910000008800000301000000070000000000000200000001000000004000000041000002c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0xae2ac97540028007157152e5401c5 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x45550172e0502a54028a152a0145 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part461) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part460) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part459) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part458) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part463 : Invalid 10 5 0x900000008800000301000000070000000000000200000001000000004000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 8 (by decide) part462) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 8 (by decide) part457) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) part456) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 1 (by decide) part455) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part452) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part450) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part449) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part443) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) part435) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part464 : Invalid 12 5 0x11000000210000004840000088800000301000000070000000000000c00000001000000024000000041000000c2 11 0 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x2542aa8545403a1f74062a00db01aa1b1b00d50001950d8d806a9d019b01b60336031b01b6030035401801b018000d80cd8cba6d900140286c80d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part465 : Invalid 12 5 0x10800000210000004840000088800000301000000070000000000000400000009000000024000000041000000c2 11 0 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x42a15150a8050060301552a0015546e9d1b8df3e75b018006e8dbe6c0c000c0e8dbe6c0c06a80a00d90180c055401801b018000d80cd8cba6d900140286c80d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part466 : Invalid 11 5 0x210000005840000028800000301000000070000000000000400000001000000024000000041000000c2 10 0 :=
  (@Direct.sound 24 _ _ _ 10 _ 0x10019d3a1b7cf8d80c06c0d80c030050190320300c003001801616cd8cc2e9d36c80014028603a7436f9f1b018d8d806000c36360180640c80e16cd8cc2e9d36c800140286001801803000a170b801c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part467 : Invalid 11 5 0x210000004840000008800000301000000070000000000000400000001000000024000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x40031b064743264480600003001b0647432644800600a1b22e64b80b81c5 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x26c060364066406c80cd80c0364060500180c05 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 10 (by decide) part466) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x82a2a54003746df360600060746df3606035400c0d5 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part465) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part464) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x400c0180aa9b019b01806d80d536031b018140180c05540606aba0336036c066c0636036c06006a80a00d90180c055400c0d5 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part468 : Invalid 11 4 0x204000004840000008800000301000000070000000000000000000001000000064000000041000000c2 10 0 :=
  (@Direct.sound 23 _ _ _ 10 _ 0xb20c800c8011000036c07c018f8001b6000db1122044000221100181800c006034400364400e874e800300e9100444400303001800c068800303018180006000300300d1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part469 : Invalid 12 5 0x41000000a02000004840000008800000301000000070000000000000800000001000000024000000441000000c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x801401400050500001400a3e3e0500000a000a0f8f81400a05 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 6 _ _ _ 8 _ 0x20505 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 8 (by decide) (@Direct.sound 13 _ _ _ 8 _ 0x400a0a005000a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x14408808a10000a0282a201f1f02a2000544000a881108a2007c7c0a8801100014151 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x1220880544002a22200880505440014151 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part470 : Invalid 14 6 0x1020000028100000140200000a02000004840000008800000301000000070000200000001000000001000000024000000c41000000c2 8 0 :=
  (@Direct.sound 20 _ _ _ 8 _ 0x82b6d81b0140d80056cd802b6000005119182b6056c056d1a310ca94841402b600d8000288c8c15b95288e74e460a02b66c000a0ad802b600ad8002b6 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part471 : Invalid 15 5 0x10800001010000028100000140200000a02000004840000408800000301000000070000000000003000000041000000024000000c41000000c2 14 0 :=
  (@Direct.sound 23 _ _ _ 14 _ 0x1366c000536000a3601b1b42008c8c14d82346219529082806c251280a001610023230536014d9b1b00051b006c00502805028015b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part472 : Invalid 14 5 0x1010000028100000140200000a02000004840000008800000301000000070000000000003000000001000000024000000c41000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 13 (by decide) (@Direct.sound 10 _ _ _ 13 _ 0x2000a00500 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) part471) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 19 _ _ _ 14 _ 0x46e31b0d8146c0a6c028d8363636028050502805050140a3600502805028015b (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part473 : Invalid 13 5 0x8100000140200000a02000004840000008800000301000000070000000000001000000001000000024000000c41000000c2 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 11 _ _ _ 8 _ 0x2000a00500 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part472) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) part470) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part474 : Invalid 12 4 0x40200000a02000004840000008800000301000000070000000000000000000001000000024000000c41000000c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x801401400050500001400a3e3e0500000a000a0f8f81400a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part473) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part475 : Invalid 11 4 0x202000004840000008800000301000000070000000000000000000001000000024000000441000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x40280280a00140280282e170038a02b22e64b80b81c5 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part474) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part469) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part476 : Invalid 13 6 0x4200000041000001802000001840000028800000301000000070000100000000800000001000000024000000441000000c2 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x21d0e80280a0146c0050d86c366c1b00a0281401405000a5c00a029b015b005014029b06c3600a0280536000140a052e0501702ae028000a0502800a0297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part477 : Invalid 12 5 0x41000000802000001840000028800000301000000070000000000000800000001000000024000000441000000c2 10 528 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x100140500280140140a0280a0280a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x42e0051d0740500a5c0a00a05ce8002977c1d05c028170000a0502800a0297 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part476) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part478 : Invalid 11 5 0x12000001840000028800000301000000070000000000000400000001000000024000000441000000c2 10 0 :=
  (@Direct.sound 26 _ _ _ 10 _ 0x800a02801400a00a0501405014050280050140a00050002800a000a6c0281400a02800a000140a050140282e170038a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part479 : Invalid 11 4 0x2000001840000028800000301000000070000000000000000000001000000024000000441000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part478) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x80141400a00140a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x86400a3a0e80a014c8140140c9d000532f83a0c805032000140a0500140517 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part477) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part480 : Invalid 10 4 0x1840000028800000301000000070000000000000000000001000000024000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x4150aaea800b (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part479) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part481 : Invalid 10 5 0x940000008800000301000000070000000000000200000001000000024000000041000000c2 8 0 :=
  (@Direct.sound 21 _ _ _ 8 _ 0x200a64066c061b0180d901970140143035c050050c0601c014323664060032366406645db32b801435c050050c0645db32b800e180c0a8baabaa00a8162aa0280286b8ab25d5000a0038ab8a972a02a07143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part482 : Invalid 10 4 0x840000008800000301000000070000000000000000000001000000024000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) part481) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 1 (by decide) part480) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part475) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part468) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part467) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part483 : Invalid 12 6 0x42000000a10000004810000008800000301000000070000080000000400000001000000004000000041000002c2 8 0 :=
  (@Direct.sound 24 _ _ _ 8 _ 0x10746df3606b9d1b7cd81ae0746df3606b800eb600366c0ab800064006464641906400a0c806320186c030c806d8cba640db1974c81802814050140500adb632eba6412 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part484 : Invalid 12 5 0x41000000a10000004810000008800000301000000070000000000000c00000001000000004000000041000002c2 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x4004400000a8806c0302a21b1b00c0a880363601815100e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141433a36f9b0300eb600366c0a6c65d3206d8cba640db6c65d74c8251 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part485 : Invalid 12 5 0x40800000a10000004810000008800000301000000070000000000000400000009000000004000000041000002c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 12 _ _ _ 8 _ 0x5d1b7cd819b1974c81b632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 1 (by decide) (@Direct.sound 19 _ _ _ 1 _ 0x203a74051b6c1901b36029b1b6db1b32e86cdb6d8d9901400a0a05003232190000050505 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x4e8dbe6c0c320180e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c86400001414143 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x208a289b1b00d1 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) (@Direct.sound 13 _ _ _ 8 _ 0x200190006c6c03000 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part486 : Invalid 12 5 0x40200000a10000004810000008800000301000000070000000000000400000001000000004000000841000002c2 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x200220d86c1b0005005320e8741d06cd9b1b366402b6746d900ad9d1b64000000a05000a00a01b0366db0a006464028a064c8151 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part487 : Invalid 11 5 0x218000004810000008800000301000000070000000000000400000005000000004000000041000002c2 8 0 :=
  (@Direct.sound 24 _ _ _ 8 _ 0x46c030c806d8cba640db1974c8180000e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141436c65d32060006c033632e9903002e2e005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part488 : Invalid 11 5 0x210000004810000008800000301000000070000000000000400000001000000004000000041000002c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x402814050140500adb632eba640e000280a0500536d8cbae990380286c8bb6657001c3 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) part487) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 16 _ _ _ 8 _ 0x832018c806064031900c1900c193205002e2e005005c5c00a0143 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part486) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part485) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part484) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) part483) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part489 : Invalid 12 5 0x41000000a08000004810000008800000301000000070000000000000800000005000000004000000041000002c2 8 0 :=
  (@Direct.sound 22 _ _ _ 8 _ 0x4b83a1d1b0f87cd819d1b7cd81ae5c5cb86c030c806d8cba640db1974c8180000e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141436c65d3206 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part490 : Invalid 11 5 0x218000004810000008800000301000000070000000000000400000005000000004000000041000002c2 8 0 :=
  (@Direct.sound 24 _ _ _ 8 _ 0x46c030c806d8cba640db1974c8180000e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141436c65d32060006c033632e9903002e2e005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part491 : Invalid 11 4 0x208000004810000008800000301000000070000000000000000000005000000004000000041000002c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) part490) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x10001b00c88d8cba640d1 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part489) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part492 : Invalid 12 5 0x41000000a04000004810000008800000301000000070000000000000800000001000000044000000041000002c2 8 0 :=
  (@Direct.sound 24 _ _ _ 8 _ 0x2643200c80000028000a002828140a0502ba36f9b052e01d1d00028e8028005052e0170000ab8000ab80317001570060180ab80ab8b801570003a36f9b055c028006e8dbe6c0c000c0e8dbe6c0c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part493 : Invalid 15 6 0x202000005010000028100000140200000a04000004810000008800000301000000070000400000003000000001000000044000000841000002c2 8 0 :=
  (@Direct.sound 19 _ _ _ 8 _ 0x27c02be000005119182be057c057d1a310ca948414029d23003a3a000a3a0002800574000ae874234621952908280119182842420ae80014 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part494 : Invalid 15 5 0x200800005010000028100000140200000a04000004810000008800000301000000070000000000003000000041000000044000000841000002c2 14 0 :=
  (@Direct.sound 19 _ _ _ 14 _ 0x4f84a94473a7230501415f008c8c15f0944a0280057c008c8c15f00523080050161005841111088050005088028011 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part495 : Invalid 14 5 0x1010000028100000140200000a04000004810000008800000301000000070000000000003000000001000000044000000841000002c2 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 12 _ _ _ 8 _ 0x1000a0028140281400a (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) part494) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) part493) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part496 : Invalid 13 5 0x8100000140200000a04000004810000008800000301000000070000000000001000000001000000044000000841000002c2 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 12 _ _ _ 8 _ 0x4001400a00 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part495) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) (@Direct.sound 16 _ _ _ 8 _ 0x415b6c0d80a06c002b66c015b0028050500a6c1402b608414050500a6c1415b0056c015b0002b6 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part497 : Invalid 12 4 0x40200000a04000004810000008800000301000000070000000000000000000001000000044000000841000002c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) (@Direct.sound 21 _ _ _ 8 _ 0x400028000a002828140a0502ba36f9b0500a0014140002800280a050500a746df360a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part496) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part498 : Invalid 11 4 0x204000004810000008800000301000000070000000000000000000001000000044000000041000002c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x402814050140500adb632eba640e000280a0500536d8cbae990380286c8bb6657001c3 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part497) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part492) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part499 : Invalid 11 6 0x120000000910000048800000301000000070000040000000200000001000000004000000041000002c2 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x1064018c8031b1974c81b632e99030d80303600c3200c2e00d705c05000b805c2e2e0b82e005645db2e00db20032640a06172e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part500 : Invalid 11 5 0x110000000910000048800000301000000070000000000000600000001000000004000000041000002c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x46419000a00a5c6c1b0c99323264b80564d8cae01593632b80000502800500536320cb21400b8b805 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x86cd80a32c82e1932029919659192ed864cb2c8c9701400a0a05002e2e170000050505 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 18 _ _ _ 2 _ 0x4002e0170b8b82e0b80 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x100a642e01593632bb63264c9701401402e5c5c005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x1036018d803002800a00280a1b006646403 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x10006c033632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x1000036019b1974c81b632e9903646403 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part501 : Invalid 11 5 0x108000000910000048800000301000000070000000000000200000005000000004000000041000002c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x1000d8030c80364640181919006645db2e00db20032640a061b36028cb20b864c80a646596464bb61932cb2325c050028281400b8b85c00001414143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part502 : Invalid 11 5 0x102000000910000048800000301000000070000000000000200000001000000004000000441000002c2 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x4064c814172e014519064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part503 : Invalid 10 5 0x910000008800000301000000070000000000000200000001000000004000000041000002c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0xae2ac97540028007157152e5401c5 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x45550172e0502a54028a152a0145 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part502) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part501) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part500) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part499) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part504 : Invalid 10 4 0x810000008800000301000000070000000000000000000001000000004000000041000002c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) part503) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part498) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part491) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part488) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part505 : Invalid 10 6 0x1200000028800000111000000070000020000000080000001000000004000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x10a9500500501c5 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 4 (by decide) (@Direct.sound 15 _ _ _ 4 _ 0xae557054b8baaa8150001801803 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 5 (by decide) (@Direct.sound 13 _ _ _ 5 _ 0x2325d5541700155c5c03000c2e00c5d9176cb818b970182a0a95000300305 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x5754a8b805007 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 4 (by decide) (@Direct.sound 20 _ _ _ 4 _ 0xaa5caaa2a6575ca864c80c193203006403191932063201864031900c6464c818c8060c8061900c64032e2e5c0c006030155403 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10db6030c8061b6c06191900cd8d806191900cb8b803 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x4064c8142e0242e5c05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x2dba36f9b0332d8cba640c0000e8dbe6c0ccb632e99033a36f9b0301900c5c035d9176cb80c2e5c05 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x2dba36f9b033632e9900d96c65d320632d8cba640d91900cd8d80600c8036464032ec8bb65c06b8b803 (by decide +kernel))) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part506 : Invalid 11 6 0x220000005080000028800000111000000070000040000000080000003000000004000000041000000c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x401b0066464db200c0006c0501b1964d80a1b36d8c8643a75d3206d8cba640600c8c8063200cb85c05d705cb8000c00c140017005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part507 : Invalid 11 5 0x210000005080000028800000111000000070000000000000480000003000000004000000041000000c2 10 0 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x401b746df360606c0501b1964d80a1b36d8c8643a75d3206cb632e990364640300600031b746df360665b1974c818000a6c19002b66db6c6ccba1b36db6366405001400c8c8640001436464032e170175c172e000300305 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part508 : Invalid 11 5 0x201000005080000028800000111000000070000000000000080000003000000004000000041000004c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x16c6c030c8c80632c80d919006000a6c19002b66db6c6ccba1b36db6366405001400c8c8640001431964060d8d8060500a00280a64640180017005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part509 : Invalid 10 5 0x1080000028800000111000000070000000000000080000003000000004000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 3 (by decide) (@Direct.sound 13 _ _ _ 3 _ 0x42aa8b9502e5c0a009 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 5 (by decide) (@Direct.sound 13 _ _ _ 5 _ 0x2325d5541700155c5c03000c2e00c5d9176cb818b970182a0a95000300305 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x40281500ab9917542e5cb95002802801407 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part508) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part507) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part506) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part510 : Invalid 10 5 0x1040000028800000111000000070000000000000080000001000000024000000041000000c2 9 0 :=
  (@Direct.sound 22 _ _ _ 9 _ 0x2d8030c8030c8030006028b804801400300c0030b804971564baa00280286b8ab25d5000a0038ab8a972a00e286b955c152e2eaaa054000600600c9 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part511 : Invalid 11 5 0x202000005020000028800000111000000070000000000000080000001000000004000000641000000c2 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x2064c814172e014519064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part512 : Invalid 10 5 0x1020000028800000111000000070000000000000080000001000000004000000241000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 3 (by decide) (@Direct.sound 13 _ _ _ 3 _ 0x42aa8b9502e5c0a009 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x10a9500500501c5 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part511) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x400b19064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x20c990281932050c990285c04816172e0145 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part513 : Invalid 10 5 0x20000009800000111000000070000000000000180000001000000004000000241000000c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x82a36540150140a0aa950a8002a260152a02805540054aaa00aa935c2e000b95002e5d70052a9802e001c0a00a028140281401415048016 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part514 : Invalid 9 5 0x9800000111000000070000000000000180000001000000004000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 3 (by decide) (@Direct.sound 12 _ _ _ 3 _ 0x20984d54c009 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 16 _ _ _ 2 _ 0x204c13002a6015300a4c0a980a00a0050014050280500a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part513) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part515 : Invalid 10 5 0x20000008900000111000000070000000000000080000001000000004000000241000001c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x2b970145409aa54052a2aaaa2a4c152aaaa2a4c0500a0500a0a0500172e05054a8051405cb814152a01455c002802950b972e2e5c5cb9500ab99175402ae645d50002814002802995c5d70a005454028a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part516 : Invalid 9 5 0x8900000111000000070000000000000080000001000000004000000041000001c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 17 _ _ _ 2 _ 0x42626130140a26000140a0141401401c5 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part515) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part517 : Invalid 9 5 0x8800000111000000070000000000000080000001000000004000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part516) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 16 _ _ _ 1 _ 0x1542a4caaa0980a0a00a00a0071400542a00e2814154c01c071426130001c1c01c5 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part514) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 19 _ _ _ 1 _ 0x53132a985cb814172e050172e050a8090172e05054a80a05cb814a80e152a0284d54d30054a8141304922a980a950280247 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part512) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part510) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part509) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part505) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part518 : Invalid 9 4 0x8800000101000000070000000000000000000001000000004000000041000000c2 7 8 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) part517) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part504) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part482) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part463) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part519 : Invalid 12 5 0x21000000110000008880000048400000301000000070000000000000c00000002000000014000000041000000c2 11 0 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x2542aa8545403a1f74062a00db01aa1b1b00d50001950d8d806a9d019b01b60336031b01b6030035401801b018000d80cd8cba6d900140286c80d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part520 : Invalid 12 5 0x2080000011000000888000004840000030100000007000000000000040000000a000000014000000041000000c2 11 0 :=
  (@Direct.sound 19 _ _ _ 11 _ 0x42a15150a8050060301552a0015546e9d1b8df3e75b018006e8dbe6c0c000c0e8dbe6c0c06a80a00d90180c055401801b018000d80cd8cba6d900140286c80d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part521 : Invalid 11 5 0x110000001880000068400000301000000070000000000000400000002000000014000000041000000c2 10 0 :=
  (@Direct.sound 24 _ _ _ 10 _ 0x10019d3a1b7cf8d80c06c0d80c030050190320300c003001801616cd8cc2e9d36c80014028603a7436f9f1b018d8d806000c36360180640c80e16cd8cc2e9d36c800140286001801803000a170b801c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part522 : Invalid 11 5 0x110000000880000048400000301000000070000000000000400000002000000014000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x40031b064743264480600003001b0647432644800600a1b22e64b80b81c5 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x26c060364066406c80cd80c0364060500180c05 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) part521) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x82a2a54003746df360600060746df3606035400c0d5 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part520) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part519) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x400c0180aa9b019b01806d80d536031b018140180c05540606aba0336036c066c0636036c06006a80a00d90180c055400c0d5 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part523 : Invalid 11 4 0x104000000880000048400000301000000070000000000000000000002000000054000000041000000c2 10 0 :=
  (@Direct.sound 23 _ _ _ 10 _ 0xb20c800c8013000036c07c018f8001b6000db132604c000261300181800c006034c00364c00e874e800300e93004c4c00303001800c069800303018180006000300300d3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part524 : Invalid 12 5 0x41000000902000000880000048400000301000000070000000000000800000002000000014000000441000000c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x801401400050500001400a3e3e0500000a000a0f8f81400a05 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 6 _ _ _ 9 _ 0x20505 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x400a0a005000a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x14c09809a10000a0282a601f1f02a600054c000a981309a6007c7c0a9801300014153 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 14 _ _ _ 12 _ 0x126098054c002a626009805054c0014153 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part525 : Invalid 14 6 0x1020000028100000140200000902000000880000048400000301000000070000200000001000000002000000014000000c41000000c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x82b6d81b0140d80056cd802b6000005119182b6056c056d1a310ca94841402b600d8000288c8c15b95288e74e460a02b66c000a0ad802b600ad8002b6 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part526 : Invalid 15 5 0x20800001010000028100000140200000902000040880000048400000301000000070000000000003000000042000000014000000c41000000c2 14 0 :=
  (@Direct.sound 23 _ _ _ 14 _ 0x1366c000536000a3601b1b42008c8c14d82346219529082806c251280a001610023230536014d9b1b00051b006c00502805028015b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part527 : Invalid 14 5 0x1010000028100000140200000902000000880000048400000301000000070000000000003000000002000000014000000c41000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 13 (by decide) (@Direct.sound 10 _ _ _ 13 _ 0x2000a00500 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) part526) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 19 _ _ _ 14 _ 0x46e31b0d8146c0a6c028d8363636028050502805050140a3600502805028015b (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part528 : Invalid 13 5 0x8100000140200000902000000880000048400000301000000070000000000001000000002000000014000000c41000000c2 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 11 _ _ _ 9 _ 0x2000a00500 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part527) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part525) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part529 : Invalid 12 4 0x40200000902000000880000048400000301000000070000000000000000000002000000014000000c41000000c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x801401400050500001400a3e3e0500000a000a0f8f81400a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part528) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part530 : Invalid 11 4 0x102000000880000048400000301000000070000000000000000000002000000014000000441000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 15 _ _ _ 9 _ 0x40280280a00140280282e170038a02b22e64b80b81c5 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part529) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part524) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part531 : Invalid 13 6 0x4200000041000001802000001880000028400000301000000070000100000000800000002000000014000000441000000c2 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x21d0e80280a0146c0050d86c366c1b00a0281401405000a5c00a029b015b005014029b06c3600a0280536000140a052e0501702ae028000a0502800a0297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part532 : Invalid 12 5 0x41000000802000001880000028400000301000000070000000000000800000002000000014000000441000000c2 10 272 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x100140500280140140a0280a0280a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x42e0051d0740500a5c0a00a05ce8002977c1d05c028170000a0502800a0297 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part531) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part533 : Invalid 11 5 0x12000001880000028400000301000000070000000000000400000002000000014000000441000000c2 10 0 :=
  (@Direct.sound 26 _ _ _ 10 _ 0x800a02801400a00a0501405014050280050140a00050002800a000a6c0281400a02800a000140a050140282e170038a05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part534 : Invalid 11 4 0x2000001880000028400000301000000070000000000000000000002000000014000000441000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part533) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x80141400a00140a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x86400a3a0e80a014c8140140c9d000532f83a0c805032000140a0500140517 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part532) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part535 : Invalid 10 4 0x1880000028400000301000000070000000000000000000002000000014000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x4150aaea800b (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part534) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part536 : Invalid 10 5 0x880000009400000301000000070000000000000100000002000000014000000041000000c2 9 0 :=
  (@Direct.sound 21 _ _ _ 9 _ 0x200a64066c061b0180d901970140143035c050050c0601c014323664060032366406645db32b801435c050050c0645db32b800e180c0a8baabaa00a8162aa0280286b8ab25d5000a0038ab8a972a02a07143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part537 : Invalid 10 4 0x880000008400000301000000070000000000000000000002000000014000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part536) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) part535) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part530) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part523) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part522) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part538 : Invalid 12 5 0x11000000208000004810000088400000301000000070000000000000800000004000000014000000041000002c2 10 0 :=
  (@Direct.sound 24 _ _ _ 10 _ 0x2643200c80000028000a002828140a0502ba36f9b052e01d1d00028e8028005052e0170000ab8000ab80317001570060180ab80ab8b801570003a36f9b055c028006e8dbe6c0c000c0e8dbe6c0c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part539 : Invalid 15 6 0x202000005010000028100000110200000208000004810000088400000301000000070000400000003000000004000000014000000841000002c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x27c02be000005119182be057c057d1a310ca948414029d23003a3a000a3a0002800574000ae874234621952908280119182842420ae80014 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part540 : Invalid 15 5 0x200800005010000028100000110200000208000004810000088400000301000000070000000000003000000044000000014000000841000002c2 14 0 :=
  (@Direct.sound 19 _ _ _ 14 _ 0x4f84a94473a7230501415f008c8c15f0944a0280057c008c8c15f0052b0800501610058415150a80500050a8028015 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part541 : Invalid 14 5 0x1010000028100000110200000208000004810000088400000301000000070000000000003000000004000000014000000841000002c2 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 12 _ _ _ 10 _ 0x1000a0028140281400a (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) part540) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part539) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part542 : Invalid 13 5 0x8100000110200000208000004810000088400000301000000070000000000001000000004000000014000000841000002c2 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 12 _ _ _ 10 _ 0x4001400a00 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part541) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x415b6c0d80a06c002b66c015b0028050500a6c1402b608414050500a6c1415b0056c015b0002b6 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part543 : Invalid 12 4 0x10200000208000004810000088400000301000000070000000000000000000004000000014000000841000002c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 21 _ _ _ 10 _ 0x400028000a002828140a0502ba36f9b0500a0014140002800280a050500a746df360a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part542) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part544 : Invalid 11 4 0x208000004810000008400000301000000070000000000000000000004000000014000000041000002c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x402814050140500adb632eba640e000280a0500536d8cbae990380286c8bb6657001c3 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part543) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part538) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part545 : Invalid 11 3 0x204000004810000008400000301000000070000000000000000000000000000054000000041000002c2 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x80006cb8000e80e9d1192c600c001d2e0005c5c003746df360600060746df36060322003746df360600060746df360603322ed995c0070d1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part546 : Invalid 10 4 0x890000008400000301000000070000000000000000000002000000014000000041000002c2 8 0 :=
  (@Direct.sound 24 _ _ _ 8 _ 0x1000c6c191d0c99120180000c006c191d0c991200180286c8b992e02e07140014014001414000005028f8f81400140014003e3e05002814c8b992e02e0714b8ab25d5000a0038ab8a972a02a07143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part547 : Invalid 10 3 0x810000008400000301000000070000000000000000000000000000014000000041000002c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) part546) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part545) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part544) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part548 : Invalid 9 3 0x8400000101000000070000000000000000000000000000014000000041000000c2 7 8 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part547) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part537) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part549 : Invalid 12 6 0x42000000910000000880000048100000301000000070000080000000400000002000000004000000041000001c2 9 0 :=
  (@Direct.sound 24 _ _ _ 9 _ 0x10746df3606b9d1b7cd81ae0746df3606b800eb600366c0ab800064006464641906400a0c806320186c030c806d8cba640db1974c81802814050140500adb632eba6412 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part550 : Invalid 12 5 0x41000000910000000880000048100000301000000070000000000000c00000002000000004000000041000001c2 11 0 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x4004c00000a9806c0302a61b1b00c0a980363601815300e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141433a36f9b0300eb600366c0a6c65d3206d8cba640db6c65d74c8253 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part551 : Invalid 12 5 0x4080000091000000088000004810000030100000007000000000000040000000a000000004000000041000001c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x5d1b7cd819b1974c81b632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x4e8dbe6c0c320180e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c86400001414143 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 1 (by decide) (@Direct.sound 19 _ _ _ 1 _ 0x203a74051b6c1901b36029b1b6db1b32e86cdb6d8d9901400a0a05003232190000050505 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x209a699b1b00d3 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x200190006c6c03000 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part552 : Invalid 12 5 0x40200000910000000880000048100000301000000070000000000000400000002000000004000000841000001c2 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x200260d86c1b0005005320e8741d06cd9b1b366402b6746d900ad9d1b64000000a05000a00a01b0366db0a006464028a064c8153 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part553 : Invalid 11 5 0x118000000880000048100000301000000070000000000000400000006000000004000000041000001c2 9 0 :=
  (@Direct.sound 24 _ _ _ 9 _ 0x46c030c806d8cba640db1974c8180000e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141436c65d32060006c033632e9903002e2e005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part554 : Invalid 11 5 0x110000000880000048100000301000000070000000000000400000002000000004000000041000001c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x402814050140500adb632eba640e000280a0500536d8cbae990380286c8bb6657001c3 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 9 (by decide) part553) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 16 _ _ _ 9 _ 0x832018c806064031900c1900c193205002e2e005005c5c00a0143 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part552) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part551) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part550) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part549) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part555 : Invalid 12 5 0x41000000908000000880000048100000301000000070000000000000800000006000000004000000041000001c2 9 0 :=
  (@Direct.sound 22 _ _ _ 9 _ 0x4b83a1d1b0f87cd819d1b7cd81ae5c5cb86c030c806d8cba640db1974c8180000e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141436c65d3206 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part556 : Invalid 11 5 0x118000000880000048100000301000000070000000000000400000006000000004000000041000001c2 9 0 :=
  (@Direct.sound 24 _ _ _ 9 _ 0x46c030c806d8cba640db1974c8180000e9d0146db06406cd80a6c6db6c6ccba1b36db63664050028281400c8c864000014141436c65d32060006c033632e9903002e2e005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part557 : Invalid 11 4 0x108000000880000048100000301000000070000000000000000000006000000004000000041000001c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part556) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x10001b00c98d8cba640d3 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part555) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part558 : Invalid 12 5 0x41000000904000000880000048100000301000000070000000000000800000002000000044000000041000001c2 9 0 :=
  (@Direct.sound 24 _ _ _ 9 _ 0x2643200c80000028000a002828140a0502ba36f9b052e01d1d00028e8028005052e0170000ab8000ab80317001570060180ab80ab8b801570003a36f9b055c028006e8dbe6c0c000c0e8dbe6c0c06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part559 : Invalid 15 6 0x202000005010000028100000140200000904000000880000048100000301000000070000400000003000000002000000044000000841000001c2 9 0 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x27c02be000005119182be057c057d1a310ca948414029d23003a3a000a3a0002800574000ae874234621952908280119182842420ae80014 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part560 : Invalid 15 5 0x200800005010000028100000140200000904000000880000048100000301000000070000000000003000000042000000044000000841000001c2 14 0 :=
  (@Direct.sound 19 _ _ _ 14 _ 0x4f84a94473a7230501415f008c8c15f0944a0280057c008c8c15f00527080050161005841313098050005098028013 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part561 : Invalid 14 5 0x1010000028100000140200000904000000880000048100000301000000070000000000003000000002000000044000000841000001c2 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x1000a0028140281400a (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) part560) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part559) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part562 : Invalid 13 5 0x8100000140200000904000000880000048100000301000000070000000000001000000002000000044000000841000001c2 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x4001400a00 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part561) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) (@Direct.sound 16 _ _ _ 9 _ 0x415b6c0d80a06c002b66c015b0028050500a6c1402b608414050500a6c1415b0056c015b0002b6 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part563 : Invalid 12 4 0x40200000904000000880000048100000301000000070000000000000000000002000000044000000841000001c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 21 _ _ _ 9 _ 0x400028000a002828140a0502ba36f9b0500a0014140002800280a050500a746df360a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part562) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part564 : Invalid 11 4 0x104000000880000048100000301000000070000000000000000000002000000044000000041000001c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 17 _ _ _ 9 _ 0x402814050140500adb632eba640e000280a0500536d8cbae990380286c8bb6657001c3 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part563) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part558) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part565 : Invalid 11 6 0x220000004880000009100000301000000070000040000000100000002000000004000000041000001c2 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x1064018c8031b1974c81b632e99030d80303600c3200c2e00d705c05000b805c2e2e0b82e005645db2e00db20032640a06172e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part566 : Invalid 11 5 0x210000004880000009100000301000000070000000000000500000002000000004000000041000001c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x46419000a00a5c6c1b0c99323264b80564d8cae01593632b80000502800500536320cb21400b8b805 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x86cd80a32c82e1932029919659192ed864cb2c8c9701400a0a05002e2e170000050505 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 18 _ _ _ 2 _ 0x4002e0170b8b82e0b80 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x100a642e01593632bb63264c9701401402e5c5c005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x1036018d803002800a00280a1b006646403 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x10006c033632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x1000036019b1974c81b632e9903646403 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part567 : Invalid 11 5 0x208000004880000009100000301000000070000000000000100000006000000004000000041000001c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x1000d8030c80364640181919006645db2e00db20032640a061b36028cb20b864c80a646596464bb61932cb2325c050028281400b8b85c00001414143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part568 : Invalid 11 5 0x202000004880000009100000301000000070000000000000100000002000000004000000441000001c2 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x4064c814172e014519064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part569 : Invalid 10 5 0x880000009100000301000000070000000000000100000002000000004000000041000001c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0xae2ac97540028007157152e5401c5 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x45550172e0502a54028a152a0145 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part568) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part567) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part566) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part565) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part570 : Invalid 10 4 0x880000008100000301000000070000000000000000000002000000004000000041000001c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part569) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part564) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part557) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part554) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part571 : Invalid 12 5 0x11000000208000004840000088100000301000000070000000000000800000004000000024000000041000001c2 11 0 :=
  (@Direct.sound 25 _ _ _ 11 _ 0xb20c803200000050000a00a0a05028140ae8dbe6c14a807474000a3a001401414a800155000155002a00c54005540180602aa02aa2a00554000e8dbe6c15500aa800dd1b7cd81800181d1b7cd8180d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part572 : Invalid 11 4 0x208000004840000008100000301000000070000000000000000000004000000024000000041000001c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x40031b064743264380600003001b0647432643800600a1b22e64b801c5 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x20001b2a0003a03a74464b180300074a8001515000dd1b7cd81800181d1b7cd8180d5 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part571) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part573 : Invalid 14 6 0x1020000021100000040800000a02000004840000108100000301000000070000200000001000000008000000024000000441000001c2 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x82b6d81b0140d80056cd802b6000005119182b6056c056d1a310ca94841402b600d8000288c8c15b95288e74e460a02b66c000a0ad802b600ad8002b6 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part574 : Invalid 15 5 0x80800001010000021100000440800000a02000004840000108100000301000000070000000000003000000048000000024000000441000001c2 14 0 :=
  (@Direct.sound 23 _ _ _ 14 _ 0x1366c000536000a3601b1b42008c8c14d82346219529082806c251280a001610023230536014d9b1b00051b006c00502805028015b (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part575 : Invalid 14 5 0x1010000021100000040800000a02000004840000108100000301000000070000000000003000000008000000024000000441000001c2 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 13 (by decide) (@Direct.sound 10 _ _ _ 13 _ 0x2000a00500 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) part574) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 19 _ _ _ 14 _ 0x46e31b0d8146c0a6c028d8363636028050502805050140a3600502805028015b (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part576 : Invalid 13 5 0x1100000040800000a02000004840000108100000301000000070000000000001000000008000000024000000441000001c2 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x2000a00500 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part575) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part573) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part577 : Invalid 12 4 0x40800000a02000004840000008100000301000000070000000000000000000008000000024000000441000001c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x801401400050500001400a3e3e0500000a000a0f8f81400a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part576) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part578 : Invalid 11 3 0x202000004840000008100000301000000070000000000000000000000000000024000000441000001c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) (@Direct.sound 24 _ _ _ 8 _ 0x4000140002802828140a0502ba36f9b050014014140014001400a050500a746df360a05322e64b801c5 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part577) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part579 : Invalid 10 4 0x8c0000008100000301000000070000000000000000000002000000024000000041000001c2 8 0 :=
  (@Direct.sound 19 _ _ _ 8 _ 0x100a050140501402b6d8cbae99048000a02814014db632eba641200a1b22ed995c0070c003746df360600060746df360603322ed995c0070cb8ab25d5000a001c55c54b95007143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part580 : Invalid 10 3 0x840000008100000301000000070000000000000000000000000000024000000041000001c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) part579) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part578) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part572) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part581 : Invalid 9 3 0x8100000101000000070000000000000000000000000000004000000041000001c2 7 8 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part580) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part570) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part582 : Invalid 10 6 0x1200000029000000109000000070000020000000100000000800000004000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x2152a00a00a01c5 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 3 (by decide) (@Direct.sound 16 _ _ _ 3 _ 0xae54b8baab82aa8150001801803 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 5 (by decide) (@Direct.sound 13 _ _ _ 5 _ 0x2325d5541700155c5c03000c2e00c5d9176cb818b970182a0a95000300305 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x5754a8b805009 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 3 (by decide) (@Direct.sound 20 _ _ _ 3 _ 0xaaa972a2a6575ca864c80c1932030064033232640c6403064031900c6464c818c8061900c1900c64032e2e5c0c006030155403 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x106db01991900c36d80c1900cd8d806191900cb8b803 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x4064c814b801c2e5c05 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x20000e8dbe6c0ccb632e990336e8dbe6c0ccb632e99033a36f9b0301900c5c035d9176cb80c2e5c05 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x265b1974c81b232019b746df36066c65d3201b2d8cba640cd8d80600c8036464032ec8bb65c06b8b803 (by decide +kernel))) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part583 : Invalid 11 6 0x220000005100000029000000109000000070000040000000300000000800000004000000041000000c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x401b0066464db200c0006c0501b1964d80a1b36d8c8643a75d3206d8cba640600c8c8063200cb85c05d705cb8000c00c140017005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part584 : Invalid 11 5 0x208000005100000029000000109000000070000000000000300000004800000004000000041000000c2 10 0 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x401b746df360606c0501b1964d80a1b36d8c8643a75d3206cb632e990364640300600031b746df360665b1974c818000a6c19002b66db6c6ccba1b36db6366405001400c8c8640001436464032e170175c172e000300305 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part585 : Invalid 11 5 0x201000005100000029000000109000000070000000000000300000000800000004000000041000004c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x16c6c030c8c80632c80d919006000a6c19002b66db6c6ccba1b36db6366405001400c8c8640001431964060d8d8060500a00280a64640180017005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part586 : Invalid 10 5 0x1100000029000000109000000070000000000000300000000800000004000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 3 (by decide) (@Direct.sound 15 _ _ _ 3 _ 0x571564baa0000b9702b2b81c05cb814007 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 5 (by decide) (@Direct.sound 13 _ _ _ 5 _ 0x2325d5541700155c5c03000c2e00c5d9176cb818b970182a0a95000300305 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 15 _ _ _ 1 _ 0x40281500ab9917542e5cb95002802801409 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part585) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part584) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part583) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part587 : Invalid 10 5 0x1040000029000000109000000070000000000000100000000800000024000000041000000c2 9 0 :=
  (@Direct.sound 22 _ _ _ 9 _ 0x2d8030c8030c803000602ae003801400300c0032e003971564baa00280286b8ab25d5000a007157152e5400e286b952e2eaae0aaa054000600600c7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part588 : Invalid 11 5 0x202000005020000029000000109000000070000000000000100000000800000004000000641000000c2 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x2064c814172e014519064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part589 : Invalid 10 5 0x1020000029000000109000000070000000000000100000000800000004000000241000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 3 (by decide) (@Direct.sound 15 _ _ _ 3 _ 0x571564baa0000b9702b2b81c05cb814007 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x2152a00a00a01c5 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part588) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x400b19064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x20c990281932050c990297003816172e0145 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part590 : Invalid 9 6 0xb000000109000000070000010000000100000000800000004000000041000000c2 1 0 :=
  (@Direct.sound 19 _ _ _ 1 _ 0x14c4caa6172e0505cb81405cb814a801c0b97029500380b970282a54050a95014553269802a540a2601c7553269802a540a2601c7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part591 : Invalid 10 5 0x20000009800000109000000070000000000000100000001800000004000000241000000c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x82a36540150140a0aa950a8002a260152a02805540054aaa00aa935c2e000b95002e5d70052a98032b81c0a00a028140281401454038016 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part592 : Invalid 9 5 0x9800000109000000070000000000000100000001800000004000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 3 (by decide) (@Direct.sound 13 _ _ _ 3 _ 0x2a89952600a9502809 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 16 _ _ _ 2 _ 0x204c13002a6015300a4c0a980a00a0050014050280500a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part591) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part593 : Invalid 10 5 0x20000009100000109000000070000000000000100000000800000004000000241000001c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x2b970145409aa54052a2aaaa2a4c152aaaa2a4c0500a0500a0a0500172e05054a8051405cb814152a01455c002802950b972e2e5c5cb9500ab99175402ae645d50002814002802995c5d70a005454028a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part594 : Invalid 9 5 0x9100000109000000070000000000000100000000800000004000000041000001c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 17 _ _ _ 2 _ 0x42626130140a26000140a0141401401c5 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part593) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part595 : Invalid 9 5 0x9000000109000000070000000000000100000000800000004000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) part594) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 16 _ _ _ 1 _ 0x550a932aa8260282802802800e2800a85400e2814154c03801c50984c000381c0245 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) part592) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) part590) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part589) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part587) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part586) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part582) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part596 : Invalid 12 6 0x40800000a20000005100000028800000109000000070000040000000200000009800000004000000041000000c2 11 0 :=
  (@Direct.sound 22 _ _ _ 11 _ 0x803a000501d3674000a1d0e8e8d86c3e1f1f3601801d000280e9b3a00050e874746c361f0f8f9b00c03206403 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part597 : Invalid 11 6 0x220000005100000028800000109000000070000040000000200000001800000004000000041000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 8 _ _ _ 1 _ 0xae2e0 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x400c80a6401917003602b200cb2cb22ed80365c01b6db6cb8007 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 1 (by decide) (@Direct.sound 13 _ _ _ 1 _ 0x8c8c8b8d8d970 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 9 _ _ _ 11 _ 0x803201b632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part596) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x80003ee8e80181f747400c00d8cba640603206403 (by decide +kernel))) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part598 : Invalid 12 6 0x42000000a10000005100000028800000109000000070000080000000600000001800000004000000041000000c2 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x40000281d0030000501402801b036019d6c6c00c85f1f003217c7c00c003ad8d8019b1974c80603206403 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part599 : Invalid 11 5 0x210000005100000028800000109000000070000000000000600000001800000004000000041000000c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x400a02e00564cb2c8c97064cb2c8c97014005002e2e1700005 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x400c80a6401917003602b200cb2cb22ed80365c01b6db6cb8007 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x200003206403 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part598) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part600 : Invalid 11 5 0x201000005100000028800000109000000070000000000000200000001800000004000000041000004c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x20d806064031900c640183601ba36f9b030001d1b7cd818640301b00c0a0140050143200cb8b80300280b8015932cb2325c1932cb2325c05001400b8b85c000143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part601 : Invalid 10 5 0x1100000028800000109000000070000000000000200000001800000004000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 3 (by decide) (@Direct.sound 13 _ _ _ 3 _ 0x57152e540172e05009 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0x15d7156592a007 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 17 _ _ _ 1 _ 0x8d80502a360157322ea85cb972a0c8050c8050b80505409 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part600) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part599) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part597) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part602 : Invalid 10 5 0x20000009800000109000000070000000000000100000001800000004000000241000000c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x82a36540150140a0aa950a8002a260152a02805540054aaa00aa935c2e000b95002e5d70052a98032b81c0a00a028140281401454038016 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part603 : Invalid 9 5 0x9800000109000000070000000000000100000001800000004000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 3 (by decide) (@Direct.sound 13 _ _ _ 3 _ 0x2a89952600a9502809 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 16 _ _ _ 2 _ 0x204c13002a6015300a4c0a980a00a0050014050280500a05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part602) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part604 : Invalid 11 5 0x210000004020000008c00000109000000070000000000000400000001800000014000000241000000c2 9 272 :=
  (@Direct.sound 22 _ _ _ 9 _ 0x20540a055402aa2a00155150320c8c83200502814a8142a055405005028140280a5402802aa05014051500a5555405150028140a014052a0140280281405014050140a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part605 : Invalid 10 4 0x20000008c00000109000000070000000000000000000001800000014000000241000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x2028050050280a0280a028140050029900a0500280a01400a050280a014150a8038a05 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x400a0a0280140a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 14 _ _ _ 9 _ 0x2028028157014051700a5d75c05170028140a0140515 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part604) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part606 : Invalid 9 4 0x8c00000109000000070000000000000000000001800000014000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x20984d54c007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part605) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part607 : Invalid 9 4 0x8800000109000000070000000000000000000001800000004000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) part606) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part603) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 18 _ _ _ 9 _ 0x10003864c8140e1932050000e000700c990280e5c54b95005cb8140247 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part601) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part608 : Invalid 10 5 0x1100000028400000109000000070000000000000200000000800000014000000041000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x2150a8000703801c7 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0x2b8ab25d5000e007 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 16 _ _ _ 2 _ 0x46c063603005d500c018001803 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 1 (by decide) (@Direct.sound 11 _ _ _ 1 _ 0xae2ac9754005005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x201700b (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x20280280502e170038a05 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x200a6c0180199018190199176cb9709 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x100332030003603006c0664065d7195c060180182802b22ed972e12051700b (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part609 : Invalid 10 4 0x1040000028400000109000000070000000000000000000000800000034000000041000000c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x40180c0300c0300db1974c80c0000c03018019b1974c80c030b8cae0038600181800c0060305c657001c32e2ac9754003801c3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part610 : Invalid 10 4 0x1020000028400000109000000070000000000000000000000800000014000000241000000c2 9 0 :=
  (@Direct.sound 26 _ _ _ 9 _ 0x201401405000a014014170b801c5015917325c00e28000140002802828140a0502ba36f9b050014014140014001400a050500a746df360a05322e64b801c50542a0001c0e0071c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part611 : Invalid 11 5 0x210000004020000008c00000109000000070000000000000400000001800000014000000241000000c2 9 272 :=
  (@Direct.sound 22 _ _ _ 9 _ 0x20540a055402aa2a00155150320c8c83200502814a8142a055405005028140280a5402802aa05014051500a5555405150028140a014052a0140280281405014050140a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part612 : Invalid 10 4 0x20000008c00000109000000070000000000000000000001800000014000000241000000c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x2028050050280a0280a028140050029900a0500280a01400a050280a014150a8038a05 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 9 (by decide) (@Direct.sound 12 _ _ _ 9 _ 0x400a0a0280140a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 14 _ _ _ 9 _ 0x2028028157014051700a5d75c05170028140a0140515 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part611) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part613 : Invalid 9 4 0x8c00000109000000070000000000000000000001800000014000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) (@Direct.sound 12 _ _ _ 2 _ 0x20984d54c007 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part612) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part614 : Invalid 9 4 0x8400000109000000070000000000000000000000800000014000000041000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) part613) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 16 _ _ _ 1 _ 0x550a932aa8260282802802800e2800a85400e2814154c03801c50984c000381c0245 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part610) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part609) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part608) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part615 : Invalid 11 6 0x220000005100000028100000109000000070000040000000200000000800000004000000041000001c2 10 0 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x1064018c8031b1974c81b632e99030d80303600c3200c2e00d705c05645db2e00db20032640a06001700b85c5c1705c00a172e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part616 : Invalid 11 5 0x210000005100000028100000109000000070000000000000600000000800000004000000041000001c2 10 0 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x1000d8030c80364640181919006645db2e00db20032640a061b36028cb20b864c80a646596464bb61932cb2325c050028281400b8b85c00001414143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part617 : Invalid 11 5 0x208000005100000028100000109000000070000000000000200000004800000004000000041000001c2 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x46419000a00a5c6c1b0c99323264b80564d8cae01593632b80000502800500536320cb21400b8b805 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) (@Direct.sound 18 _ _ _ 1 _ 0x86cd80a32c82e1932029919659192ed864cb2c8c9701400a0a05002e2e170000050505 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 18 _ _ _ 2 _ 0x4002e0170b8b82e0b80 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x100a642e01593632bb63264c9701401402e5c5c005 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x1036018d803002800a00280a1b006646403 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x10006c033632e9903 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 13 _ _ _ 11 _ 0x1000036019b1974c81b632e9903646403 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part618 : Invalid 11 5 0x202000005100000028100000109000000070000000000000200000000800000004000000441000001c2 10 0 :=
  (@Direct.sound 22 _ _ _ 10 _ 0x4064c814172e014519064002802971b06c3264c8c992e01593632b80564d8cae0000140a0014014d8c832c85002e2e0145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part619 : Invalid 10 5 0x1100000028100000109000000070000000000000200000000800000004000000041000001c2 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 1 (by decide) (@Direct.sound 12 _ _ _ 1 _ 0xae2ac9754002800e2ae2a5ca80a81c5 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 14 _ _ _ 1 _ 0x45550172e0502a54028a152a0145 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part618) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part617) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part616) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part615) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part620 : Invalid 10 4 0x1040000028100000109000000070000000000000000000000800000024000000041000001c2 9 0 :=
  (@Direct.sound 24 _ _ _ 9 _ 0x1000c6c191d0c99120180000c006c191d0c991200180286c8b992e02e07140014014001414000005028f8f81400140014003e3e05002814c8b992e02e0714b8ab25d5000a0038ab8a972a02a07143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part621 : Invalid 10 5 0x20000009100000109000000070000000000000100000000800000004000000241000001c2 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x2b970145409aa54052a2aaaa2a4c152aaaa2a4c0500a0500a0a0500172e05054a8051405cb814152a01455c002802950b972e2e5c5cb9500ab99175402ae645d50002814002802995c5d70a005454028a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part622 : Invalid 9 5 0x9100000109000000070000000000000100000000800000004000000041000001c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 17 _ _ _ 2 _ 0x42626130140a26000140a0141401401c5 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part621) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part623 : Invalid 9 4 0x8100000109000000070000000000000000000000800000004000000041000001c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part622) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part620) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part619) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part624 : Invalid 9 5 0x1200000019000000070000000000000180000000800000004000000141000000c2 8 8 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0x10993005005 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x102e5c0a0a9500a2ae0014014a85cb97172e2e5ca8055cc8baa0157322ea800140a0014014cae2eb85002a2a0145 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x10152a02ae0014014a85cb97172e2e5ca8055cc8baa0157322ea800140a0014014cae2eb85002a2a0145 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x8172e050172e05007 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) (@Direct.sound 15 _ _ _ 9 _ 0x10b97028172e050b9702803854a80a152a0145 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part625 : Invalid 9 5 0xa00000019000000070000000000000080000001800000004000000141000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 11 _ _ _ 2 _ 0x10993005005 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x102e5c0a0a9500a2ae0014014a85cb97172e2e5ca8055cc8baa0157322ea800140a0014014cae2eb85002a2a0145 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) (@Direct.sound 13 _ _ _ 9 _ 0x8172e050172e05009 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x10152a02ae0014014a85cb97172e2e5ca8055cc8baa0157322ea800140a0014014cae2eb85002a2a0145 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) (@Direct.sound 15 _ _ _ 9 _ 0x10b97028172e050b970282a5405012152a0145 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part626 : Invalid 9 5 0x200000019000000070000000000000080000000800000004000000141000000c2 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) part625) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 8 (by decide) part624) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x4160502a0902854a805142a01c0a152a014500280a00500a050281405054a805142a54028a (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x200b970285cb815326054aaa0293 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) (@Direct.sound 11 _ _ _ 8 _ 0xa64c0502a604c9a602a6 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) (@Direct.sound 14 _ _ _ 8 _ 0xa62605cb815302e5c0a98264d30172e054c0b9702a6 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) (@Direct.sound 14 _ _ _ 8 _ 0xa62605cb815302e5c0a98264d30172e054c0b9702a6 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x44c0172e054c4c0b9702a613005cb81531302e5c0a9952a0281498130172e054c0b9702a6 (by decide +kernel))) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part627 : Invalid 8 5 0x19000000070000000000000080000000800000004000000041000000c2 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 21 _ _ _ 2 _ 0x1088880544015100a88005440500500a0014050028050014038a050014038a0504d100e0a26881c05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 8 (by decide) part626) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part628 : Invalid 8 4 0x9000000070000000000000000000000800000004000000041000000c2 7 0 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part627) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 8 (by decide) part623) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) part614) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part607) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part595) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part629 : Invalid 8 3 0x1000000070000000000000000000000000000004000000041000000c2 7 0 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 7 (by decide) part628) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 7 (by decide) part581) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 7 (by decide) part548) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 7 (by decide) part518) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part630 : Invalid 11 6 0x220000004a000000090000003020000000700000600000001000000000100000040000000c10000004a 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x244323201590056400500500a00280a05014143232032000544442206464064000a880a8803814028141717017000028282a205cb8151 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part631 : Invalid 10 6 0x1a000000290000003020000000700000200000001000000000100000040000000c10000004a 4 0 :=
  (@Direct.sound 19 _ _ _ 4 _ 0xaaaaa19190190002832320320005000500a02802805064640640000a0a0a06464064000a0280a05c5c02ae055c1700050502809 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part632 : Invalid 10 6 0xa000000090000003020000000700000200000001000000000100000040000000c10000004a 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x10280a05cb8b800a1717017000028282975c2eb85c00502e2e02e000050505175c2eb85c005054a8051409 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 8 (by decide) (@Direct.sound 10 _ _ _ 8 _ 0x40a17070140b (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x82e5c0a0b97028172e050b970280e152a0145 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 4 (by decide) part631) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x26590cb219001405cb8151175c2eb85c0054405cb8151 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 12 _ _ _ 10 _ 0x14400a028882e0e880a0280291 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x5100701c220280a00a4405cb8151 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x24488140511220b971700151007028050282e2e02e000050505445d70bae1700151 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part630) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part633 : Invalid 10 5 0x8800000090000003020000000700000000000001000000020100000040000000c10000004a 9 0 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x201d500ea950a854a80e01c5c0285c02910882208972e0015b1974c82950015500d8cba641552aa8014882a155d50024705cb814172e0502e5c0a172e0501c2a54028a88050050140140280282a1500714055c54b95007151 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part634 : Invalid 10 5 0x8400000090000003020000000700000000000001000000000100000240000000c10000004a 8 0 :=
  (@Direct.sound 20 _ _ _ 8 _ 0x4002a601401402a6054c0501401405015313000a00a0153000a9802a60280a00a0280a98017074c4c0a855754002c500a00a0280a01401405ae2a5ca8038a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part635 : Invalid 11 6 0x2200000048200000090000003020000000700000400000001000000000100000040000002c10000004a 10 0 :=
  (@Direct.sound 21 _ _ _ 10 _ 0x1064640640000a0a0a03232032000050505443232032000050505196432c864005064640640000a0a0a2205cb815105c1d1 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part636 : Invalid 10 5 0x8200000090000003020000000700000000000001000000000100000040000002c10000004a 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x10280a05cb8b800a1717017000028282975c2eb85c00502e2e02e000050505175c2eb85c005054a8051409 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x8220442205c1d1014140a0502815b1974c82800281414029b1974c828151 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x82205cb8151014140a0502815b1974c82800281414029b1974c828151 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x20c8c80c80001414148a288323203200005050511 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part635) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part637 : Invalid 9 6 0x90000001220000000700000080000001000000000100000040000000c10000004a 8 0 :=
  (@Direct.sound 25 _ _ _ 8 _ 0x8323203200050323203200050280a012090038142a54028a002aa01205175c2eb85c005175c2eb85c0050242a54028a04c9800a0280249154c0a95028091c55302a0e024509898140a260980005028050500501307145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part638 : Invalid 9 5 0x90000001020000000700000000000001000000000100000040000000c10000004a 7 16 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 8 (by decide) part637) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part636) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) part634) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part633) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 9 (by decide) part632) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part639 : Invalid 10 5 0x9000000088000003020000000700000000000002000000010100000040000000c10000004a 8 0 :=
  (@Direct.sound 19 _ _ _ 8 _ 0x8075403aa542a152a038071700a1700a4c26098265cb80056c65d320a540055403632e990554aaa005260a8557540091c172e0505cb8140b970285cb814070a9500a280280280a00a014014150a8038a02ae2a5ca8038a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part640 : Invalid 9 4 0x88000001020000000700000000000000000000010100000040000000c10000004a 7 16 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x10540b970280505028140a056c65d320a000a050500a6c65d320a0522088172e05442e014152a01455c54b95007151 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part639) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part641 : Invalid 10 5 0x9000000084000003020000000700000000000002000000000100000140000000c10000004a 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x1000a880500500a881510140500501405444400280280544002a200a880a0280280a02a2005c1d11102a155d5000b140280280a02a20280280b5c54b95007151 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part642 : Invalid 9 4 0x84000001020000000700000000000000000000000100000140000000c10000004a 7 16 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x402828140a0502b632e990522000140a0a4401511b1974c82a202a20b83a20441707440280280b5c54b95007151 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part641) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part643 : Invalid 11 6 0x1200000009000000482000003020000000700000400000002000000000100000040000001c10000004a 10 0 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x1064640640000a0a0a032320320000505050c8c80c80001414153196432c864005064640640000a0a0a2605cb815305c1d3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part644 : Invalid 10 5 0x9000000082000003020000000700000000000002000000000100000040000001c10000004a 8 0 :=
  (@branch _ _ _ 8 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x10280a05cb8b800a1717017000028282975c2eb85c00502e2e02e000050505175c2eb85c005054a8051409 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x82604c2605c1d3014140a0502815b1974c82800281414029b1974c828153 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x82605cb8153014140a0502815b1974c82800281414029b1974c828153 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x20c8c80c80001414149a698323203200005050513 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part643) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part645 : Invalid 9 4 0x82000001020000000700000000000000000000000100000040000001c10000004a 7 16 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x2014140a0502815b1974c82930000a05052600a98d8cba64153015305c1d30260b83a601401405ae2a5ca8038a (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) (@Direct.sound 18 _ _ _ 9 _ 0x10a82a1700a440b970280b970282a54028a880a0a05028140ad8cba641400140a0a014d8cba64140a5c54b95007151 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part644) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part646 : Invalid 9 6 0xa0000001120000000700000100000000800000000100000040000000c10000004a 8 0 :=
  (@Direct.sound 25 _ _ _ 8 _ 0x4191901900028191901900028140500b05801c0a152a01450014540b028bae175c2e0028bae175c2e002816152a01451304c00501401658aa6054a8140247154c0a838024509898140a260980005028050500501307145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part647 : Invalid 9 5 0x90000001120000000700000000000001800000000100000040000000c10000004a 8 0 :=
  (@Direct.sound 21 _ _ _ 8 _ 0x20b8b80b800140280a05c5c05c000a150162a02c02a02c4c13001405005960984d54c01238261355300245 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part648 : Invalid 9 5 0x88000001120000000700000000000000800000010100000040000000c10000004a 8 0 :=
  (@Direct.sound 18 _ _ _ 8 _ 0x1000e070240e02e5c0a02e5c0a024014140140297152e5401c503855302a540a0123826135530048e13098000e0e01c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part649 : Invalid 9 5 0x84000001120000000700000000000000800000000100000140000000c10000004a 8 0 :=
  (@Direct.sound 17 _ _ _ 8 _ 0x4028050280901400a0a00a028542a00e28170702e0e01201414050140500a150a8038a154c0a838024504c26aa60048a13098000e0e01c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part650 : Invalid 9 5 0x82000001120000000700000000000000800000000100000040000001c10000004a 8 0 :=
  (@Direct.sound 23 _ _ _ 8 _ 0x20b8b80b8000141414050140b971700142e2e02e0000505052eb85d70b800a2eb85d70b800a0a9500a28161700a0a9500a2ae2a5ca8038a01401405ae2a5ca8038a09898140a260980005028050500501307145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part651 : Invalid 8 5 0x120000000700000000000000800000000100000040000000c10000004a 7 0 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 22 _ _ _ 2 _ 0x108888054402a200151005440500500a001409838a002813071400501400a0140a0504d10260e0a26884c1c05 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 8 (by decide) part650) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 8 (by decide) part649) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 8 (by decide) part648) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 8 (by decide) part647) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 8 (by decide) part646) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part652 : Invalid 8 4 0x20000000700000000000000000000000100000040000000c10000004a 7 0 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 7 (by decide) part651) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 7 (by decide) part645) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 7 (by decide) part642) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 7 (by decide) part640) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 7 (by decide) part638) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part653 : Invalid 8 5 0xc00000007000000000000000200000081000000c0000000510000004a 7 0 :=
  (@Direct.sound 18 _ _ _ 7 _ 0x8140280a0701400a0a014050984c01c500a0140380701c028280a0280a014261300714889a20038a11088000e0e01c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part654 : Invalid 8 5 0x400000007000000000000000200000001000000c0000000510000004a 7 0 :=
  (@branch _ _ _ 7 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 7 (by decide) part653) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 7 (by decide) (@Direct.sound 16 _ _ _ 7 _ 0x40500a050480a014028014140280a13098038a0541c0a8381201414050140500a13098038a444d100245 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 7 (by decide) (@Direct.sound 15 _ _ _ 7 _ 0x80a028070480a01c0e0280481c00a02801405268889100705 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 7 (by decide) (@Direct.sound 13 _ _ _ 7 _ 0x200140a0280280a13098038a0280280a13098038a (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x8f0f00a029e014f00a78f1e78053c05050141c070140280a780a00a014261300714f (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 8 (by decide) (@Direct.sound 15 _ _ _ 8 _ 0x8f0f00a029e014f00a78f1e78053c0515070141415070140280a780a00a014261300714f (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 7 (by decide) (@Direct.sound 12 _ _ _ 7 _ 0xa28910541d103a200a83a2003a2 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 7 (by decide) (@Direct.sound 12 _ _ _ 7 _ 0x104510141510283a21101415111448a20283a2 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 7 (by decide) (@Direct.sound 12 _ _ _ 7 _ 0x10451014541d10282a2228914405150744220282a2 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 7 (by decide) (@Direct.sound 14 _ _ _ 7 _ 0x4134c051507014148826980a0a0283914d3260a8380e44014054400a02a2 (by decide +kernel))) (endRules (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part655 : Invalid 7 5 0x700000000000000020000000100000040000000510000004a 2 0 :=
  (@branch _ _ _ 2 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 2 (by decide) (@Direct.sound 15 _ _ _ 2 _ 0x103c0f03cf0f01cf1e1e039e0380e001c01c0901c00e0381c (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 7 (by decide) part654) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part656 : Invalid 7 4 0x700000000000000000000000100000040000000410000004a 1 0 :=
  (@branch _ _ _ 1 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 2 (by decide) part655) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 7 (by decide) part652) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part657 : Invalid 7 3 0x7000000000000000000000000000000400000004100000042 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 1 (by decide) part656) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 7 (by decide) part629) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part658 : Invalid 7 2 0x3000000000000000000000000000000000000004100000042 6 0 :=
  (@branch _ _ _ 6 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part657) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 7 (by decide) part429) (endRules (by decide +kernel)))))
theorem ready : Invalid 7 2 0x3000000000000000000000000000000000000004100000042 6 0 := part658
end DomSix.D2

/- A triangle meeting the six dominating labels in an edge. -/
namespace DomSix
open SimpleGraph Finset
open scoped Classical

def edgeSeed := 0x3000000000000000000000000000000000000004100000042

lemma edgeBits (i j : Fin 32) (h : Hit edgeSeed i.val j.val) :
    (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
    (i.val = 0 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 0) ∨
    (i.val = 1 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 1) := by
  revert i j
  unfold Hit
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem edgeStart (cert : Invalid 7 2 edgeSeed 6 0)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ x, 3 ≤ G.degree x)
    (D : Finset V) (six : D.card = 6)
    (dom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d)
    (a b c : V) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∉ D)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : Goal G := by
  by_contra no
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := ca.ne
  let T : Finset V := {a,b}
  have card : T.card = 2 := by simp [T,ne₁]
  have sub : T ⊆ D := insert_subset ha (singleton_subset_iff.mpr hb)
  have left : (D \ T).card = 4 := by rw [card_sdiff_of_subset sub,six,card]
  obtain ⟨d,e,t,s,de,dt,ds,et,es,ts,eq⟩ := Finset.card_eq_four.mp left
  have all : ∀ x ∈ ({d,e,t,s} : Finset V), x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro x h
    rw [←eq] at h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    have nc : x ≠ c := fun k => hc (k ▸ h₁)
    simpa [T,and_assoc] using And.intro h₂ nc
  obtain ⟨da,db,dc⟩ := all d (by simp)
  obtain ⟨ea,eb,ec⟩ := all e (by simp)
  obtain ⟨ta,tb,tc⟩ := all t (by simp)
  obtain ⟨sa,sb,sc⟩ := all s (by simp)
  let f (i : ℕ) := if i=0 then a else if i=1 then b else if i=2 then d else
    if i=3 then e else if i=4 then t else if i=5 then s else c
  have inj : ∀ i < 7, ∀ j < 7, f i = f j → i = j := by
    intro i h j k
    unfold f
    split_ifs <;> grind
  have cov : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i) := by
    have idx : ∀ z ∈ D, ∃ i < 6, f i = z := by
      intro z hz
      by_cases k : z ∈ T
      · simp only [T,mem_insert,mem_singleton] at k
        rcases k with rfl|rfl
        · exact ⟨0,by decide,rfl⟩
        · exact ⟨1,by decide,rfl⟩
      have m := mem_sdiff.mpr ⟨hz,k⟩
      rw [eq] at m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact ⟨2,by decide,rfl⟩
      · exact ⟨3,by decide,rfl⟩
      · exact ⟨4,by decide,rfl⟩
      · exact ⟨5,by decide,rfl⟩
    intro v
    by_cases h : v ∈ D
    · obtain ⟨i,l,rfl⟩ := idx v h
      exact ⟨i,l,.inl rfl⟩
    obtain ⟨z,hz,ev⟩ := dom v h
    obtain ⟨i,lt,rfl⟩ := idx z hz
    exact ⟨i,lt,.inr ev⟩
  apply all_zero cert G f
  refine ⟨by decide,by decide,inj,deg,cov,?_,no⟩
  intro i hi j h
  have hj := ((testrow _ _ _).mp h).1
  have bits := edgeBits ⟨i,hi⟩ ⟨j,hj⟩ h
  simp only at bits
  rcases bits with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
  · exact ab
  · exact ab.symm
  · exact ca.symm
  · exact ca
  · exact bc
  · exact bc.symm

end DomSix

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1.H2 := by
  intro n G inst deg D six dom a b c ha hb hc ab bc ca
  exact DomSix.edgeStart DomSix.D2.ready G deg D six dom a b c ha hb hc ab bc ca
