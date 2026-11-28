import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2
import Mathlib

open Finset SimpleGraph

theorem OMA.independent_turan {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧
      Fintype.card V ^ 2 ≤ s.card * (Fintype.card V + 2 * G.edgeFinset.card) := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨s, hs.isIndepSet, ?_⟩
  rw [hs.card_eq]
  rcases isEmpty_or_nonempty V with hempty | hnonempty
  · letI := hempty
    simp
  letI := hnonempty
  let n := Fintype.card V
  let r := G.indepNum
  have hr : 1 ≤ r := by
    change 0 < G.indepNum
    rw [← SimpleGraph.cliqueNum_compl]
    have hsingleton : Gᶜ.IsClique (({Classical.choice hnonempty} : Finset V) : Set V) := by simp
    change 1 ≤ Gᶜ.cliqueNum
    simpa only [Finset.card_singleton] using hsingleton.card_le_cliqueNum
  have hfree : Gᶜ.CliqueFree (r + 1) := by
    intro t ht
    have hi := ht.isClique.card_le_cliqueNum
    rw [SimpleGraph.cliqueNum_compl, ht.card_eq] at hi
    change r + 1 ≤ r at hi
    omega
  have heg : Gᶜ.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := by
    first | exact hfree.card_edgeFinset_le | rw [SimpleGraph.card_edgeFinset_turanGraph]; exact hfree.card_edgeFinset_le
  have hm : 2 * r * Gᶜ.edgeFinset.card ≤ (r - 1) * n ^ 2 :=
    (Nat.mul_le_mul_left _ heg).trans SimpleGraph.mul_card_edgeFinset_turanGraph_le
  have hedges : G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
    have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset := SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
    have hu : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj, SimpleGraph.compl_adj]
        exact ⟨fun h => h.elim (fun a => a.ne) (fun a => a.1),
          fun h => (em (G.Adj x y)).imp_right (fun a => ⟨h, a⟩)⟩
    rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have htriangle (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith only [ih]
  have htotal : 2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) + n = n ^ 2 := by
    rw [hedges, htriangle]
  have hmul : r * (2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) + n) = r * n ^ 2 :=
    congrArg (fun a : ℕ => r * a) htotal
  have hpred : (r - 1) * n ^ 2 + n ^ 2 = r * n ^ 2 := by
    calc
      (r - 1) * n ^ 2 + n ^ 2 = (r - 1 + 1) * n ^ 2 := by ring
      _ = r * n ^ 2 := by rw [Nat.sub_add_cancel hr]
  change n ^ 2 ≤ r * (n + 2 * G.edgeFinset.card)
  nlinarith only [hm, hmul, hpred]

open Finset
open scoped Sym2

namespace OMA

theorem label_bound_of_graph
    (graphBound : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ b : Finset V, G.IsIndepSet (b : Set V) ∧
        Fintype.card V ^ 2 ≤ b.card * (Fintype.card V + 2 * G.edgeFinset.card))
    (V I : Type) [DecidableEq V] [DecidableEq I]
    (A : Finset V) (E : Finset I) (s t : I → V)
    (noLoop : ∀ i ∈ E, s i ≠ t i) :
    ∃ B ⊆ A, (∀ i ∈ E, s i ∈ B → t i ∉ B) ∧
      A.card ^ 2 ≤ B.card * (A.card + 2 * E.card) := by
  classical
  let F := E.filter fun i => s i ∈ A ∧ t i ∈ A
  let edge (i : ↥F) : Sym2 (↥A) :=
    s(⟨s i.val, (mem_filter.mp i.property).2.1⟩,
      ⟨t i.val, (mem_filter.mp i.property).2.2⟩)
  let L := (univ : Finset (↥F)).image edge
  let G := SimpleGraph.fromEdgeSet (L : Set (Sym2 (↥A)))
  letI : DecidableRel G.Adj := Classical.decRel _
  letI : Fintype G.edgeSet := G.fintypeEdgeSet
  have edgeBound : G.edgeFinset.card ≤ E.card := by
    have sub : G.edgeFinset ⊆ L := by
      intro e he
      have h := SimpleGraph.mem_edgeFinset.mp he
      rw [show G = SimpleGraph.fromEdgeSet (L : Set (Sym2 (↥A))) from rfl,
        SimpleGraph.edgeSet_fromEdgeSet] at h
      exact h.1
    calc
      G.edgeFinset.card ≤ L.card := card_le_card sub
      _ ≤ (univ : Finset (↥F)).card := card_image_le
      _ = F.card := by simp
      _ ≤ E.card := card_le_card (filter_subset _ _)
  obtain ⟨b, hInd, hSize⟩ := graphBound G
  let B := b.image Subtype.val
  have subA : B ⊆ A := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact u.property
  refine ⟨B, subA, ?_, ?_⟩
  · intro i hi hs ht
    obtain ⟨u, hu, hus⟩ := mem_image.mp hs
    obtain ⟨v, hv, hvt⟩ := mem_image.mp ht
    have huv : u ≠ v := fun h => noLoop i hi (hus.symm.trans ((congrArg Subtype.val h).trans hvt))
    have fi : i ∈ F := mem_filter.mpr ⟨hi, subA hs, subA ht⟩
    apply hInd hu hv huv
    change s(u, v) ∈ L ∧ u ≠ v
    refine ⟨mem_image.mpr ⟨⟨i, fi⟩, mem_univ _, ?_⟩, huv⟩
    have hs' : (⟨s i, (mem_filter.mp fi).2.1⟩ : ↥A) = u := Subtype.ext hus.symm
    have ht' : (⟨t i, (mem_filter.mp fi).2.2⟩ : ↥A) = v := Subtype.ext hvt.symm
    change s(⟨s i, _⟩, ⟨t i, _⟩) = s(u, v)
    rw [hs', ht']
  · have hc : B.card = b.card := card_image_of_injective b Subtype.val_injective
    rw [hc]
    simp only [Fintype.card_coe] at hSize
    exact hSize.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 edgeBound) A.card))

end OMA

namespace OMA.SharpCyclic
open Finset

theorem extract
    (independent : ∀ (V I : Type) [DecidableEq V] [DecidableEq I]
      (A : Finset V) (E : Finset I) (s t : I → V), (∀ i ∈ E, s i ≠ t i) →
      ∃ B ⊆ A, (∀ i ∈ E, s i ∈ B → t i ∉ B) ∧ A.card ^ 2 ≤ B.card * (A.card + 2 * E.card))
    (p k : ℕ) [Fact p.Prime] [NeZero p] (hk : 2 ≤ k) (A : Finset (ZMod p)) :
    ∃ B ⊆ A,
      (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) ∧
      A.card ^ 2 ≤ B.card * (univ.filter fun u : ZMod p × ZMod p =>
        ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  classical
  let S := univ.filter fun u : ZMod p × ZMod p =>
    ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have diagSub : A ×ˢ ({0} : Finset (ZMod p)) ⊆ S := by
    intro u hu
    obtain ⟨ha, h0⟩ := mem_product.mp hu
    have hd : u.2 = 0 := mem_singleton.mp h0
    exact mem_filter.mpr ⟨mem_univ _, fun i => by simpa [hd] using ha⟩
  by_cases heven : p = 2
  · by_cases hA : A = univ
    · subst A
      refine ⟨{0}, subset_univ _, ?_, ?_⟩
      · intro a d ha
        have h0 : a = 0 := by simpa using ha ⟨0, by omega⟩
        simpa [h0] using ha ⟨1, by omega⟩
      · simp [pow_two, ZMod.card]
    · refine ⟨A, Subset.rfl, ?_, ?_⟩
      · intro a d ha
        by_contra hd
        apply hA
        apply eq_univ_of_forall
        intro y
        let r := (y - a) / d
        let i : Fin k := ⟨r.val, lt_of_lt_of_le r.val_lt (heven ▸ hk)⟩
        have hr : (i.val : ZMod p) = r := ZMod.natCast_zmod_val r
        have hy := ha i
        rw [hr] at hy
        have hterm : a + r * d = y := by
          dsimp [r]
          rw [div_mul_cancel₀ _ hd]
          abel
        rwa [hterm] at hy
      · have h : A.card ≤ S.card := by simpa using card_le_card diagSub
        exact (by simpa [pow_two] using Nat.mul_le_mul_left A.card h)
  have h2p : 2 < p := lt_of_le_of_ne (Fact.out : Nat.Prime p).two_le (Ne.symm heven)
  have twoNZ : (2 : ZMod p) ≠ 0 := by
    have : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) h2p
    exact fun h => this ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  let rev (u : ZMod p × ZMod p) := (u.1 + ((k - 1 : ℕ) : ZMod p) * u.2, -u.2)
  have revRev (u : ZMod p × ZMod p) : rev (rev u) = u := by
    apply Prod.ext <;> dsimp [rev] <;> ring
  have revAP (X : Finset (ZMod p)) (u : ZMod p × ZMod p)
      (hu : ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ X) :
      ∀ i : Fin k, (rev u).1 + (i.val : ZMod p) * (rev u).2 ∈ X := by
    intro i
    let j : Fin k := ⟨k - 1 - i.val, by omega⟩
    have hij : j.val + i.val = k - 1 := by dsimp [j]; omega
    have hc : (j.val : ZMod p) + (i.val : ZMod p) = ((k - 1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hij
    have he : (rev u).1 + (i.val : ZMod p) * (rev u).2 = u.1 + (j.val : ZMod p) * u.2 := by
      dsimp [rev]
      rw [← hc]
      ring
    rw [he]
    exact hu j
  let E := S.filter fun u => u.2.val < (-u.2).val
  let R := E.image rev
  let D := A ×ˢ ({0} : Finset (ZMod p))
  have revSub : R ⊆ S := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _, revAP A v (mem_filter.mp (mem_filter.mp hv).1).2⟩
  have disER : Disjoint E R := by
    apply Finset.disjoint_left.mpr
    intro u hu hur
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hur
    have h1 := (mem_filter.mp hv).2
    have h2 := (mem_filter.mp hu).2
    simp only [rev, neg_neg] at h2
    exact (not_lt_of_gt h1) h2
  have noZero (u : ZMod p × ZMod p) (hu : u ∈ E) : u.2 ≠ 0 := by
    intro h
    have := (mem_filter.mp hu).2
    simp [h] at this
  have disD : Disjoint D (E ∪ R) := by
    apply Finset.disjoint_left.mpr
    intro u hu hur
    have hz : u.2 = 0 := mem_singleton.mp (mem_product.mp hu).2
    obtain hE | hR := mem_union.mp hur
    · exact noZero u hE hz
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hR
      exact noZero v hv (by simpa [rev] using hz)
  have hsub : D ∪ (E ∪ R) ⊆ S :=
    union_subset diagSub (union_subset (filter_subset _ _) revSub)
  have hRcard : R.card = E.card :=
    card_image_of_injective E (fun u v he => (revRev u).symm.trans ((congrArg rev he).trans (revRev v)))
  have cardBound : A.card + 2 * E.card ≤ S.card := by
    have h := card_le_card hsub
    rw [card_union_of_disjoint disD, card_union_of_disjoint disER, hRcard] at h
    simpa [D, two_mul, Nat.add_assoc] using h
  obtain ⟨B, hBA, hAvoid, hsize⟩ := independent _ _ A E Prod.fst (fun u => u.1 + u.2) (by
    intro u hu h
    have he : u.1 + 0 = u.1 + u.2 := by simpa only [add_zero] using h
    exact noZero u hu (add_left_cancel he).symm)
  refine ⟨B, hBA, ?_, hsize.trans (Nat.mul_le_mul_left _ cardBound)⟩
  have noOriented (u : ZMod p × ZMod p) (hpos : u.2.val < (-u.2).val)
      (hAP : ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ B) : False := by
    have hE : u ∈ E := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i => hBA (hAP i)⟩, hpos⟩
    exact hAvoid u hE (by simpa using hAP ⟨0, by omega⟩) (by simpa using hAP ⟨1, by omega⟩)
  intro a d hAP
  by_contra hd
  have hne : d.val ≠ (-d).val := by
    intro he
    have hdneg : d = -d := by simpa using congrArg (fun n : ℕ => (n : ZMod p)) he
    apply hd
    apply (mul_eq_zero.mp (show (2 : ZMod p) * d = 0 by linear_combination hdneg)).resolve_left twoNZ
  rcases lt_or_gt_of_ne hne with h | h
  · exact noOriented (a,d) h hAP
  · exact noOriented (rev (a,d)) (by simpa [rev] using h) (revAP B (a,d) hAP)

end OMA.SharpCyclic

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H2 := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro k hk A
  exact OMA.SharpCyclic.extract (OMA.label_bound_of_graph @OMA.independent_turan) p k hk A
