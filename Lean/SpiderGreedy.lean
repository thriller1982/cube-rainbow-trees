module

public import SpiderFinish

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u} [DecidableEq V]
variable {G : Graph V} {c : V → V → Nat} {x : V}

theorem fresh_tip (hc : Proper G c) (hk : G.commonBound) (hx : x ∈ G.vertices)
    {u : V} (hu : u ∈ G.neighbors x) {rs : List V} (hroot : rs ⊆ G.neighbors x)
    (hne : u ∉ rs) (res : List Nat) (hres : c x u ∈ res)
    (budget : res.length + rs.length < G.degree u) :
    ∃ z ∈ G.neighbors u, c u z ∉ res ∧ ∀ v ∈ rs, ¬ G.Adj v z := by
  classical
  have huv := Graph.neighbor_iff.mp hu
  let colors := (G.neighbors u).filter fun z => decide (c u z ∈ res)
  let shared := (G.neighbors u).filter fun z =>
    decide (z ≠ x ∧ ∃ v ∈ rs, G.Adj v z)
  have hcLen : colors.length ≤ res.length := by
    apply lengthInj (nodupFilter (G.neighbors_nodup u)) (c u)
    · intro z hz
      have hh := (List.mem_filter.mp hz).2
      simpa using hh
    · intro z hz w hw he
      have hzv := Graph.neighbor_iff.mp (List.mem_filter.mp hz).1
      have hwv := Graph.neighbor_iff.mp (List.mem_filter.mp hw).1
      exact hc.2 u huv.1 z hzv.1 w hwv.1 hzv.2 hwv.2 he
  let f (z : V) := if hz : ∃ v ∈ rs, G.Adj v z then Classical.choose hz else x
  have witness (z : V) (hz : z ∈ shared) : f z ∈ rs ∧ G.Adj (f z) z := by
    have hh : z ≠ x ∧ ∃ v ∈ rs, G.Adj v z := by
      have hh := (List.mem_filter.mp hz).2
      simpa using hh
    simp only [f, dite_eq_left hh.2]
    exact Classical.choose_spec hh.2
  have hsLen : shared.length ≤ rs.length := by
    apply lengthInj (nodupFilter (G.neighbors_nodup u)) f
    · intro z hz
      exact (witness z hz).1
    · intro z hz w hw he
      apply Classical.byContradiction
      intro hzw
      obtain ⟨hfv,hfz⟩ := witness z hz
      obtain ⟨_,hfw⟩ := witness w hw
      have hfv' := Graph.neighbor_iff.mp (hroot hfv)
      have hzv := Graph.neighbor_iff.mp (List.mem_filter.mp hz).1
      have hwv := Graph.neighbor_iff.mp (List.mem_filter.mp hw).1
      have hzx : z ≠ x := by
        have hh : z ≠ x ∧ ∃ v ∈ rs, G.Adj v z := by
          have hh := (List.mem_filter.mp hz).2
          simpa using hh
        exact hh.1
      have hwx : w ≠ x := by
        have hh : w ≠ x ∧ ∃ v ∈ rs, G.Adj v w := by
          have hh := (List.mem_filter.mp hw).2
          simpa using hh
        exact hh.1
      exact hk u huv.1 (f z) hfv'.1 (fun e => hne (e.symm ▸ hfv)) x z w
        (Ne.symm hzx) (Ne.symm hwx) hzw
        ⟨hx,Graph.rev huv.2,Graph.rev hfv'.2⟩
        ⟨hzv.1,hzv.2,hfz⟩
        ⟨hwv.1,hwv.2,he.symm ▸ hfw⟩
  apply Classical.byContradiction
  intro hn
  have sub : G.neighbors u ⊆ colors ++ shared := by
    intro z hz
    by_cases hcolor : c u z ∈ res
    · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hz,by simp [hcolor]⟩))
    · have hzx : z ≠ x := by
        intro e
        subst z
        exact hcolor ((hc.1 x hx u huv.1 huv.2) ▸ hres)
      have hs : ∃ v ∈ rs, G.Adj v z := by
        apply Classical.byContradiction
        intro hh
        exact hn ⟨z,hz,hcolor,fun v hv h => hh ⟨v,hv,h⟩⟩
      exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hz,by simp [hzx,hs]⟩))
  have hl := lengthSubset (G.neighbors_nodup u) sub
  rw [← G.degree_eq_length, List.length_append] at hl
  omega

theorem greedy_legs (hc : Proper G c) (hk : G.commonBound) (hx : x ∈ G.vertices)
    (ss : List V) (hnd : ss.Nodup) (hs : ss ⊆ G.neighbors x)
    (res : List Nat) (hstem : ∀ u ∈ ss, c x u ∈ res)
    (hdeg : ∀ u ∈ ss, res.length + ss.length ≤ G.degree u) :
    ∃ ls : List (Leg V), Packing G c x ls ∧ ls.map Prod.fst = ss ∧
      ∀ p ∈ ls, c p.1 p.2 ∉ res := by
  induction ss generalizing res with
  | nil => exact ⟨[],Packing.empty G c x,rfl,fun _ he => False.elim (List.not_mem_nil he)⟩
  | cons u us ih =>
    obtain ⟨hn,hnd'⟩ := List.nodup_cons.mp hnd
    have hu := hs List.mem_cons_self
    have hs' : us ⊆ G.neighbors x := fun v hv => hs (List.mem_cons_of_mem u hv)
    have hr := hstem u List.mem_cons_self
    have hb := hdeg u List.mem_cons_self
    have hbound : res.length+us.length < G.degree u := by
      simp only [List.length_cons] at hb
      omega
    obtain ⟨z,hz,hzcolor,hzadj⟩ := fresh_tip hc hk hx hu hs' hn res hr hbound
    have hv (v : V) (hv : v ∈ us) : c x v ∈ c u z :: res :=
      List.mem_cons_of_mem _ (hstem v (List.mem_cons_of_mem u hv))
    have hdeg' (v : V) (hv : v ∈ us) : (c u z :: res).length + us.length ≤ G.degree v := by
      have hh := hdeg v (List.mem_cons_of_mem u hv)
      simp only [List.length_cons] at hh ⊢
      omega
    obtain ⟨ls,hp,he,hf⟩ := ih hnd' hs' (c u z :: res) hv hdeg'
    have hzu := Graph.neighbor_iff.mp hz
    have huu := Graph.neighbor_iff.mp hu
    have hzx : z ≠ x := by
      intro e
      subst z
      exact hzcolor ((hc.1 x hx u huu.1 huu.2) ▸ hr)
    have valid : Leg.Valid G x (u,z) := ⟨huu.1,hzu.1,huu.2,hzu.2,hzx⟩
    have apart (p : Leg V) (hm : p ∈ ls) : Leg.Apart c x (u,z) p := by
      have hpu : p.1 ∈ us := he ▸ List.mem_map.mpr ⟨p,hm,rfl⟩
      have hscol := hstem p.1 (List.mem_cons_of_mem u hpu)
      have hf' := hf p hm
      have diff : u ≠ p.1 := fun e => hn (e.symm ▸ hpu)
      refine ⟨diff,?_,?_⟩
      · intro e
        change z = p.2 at e
        exact hzadj p.1 hpu (by rw [e]; exact (hp.valid p hm).2.2.2.1)
      · intro k h1 h2
        simp only [Leg.colors, List.mem_cons,List.not_mem_nil,or_false] at h1 h2
        rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
        · exact diff (stem_inj hc hx hu (hs' hpu) (e1.symm.trans e2))
        · exact hf' (List.mem_cons_of_mem _ ((e2.symm.trans e1) ▸ hr))
        · exact hzcolor ((e2.symm.trans e1) ▸ hscol)
        · exact hf' (List.mem_cons.mpr (Or.inl (e2.symm.trans e1)))
    refine ⟨(u,z) :: ls,hp.cons valid apart,by simp [he],?_⟩
    intro p hp'
    rcases List.mem_cons.mp hp' with e | e
    · exact e.symm ▸ hzcolor
    · intro hcol
      exact hf p e (List.mem_cons_of_mem _ hcol)

def highNeighbors (G : Graph V) (x : V) (k : Nat) : List V :=
  (G.neighbors x).filter fun y => decide (k ≤ G.degree y)

omit [DecidableEq V] in
theorem highNeighbors_mem {u : V} {k : Nat} :
    u ∈ highNeighbors G x k ↔ u ∈ G.neighbors x ∧ k ≤ G.degree u := by
  simp [highNeighbors,List.mem_filter]

theorem many_high (hc : Proper G c) (ht : G.triangleFree) (hk : G.commonBound)
    (hx : x ∈ G.vertices) {r a : Nat} (hd : r+a ≤ G.degree x)
    (hh : r ≤ (highNeighbors G x (2*r+a)).length) :
    Nonempty (Embedding G c r a) := by
  let ss := (highNeighbors G x (2*r+a)).take r
  let ds := ((G.neighbors x).filter (fun y => decide (y ∉ ss))).take a
  let res := (ss ++ ds).map (c x)
  have hsLen : ss.length = r := by simp [ss,List.length_take, Nat.min_eq_left hh]
  have hsHigh : ss ⊆ highNeighbors G x (2*r+a) := List.take_subset _ _
  have hs : ss ⊆ G.neighbors x := fun u he => (highNeighbors_mem.mp (hsHigh he)).1
  have hsNd : ss.Nodup := List.Nodup.sublist (List.take_sublist _ _)
    (nodupFilter (G.neighbors_nodup x))
  have husedLen : ((G.neighbors x).filter fun y => !(decide (y ∉ ss))).length ≤ r := by
    rw [← hsLen]
    exact lengthSubset (nodupFilter (G.neighbors_nodup x)) (by
      intro y hy
      have h := (List.mem_filter.mp hy).2
      by_cases hh : y ∈ ss
      · exact hh
      · simp [hh] at h)
  have hremain := length_filter_split (fun y => decide (y ∉ ss)) (G.neighbors x)
  rw [← G.degree_eq_length] at hremain
  have haBound : a ≤ ((G.neighbors x).filter (fun y => decide (y ∉ ss))).length := by omega
  have hdLen : ds.length = a := by
    change (((G.neighbors x).filter (fun y => decide (y ∉ ss))).take a).length = a
    rw [List.length_take,Nat.min_eq_left haBound]
  have hdNd : ds.Nodup := List.Nodup.sublist (List.take_sublist _ _) (nodupFilter (G.neighbors_nodup x))
  have hdOk (y : V) (hy : y ∈ ds) : y ∈ G.neighbors x ∧ y ∉ ss := by
    have hm := List.take_subset _ _ hy
    simpa [List.mem_filter] using hm
  have hrLen : res.length = r+a := by simp [res,hsLen,hdLen]
  obtain ⟨ls,hp,he,hf⟩ := greedy_legs hc hk hx ss hsNd hs res
    (fun u hu => List.mem_map.mpr ⟨u,List.mem_append.mpr (Or.inl hu),rfl⟩) (by
      intro u hu
      rw [hrLen,hsLen]
      have h := (highNeighbors_mem.mp (hsHigh hu)).2
      omega)
  have hfree : ds ⊆ free G c x ls := by
    intro y hy
    obtain ⟨hyN,hyS⟩ := hdOk y hy
    refine mem_free.mpr ⟨hyN,?_⟩
    intro bad
    obtain ⟨p,hp',hcol⟩ := mem_used.mp bad
    simp only [Leg.colors,List.mem_cons,List.not_mem_nil,or_false] at hcol
    rcases hcol with hcol | hcol
    · have ps : p.1 ∈ ss := he ▸ List.mem_map.mpr ⟨p,hp',rfl⟩
      exact hyS ((stem_inj hc hx hyN (hs ps) hcol).symm ▸ ps)
    · exact hf p hp' (hcol ▸ (List.mem_map.mpr ⟨y,List.mem_append.mpr (Or.inr hy),rfl⟩))
  have lr : ls.length = r := (List.length_map _).symm.trans ((congrArg List.length he).trans hsLen)
  exact ⟨hdLen ▸ lr ▸ hp.embedding hc ht hx hdNd hfree⟩

end Spider
