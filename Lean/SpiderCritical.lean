module

public import SpiderPayment

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u} [DecidableEq V]
variable {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}

theorem receive_large {r a : Nat} (hm : Maximum G c x ls) (hc : Proper G c)
    (hk : G.commonBound) (hx : x ∈ G.vertices) (mn : ∀ y ∈ G.vertices, r ≤ G.degree y)
    (ht : ls.length ≤ r-1) (hr : 1 ≤ r) (hq : 3 ≤ (free G c x ls).length) :
    (r-1)*(G.degree x-(2*r+a-1)) ≤ received G r x := by
  let us := free G c x ls
  let q := us.length
  have he := free_excess hm hc hk hx mn ht hr hq
  have hp (u : V) (hu : u ∈ us) : G.degree u ≤ 2*r-1 := by
    have hu' := sumBy_one_le (fun u => G.degree u-r) hu
    change G.degree u-r ≤ sumBy us (fun u => G.degree u-r) at hu'
    dsimp only [us] at hu'
    omega
  have pairSum : sumBy us (weight G r) + sumBy us (fun u => G.degree u-r) = (r-1)*q := by
    rw [← sumBy_add, ← sumBy_const us]
    apply sumBy_congr
    intro u hu
    have hu' := mn u (Graph.neighbor_iff.mp (mem_free.mp hu).1).1
    have h := hp u hu
    unfold weight
    omega
  have hfree := free_length_lower (ls := ls) hc hx
  have hq' : G.degree x-(2*r+a-1)+1 ≤ q := by
    change _ ≤ (free G c x ls).length
    by_cases h : 2*r+a-1 ≤ G.degree x
    · omega
    · omega
  have hmul := Nat.mul_le_mul_left (r-1) hq'
  rw [Nat.mul_add,Nat.mul_one] at hmul
  have hf : sumBy us (weight G r) ≤ received G r x := sumBy_filter_le _ _ _
  change sumBy us (fun u => G.degree u-r) ≤ r-1 at he
  omega

theorem list_two {A : Type u} {ys : List A} (h : ys.length = 2) :
    ∃ u v, ys = [u,v] := by
  cases ys with
  | nil => simp at h
  | cons u us =>
    cases us with
    | nil => simp at h
    | cons v vs =>
      have hz : vs.length = 0 := by
        simp only [List.length_cons] at h
        omega
      rw [List.eq_nil_of_length_eq_zero hz]
      exact ⟨u,v,rfl⟩

/-- All configurations at a high vertex with insufficient receipts have this
    shape.  In particular this lemma is usable again after a one-for-one swap. -/
theorem short_two {r a : Nat} (hm : Maximum G c x ls) (hc : Proper G c) (hk : G.commonBound)
    (hx : x ∈ G.vertices) (mn : ∀ y ∈ G.vertices, r ≤ G.degree y) (hr : 2 ≤ r)
    (ht : ls.length ≤ r-1) (hd : 2*r+a ≤ G.degree x)
    (short : received G r x < (r-1)*(G.degree x-(2*r+a-1))) :
    a = 0 ∧ G.degree x = 2*r ∧ ls.length = r-1 ∧
    ∃ u v, free G c x ls = [u,v] ∧ u ≠ v ∧
      G.degree u ≤ 2*r-1 ∧ G.degree v ≤ 2*r-1 ∧ G.degree u + G.degree v = 3*r ∧
      ∀ y ∈ G.neighbors x, y ≠ u → y ≠ v → 2*r-1 ≤ G.degree y := by
  have lower := free_length_lower (ls := ls) hc hx
  have hq : (free G c x ls).length = 2 := by
    by_cases hh : 3 ≤ (free G c x ls).length
    · exact False.elim (Nat.not_lt_of_ge (receive_large hm hc hk hx mn ht (by omega) hh) short)
    · omega
  have hal : a = 0 := by omega
  have hD : G.degree x = 2*r := by omega
  have htt : ls.length = r-1 := by omega
  have limit : G.degree x-(2*r+a-1) = 1 := by omega
  rw [limit,Nat.mul_one] at short
  obtain ⟨u,v,eq⟩ := list_two hq
  have nd := free_nodup G c x ls
  rw [eq] at nd
  have hn : u ≠ v := by
    intro e
    exact (List.nodup_cons.mp nd).1 (by simp [e])
  have fu : u ∈ free G c x ls := by rw [eq]; simp
  have fv : v ∈ free G c x ls := by rw [eq]; simp
  have hu := (mem_free.mp fu).1
  have hv := (mem_free.mp fv).1
  have hmu := mn u (Graph.neighbor_iff.mp hu).1
  have hmv := mn v (Graph.neighbor_iff.mp hv).1
  have hs := two_free_degrees hm hc hk hx mn ht (by omega) fu fv hn
  have wl : weight G r u + weight G r v ≤ received G r x := sumBy_two_le _ hu hv hn
  have wlu : weight G r u ≤ received G r x := sumBy_one_le _ hu
  have wlv : weight G r v ≤ received G r x := sumBy_one_le _ hv
  unfold weight at wl wlu wlv
  have hloU : G.degree u ≤ 2*r-1 := by omega
  have hloV : G.degree v ≤ 2*r-1 := by omega
  have hsum : G.degree u+G.degree v=3*r := by omega
  refine ⟨hal,hD,htt,u,v,eq,hn,hloU,hloV,hsum,?_⟩
  intro y hy hyu hyv
  have hh := sumBy_three_le (weight G r) hu hv hy hn (Ne.symm hyu) (Ne.symm hyv)
  change _ ≤ received G r x at hh
  unfold weight at hh
  omega

theorem candidate_at {u : V} (hu : u ∈ free G c x ls)
    (hd : ls.length+1 < G.degree u) :
    ∃ z, Candidate G c x ls (u,z) := by
  have hl := outlet_degree (G := G) (x := x) (ls := ls) u
  have hb : (ls.map Prod.snd).countP (G.adj u) ≤ ls.length := by
    simpa only [List.length_map] using
      (List.countP_le_length (p := G.adj u) (l := ls.map Prod.snd))
  have ne : outlets G x ls u ≠ [] := by
    intro e
    rw [e] at hl
    simp only [List.length_nil,Nat.zero_add] at hl
    omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨hzn,hzx,hz'⟩ := mem_outlets.mp hz
  obtain ⟨hu',huc⟩ := mem_free.mp hu
  obtain ⟨huv,hua⟩ := Graph.neighbor_iff.mp hu'
  obtain ⟨hzv,hza⟩ := Graph.neighbor_iff.mp hzn
  exact ⟨z,⟨⟨huv,hzv,hua,hza,hzx⟩,huc,hz'⟩⟩

theorem swap_raises {r : Nat} (hm : Maximum G c x ls) (hc : Proper G c) (hk : G.commonBound)
    (hx : x ∈ G.vertices) (mn : ∀ y ∈ G.vertices, r ≤ G.degree y)
    (hr : 2 ≤ r) (ht : ls.length = r-1)
    (eqRoot : (free G c x ls).length + 2*ls.length = G.degree x)
    {u v : V} (fu : u ∈ free G c x ls) (fv : v ∈ free G c x ls) (hne : u ≠ v)
    (hdeg : r+1 ≤ G.degree u) (hs : G.degree u+G.degree v = 3*r)
    (hother : ∀ y ∈ G.neighbors x, y ≠ u → y ≠ v → G.degree u < G.degree y) :
    False := by
  obtain ⟨z,hp⟩ := candidate_at fu (by omega)
  let p : Leg V := (u,z)
  have cp : Candidate G c x ls p := hp
  obtain ⟨old,hold,hi⟩ := mem_used.mp (hm.tip_used cp)
  let alpha := c p.1 p.2
  obtain ⟨beta,hbeta,ne⟩ : ∃ beta ∈ old.colors c x, alpha ≠ beta := by
    have hb := Leg.Valid.stem_ne_tip hc hx (hm.1.valid old hold)
    change alpha ∈ old.colors c x at hi
    have hi' := hi
    simp only [Leg.colors,List.mem_cons,List.not_mem_nil,or_false] at hi'
    rcases hi' with he | he
    · exact ⟨c old.1 old.2,by simp [Leg.colors],he ▸ hb⟩
    · exact ⟨c x old.1,by simp [Leg.colors],he ▸ Ne.symm hb⟩
  have oldTip : c p.1 p.2 ∈ old.colors c x := hi
  have oldBeta : beta ∈ used c x ls := mem_used.mpr ⟨old,hold,hbeta⟩
  obtain ⟨y,hy,hcolor⟩ := used_in_root_of_eq hc hx eqRoot oldBeta
  have hyu : y ≠ u := by
    intro e
    subst y
    exact (mem_free.mp fu).2 (hcolor.symm ▸ oldBeta)
  have hyv : y ≠ v := by
    intro e
    subst y
    exact (mem_free.mp fv).2 (hcolor.symm ▸ oldBeta)
  let ls' := p :: ls.erase old
  have hm' : Maximum G c x ls' := replace_same_size hm hold cp oldTip
  have lt' : ls'.length = ls.length := by
    change (p :: ls.erase old).length = _
    rw [List.length_cons,List.length_erase_of_mem hold]
    omega
  have betaFree : beta ∉ used c x ls' := by
    intro hb
    change beta ∈ used c x (p :: ls.erase old) at hb
    rw [used_cons] at hb
    rcases List.mem_append.mp hb with hh | hh
    · simp only [Leg.colors,List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with e | e
      · exact cp.freshStem (e ▸ oldBeta)
      · exact ne e.symm
    · exact hm.1.erase_color_absent hold hbeta hh
  have fy' : y ∈ free G c x ls' := mem_free.mpr ⟨hy,hcolor.symm ▸ betaFree⟩
  have fv' : v ∈ free G c x ls' := by
    refine mem_free.mpr ⟨(mem_free.mp fv).1,?_⟩
    intro h
    change c x v ∈ used c x (p :: ls.erase old) at h
    rw [used_cons] at h
    rcases List.mem_append.mp h with hh | hh
    · simp only [Leg.colors,List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with he | he
      · exact hne (stem_inj hc hx (mem_free.mp fu).1 (mem_free.mp fv).1 he.symm)
      · exact (mem_free.mp fv).2 (he.symm ▸ (hm.tip_used cp))
    · exact (mem_free.mp fv).2 (used_mono List.erase_subset hh)
  have bound := two_free_degrees hm' hc hk hx mn (by rw [lt',ht]; exact Nat.le_refl _)
    (by omega) fy' fv' hyv
  have hhi := hother y hy hyu hyv
  omega

end Spider
