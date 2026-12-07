module

public import SpiderFour

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u} [DecidableEq V]
variable {G : Graph V} {c : V → V → Nat}

theorem receipt_bound (hc : Proper G c) (ht : G.triangleFree) (hk : G.commonBound)
    {r a : Nat} (hr : 2 ≤ r) (mn : ∀ y ∈ G.vertices, r ≤ G.degree y)
    (none : ¬ Nonempty (Embedding G c r a)) {x : V} (hx : x ∈ G.vertices)
    (hd : 2*r+a ≤ G.degree x) : (r-1)*(G.degree x-(2*r+a-1)) ≤ received G r x := by
  obtain ⟨ls,hm⟩ := maximum G c x
  have ht' : ls.length ≤ r-1 := by
    apply Nat.le_of_not_gt
    intro h
    have le : r ≤ ls.length := by omega
    exact none ((hm.1.sublist (List.take_sublist r ls)).finish hc ht hx
      (by rw [List.length_take,Nat.min_eq_left le]) hd)
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨ha,hD,hls,u,v,eq,hne,hu,hv,hsum,others⟩ := short_two hm hc hk hx mn hr ht' hd short
  have fu : u ∈ free G c x ls := by rw [eq]; simp
  have fv : v ∈ free G c x ls := by rw [eq]; simp
  by_cases large : 3 ≤ r
  · have eqRoot : (free G c x ls).length + 2*ls.length = G.degree x := by
      rw [eq,hls,hD]
      simp only [List.length_cons,List.length_nil]
      omega
    by_cases small : G.degree u < 2*r-1
    · exact swap_raises hm hc hk hx mn hr hls eqRoot fu fv hne (by omega) hsum
        (fun y hy hyu hyv => Nat.lt_of_lt_of_le small (others y hy hyu hyv))
    · have hsmall : G.degree v < 2*r-1 := by omega
      exact swap_raises hm hc hk hx mn hr hls eqRoot fv fu (Ne.symm hne) (by omega)
        (by omega) (fun y hy hyv hyu => Nat.lt_of_lt_of_le hsmall (others y hy hyu hyv))
  · have r2 : r = 2 := by omega
    have one : ls.length = 1 := by omega
    have four : G.degree x = 4 := by omega
    have neigh : ∀ y ∈ G.neighbors x, 3 ≤ G.degree y := by
      intro y hy
      by_cases e : y = u
      · subst y
        omega
      · by_cases e' : y = v
        · subst y
          omega
        · have hh := others y hy e e'
          omega
    have pal : RootPalette G c x := by
      intro p hp
      have hm' : Maximum G c x [p] :=
        ⟨(Packing.empty G c x).cons hp (by simp),fun qs hq => by
          have hh := hm.2 qs hq
          simpa [one] using hh⟩
      have hh : [p].length ≤ r-1 := by simp [r2]
      obtain ⟨_,_,_,s,t,eq',_,_,_,_,_⟩ := short_two hm' hc hk hx mn hr hh hd short
      have ee : (free G c x [p]).length + 2*[p].length = G.degree x := by
        rw [eq',four]
        rfl
      obtain ⟨y,hy,he⟩ := used_in_root_of_eq hc hx ee (tip_mem List.mem_cons_self)
      exact ⟨y,hy,he.symm⟩
    obtain ⟨qs,hq,pack⟩ := four_root hk hc hx four neigh pal
    exact none (pack.finish hc ht hx (hq.trans r2.symm) hd)

theorem one_branch (hc : Proper G c) (ht : G.triangleFree)
    {a : Nat} (h : G.Dense (2+a-1)) : Nonempty (Embedding G c 1 a) := by
  cases a with
  | zero =>
    obtain ⟨x,hx,hd⟩ := G.exists_degree_gt h
    have hlen : 2 ≤ (G.neighbors x).length := by
      rw [← G.degree_eq_length]
      exact hd
    obtain ⟨u,hu,v,hv,hn⟩ := two_members (G.neighbors_nodup x) hlen
    obtain ⟨hum,hua⟩ := Graph.neighbor_iff.mp hu
    obtain ⟨hvm,hva⟩ := Graph.neighbor_iff.mp hv
    have hp : Leg.Valid G u (x,v) := ⟨hx,hvm,Graph.rev hua,hva,Ne.symm hn⟩
    have hpack := (Packing.empty G c u).cons hp (by simp)
    exact ⟨hpack.embedding hc ht hum List.Pairwise.nil (fun _ hm => by simp at hm)⟩
  | succ a =>
    obtain ⟨H,hi,hh,hm⟩ := G.peel _ h
    obtain ⟨x,hx,hd⟩ := H.exists_degree_gt hh
    have hxn : H.neighbors x ≠ [] := by
      intro e
      rw [H.degree_eq_length,e] at hd
      simp at hd
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hxn
    have huv := Graph.neighbor_iff.mp hu
    have d2 : 2 ≤ H.degree u := by have hh' := hm u huv.1; omega
    have rootIn : x ∈ H.neighbors u := Graph.neighbor_iff.mpr ⟨hx,Graph.rev huv.2⟩
    have ne' : (H.neighbors u).erase x ≠ [] := by
      intro e
      have he := List.length_erase_of_mem rootIn
      rw [e, ← H.degree_eq_length] at he
      simp at he
      omega
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne'
    have hvm := Graph.neighbor_iff.mp (List.mem_of_mem_erase hv)
    have hne : v ≠ x := fun e => (H.neighbors_nodup u).not_mem_erase (e ▸ hv)
    have p : Leg.Valid H x (u,v) := ⟨huv.1,hvm.1,huv.2,hvm.2,hne⟩
    have hpack := (Packing.empty H c x).cons p (by simp)
    have hd' : 2*1+(a+1) ≤ H.degree x := by omega
    obtain ⟨E⟩ := hpack.finish (hc.inside hi) (hi.triangleFree ht) hx rfl hd'
    exact ⟨E.lift hi⟩

omit [DecidableEq V] in
/-- Strict average degree for a star with r subdivided edges and a direct edges.
    Colors are unrestricted natural numbers, and the embedding is ordinary. -/
theorem rainbow_subdivided_star (G : Graph V) (color : V → V → Nat)
    (r a : Nat) (hr : 1 ≤ r) (_nonempty : G.vertices ≠ [])
    (proper : Proper G color) (noTriangle : G.triangleFree) (noK23 : ¬G.hasK23)
    (density : 2 * G.edgeCount > (2*r+a-1) * G.vertices.length) :
    Nonempty (Embedding G color r a) := by
  classical
  by_cases r1 : r = 1
  · subst r
    exact one_branch proper noTriangle density
  · have h2 : 2 ≤ r := by omega
    let k := 2*r+a
    obtain ⟨H,hi,hd,hm⟩ := G.peel (k-1) density
    have hc := proper.inside hi
    have ht := hi.triangleFree noTriangle
    have hk := hi.commonBound ((G.commonBound_iff).mpr noK23)
    have mn (y : V) (hy : y ∈ H.vertices) : r ≤ H.degree y := by
      have hh := hm y hy
      dsimp [k] at hh
      omega
    apply Classical.byContradiction
    intro noG
    have noH : ¬ Nonempty (Embedding H color r a) := fun ⟨e⟩ => noG ⟨e.lift hi⟩
    let surplus (x : V) := H.degree x - (k-1)
    let deficit (x : V) := k-1-H.degree x
    have receipts : sumBy H.vertices (fun x => (r-1)*surplus x) ≤
        sumBy H.vertices (fun x => if k ≤ H.degree x then received H r x else 0) := by
      apply sumBy_le
      intro x hx
      by_cases he : k ≤ H.degree x
      · rw [ite_eq_left he]
        exact receipt_bound hc ht hk h2 mn noH hx he
      · rw [ite_eq_right he]
        have hz : surplus x = 0 := by unfold surplus; omega
        simp [hz]
    have few (y : V) (hy : y ∈ H.vertices) (he : r+a ≤ H.degree y) :
        (highNeighbors H y k).length ≤ r-1 := by
      apply Nat.le_of_not_gt
      intro hh
      have hhigh : r ≤ (highNeighbors H y k).length := by omega
      exact noH (many_high hc ht hk hy he hhigh)
    have pay : sumBy H.vertices (fun y => (highNeighbors H y k).length * weight H r y) ≤
        sumBy H.vertices (fun y => (r-1)*deficit y) := by
      exact sumBy_le (fun y hy => payment_bound hr mn few hy)
    rw [receipt_flip] at receipts
    have bound := Nat.le_trans receipts pay
    rw [sumBy_mul,sumBy_mul] at bound
    have net := Nat.le_of_mul_le_mul_left bound (show 0 < r-1 by omega)
    have accounting : sumBy H.vertices H.degree + sumBy H.vertices deficit =
        (k-1)*H.vertices.length + sumBy H.vertices surplus := by
      rw [← sumBy_add, ← sumBy_const H.vertices (k-1), ← sumBy_add]
      apply sumBy_congr
      intro t _
      unfold deficit surplus
      omega
    rw [H.degreeSum] at accounting
    change (k-1)*H.vertices.length < 2*H.edgeCount at hd
    omega

end Spider
