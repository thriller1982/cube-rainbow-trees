module

public import SpiderCritical

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u} [DecidableEq V]
variable {G : Graph V} {c : V → V → Nat} {x : V}

def tipChoice (G : Graph V) (c : V → V → Nat) (x u v : V) : Bool :=
  (G.neighbors u).any fun z => decide (z ≠ x ∧ c u z = c x v)

theorem tipChoice_witness {u v : V} (hu : u ∈ G.neighbors x)
    (h : tipChoice G c x u v = true) :
    ∃ z, Leg.Valid G x (u,z) ∧ c u z = c x v := by
  obtain ⟨z,hz,hh⟩ := List.any_eq_true.mp h
  have he : z ≠ x ∧ c u z = c x v := by simpa using hh
  have huv := Graph.neighbor_iff.mp hu
  have hzu := Graph.neighbor_iff.mp hz
  exact ⟨z,⟨huv.1,hzu.1,huv.2,hzu.2,he.1⟩,he.2⟩

theorem tipChoice_self (hc : Proper G c) (hx : x ∈ G.vertices) {u : V}
    (hu : u ∈ G.neighbors x) : tipChoice G c x u u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨z,p,hz⟩ := tipChoice_witness hu h
  exact (Leg.Valid.stem_ne_tip hc hx p) hz.symm

def RootPalette (G : Graph V) (c : V → V → Nat) (x : V) : Prop :=
  ∀ p : Leg V, p.Valid G x → ∃ y ∈ G.neighbors x, c p.1 p.2 = c x y

theorem tipChoice_count (hc : Proper G c) (hx : x ∈ G.vertices) {u : V} (hu : u ∈ G.neighbors x)
    (pal : RootPalette G c x) :
    G.degree u-1 ≤ (G.neighbors x).countP (tipChoice G c x u) := by
  classical
  have huv := Graph.neighbor_iff.mp hu
  let ys := (G.neighbors u).erase x
  have inside (z : V) (hz : z ∈ ys) : Leg.Valid G x (u,z) := by
    have hz' := Graph.neighbor_iff.mp (List.mem_of_mem_erase hz)
    have hne : z ≠ x := fun e => (G.neighbors_nodup u).not_mem_erase (e ▸ hz)
    exact ⟨huv.1,hz'.1,huv.2,hz'.2,hne⟩
  let f (z : V) := if h : ∃ y ∈ G.neighbors x, c u z = c x y then Classical.choose h else x
  have spec (z : V) (hz : z ∈ ys) : f z ∈ G.neighbors x ∧ c u z = c x (f z) := by
    have hh := pal (u,z) (inside z hz)
    simp only [f,dite_eq_left hh]
    exact Classical.choose_spec hh
  have hl := lengthInj (List.Nodup.erase x (G.neighbors_nodup u)) f
    (ys := (G.neighbors x).filter (tipChoice G c x u)) (by
      intro z hz
      have hh := spec z hz
      exact List.mem_filter.mpr ⟨hh.1,List.any_eq_true.mpr ⟨z,List.mem_of_mem_erase hz,
        by simp [(inside z hz).2.2.2.2,hh.2]⟩⟩)
    (by
      intro z hz w hw e
      have hp := inside z hz
      have hq := inside w hw
      exact hc.2 u huv.1 z hp.2.1 w hq.2.1 hp.2.2.2.1 hq.2.2.2.1
        ((spec z hz).2.trans ((congrArg (c x) e).trans (spec w hw).2.symm)))
  have hroot : x ∈ G.neighbors u := Graph.neighbor_iff.mpr ⟨hx,Graph.rev huv.2⟩
  rw [← List.countP_eq_length_filter, List.length_erase_of_mem hroot, ← G.degree_eq_length] at hl
  exact hl

theorem match_three (hk : G.commonBound) (hc : Proper G c) (hx : x ∈ G.vertices)
    {u v w y : V} (hu : u ∈ G.neighbors x) (hv : v ∈ G.neighbors x)
    (hw : w ∈ G.neighbors x) (hy : y ∈ G.neighbors x)
    (huw : u ≠ w) (huy : u ≠ y) (hvw : v ≠ w) (hvy : v ≠ y) (hwy : w ≠ y)
    (left : tipChoice G c x u v = true) (right : tipChoice G c x w y = true)
    (right' : tipChoice G c x y w = true) :
    ∃ qs : List (Leg V), qs.length = 2 ∧ Packing G c x qs := by
  obtain ⟨z,hz,hzc⟩ := tipChoice_witness hu left
  obtain ⟨s,hs,hsc⟩ := tipChoice_witness hw right
  obtain ⟨t,ht,htc⟩ := tipChoice_witness hy right'
  have build {j l leaf : V} (hj : j ∈ G.neighbors x) (hl : l ∈ G.neighbors x)
      (huJ : u ≠ j) (huL : u ≠ l) (hvJ : v ≠ j) (hvL : v ≠ l)
      (hp : Leg.Valid G x (j,leaf)) (hpc : c j leaf = c x l) (hn : z ≠ leaf) :
      ∃ qs : List (Leg V), qs.length = 2 ∧ Packing G c x qs := by
    refine ⟨[(u,z),(j,leaf)],rfl,((Packing.empty G c x).cons hp (by simp)).cons hz ?_⟩
    intro q hq
    have e : q = (j,leaf) := List.eq_of_mem_singleton hq
    subst q
    refine ⟨huJ,hn,?_⟩
    intro k h1 h2
    simp only [Leg.colors, List.mem_cons,List.not_mem_nil,or_false] at h1 h2
    rw [hzc] at h1
    rw [hpc] at h2
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · exact huJ (stem_inj hc hx hu hj (e1.symm.trans e2))
    · exact huL (stem_inj hc hx hu hl (e1.symm.trans e2))
    · exact hvJ (stem_inj hc hx hv hj (e1.symm.trans e2))
    · exact hvL (stem_inj hc hx hv hl (e1.symm.trans e2))
  by_cases hn : z ≠ s
  · exact build hw hy huw huy hvw hvy hs hsc hn
  · by_cases ht' : z ≠ t
    · exact build hy hw huy huw hvy hvw ht htc ht'
    · have hzs := Classical.byContradiction (fun h => hn h)
      have hzt := Classical.byContradiction (fun h => ht' h)
      exact False.elim (hk x hx z hz.2.1 (Ne.symm hz.2.2.2.2) u w y huw huy hwy
        ⟨hz.1,hz.2.2.1,Graph.rev hz.2.2.2.1⟩
        ⟨hs.1,hs.2.2.1,hzs.symm ▸ Graph.rev hs.2.2.2.1⟩
        ⟨ht.1,ht.2.2.1,hzt.symm ▸ Graph.rev ht.2.2.2.1⟩)

theorem score_pair (hk : G.commonBound) (hc : Proper G c) (hx : x ∈ G.vertices)
    {u v w y : V} (hu : u ∈ G.neighbors x) (hv : v ∈ G.neighbors x)
    (hw : w ∈ G.neighbors x) (hy : y ∈ G.neighbors x)
    (huv : u ≠ v) (huw : u ≠ w) (huy : u ≠ y)
    (hvw : v ≠ w) (hvy : v ≠ y) (hwy : w ≠ y)
    (score : 3 ≤ bit (tipChoice G c x u v) + bit (tipChoice G c x v u) +
        bit (tipChoice G c x w y) + bit (tipChoice G c x y w)) :
    ∃ qs : List (Leg V), qs.length = 2 ∧ Packing G c x qs := by
  cases h1 : tipChoice G c x u v <;> cases h2 : tipChoice G c x v u <;>
    cases h3 : tipChoice G c x w y <;> cases h4 : tipChoice G c x y w <;>
    simp [bit,h1,h2,h3,h4] at score
  all_goals first
    | exact match_three hk hc hx hu hv hw hy huw huy hvw hvy hwy h1 h3 h4
    | exact match_three hk hc hx hv hu hw hy hvw hvy huw huy hwy h2 h3 h4
    | exact match_three hk hc hx hw hy hu hv (Ne.symm huw) (Ne.symm hvw)
        (Ne.symm huy) (Ne.symm hvy) huv h3 h1 h2
    | exact match_three hk hc hx hy hw hu hv (Ne.symm huy) (Ne.symm hvy)
        (Ne.symm huw) (Ne.symm hvw) huv h4 h1 h2

theorem list_four {A : Type u} {ys : List A} (h : ys.length = 4) :
    ∃ a b c d, ys = [a,b,c,d] := by
  cases ys with
  | nil => simp at h
  | cons a as =>
    cases as with
    | nil => simp at h
    | cons b bs =>
      cases bs with
      | nil => simp at h
      | cons c cs =>
        cases cs with
        | nil => simp at h
        | cons d ds =>
          have hh : ds.length = 0 := by
            simp only [List.length_cons] at h
            omega
          rw [List.eq_nil_of_length_eq_zero hh]
          exact ⟨a,b,c,d,rfl⟩

theorem four_root (hk : G.commonBound) (hc : Proper G c) (hx : x ∈ G.vertices)
    (hd : G.degree x = 4) (hn : ∀ u ∈ G.neighbors x, 3 ≤ G.degree u)
    (pal : RootPalette G c x) : ∃ qs : List (Leg V), qs.length = 2 ∧ Packing G c x qs := by
  have hlen : (G.neighbors x).length = 4 := (G.degree_eq_length x).symm.trans hd
  obtain ⟨u,v,w,y,eq⟩ := list_four hlen
  have hu : u ∈ G.neighbors x := by rw [eq]; simp
  have hv : v ∈ G.neighbors x := by rw [eq]; simp
  have hw : w ∈ G.neighbors x := by rw [eq]; simp
  have hy : y ∈ G.neighbors x := by rw [eq]; simp
  have nd := G.neighbors_nodup x
  rw [eq] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
  obtain ⟨⟨huv,huw,huy⟩,⟨hvw,hvy⟩,⟨hwy,_⟩⟩ := nd
  have counts (z : V) (hz : z ∈ G.neighbors x) :
      2 ≤ sumBy [u,v,w,y] (fun p => bit (tipChoice G c x z p)) := by
    have hh := tipChoice_count hc hx hz pal
    have hh' : 2 ≤ (G.neighbors x).countP (tipChoice G c x z) :=
      Nat.le_trans (show 2 ≤ G.degree z - 1 by have h := hn z hz; omega) hh
    rw [countP_sumBy,eq] at hh'
    exact hh'
  have a1 := counts u hu
  have a2 := counts v hv
  have a3 := counts w hw
  have a4 := counts y hy
  simp only [sumBy_cons,sumBy_nil,tipChoice_self hc hx hu,bit,ite_false,Bool.false_eq_true] at a1
  simp only [sumBy_cons,sumBy_nil,tipChoice_self hc hx hv,bit,ite_false,Bool.false_eq_true] at a2
  simp only [sumBy_cons,sumBy_nil,tipChoice_self hc hx hw,bit,ite_false,Bool.false_eq_true] at a3
  simp only [sumBy_cons,sumBy_nil,tipChoice_self hc hx hy,bit,ite_false,Bool.false_eq_true] at a4
  by_cases h1 : 3 ≤ bit (tipChoice G c x u v) + bit (tipChoice G c x v u) +
      bit (tipChoice G c x w y) + bit (tipChoice G c x y w)
  · exact score_pair hk hc hx hu hv hw hy huv huw huy hvw hvy hwy h1
  · by_cases h2 : 3 ≤ bit (tipChoice G c x u w) + bit (tipChoice G c x w u) +
        bit (tipChoice G c x v y) + bit (tipChoice G c x y v)
    · exact score_pair hk hc hx hu hw hv hy huw huv huy (Ne.symm hvw) hwy hvy h2
    · have h3 : 3 ≤ bit (tipChoice G c x u y) + bit (tipChoice G c x y u) +
          bit (tipChoice G c x v w) + bit (tipChoice G c x w v) := by
        unfold bit at *
        omega
      exact score_pair hk hc hx hu hy hv hw huy huv huw (Ne.symm hvy) (Ne.symm hwy) hvw h3

end Spider
