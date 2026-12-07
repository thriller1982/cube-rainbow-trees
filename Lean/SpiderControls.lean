module

public import SpiderTheorem

@[expose] public section

namespace Spider
namespace Controls

def bits (x y : Fin 8) : Nat := x.val ^^^ y.val

def cubeAdjacent (x y : Fin 8) : Bool :=
  decide (bits x y = 1 ∨ bits x y = 2 ∨ bits x y = 4)

def cube3 : Graph (Fin 8) where
  vertices := [0,1,2,3,4,5,6,7]
  distinct := by decide
  adj := cubeAdjacent
  symmetric x y := by unfold cubeAdjacent bits; rw [Nat.xor_comm]
  loopless x := by simp [cubeAdjacent,bits,Nat.xor_self]

theorem cube_proper : Proper cube3 bits := by
  constructor
  · intro x _ y _ _
    exact Nat.xor_comm _ _
  · intro x _ y _ z _ ha hb hc
    have hh : ∀ x y z : Fin 8, cubeAdjacent x y = true → cubeAdjacent x z = true →
        bits x y = bits x z → y = z := by decide
    exact hh x y z ha hb hc

theorem cube_triangleFree : cube3.triangleFree := by
  unfold Graph.triangleFree Graph.Adj
  decide

theorem cube_commonBound : cube3.commonBound := by
  have check : ∀ x y : Fin 8, x ≠ y →
      (cube3.vertices.filter (fun u => cube3.adj x u && cube3.adj y u)).length ≤ 2 := by decide
  intro x _ y _ hxy u v w huv huw hvw hu hv hw
  let xs := cube3.vertices.filter (fun u => cube3.adj x u && cube3.adj y u)
  have incl : [u,v,w] ⊆ xs := by
    intro z hz
    change z ∈ [u,v,w] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with e | e | e <;> subst z
    · exact List.mem_filter.mpr ⟨hu.1, by simp only [Bool.and_eq_true]; exact ⟨hu.2.1,hu.2.2⟩⟩
    · exact List.mem_filter.mpr ⟨hv.1, by simp only [Bool.and_eq_true]; exact ⟨hv.2.1,hv.2.2⟩⟩
    · exact List.mem_filter.mpr ⟨hw.1, by simp only [Bool.and_eq_true]; exact ⟨hw.2.1,hw.2.2⟩⟩
  have nd : [u,v,w].Nodup := by simp [List.nodup_cons, huv,huw,hvw]
  have low := Finite.lengthSubset nd incl
  have upper := check x y hxy
  change xs.length ≤ 2 at upper
  simp only [List.length_cons,List.length_nil] at low
  omega

theorem cube_palette {x y : Fin 8} (h : cube3.Adj x y) :
    bits x y ∈ [1,2,4] := by
  have h' : (decide (bits x y = 1 ∨ bits x y = 2 ∨ bits x y = 4)) = true := h
  have hs : bits x y = 1 ∨ bits x y = 2 ∨ bits x y = 4 := of_decide_eq_true h'
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hs

theorem cube_no_four_edge_rainbow : ¬Nonempty (Embedding cube3 bits 2 0) := by
  intro ⟨E⟩
  let es : List (TreeEdge 2 0) := [.stem 0,.stem 1,.tip 0,.tip 1]
  have nd : es.Nodup := by simp [es,List.nodup_cons]
  let f (e : TreeEdge 2 0) := bits (E.map e.source) (E.map e.target)
  have h := Finite.lengthInj (ys := [1,2,4]) nd f (fun e _ => cube_palette (E.edge e))
    (fun _ _ _ _ he => E.rainbow he)
  simp [es] at h

theorem equality_threshold_control :
    cube3.vertices ≠ [] ∧ cube3.triangleFree ∧ ¬cube3.hasK23 ∧ Proper cube3 bits ∧
    2 * cube3.edgeCount = (2*2+0-1) * cube3.vertices.length ∧
    ¬Nonempty (Embedding cube3 bits 2 0) :=
  ⟨by decide,cube_triangleFree,cube3.commonBound_iff.mp cube_commonBound,cube_proper,
    by decide,cube_no_four_edge_rainbow⟩

def uniqueEdge (x y : Fin 8) : Nat :=
  min x.val y.val * 8 + max x.val y.val

theorem uniqueEdge_proper : Proper cube3 uniqueEdge := by
  constructor
  · intro x _ y _ _
    have hh : ∀ x y : Fin 8, uniqueEdge x y = uniqueEdge y x := by decide
    exact hh x y
  · intro x _ y _ z _ ha hb hc
    have hh : ∀ x y z : Fin 8, cubeAdjacent x y = true → cubeAdjacent x z = true →
        uniqueEdge x y = uniqueEdge x z → y = z := by decide
    exact hh x y z ha hb hc

def leafCollision : List (Leg (Fin 8)) := [(1,3),(2,3)]

theorem shared_leaf_control :
    (∀ p ∈ leafCollision, p.Valid cube3 0) ∧
    (used uniqueEdge 0 leafCollision).Nodup ∧
    ¬Packing cube3 uniqueEdge 0 leafCollision := by
  have p : Leg.Valid cube3 0 (1,3) := by unfold Leg.Valid Graph.Adj; decide
  have q : Leg.Valid cube3 0 (2,3) := by unfold Leg.Valid Graph.Adj; decide
  refine ⟨?_,by decide,?_⟩
  · intro l hl
    simp only [leafCollision,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e | e <;> subst l
    · exact p
    · exact q
  · intro pack
    have hh := (List.pairwise_cons.mp pack.apart).1 (2,3) (by simp)
    exact hh.2.1 rfl

def colorCollision : List (Leg (Fin 8)) := [(1,5),(2,6)]

theorem shared_color_control :
    (∀ p ∈ colorCollision, p.Valid cube3 0) ∧
    (colorCollision.map Prod.fst).Nodup ∧ (colorCollision.map Prod.snd).Nodup ∧
    ¬Packing cube3 bits 0 colorCollision := by
  have p : Leg.Valid cube3 0 (1,5) := by unfold Leg.Valid Graph.Adj; decide
  have q : Leg.Valid cube3 0 (2,6) := by unfold Leg.Valid Graph.Adj; decide
  refine ⟨?_,by decide,by decide,?_⟩
  · intro l hl
    simp only [colorCollision,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e | e <;> subst l
    · exact p
    · exact q
  · intro pack
    have hh := (List.pairwise_cons.mp pack.apart).1 (2,6) (by simp)
    exact hh.2.2 4 (by decide) (by decide)

def stemTipCollision : List (Leg (Fin 8)) := [(1,3),(2,6)]

theorem stem_tip_collision_control :
    (∀ p ∈ stemTipCollision, p.Valid cube3 0) ∧
    (stemTipCollision.map Prod.fst).Nodup ∧ (stemTipCollision.map Prod.snd).Nodup ∧
    bits 1 3 = bits 0 2 ∧ ¬Packing cube3 bits 0 stemTipCollision := by
  have p : Leg.Valid cube3 0 (1,3) := by unfold Leg.Valid Graph.Adj; decide
  have q : Leg.Valid cube3 0 (2,6) := by unfold Leg.Valid Graph.Adj; decide
  refine ⟨?_,by decide,by decide,by decide,?_⟩
  · intro l hl
    simp only [stemTipCollision,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e | e <;> subst l
    · exact p
    · exact q
  · intro pack
    have hh := (List.pairwise_cons.mp pack.apart).1 (2,6) (by simp)
    exact hh.2.2 2 (by decide) (by decide)

end Controls
end Spider
