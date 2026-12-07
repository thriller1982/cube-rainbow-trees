module

public import CubeDegree

@[expose] public section

namespace Spider
namespace Cube
open Finite

def firstDiff {n : Nat} (x y : Word n) (fallback : Nat) : List (Fin n) → Nat
  | [] => fallback
  | i :: is => if x i = y i then firstDiff x y fallback is else i.val

/-- Edges are colored by the coordinate they flip. The fallback concerns nonedges. -/
def coordinateColor {n : Nat} (x y : Word n) : Nat :=
  firstDiff x y n (directions n)

theorem firstDiff_flip {n : Nat} (x : Word n) (i : Fin n) (fallback : Nat)
    {is : List (Fin n)} (h : i ∈ is) :
    firstDiff x (flip i x) fallback is = i.val := by
  induction is with
  | nil => simp at h
  | cons j js ih =>
    by_cases e : j = i
    · subst j
      exact ite_eq_right (Ne.symm (flip_diff i x))
    · have eq : x j = flip i x j := (flip_other e x).symm
      rw [firstDiff, ite_eq_left eq]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

theorem coordinateColor_of_flip {n : Nat} {x y : Word n} {i : Fin n}
    (h : flip i x = y) : coordinateColor x y = i.val := by
  rw [← h]
  exact firstDiff_flip x i n (mem_directions i)

theorem prefix_proper (n m : Nat) :
    Proper (prefixCube n m) coordinateColor := by
  constructor
  · intro x _ y _ h
    obtain ⟨i,_,hi⟩ := prefix_adj_iff.mp h
    have e : flip i y = x := by rw [← hi, flip_involutive]
    exact (coordinateColor_of_flip hi).trans (coordinateColor_of_flip e).symm
  · intro x _ y _ z _ hxy hxz he
    obtain ⟨i,_,hi⟩ := prefix_adj_iff.mp hxy
    obtain ⟨j,_,hj⟩ := prefix_adj_iff.mp hxz
    have e : i.val = j.val :=
      (coordinateColor_of_flip hi).symm.trans (he.trans (coordinateColor_of_flip hj))
    have ee : i = j := Fin.ext e
    simpa [ee,hj] using hi.symm

theorem prefix_color_lt {n m : Nat} {x y : Word n} (h : (prefixCube n m).Adj x y) :
    coordinateColor x y < m := by
  obtain ⟨i,hi,he⟩ := prefix_adj_iff.mp h
  rwa [coordinateColor_of_flip he]

def treeEdges (r a : Nat) : List (TreeEdge r a) :=
  ((directions r).map TreeEdge.stem ++ (directions r).map TreeEdge.tip) ++
    (directions a).map TreeEdge.direct

theorem directions_length (n : Nat) : (directions n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [directions,ih]

theorem treeEdges_length (r a : Nat) : (treeEdges r a).length = 2*r+a := by
  simp only [treeEdges,List.length_append,List.length_map,directions_length]
  omega

theorem treeEdges_nodup (r a : Nat) : (treeEdges r a).Nodup := by
  unfold treeEdges
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨?_,?_,?_⟩, ?_, ?_⟩
  · exact nodupMapOn (directions_nodup r) (fun _ _ _ _ e => TreeEdge.stem.inj e)
  · exact nodupMapOn (directions_nodup r) (fun _ _ _ _ e => TreeEdge.tip.inj e)
  · intro x hx y hy he
    obtain ⟨i,_,e⟩ := List.mem_map.mp hx
    obtain ⟨j,_,f⟩ := List.mem_map.mp hy
    cases (e.trans (he.trans f.symm))
  · exact nodupMapOn (directions_nodup a) (fun _ _ _ _ e => TreeEdge.direct.inj e)
  · intro x hx y hy he
    obtain ⟨j,_,f⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx | hx <;>
      obtain ⟨i,_,e⟩ := List.mem_map.mp hx <;>
      cases (e.trans (he.trans f.symm))

theorem no_embedding_bounded_colors {V : Type u} {G : Graph V} {c : V → V → Nat}
    {r a m : Nat} (hsmall : m < 2*r+a)
    (bound : ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, G.Adj x y → c x y < m) :
    ¬ Nonempty (Embedding G c r a) := by
  intro ⟨E⟩
  let f (e : TreeEdge r a) := c (E.map e.source) (E.map e.target)
  have he (e : TreeEdge r a) : f e ∈ List.range m :=
    List.mem_range.mpr (bound _ (E.vertex e.source) _ (E.vertex e.target) (E.edge e))
  have hl := lengthInj (ys := List.range m) (treeEdges_nodup r a) f (fun e _ => he e)
    (fun _ _ _ _ h => E.rainbow h)
  rw [treeEdges_length, List.length_range] at hl
  exact Nat.not_lt_of_ge hl hsmall

theorem prefix_avoids (n : Nat) {m r a : Nat} (hsmall : m < 2*r+a) :
    ¬ Nonempty (Embedding (prefixCube n m) coordinateColor r a) :=
  no_embedding_bounded_colors hsmall (fun _ _ _ _ h => prefix_color_lt h)

end Cube
end Spider

