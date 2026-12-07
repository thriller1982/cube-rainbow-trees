module

public import CubeExtremal

@[expose] public section

namespace Spider
namespace Cube
namespace Controls

theorem q3_equality_negative :
    (cube 3).edgeCount = 12 ∧
    2*(cube 3).edgeCount = 3*(cube 3).vertices.length ∧
    Proper (cube 3) coordinateColor ∧
    ¬ Nonempty (Embedding (cube 3) coordinateColor 2 0) := by
  have h := equality_control (n := 3) (r := 2) (a := 0) (by decide) (by decide)
  exact ⟨by decide,h.2.2.1,h.2.1,h.2.2.2⟩

theorem short_dimension_control :
    (cube 2).edgeCount = extremalSize 2 3 0 ∧
    Proper (cube 2) coordinateColor ∧
    ¬ Nonempty (Embedding (cube 2) coordinateColor 3 0) := by
  have h := extremal_construction (n := 2) (r := 3) (a := 0) (by decide) (by decide)
  exact ⟨h.2.2.2.2,h.2.2.1,h.2.2.2.1⟩

theorem q4_arbitrary_coloring (color : Word 4 → Word 4 → Nat)
    (hc : Proper (cube 4) color) : Nonempty (Embedding (cube 4) color 2 0) := by
  have hd : (2*2+0-1)*2^4 < 2*(cube 4).edgeCount := by
    rw [cube_double_edges]
    decide
  exact cubical_rainbow_of_density (cube 4) (prefix_cubical 4 4) color hc
    (by decide) hd

def zero2 : Word 2 := fun _ => false
def one0 : Word 2 := flip (0 : Fin 2) zero2
def one1 : Word 2 := flip (1 : Fin 2) zero2

/-- Three of the four vertices, with the edge along direction one also deleted. -/
def sparse : Graph (Word 2) where
  vertices := [zero2,one0,one1]
  distinct := by
    have h0 : zero2 ≠ one0 := Ne.symm (flip_ne _ _)
    have h1 : zero2 ≠ one1 := Ne.symm (flip_ne _ _)
    have h01 : one0 ≠ one1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (flip_index_inj e)
    simp [List.nodup_cons,h0,h1,h01]
  adj := adjacent 1
  symmetric := adjacent_symm 1
  loopless := adjacent_loopless 1

def shifted (x y : Word 2) : Nat := coordinateColor x y + 7

theorem sparse_cubical : Cubical sparse :=
  fun x _ y _ h => prefix_cubical 2 1 x (mem_words x) y (mem_words y) h

theorem sparse_shifted_proper : Proper sparse shifted := by
  have inside : sparse.Inside (prefixCube 2 1) :=
    ⟨fun x _ => mem_words x, fun _ _ _ _ => rfl⟩
  have hc := (prefix_proper 2 1).inside inside
  constructor
  · intro x hx y hy ha
    exact congrArg (fun c => c+7) (hc.1 x hx y hy ha)
  · intro x hx y hy z hz ha hb he
    exact hc.2 x hx y hy z hz ha hb (Nat.add_right_cancel he)

theorem sparse_missing_edge : (cube 2).Adj zero2 one1 ∧ ¬ sparse.Adj zero2 one1 := by
  refine ⟨cube_adj_iff.mpr ⟨1,rfl⟩,?_⟩
  intro h
  have hh : (prefixCube 2 1).Adj zero2 one1 := h
  obtain ⟨i,hi,he⟩ := prefix_adj_iff.mp hh
  have e : i = (1 : Fin 2) := flip_index_inj he
  subst i
  exact (by decide : ¬ (1 : Fin 2).val < 1) hi

theorem sparse_shifted_avoids : ¬ Nonempty (Embedding sparse shifted 1 0) := by
  intro ⟨E⟩
  let e : TreeEdge 1 0 := .stem 0
  let f : TreeEdge 1 0 := .tip 0
  have mono {x y : Word 2} (h : sparse.Adj x y) : shifted x y = 7 := by
    have h' : (prefixCube 2 1).Adj x y := h
    have lt := prefix_color_lt h'
    unfold shifted
    omega
  have impossible : e ≠ f := by simp [e,f]
  exact impossible (E.rainbow ((mono (E.edge e)).trans (mono (E.edge f)).symm))

theorem nonspanning_noninduced_control :
    Cubical sparse ∧ sparse.vertices.length = 3 ∧ sparse.edgeCount = 1 ∧
    (cube 2).vertices.length = 4 ∧
    (cube 2).Adj zero2 one1 ∧ ¬ sparse.Adj zero2 one1 ∧
    Proper sparse shifted ∧ shifted zero2 one0 = 7 ∧
    (¬ Nonempty (Embedding sparse shifted 1 0)) ∧ sparse.edgeCount ≤ extremalSize 2 1 0 :=
  ⟨sparse_cubical,rfl,by decide,words_length 2,
    sparse_missing_edge.1,sparse_missing_edge.2,sparse_shifted_proper,
    by decide,sparse_shifted_avoids,
    extremal_upper (by decide) (by decide) sparse sparse_cubical shifted
      sparse_shifted_proper sparse_shifted_avoids⟩

end Controls
end Cube
end Spider
