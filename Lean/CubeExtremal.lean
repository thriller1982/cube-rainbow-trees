module

public import CubeColor

@[expose] public section

namespace Spider
namespace Cube

def extremalSize (n r a : Nat) : Nat := min n (2*r+a-1) * 2^(n-1)

/-- This side allows an arbitrary choice of vertices, edges, and proper coloring. -/
theorem extremal_upper {n r a : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (G : Graph (Word n)) (hG : Cubical G)
    (color : Word n → Word n → Nat) (hc : Proper G color)
    (avoid : ¬ Nonempty (Embedding G color r a)) :
    G.edgeCount ≤ extremalSize n r a := by
  have b1 := cubical_color_bound G hG color hc hr avoid
  have b2 := cubical_edge_bound hG
  have bound : 2*G.edgeCount ≤ min n (2*r+a-1)*2^n := by
    by_cases h : n ≤ 2*r+a-1
    · simpa only [Nat.min_eq_left h] using b2
    · simpa only [Nat.min_eq_right (Nat.le_of_not_ge h)] using b1
  cases n with
  | zero => omega
  | succ n =>
    rw [times_pow_succ] at bound
    unfold extremalSize
    simp only [Nat.succ_sub_one]
    exact Nat.le_of_mul_le_mul_left bound (by decide)

theorem extremal_construction {n r a : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    let m := min n (2*r+a-1)
    Cubical (prefixCube n m) ∧ (prefixCube n m).vertices = (cube n).vertices ∧
    Proper (prefixCube n m) coordinateColor ∧
    (¬ Nonempty (Embedding (prefixCube n m) coordinateColor r a)) ∧
    (prefixCube n m).edgeCount = extremalSize n r a := by
  let m := min n (2*r+a-1)
  have hm : m ≤ n := Nat.min_le_left _ _
  have small : m < 2*r+a := by
    have hh : m ≤ 2*r+a-1 := Nat.min_le_right _ _
    omega
  refine ⟨prefix_cubical _ _,rfl,prefix_proper _ _,prefix_avoids _ small,?_⟩
  rw [prefix_edgeCount hn, Nat.min_eq_right hm]
  rfl

/-- Exact relative rainbow extremum, expressed as a universal upper bound with an
    attaining spanning ordinary subgraph. -/
theorem exact_extremal {n r a : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (∀ (G : Graph (Word n)) (color : Word n → Word n → Nat),
      Cubical G → Proper G color → (¬ Nonempty (Embedding G color r a)) →
      G.edgeCount ≤ extremalSize n r a) ∧
    (∃ (G : Graph (Word n)) (color : Word n → Word n → Nat),
      Cubical G ∧ G.vertices = (cube n).vertices ∧ Proper G color ∧
      (¬ Nonempty (Embedding G color r a)) ∧ G.edgeCount = extremalSize n r a) := by
  refine ⟨fun G color hg hc ha => extremal_upper hn hr G hg color hc ha,?_⟩
  exact ⟨prefixCube n (min n (2*r+a-1)),coordinateColor,extremal_construction hn hr⟩

theorem word_zero_eq (x y : Word 0) : x = y := by
  funext i
  exact Fin.elim0 i

theorem zero_no_embedding {G : Graph (Word 0)} (color : Word 0 → Word 0 → Nat)
    {r a : Nat} (hr : 1 ≤ r) : ¬ Nonempty (Embedding G color r a) := by
  intro ⟨E⟩
  let e : TreeEdge r a := .stem ⟨0, by omega⟩
  exact (Graph.ne (E.edge e)) (word_zero_eq _ _)

theorem exact_zero {r a : Nat} (hr : 1 ≤ r) :
    (∀ G : Graph (Word 0), Cubical G → G.edgeCount = 0) ∧
    ((cube 0).vertices = [fun i => Fin.elim0 i] ∧ (cube 0).edgeCount = 0 ∧
      Proper (cube 0) coordinateColor ∧
      ¬ Nonempty (Embedding (cube 0) coordinateColor r a)) :=
  ⟨fun _ hG => cubical_zero_edges hG, cube_zero_vertices,
    cubical_zero_edges (prefix_cubical 0 0), prefix_proper 0 0,
    zero_no_embedding coordinateColor hr⟩

/-- The non-strict version of the density hypothesis fails in every ambient
    dimension that has at least k-1 directions. -/
theorem equality_control {n r a : Nat} (hr : 1 ≤ r) (hdim : 2*r+a-1 ≤ n) :
    let G := prefixCube n (2*r+a-1)
    Cubical G ∧ Proper G coordinateColor ∧
    2*G.edgeCount = (2*r+a-1)*G.vertices.length ∧
    ¬ Nonempty (Embedding G coordinateColor r a) := by
  refine ⟨prefix_cubical _ _, prefix_proper _ _, ?_, prefix_avoids _ (by omega)⟩
  change 2*(prefixCube n (2*r+a-1)).edgeCount = (2*r+a-1)*(words n).length
  rw [prefix_double_edges, Nat.min_eq_right hdim, words_length]

end Cube
end Spider

