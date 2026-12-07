module

public import CubeGraph

@[expose] public section

namespace Spider
namespace Cube
open Finite

theorem mem_prefix_neighbors {n m : Nat} {x y : Word n} :
    y ∈ (prefixCube n m).neighbors x ↔ y ∈ (enabled n m).map (fun i => flip i x) := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := prefix_adj_iff.mp (Graph.neighbor_iff.mp h).2
    exact List.mem_map.mpr ⟨i, mem_enabled.mpr hi,he⟩
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    exact Graph.neighbor_iff.mpr ⟨mem_words y, prefix_adj_iff.mpr ⟨i,mem_enabled.mp hi,he⟩⟩

theorem prefix_degree {n : Nat} (m : Nat) (x : Word n) :
    (prefixCube n m).degree x = min n m := by
  classical
  rw [Graph.degree_eq_length]
  let ys := (enabled n m).map (fun i => flip i x)
  have hy : ys.Nodup :=
    nodupMapOn (enabled_nodup n m) (fun _ _ _ _ h => flip_index_inj h)
  have e : ((prefixCube n m).neighbors x).length = ys.length :=
    Nat.le_antisymm
      (lengthSubset ((prefixCube n m).neighbors_nodup x) (fun _ h => mem_prefix_neighbors.mp h))
      (lengthSubset hy (fun _ h => mem_prefix_neighbors.mpr h))
  rw [e]
  simp [ys,enabled_length]

theorem cube_degree {n : Nat} (x : Word n) : (cube n).degree x = n := by
  change (prefixCube n n).degree x = n
  rw [prefix_degree, Nat.min_self]

theorem prefix_double_edges (n m : Nat) :
    2*(prefixCube n m).edgeCount = min n m * 2^n := by
  rw [← Graph.degreeSum]
  change sumBy (words n) (prefixCube n m).degree = _
  rw [sumBy_congr (fun x _ => prefix_degree m x), sumBy_const, words_length]

theorem cube_double_edges (n : Nat) : 2*(cube n).edgeCount = n*2^n := by
  change 2*(prefixCube n n).edgeCount = _
  rw [prefix_double_edges, Nat.min_self]

theorem cubical_degree_bound {n : Nat} {G : Graph (Word n)} (hG : Cubical G)
    {x : Word n} (hx : x ∈ G.vertices) : G.degree x ≤ n := by
  classical
  have sub : G.neighbors x ⊆ (cube n).neighbors x := by
    intro y hy
    obtain ⟨hyv,hxy⟩ := Graph.neighbor_iff.mp hy
    exact Graph.neighbor_iff.mpr ⟨mem_words y, hG x hx y hyv hxy⟩
  have h := lengthSubset (G.neighbors_nodup x) sub
  rw [← G.degree_eq_length, ← (cube n).degree_eq_length, cube_degree] at h
  exact h

theorem cubical_edge_bound {n : Nat} {G : Graph (Word n)} (hG : Cubical G) :
    2*G.edgeCount ≤ n*2^n := by
  rw [← G.degreeSum]
  have hs : sumBy G.vertices G.degree ≤ sumBy G.vertices (fun _ => n) :=
    sumBy_le (fun _ h => cubical_degree_bound hG h)
  rw [sumBy_const] at hs
  exact Nat.le_trans hs (Nat.mul_le_mul_left n (vertex_bound G))

theorem times_pow_succ (m k : Nat) :
    m*2^(k+1) = 2*(m*2^k) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]

theorem prefix_edgeCount {n : Nat} (hn : 1 ≤ n) (m : Nat) :
    (prefixCube n m).edgeCount = min n m * 2^(n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := prefix_double_edges (n+1) m
    rw [times_pow_succ] at h
    simp only [Nat.succ_sub_one]
    omega

theorem cube_edgeCount {n : Nat} (hn : 1 ≤ n) :
    (cube n).edgeCount = n * 2^(n-1) := by
  change (prefixCube n n).edgeCount = _
  rw [prefix_edgeCount hn, Nat.min_self]

theorem cube_zero_vertices : (cube 0).vertices = [fun i => Fin.elim0 i] := rfl

theorem cubical_zero_edges {G : Graph (Word 0)} (hG : Cubical G) :
    G.edgeCount = 0 := by
  have h := cubical_edge_bound hG
  omega

end Cube
end Spider
