module

public import CubeBits

@[expose] public section

namespace Spider
namespace Cube
open Finite

/-- All vertices are retained. The permitted flip indices are strictly below m. -/
def prefixCube (n m : Nat) : Graph (Word n) where
  vertices := words n
  distinct := words_nodup n
  adj := adjacent m
  symmetric := adjacent_symm m
  loopless := adjacent_loopless m

def cube (n : Nat) : Graph (Word n) := prefixCube n n

theorem prefix_adj_iff {n m : Nat} {x y : Word n} :
    (prefixCube n m).Adj x y ↔ ∃ i : Fin n, i.val < m ∧ flip i x = y :=
  adjacent_iff

theorem cube_adj_iff {n : Nat} {x y : Word n} :
    (cube n).Adj x y ↔ ∃ i : Fin n, flip i x = y := by
  change (prefixCube n n).Adj x y ↔ _
  rw [prefix_adj_iff]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

theorem prefix_triangleFree (n m : Nat) : (prefixCube n m).triangleFree := by
  intro x _ y _ z _ hxy hyz hzx
  obtain ⟨i,_,hi⟩ := prefix_adj_iff.mp hxy
  obtain ⟨j,_,hj⟩ := prefix_adj_iff.mp hyz
  obtain ⟨l,_,hl⟩ := prefix_adj_iff.mp (Graph.rev hzx)
  have he : flip j (flip i x) = flip l x := by rw [hi,hj,hl]
  by_cases h : i = j
  · subst j
    rw [flip_involutive] at he
    exact flip_ne l x he.symm
  · have key (s : Fin n) (hd : flip j (flip i x) s ≠ x s) : s = l := by
      by_cases hh : s = l
      · exact hh
      · have hv := congrFun he s
        rw [flip_other hh] at hv
        exact False.elim (hd hv)
    exact h ((key i (double_diff_left h x)).trans (key j (double_diff_right h x)).symm)

/-- In a two-edge walk with distinct endpoints, its two flip indices differ. -/
theorem common_indices {n m : Nat} {x y z : Word n} (hne : x ≠ y)
    (hx : (prefixCube n m).Adj x z) (hy : (prefixCube n m).Adj y z) :
    ∃ i j : Fin n, i ≠ j ∧ flip i x = z ∧ flip j (flip i x) = y := by
  obtain ⟨i,_,hi⟩ := prefix_adj_iff.mp hx
  obtain ⟨j,_,hj⟩ := prefix_adj_iff.mp (Graph.rev hy)
  refine ⟨i,j,?_,hi,hi.symm ▸ hj⟩
  intro e
  subst j
  exact hne ((flip_involutive i x).symm.trans (hi.symm ▸ hj))

theorem common_flip_choices {n m : Nat} {x y z : Word n} {i j : Fin n}
    (hne : x ≠ y) (he : flip j (flip i x) = y)
    (hx : (prefixCube n m).Adj x z) (hy : (prefixCube n m).Adj y z) :
    z = flip i x ∨ z = flip j x := by
  obtain ⟨l,b,hl,el,eb⟩ := common_indices hne hx hy
  by_cases h₁ : l = i
  · exact Or.inl (h₁ ▸ el.symm)
  · by_cases h₂ : l = j
    · exact Or.inr (h₂ ▸ el.symm)
    · have diff := double_diff_left hl x
      rw [eb, ← he, double_same_outside h₁ h₂] at diff
      exact False.elim (diff rfl)

theorem prefix_commonBound (n m : Nat) : (prefixCube n m).commonBound := by
  intro x _ y _ hxy u v w huv huw hvw hu hv hw
  obtain ⟨i,j,_,_,he⟩ := common_indices hxy hu.2.1 hu.2.2
  have one := common_flip_choices hxy he hu.2.1 hu.2.2
  have two := common_flip_choices hxy he hv.2.1 hv.2.2
  have three := common_flip_choices hxy he hw.2.1 hw.2.2
  rcases one with e | e <;> rcases two with f | f <;> rcases three with g | g <;>
    first
    | exact huv (e.trans f.symm)
    | exact huw (e.trans g.symm)
    | exact hvw (f.trans g.symm)

theorem prefix_noK23 (n m : Nat) : ¬ (prefixCube n m).hasK23 :=
  (Graph.commonBound_iff _).mp (prefix_commonBound n m)

/-- Ordinary subgraph on any subset of the cube vertices, with arbitrary edges deleted.
    Every value of the vertex type is already a vertex of the full cube. -/
def Cubical {n : Nat} (G : Graph (Word n)) : Prop :=
  ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, G.Adj x y → (cube n).Adj x y

theorem prefix_cubical (n m : Nat) : Cubical (prefixCube n m) := by
  intro x _ y _ h
  obtain ⟨i,_,he⟩ := prefix_adj_iff.mp h
  exact cube_adj_iff.mpr ⟨i,he⟩

theorem cubical_triangleFree {n : Nat} {G : Graph (Word n)} (hG : Cubical G) :
    G.triangleFree := by
  intro x hx y hy z hz hxy hyz hzx
  exact prefix_triangleFree n n x (mem_words x) y (mem_words y) z (mem_words z)
    (hG x hx y hy hxy) (hG y hy z hz hyz) (hG z hz x hx hzx)

theorem cubical_commonBound {n : Nat} {G : Graph (Word n)} (hG : Cubical G) :
    G.commonBound := by
  intro x hx y hy hxy u v w huv huw hvw hu hv hw
  have lift (z : Word n) (hz : G.common x y z) : (cube n).common x y z :=
    ⟨mem_words z, hG x hx z hz.1 hz.2.1, hG y hy z hz.1 hz.2.2⟩
  exact prefix_commonBound n n x (mem_words x) y (mem_words y)
    hxy u v w huv huw hvw (lift u hu) (lift v hv) (lift w hw)

theorem cubical_noK23 {n : Nat} {G : Graph (Word n)} (hG : Cubical G) :
    ¬ G.hasK23 :=
  (Graph.commonBound_iff G).mp (cubical_commonBound hG)

theorem vertex_bound {n : Nat} (G : Graph (Word n)) : G.vertices.length ≤ 2^n := by
  classical
  rw [← words_length]
  exact lengthSubset G.distinct (fun x _ => mem_words x)

theorem cubical_rainbow_of_density {n r a : Nat} (G : Graph (Word n))
    (hG : Cubical G) (color : Word n → Word n → Nat) (hc : Proper G color)
    (hr : 1 ≤ r) (hd : (2*r+a-1)*2^n < 2*G.edgeCount) :
    Nonempty (Embedding G color r a) := by
  have ht := Nat.mul_le_mul_left (2*r+a-1) (vertex_bound G)
  have hs : G.Dense (2*r+a-1) := Nat.lt_of_le_of_lt ht hd
  exact rainbow_subdivided_star G color r a hr hs.nonempty hc
    (cubical_triangleFree hG) (cubical_noK23 hG) hs

theorem cubical_color_bound {n r a : Nat} (G : Graph (Word n))
    (hG : Cubical G) (color : Word n → Word n → Nat) (hc : Proper G color)
    (hr : 1 ≤ r) (avoid : ¬ Nonempty (Embedding G color r a)) :
    2*G.edgeCount ≤ (2*r+a-1)*2^n :=
  Nat.le_of_not_gt (fun hd => avoid (cubical_rainbow_of_density G hG color hc hr hd))

end Cube
end Spider

