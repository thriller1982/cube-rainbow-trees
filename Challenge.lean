module

public import Init

@[expose] public section

/-!
# Rainbow subdivided stars at a sharp average-degree threshold

The tree has a common root, r legs of length two and a legs of length one. With
r at least one, it has k = 2r+a edges. The first theorem gives a rainbow
ordinary copy above average degree k−1 in every properly edge-colored
finite simple graph with no triangle or ordinary K₂,₃.

The cube theorems give the relative rainbow extremal number. Positive
dimensions have maximum min(n,k−1)·2^(n−1), for arbitrary subgraphs and
proper edge colorings that avoid a rainbow copy. The bound is attained by
a spanning subgraph. The zero-dimensional cube has one vertex and no edges.
-/

namespace Spider

universe u
variable {V : Type u}

/-- The list fixes the finite vertex domain. Adjacency outside it is immaterial. -/
structure Graph (V : Type u) where
  vertices : List V
  distinct : vertices.Nodup
  adj : V → V → Bool
  symmetric : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

namespace Graph

def Adj (G : Graph V) (x y : V) : Prop := G.adj x y = true

def triangleFree (G : Graph V) : Prop :=
  ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, ∀ z ∈ G.vertices,
    G.Adj x y → G.Adj y z → G.Adj z x → False

def common (G : Graph V) (x y u : V) : Prop :=
  u ∈ G.vertices ∧ G.Adj x u ∧ G.Adj y u

/-- An ordinary K₂,₃ has five distinct vertices and all six cross edges. -/
def hasK23 (G : Graph V) : Prop :=
  ∃ x y u v w, (∀ t ∈ [x,y,u,v,w], t ∈ G.vertices) ∧
    [x,y,u,v,w].Nodup ∧ G.common x y u ∧ G.common x y v ∧ G.common x y w

def edgesOn (adj : V → V → Bool) : List V → Nat
  | [] => 0
  | x :: xs => xs.countP (adj x) + edgesOn adj xs

def edgeCount (G : Graph V) : Nat := edgesOn G.adj G.vertices

end Graph

/-- Colors agree on both orientations of an edge and differ on incident edges. -/
def Proper (G : Graph V) (color : V → V → Nat) : Prop :=
  (∀ x ∈ G.vertices, ∀ y ∈ G.vertices, G.Adj x y → color x y = color y x) ∧
  ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, ∀ z ∈ G.vertices,
    G.Adj x y → G.Adj x z → color x y = color x z → y = z

inductive TreeVertex (r a : Nat) where
  | root
  | joint (i : Fin r)
  | leaf (i : Fin r)
  | direct (i : Fin a)

inductive TreeEdge (r a : Nat) where
  | stem (i : Fin r)
  | tip (i : Fin r)
  | direct (i : Fin a)

def TreeEdge.source {r a : Nat} : TreeEdge r a → TreeVertex r a
  | .stem _ => .root
  | .tip i => .joint i
  | .direct _ => .root

def TreeEdge.target {r a : Nat} : TreeEdge r a → TreeVertex r a
  | .stem i => .joint i
  | .tip i => .leaf i
  | .direct i => .direct i

/-- An ordinary embedding sends distinct tree vertices to distinct host vertices,
    preserves the tree's edges, and uses distinct colors on those edges. -/
structure Embedding (G : Graph V) (color : V → V → Nat) (r a : Nat) where
  map : TreeVertex r a → V
  vertex : ∀ v, map v ∈ G.vertices
  injective : ∀ {u v}, map u = map v → u = v
  edge : ∀ e : TreeEdge r a, G.Adj (map e.source) (map e.target)
  rainbow : ∀ {e f : TreeEdge r a},
    color (map e.source) (map e.target) = color (map f.source) (map f.target) → e = f

namespace Finite

universe v
variable {A : Type u} {B : Type v}

theorem nodupMapOn {f : A → B} {xs : List A} (h : xs.Nodup)
    (inject : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y, hy, hey⟩ := List.mem_map.mp hm
      have : y = x := inject y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hey
      exact hx (this ▸ hy)
    · exact ih hxs (fun y hy z hz => inject y (List.mem_cons_of_mem _ hy) z
        (List.mem_cons_of_mem _ hz))

end Finite

namespace Cube
open Finite

abbrev Word (n : Nat) := Fin n → Bool

def directions : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (directions n).map Fin.succ

theorem mem_directions {n : Nat} (i : Fin n) : i ∈ directions n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (i := i) ?_ (fun j => ?_)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,ih j,rfl⟩)

def enabled (n m : Nat) : List (Fin n) :=
  (directions n).filter (fun i => decide (i.val < m))

theorem mem_enabled {n m : Nat} {i : Fin n} :
    i ∈ enabled n m ↔ i.val < m := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨mem_directions i, decide_eq_true h⟩

def prepend {n : Nat} (b : Bool) (x : Word n) : Word (n+1) :=
  Fin.cases b x

def tail {n : Nat} (x : Word (n+1)) : Word n := fun i => x i.succ

theorem head_prepend {n : Nat} (b : Bool) (x : Word n) :
    prepend b x 0 = b := by simp [prepend]

theorem tail_prepend {n : Nat} (b : Bool) (x : Word n) :
    tail (prepend b x) = x := by
  funext i
  simp [tail, prepend]

def words : (n : Nat) → List (Word n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (words n).map (prepend false) ++ (words n).map (prepend true)

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words, List.nodup_cons]
  | succ n ih =>
    apply List.pairwise_append.mpr
    have inj (b : Bool) {x y : Word n} (e : prepend b x = prepend b y) : x = y := by
      simpa only [tail_prepend] using congrArg tail e
    refine ⟨nodupMapOn ih (fun _ _ _ _ e => inj false e),
      nodupMapOn ih (fun _ _ _ _ e => inj true e), ?_⟩
    intro a ha b hb e
    obtain ⟨x,_,hx⟩ := List.mem_map.mp ha
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hb
    have hh := congrFun (hx.trans (e.trans hy.symm)) 0
    simp [head_prepend] at hh

def flip {n : Nat} (i : Fin n) (x : Word n) : Word n :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem flip_at {n : Nat} (i : Fin n) (x : Word n) :
    flip i x i = !(x i) := by simp [flip]

theorem flip_involutive {n : Nat} (i : Fin n) (x : Word n) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem flip_diff {n : Nat} (i : Fin n) (x : Word n) : flip i x i ≠ x i := by
  rw [flip_at]
  cases x i <;> decide

theorem flip_ne {n : Nat} (i : Fin n) (x : Word n) : flip i x ≠ x :=
  fun h => flip_diff i x (congrFun h i)

def sameBits {n : Nat} (x y : Word n) : Bool :=
  (directions n).all (fun i => x i == y i)

theorem sameBits_iff {n : Nat} {x y : Word n} :
    sameBits x y = true ↔ x = y := by
  constructor
  · intro h
    apply funext
    intro i
    exact eq_of_beq (List.all_eq_true.mp h i (mem_directions i))
  · intro h
    subst y
    exact List.all_eq_true.mpr (fun _ _ => by simp)

def adjacent {n : Nat} (m : Nat) (x y : Word n) : Bool :=
  (enabled n m).any (fun i => sameBits (flip i x) y)

theorem adjacent_iff {n m : Nat} {x y : Word n} :
    adjacent m x y = true ↔ ∃ i : Fin n, i.val < m ∧ flip i x = y := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.any_eq_true.mp h
    exact ⟨i, mem_enabled.mp hi, sameBits_iff.mp he⟩
  · rintro ⟨i, hi, he⟩
    exact List.any_eq_true.mpr ⟨i, mem_enabled.mpr hi, sameBits_iff.mpr he⟩

theorem adjacent_symm {n : Nat} (m : Nat) (x y : Word n) :
    adjacent m x y = adjacent m y x := by
  apply Bool.eq_iff_iff.mpr
  rw [adjacent_iff, adjacent_iff]
  constructor <;> intro h
  · obtain ⟨i,hi,he⟩ := h
    exact ⟨i,hi,by rw [← he, flip_involutive]⟩
  · obtain ⟨i,hi,he⟩ := h
    exact ⟨i,hi,by rw [← he, flip_involutive]⟩

theorem adjacent_loopless {n : Nat} (m : Nat) (x : Word n) :
    adjacent m x x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,_,he⟩ := adjacent_iff.mp h
  exact flip_ne i x he

/-- Keep all vertices and the edges that flip a coordinate strictly below m. -/
def prefixCube (n m : Nat) : Graph (Word n) where
  vertices := words n
  distinct := words_nodup n
  adj := adjacent m
  symmetric := adjacent_symm m
  loopless := adjacent_loopless m

def cube (n : Nat) : Graph (Word n) := prefixCube n n

/-- The host may delete vertices and edges of the cube. -/
def Cubical {n : Nat} (G : Graph (Word n)) : Prop :=
  ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, G.Adj x y → (cube n).Adj x y

def firstDiff {n : Nat} (x y : Word n) (fallback : Nat) : List (Fin n) → Nat
  | [] => fallback
  | i :: is => if x i = y i then firstDiff x y fallback is else i.val

def coordinateColor {n : Nat} (x y : Word n) : Nat :=
  firstDiff x y n (directions n)

def extremalSize (n r a : Nat) : Nat := min n (2*r+a-1) * 2^(n-1)

end Cube
end Spider

namespace Spider

universe u
variable {V : Type u}

/-- The strict average-degree threshold is expressed by cross multiplication. -/
theorem rainbow_subdivided_star (G : Graph V) (color : V → V → Nat)
    (r a : Nat) (hr : 1 ≤ r) (_nonempty : G.vertices ≠ [])
    (proper : Proper G color) (noTriangle : G.triangleFree) (noK23 : ¬G.hasK23)
    (density : 2 * G.edgeCount > (2*r+a-1) * G.vertices.length) :
    Nonempty (Embedding G color r a) := by
  sorry

namespace Cube

/-- Exact relative extremum in every positive dimension. -/
theorem exact_extremal {n r a : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (∀ (G : Graph (Word n)) (color : Word n → Word n → Nat),
      Cubical G → Proper G color → (¬ Nonempty (Embedding G color r a)) →
      G.edgeCount ≤ extremalSize n r a) ∧
    (∃ (G : Graph (Word n)) (color : Word n → Word n → Nat),
      Cubical G ∧ G.vertices = (cube n).vertices ∧ Proper G color ∧
      (¬ Nonempty (Embedding G color r a)) ∧ G.edgeCount = extremalSize n r a) := by
  sorry

/-- The single-vertex cube attains the zero bound. -/
theorem exact_zero {r a : Nat} (hr : 1 ≤ r) :
    (∀ G : Graph (Word 0), Cubical G → G.edgeCount = 0) ∧
    ((cube 0).vertices = [fun i => Fin.elim0 i] ∧ (cube 0).edgeCount = 0 ∧
      Proper (cube 0) coordinateColor ∧
      ¬ Nonempty (Embedding (cube 0) coordinateColor r a)) := by
  sorry

end Cube
end Spider
