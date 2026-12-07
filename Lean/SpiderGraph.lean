module

public import SpiderFinite

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u}

/-- The vertex list is the finite domain. Adjacency outside it is immaterial. -/
structure Graph (V : Type u) where
  vertices : List V
  distinct : vertices.Nodup
  adj : V → V → Bool
  symmetric : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

namespace Graph

def Adj (G : Graph V) (x y : V) : Prop := G.adj x y = true

theorem rev {G : Graph V} {x y : V} (h : G.Adj x y) : G.Adj y x :=
  (G.symmetric x y).symm.trans h

theorem ne {G : Graph V} {x y : V} (h : G.Adj x y) : x ≠ y := by
  intro e
  subst y
  have hh := G.loopless x
  unfold Adj at h
  simp [hh] at h

def triangleFree (G : Graph V) : Prop :=
  ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, ∀ z ∈ G.vertices,
    G.Adj x y → G.Adj y z → G.Adj z x → False

def common (G : Graph V) (x y u : V) : Prop :=
  u ∈ G.vertices ∧ G.Adj x u ∧ G.Adj y u

/-- A forbidden copy is a subgraph, with five distinct vertices. -/
def hasK23 (G : Graph V) : Prop :=
  ∃ x y u v w, (∀ t ∈ [x,y,u,v,w], t ∈ G.vertices) ∧
    [x,y,u,v,w].Nodup ∧ G.common x y u ∧ G.common x y v ∧ G.common x y w

def commonBound (G : Graph V) : Prop :=
  ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, x ≠ y →
    ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
      G.common x y u → G.common x y v → G.common x y w → False

theorem commonBound_iff (G : Graph V) : G.commonBound ↔ ¬G.hasK23 := by
  constructor
  · intro h ex
    obtain ⟨x,y,u,v,w,mem,nd,hu,hv,hw⟩ := ex
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, and_true, List.nodup_nil] at nd
    exact h x (mem x (by simp)) y (mem y (by simp))
      nd.1.1 u v w nd.2.2.1.1 nd.2.2.1.2 nd.2.2.2.1 hu hv hw
  · intro h x hx y hy hxy u v w huv huw hvw hu hv hw
    apply h
    refine ⟨x,y,u,v,w, ?_, ?_, hu,hv,hw⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with e | e | e | e | e <;> subst t
      · exact hx
      · exact hy
      · exact hu.1
      · exact hv.1
      · exact hw.1
    · simp [List.nodup_cons, hxy, ne hu.2.1, ne hv.2.1, ne hw.2.1,
        ne hu.2.2, ne hv.2.2, ne hw.2.2, huv, huw, hvw]

def neighbors (G : Graph V) (x : V) : List V :=
  G.vertices.filter (G.adj x)

def degree (G : Graph V) (x : V) : Nat := G.vertices.countP (G.adj x)

theorem degree_eq_length (G : Graph V) (x : V) :
    G.degree x = (G.neighbors x).length :=
  List.countP_eq_length_filter

theorem neighbor_iff {G : Graph V} {x y : V} :
    y ∈ G.neighbors x ↔ y ∈ G.vertices ∧ G.Adj x y :=
  List.mem_filter

theorem neighbors_nodup (G : Graph V) (x : V) : (G.neighbors x).Nodup :=
  nodupFilter G.distinct

def edgesOn (adj : V → V → Bool) : List V → Nat
  | [] => 0
  | x :: xs => xs.countP (adj x) + edgesOn adj xs

def edgeCount (G : Graph V) : Nat := edgesOn G.adj G.vertices

theorem degreeSumOn (G : Graph V) (xs : List V) :
    sumBy xs (fun x => xs.countP (G.adj x)) = 2 * edgesOn G.adj xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumBy_cons, List.countP_cons, G.loopless, Bool.false_eq_true, ite_false,
      Nat.add_zero, edgesOn]
    rw [show (fun y : V => xs.countP (G.adj y) + if G.adj y x = true then 1 else 0)
          = (fun y => xs.countP (G.adj y) + bit (G.adj x y)) by
        funext y
        unfold bit
        rw [G.symmetric y x]]
    rw [sumBy_add, ih, ← countP_sumBy]
    omega

theorem degreeSum (G : Graph V) :
    sumBy G.vertices G.degree = 2 * G.edgeCount :=
  G.degreeSumOn G.vertices

def delete [DecidableEq V] (G : Graph V) (x : V) : Graph V :=
  ⟨G.vertices.erase x, List.Nodup.erase x G.distinct, G.adj, G.symmetric, G.loopless⟩

theorem delete_subset [DecidableEq V] (G : Graph V) (x : V) :
    (G.delete x).vertices ⊆ G.vertices :=
  List.erase_subset

theorem delete_length [DecidableEq V] {G : Graph V} {x : V} (hx : x ∈ G.vertices) :
    (G.delete x).vertices.length + 1 = G.vertices.length := by
  change (G.vertices.erase x).length + 1 = G.vertices.length
  rw [List.length_erase_of_mem hx]
  have hp : 0 < G.vertices.length := by
    cases hv : G.vertices with
    | nil => simp [hv] at hx
    | cons => simp
  omega

theorem edgesOn_erase [DecidableEq V] (G : Graph V) {xs : List V} {x : V}
    (hx : x ∈ xs) :
    edgesOn G.adj xs = edgesOn G.adj (xs.erase x) + xs.countP (G.adj x) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp [edgesOn, G.loopless, Nat.add_comm]
    · have h' : ¬ (y == x) = true := by simpa using h
      have hy : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      rw [List.erase_cons_tail h', edgesOn, edgesOn, List.countP_cons]
      rw [countPErase hy (G.adj y), ih hy, G.symmetric y x]
      cases G.adj x y <;> simp [bit] <;> omega

theorem delete_edgeCount [DecidableEq V] {G : Graph V} {x : V}
    (hx : x ∈ G.vertices) :
    G.edgeCount = (G.delete x).edgeCount + G.degree x :=
  G.edgesOn_erase hx

/-- Restriction for existential statements: both graphs have the same edges
    on the smaller vertex set. -/
structure Inside (H G : Graph V) : Prop where
  vertices : H.vertices ⊆ G.vertices
  adj : ∀ x ∈ H.vertices, ∀ y ∈ H.vertices, H.adj x y = G.adj x y

theorem Inside.refl (G : Graph V) : G.Inside G :=
  ⟨fun _ h => h, fun _ _ _ _ => rfl⟩

theorem Inside.trans {F H G : Graph V} (hf : F.Inside H) (hg : H.Inside G) :
    F.Inside G :=
  ⟨fun _ h => hg.vertices (hf.vertices h),
    fun x hx y hy => (hf.adj x hx y hy).trans (hg.adj x (hf.vertices hx) y (hf.vertices hy))⟩

theorem delete_inside [DecidableEq V] (G : Graph V) (x : V) : (G.delete x).Inside G :=
  ⟨G.delete_subset x, fun _ _ _ _ => rfl⟩

theorem Inside.adjacent {H G : Graph V} (h : H.Inside G) {x y : V}
    (hx : x ∈ H.vertices) (hy : y ∈ H.vertices) (e : H.Adj x y) : G.Adj x y :=
  (h.adj x hx y hy).symm.trans e

theorem Inside.triangleFree {H G : Graph V} (h : H.Inside G) (hg : G.triangleFree) :
    H.triangleFree := by
  intro x hx y hy z hz hxy hyz hzx
  exact hg x (h.vertices hx) y (h.vertices hy) z (h.vertices hz)
    (h.adjacent hx hy hxy) (h.adjacent hy hz hyz) (h.adjacent hz hx hzx)

theorem Inside.commonBound {H G : Graph V} (h : H.Inside G) (hg : G.commonBound) :
    H.commonBound := by
  intro x hx y hy hxy a b c hab hac hbc ha hb hc
  have lift (z : V) (hz : H.common x y z) : G.common x y z :=
    ⟨h.vertices hz.1, h.adjacent hx hz.1 hz.2.1, h.adjacent hy hz.1 hz.2.2⟩
  exact hg x (h.vertices hx) y (h.vertices hy) hxy a b c hab hac hbc
    (lift a ha) (lift b hb) (lift c hc)

def Dense (G : Graph V) (b : Nat) : Prop :=
  b * G.vertices.length < 2 * G.edgeCount

theorem Dense.nonempty {G : Graph V} {b : Nat} (h : G.Dense b) : G.vertices ≠ [] := by
  intro hnil
  simp [Dense, edgeCount, hnil, edgesOn] at h

theorem Dense.delete [DecidableEq V] {G : Graph V} {b : Nat} {x : V}
    (h : G.Dense b) (hx : x ∈ G.vertices) (hd : 2 * G.degree x ≤ b) :
    (G.delete x).Dense b := by
  unfold Dense at *
  rw [delete_edgeCount hx, ← delete_length hx, Nat.mul_add, Nat.mul_one, Nat.mul_add] at h
  omega

theorem peel [DecidableEq V] (G : Graph V) (b : Nat) (h : G.Dense b) :
    ∃ H : Graph V, H.Inside G ∧ H.Dense b ∧ ∀ x ∈ H.vertices, b < 2 * H.degree x := by
  classical
  have aux : ∀ n : Nat, ∀ G : Graph V, G.vertices.length = n → G.Dense b →
      ∃ H : Graph V, H.Inside G ∧ H.Dense b ∧ ∀ x ∈ H.vertices, b < 2 * H.degree x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F hn hd
      by_cases good : ∀ x ∈ F.vertices, b < 2 * F.degree x
      · exact ⟨F, Inside.refl F, hd, good⟩
      · have bad : ∃ x ∈ F.vertices, 2 * F.degree x ≤ b := by
          apply Classical.byContradiction
          intro hbad
          apply good
          intro x hx
          exact Nat.lt_of_not_ge (fun hh => hbad ⟨x,hx,hh⟩)
        obtain ⟨x,hx,hl⟩ := bad
        have hlen := delete_length hx
        have hlt : (F.delete x).vertices.length < n := by omega
        obtain ⟨H, hh, hh', hh''⟩ := ih _ hlt (F.delete x) rfl (hd.delete hx hl)
        exact ⟨H, hh.trans (F.delete_inside x), hh', hh''⟩
  exact aux _ G rfl h

theorem exists_degree_gt {G : Graph V} {b : Nat} (h : G.Dense b) :
    ∃ x ∈ G.vertices, b < G.degree x := by
  classical
  apply Classical.byContradiction
  intro hn
  have hle : sumBy G.vertices G.degree ≤ sumBy G.vertices (fun _ => b) :=
    sumBy_le (fun x hx => Nat.le_of_not_gt (fun hh => hn ⟨x,hx,hh⟩))
  rw [G.degreeSum, sumBy_const] at hle
  exact Nat.not_lt_of_ge hle h

end Graph

def Proper (G : Graph V) (color : V → V → Nat) : Prop :=
  (∀ x ∈ G.vertices, ∀ y ∈ G.vertices, G.Adj x y → color x y = color y x) ∧
  ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, ∀ z ∈ G.vertices,
    G.Adj x y → G.Adj x z → color x y = color x z → y = z

theorem Proper.inside {H G : Graph V} {color : V → V → Nat}
    (p : Proper G color) (hi : H.Inside G) : Proper H color := by
  constructor
  · intro x hx y hy hxy
    exact p.1 x (hi.vertices hx) y (hi.vertices hy) (hi.adjacent hx hy hxy)
  · intro x hx y hy z hz hxy hxz hc
    exact p.2 x (hi.vertices hx) y (hi.vertices hy) z (hi.vertices hz)
      (hi.adjacent hx hy hxy) (hi.adjacent hx hz hxz) hc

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

/-- Ordinary subgraph embedding. The two injectivity conditions concern the
    vertex map and the colors of the listed tree edges. -/
structure Embedding (G : Graph V) (color : V → V → Nat) (r a : Nat) where
  map : TreeVertex r a → V
  vertex : ∀ v, map v ∈ G.vertices
  injective : ∀ {u v}, map u = map v → u = v
  edge : ∀ e : TreeEdge r a, G.Adj (map e.source) (map e.target)
  rainbow : ∀ {e f : TreeEdge r a},
    color (map e.source) (map e.target) = color (map f.source) (map f.target) → e = f

def Embedding.lift {G H : Graph V} {c : V → V → Nat} {r a : Nat}
    (E : Embedding H c r a) (h : H.Inside G) : Embedding G c r a where
  map := E.map
  vertex v := h.vertices (E.vertex v)
  injective := E.injective
  edge e := h.adjacent (E.vertex e.source) (E.vertex e.target) (E.edge e)
  rainbow := E.rainbow

end Spider
