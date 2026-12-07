module

public import SpiderGraph

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u}

abbrev Leg (V : Type u) := V × V

def Leg.Valid (G : Graph V) (x : V) (p : Leg V) : Prop :=
  p.1 ∈ G.vertices ∧ p.2 ∈ G.vertices ∧ G.Adj x p.1 ∧ G.Adj p.1 p.2 ∧ p.2 ≠ x

def Leg.colors (c : V → V → Nat) (x : V) (p : Leg V) : List Nat :=
  [c x p.1, c p.1 p.2]

def Leg.Apart (c : V → V → Nat) (x : V) (p q : Leg V) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ ∀ k ∈ p.colors c x, k ∉ q.colors c x

theorem Leg.Apart.symm {c : V → V → Nat} {x : V} {p q : Leg V}
    (h : p.Apart c x q) : q.Apart c x p :=
  ⟨Ne.symm h.1, Ne.symm h.2.1, fun k hq hp => h.2.2 k hp hq⟩

theorem Leg.Valid.stem_ne_tip {G : Graph V} {c : V → V → Nat} {x : V} {p : Leg V}
    (hc : Proper G c) (hx : x ∈ G.vertices) (hp : p.Valid G x) :
    c x p.1 ≠ c p.1 p.2 := by
  intro e
  have he := hc.2 p.1 hp.1 x hx p.2 hp.2.1 (Graph.rev hp.2.2.1) hp.2.2.2.1
    ((hc.1 x hx p.1 hp.1 hp.2.2.1).symm.trans e)
  exact hp.2.2.2.2 he.symm

theorem Leg.Valid.leaf_not_adj {G : Graph V} {x : V} {p : Leg V}
    (ht : G.triangleFree) (hx : x ∈ G.vertices) (hp : p.Valid G x) :
    ¬ G.Adj x p.2 :=
  fun h => ht x hx p.1 hp.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2.1 (Graph.rev h)

def used (c : V → V → Nat) (x : V) (legs : List (Leg V)) : List Nat :=
  legs.flatMap (Leg.colors c x)

@[simp] theorem used_nil (c : V → V → Nat) (x : V) : used c x [] = [] := rfl
@[simp] theorem used_cons (c : V → V → Nat) (x : V) (p : Leg V) (ls : List (Leg V)) :
    used c x (p :: ls) = p.colors c x ++ used c x ls :=
  List.flatMap_cons

theorem mem_used {c : V → V → Nat} {x : V} {ls : List (Leg V)} {k : Nat} :
    k ∈ used c x ls ↔ ∃ p ∈ ls, k ∈ p.colors c x :=
  List.mem_flatMap

theorem stem_mem {c : V → V → Nat} {x : V} {ls : List (Leg V)} {p : Leg V}
    (hp : p ∈ ls) : c x p.1 ∈ used c x ls :=
  mem_used.mpr ⟨p,hp,by simp [Leg.colors]⟩

theorem tip_mem {c : V → V → Nat} {x : V} {ls : List (Leg V)} {p : Leg V}
    (hp : p ∈ ls) : c p.1 p.2 ∈ used c x ls :=
  mem_used.mpr ⟨p,hp,by simp [Leg.colors]⟩

theorem used_length (c : V → V → Nat) (x : V) (ls : List (Leg V)) :
    (used c x ls).length = 2 * ls.length := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    simp [Leg.colors, ih, Nat.mul_succ, Nat.add_comm] <;> omega

structure Packing (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V)) : Prop where
  valid : ∀ p ∈ ls, p.Valid G x
  apart : ls.Pairwise (Leg.Apart c x)

namespace Packing

theorem empty (G : Graph V) (c : V → V → Nat) (x : V) : Packing G c x [] :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩

theorem cons {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)} {p : Leg V}
    (h : Packing G c x ls) (hp : p.Valid G x) (hd : ∀ q ∈ ls, p.Apart c x q) :
    Packing G c x (p :: ls) := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨hd,h.apart⟩⟩
  intro q hq
  rcases List.mem_cons.mp hq with e | e
  · exact e.symm ▸ hp
  · exact h.valid q e

theorem sublist {G : Graph V} {c : V → V → Nat} {x : V} {ls ls' : List (Leg V)}
    (h : Packing G c x ls) (hs : ls'.Sublist ls) : Packing G c x ls' :=
  ⟨fun p hp => h.valid p (hs.subset hp), List.Pairwise.sublist hs h.apart⟩

theorem tail {G : Graph V} {c : V → V → Nat} {x : V} {p : Leg V} {ls : List (Leg V)}
    (h : Packing G c x (p :: ls)) : Packing G c x ls :=
  ⟨fun q hq => h.valid q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp h.apart).2⟩

theorem leg_nodup {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}
    (h : Packing G c x ls) : ls.Nodup :=
  h.apart.imp (fun h eq => h.1 (congrArg Prod.fst eq))

theorem joints_nodup {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}
    (h : Packing G c x ls) : (ls.map Prod.fst).Nodup :=
  List.pairwise_map.mpr (h.apart.imp (fun h => h.1))

theorem leaves_nodup {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}
    (h : Packing G c x ls) : (ls.map Prod.snd).Nodup :=
  List.pairwise_map.mpr (h.apart.imp (fun h => h.2.1))

theorem used_nodup {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}
    (h : Packing G c x ls) (hc : Proper G c) (hx : x ∈ G.vertices) :
    (used c x ls).Nodup := by
  induction ls with
  | nil => exact List.Pairwise.nil
  | cons p ls ih =>
    rw [used_cons]
    apply List.pairwise_append.mpr
    refine ⟨?_, ih h.tail, ?_⟩
    · have hne := Leg.Valid.stem_ne_tip hc hx (h.valid p List.mem_cons_self)
      simp [Leg.colors, hne]
    · intro a ha b hb e
      subst b
      obtain ⟨q,hq,hb⟩ := mem_used.mp hb
      exact (List.pairwise_cons.mp h.apart).1 q hq |>.2.2 a ha hb

theorem length_le [DecidableEq V] {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}
    (h : Packing G c x ls) : ls.length ≤ G.vertices.length := by
  have hs : ls.map Prod.fst ⊆ G.vertices := by
    intro v hv
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hv
    exact e ▸ (h.valid p hp).1
  simpa only [List.length_map] using lengthSubset h.joints_nodup hs

end Packing

theorem bounded_max {P : Nat → Prop} (h0 : P 0) (n : Nat)
    (bound : ∀ k, P k → k ≤ n) : ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
  classical
  induction n with
  | zero => exact ⟨0,h0,bound⟩
  | succ n ih =>
    by_cases hn : P (n+1)
    · exact ⟨n+1,hn,bound⟩
    · apply ih
      intro k hk
      have hh := bound k hk
      have ne : k ≠ n+1 := fun e => hn (e ▸ hk)
      omega

def Maximum (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V)) : Prop :=
  Packing G c x ls ∧ ∀ qs, Packing G c x qs → qs.length ≤ ls.length

theorem maximum [DecidableEq V] (G : Graph V) (c : V → V → Nat) (x : V) :
    ∃ ls, Maximum G c x ls := by
  let P (k : Nat) := ∃ ls, Packing G c x ls ∧ ls.length = k
  obtain ⟨k,⟨ls,hp,he⟩,hb⟩ := bounded_max (P := P)
    ⟨[], Packing.empty G c x, rfl⟩ G.vertices.length (by
      intro k hk
      obtain ⟨ls,hh,he⟩ := hk
      exact he ▸ hh.length_le)
  exact ⟨ls,hp,fun qs hq => he.symm ▸ hb qs.length ⟨qs,hq,rfl⟩⟩

end Spider
