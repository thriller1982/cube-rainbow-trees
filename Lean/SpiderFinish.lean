import SpiderLocal

namespace Spider
open Finite

universe u
variable {V : Type u}
variable {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}

theorem get_injective {A : Type u} {xs : List A} (h : xs.Nodup)
    {i j : Fin xs.length} (e : xs.get i = xs.get j) : i = j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    revert e
    refine Fin.cases (i := i) ?_ (fun ii => ?_)
    · refine Fin.cases (i := j) (fun _ => rfl) (fun jj e => ?_)
      change a = xs.get jj at e
      exact False.elim (hn (e.symm ▸ xs.get_mem jj.val jj.isLt))
    · refine Fin.cases (i := j) (fun e => ?_) (fun jj e => ?_)
      · change xs.get ii = a at e
        exact False.elim (hn (e ▸ xs.get_mem ii.val ii.isLt))
      · change xs.get ii = xs.get jj at e
        exact congrArg Fin.succ (ih hd e)

def packMap (x : V) (ls : List (Leg V)) (ds : List V) :
    TreeVertex ls.length ds.length → V
  | .root => x
  | .joint i => (ls.get i).1
  | .leaf i => (ls.get i).2
  | .direct i => ds.get i

def Packing.embedding (h : Packing G c x ls) (hc : Proper G c) (ht : G.triangleFree)
    (hx : x ∈ G.vertices) {ds : List V} (hd : ds.Nodup) (hs : ds ⊆ free G c x ls) :
    Embedding G c ls.length ds.length := by
  have pm (i : Fin ls.length) : ls.get i ∈ ls := ls.get_mem i.val i.isLt
  have hp (i : Fin ls.length) := h.valid (ls.get i) (pm i)
  have dn (i : Fin ds.length) : ds.get i ∈ free G c x ls := hs (ds.get_mem i.val i.isLt)
  have hv (i : Fin ds.length) := Graph.neighbor_iff.mp (mem_free.mp (dn i)).1
  have fresh (i : Fin ds.length) := (mem_free.mp (dn i)).2
  have noleaf (i : Fin ls.length) : ¬ G.Adj x (ls.get i).2 :=
    Leg.Valid.leaf_not_adj ht hx (hp i)
  have sep {i j : Fin ls.length} (hij : i ≠ j) : (ls.get i).Apart c x (ls.get j) :=
    pairwiseOfMembers Leg.Apart.symm h.apart (pm i) (pm j)
      (fun e => hij (get_injective h.leg_nodup e))
  have ji {i j : Fin ls.length} (e : (ls.get i).1 = (ls.get j).1) : i = j := by
    classical
    exact Classical.byContradiction (fun h => (sep h).1 e)
  have li {i j : Fin ls.length} (e : (ls.get i).2 = (ls.get j).2) : i = j := by
    classical
    exact Classical.byContradiction (fun h => (sep h).2.1 e)
  have jd (i : Fin ls.length) (j : Fin ds.length) : (ls.get i).1 ≠ ds.get j := by
    intro e
    apply fresh j
    rw [← e]
    exact stem_mem (pm i)
  have st (i j : Fin ls.length) : c x (ls.get i).1 ≠ c (ls.get j).1 (ls.get j).2 := by
    by_cases h' : i = j
    · subst j
      exact Leg.Valid.stem_ne_tip hc hx (hp i)
    · intro e
      exact (sep h').2.2 (c x (ls.get i).1) (by simp [Leg.colors]) (by
        rw [e]
        simp [Leg.colors])
  have ti {i j : Fin ls.length} (e : c (ls.get i).1 (ls.get i).2 =
      c (ls.get j).1 (ls.get j).2) : i = j := by
    classical
    apply Classical.byContradiction
    intro h'
    exact (sep h').2.2 (c (ls.get i).1 (ls.get i).2) (by simp [Leg.colors]) (by
      rw [e]
      simp [Leg.colors])
  refine { map := packMap x ls ds, vertex := ?_, injective := ?_, edge := ?_, rainbow := ?_ }
  · intro v
    cases v with
    | root => exact hx
    | joint i => exact (hp i).1
    | leaf i => exact (hp i).2.1
    | direct i => exact (hv i).1
  · intro u v e
    cases u <;> cases v <;> simp only [packMap] at e
    next => rfl
    next j => exact False.elim (Graph.ne (hp j).2.2.1 e)
    next j => exact False.elim ((hp j).2.2.2.2 e.symm)
    next j => exact False.elim (Graph.ne (hv j).2 e)
    next i => exact False.elim (Graph.ne (hp i).2.2.1 e.symm)
    next i j => exact congrArg TreeVertex.joint (ji e)
    next i j => exact False.elim (noleaf j (e ▸ (hp i).2.2.1))
    next i j => exact False.elim (jd i j e)
    next i => exact False.elim ((hp i).2.2.2.2 e)
    next i j => exact False.elim (noleaf i (e.symm ▸ (hp j).2.2.1))
    next i j => exact congrArg TreeVertex.leaf (li e)
    next i j => exact False.elim (noleaf i (e.symm ▸ (hv j).2))
    next i => exact False.elim (Graph.ne (hv i).2 e.symm)
    next i j => exact False.elim (jd j i e.symm)
    next i j => exact False.elim (noleaf j (e ▸ (hv i).2))
    next i j => exact congrArg TreeVertex.direct (get_injective hd e)
  · intro e
    cases e with
    | stem i => exact (hp i).2.2.1
    | tip i => exact (hp i).2.2.2.1
    | direct i => exact (hv i).2
  · intro e f eq
    cases e <;> cases f <;> simp only [TreeEdge.source,TreeEdge.target,packMap] at eq
    next i j =>
      exact congrArg TreeEdge.stem
        (ji (hc.2 x hx _ (hp i).1 _ (hp j).1 (hp i).2.2.1 (hp j).2.2.1 eq))
    next i j => exact False.elim (st i j eq)
    next i j => exact False.elim (fresh j (eq ▸ stem_mem (pm i)))
    next i j => exact False.elim (st j i eq.symm)
    next i j => exact congrArg TreeEdge.tip (ti eq)
    next i j => exact False.elim (fresh j (eq ▸ tip_mem (pm i)))
    next i j => exact False.elim (fresh i (eq.symm ▸ stem_mem (pm j)))
    next i j => exact False.elim (fresh i (eq.symm ▸ tip_mem (pm j)))
    next i j =>
      exact congrArg TreeEdge.direct
        (get_injective hd (hc.2 x hx _ (hv i).1 _ (hv j).1 (hv i).2 (hv j).2 eq))

theorem Packing.finish [DecidableEq V] (hp : Packing G c x ls) (hc : Proper G c)
    (ht : G.triangleFree) (hx : x ∈ G.vertices) {r a : Nat}
    (hr : ls.length = r) (hd : 2*r+a ≤ G.degree x) : Nonempty (Embedding G c r a) := by
  subst r
  let ds := (free G c x ls).take a
  have hfree := free_length_lower (ls := ls) hc hx
  have hsize : a ≤ (free G c x ls).length := by omega
  have ha : ds.length = a := by
    simp [ds, List.length_take,Nat.min_eq_left hsize]
  have emb := hp.embedding hc ht hx
    (List.Nodup.sublist (List.take_sublist a (free G c x ls)) (free_nodup _ _ _ _))
    (List.take_subset a (free G c x ls))
  exact ⟨ha ▸ emb⟩

end Spider
