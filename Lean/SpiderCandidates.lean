module

public import SpiderExchange

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u}
variable {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}

def outlets [DecidableEq V] (G : Graph V) (x : V) (ls : List (Leg V)) (u : V) : List V :=
  (G.neighbors u).filter fun z => decide (z ≠ x ∧ z ∉ ls.map Prod.snd)

def candidates [DecidableEq V] (G : Graph V) (c : V → V → Nat) (x : V)
    (ls : List (Leg V)) : List (Leg V) :=
  (free G c x ls).flatMap fun u => (outlets G x ls u).map (fun z => (u,z))

theorem mem_outlets [DecidableEq V] {u z : V} :
    z ∈ outlets G x ls u ↔ z ∈ G.neighbors u ∧ z ≠ x ∧ z ∉ ls.map Prod.snd := by
  simp [outlets, List.mem_filter]

theorem mem_candidates [DecidableEq V] {p : Leg V} :
    p ∈ candidates G c x ls ↔ Candidate G c x ls p := by
  constructor
  · intro hm
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨z,hz,e⟩ := List.mem_map.mp hm
    subst p
    have hu' := mem_free.mp hu
    have hj := Graph.neighbor_iff.mp hu'.1
    have hz' := mem_outlets.mp hz
    have he := Graph.neighbor_iff.mp hz'.1
    exact ⟨⟨hj.1,he.1,hj.2,he.2,hz'.2.1⟩,hu'.2,hz'.2.2⟩
  · intro hp
    apply List.mem_flatMap.mpr
    refine ⟨p.1,hp.free,List.mem_map.mpr ⟨p.2,?_,rfl⟩⟩
    exact mem_outlets.mpr
      ⟨Graph.neighbor_iff.mpr ⟨hp.valid.2.1,hp.valid.2.2.2.1⟩,hp.valid.2.2.2.2,hp.freshLeaf⟩

theorem row_nodup (xs : List V) (f : V → List V) (h : xs.Nodup)
    (hr : ∀ u ∈ xs, (f u).Nodup) :
    (xs.flatMap fun u => (f u).map (fun z => (u,z))).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons u us ih =>
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨nodupMapOn (hr u List.mem_cons_self) (fun _ _ _ _ e => congrArg Prod.snd e), ?_, ?_⟩
    · exact ih (List.nodup_cons.mp h).2 (fun z hz => hr z (List.mem_cons_of_mem _ hz))
    · intro p hp q hq e
      obtain ⟨z,hz,hp'⟩ := List.mem_map.mp hp
      obtain ⟨v,hv,hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨w,hw,hq''⟩ := List.mem_map.mp hq'
      have ee : u = v := congrArg Prod.fst ((hp'.trans e).trans hq''.symm)
      exact (List.nodup_cons.mp h).1 (ee.symm ▸ hv)

theorem candidates_nodup [DecidableEq V] :
    (candidates G c x ls).Nodup :=
  row_nodup (free G c x ls) (outlets G x ls) (free_nodup _ _ _ _)
    (fun u _ => nodupFilter (G.neighbors_nodup u))

theorem row_length (xs : List V) (f : V → List V) :
    (xs.flatMap fun u => (f u).map (fun z => (u,z))).length =
      sumBy xs (fun u => (f u).length) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,sumBy_cons,ih]

theorem candidates_length [DecidableEq V] :
    (candidates G c x ls).length = sumBy (free G c x ls) (fun u => (outlets G x ls u).length) :=
  row_length _ _

theorem sumBy_bit (xs : List V) (p : V → Bool) :
    sumBy xs (fun z => bit (p z)) = (xs.filter p).length :=
  (countP_sumBy p xs).symm.trans List.countP_eq_length_filter

theorem outlet_degree [DecidableEq V] (u : V) :
    G.degree u ≤ (outlets G x ls u).length + (ls.map Prod.snd).countP (G.adj u) + 1 := by
  let ns := G.neighbors u
  let zs := ls.map Prod.snd
  let p : V → Bool := fun z => decide (z ≠ x ∧ z ∉ zs)
  let rest : List V := ns.filter (fun z => !p z)
  have he : (outlets G x ls u).length + rest.length = G.degree u :=
    (length_filter_split p ns).trans (G.degree_eq_length u).symm
  have hsub : rest ⊆ x :: zs.filter (G.adj u) := by
    intro z hz
    obtain ⟨hzn,hf⟩ := List.mem_filter.mp hz
    by_cases h : z = x
    · exact List.mem_cons.mpr (Or.inl h)
    · apply List.mem_cons.mpr
      apply Or.inr
      have hh : z ∈ zs := by
        by_cases hm : z ∈ zs
        · exact hm
        · have hh : p z = true := by simp [p,h,hm]
          rw [hh] at hf
          contradiction
      exact List.mem_filter.mpr ⟨hh,(Graph.neighbor_iff.mp hzn).2⟩
  have hl := lengthSubset (nodupFilter (G.neighbors_nodup u)) hsub
  change rest.length ≤ (x :: zs.filter (G.adj u)).length at hl
  simp only [List.length_cons, ← List.countP_eq_length_filter] at hl
  dsimp only [zs] at hl
  omega

theorem old_leaf_free_count [DecidableEq V] (hk : G.commonBound) (hx : x ∈ G.vertices)
    (hp : Packing G c x ls) {z : V} (hz : z ∈ ls.map Prod.snd) :
    (free G c x ls).countP (G.adj z) ≤ 1 := by
  obtain ⟨p,hp',he⟩ := List.mem_map.mp hz
  have pv := hp.valid p hp'
  have hn : ∀ u ∈ (free G c x ls).filter (G.adj z), u ≠ p.1 := by
    intro u hu e
    have hf := (mem_free.mp (List.mem_filter.mp hu).1).2
    exact hf (e.symm ▸ stem_mem hp')
  have nd := nodupFilter (p := G.adj z) (free_nodup G c x ls)
  rw [List.countP_eq_length_filter]
  cases hcs : (free G c x ls).filter (G.adj z) with
  | nil => simp
  | cons a as =>
    cases ht : as with
    | nil => simp
    | cons b bs =>
      have ha : a ∈ (free G c x ls).filter (G.adj z) := by simp [hcs]
      have hb : b ∈ (free G c x ls).filter (G.adj z) := by simp [hcs,ht]
      have hab : a ≠ b := by
        intro e
        have hno : a ∉ as := (List.nodup_cons.mp (hcs ▸ nd)).1
        exact hno (by simp [ht,e])
      have cm (u : V) (hm : u ∈ (free G c x ls).filter (G.adj z)) : G.common x z u :=
        ⟨(Graph.neighbor_iff.mp (mem_free.mp (List.mem_filter.mp hm).1).1).1,
          (Graph.neighbor_iff.mp (mem_free.mp (List.mem_filter.mp hm).1).1).2,
          (List.mem_filter.mp hm).2⟩
      have hzv : z ∈ G.vertices := he ▸ pv.2.1
      have hxz : x ≠ z := Ne.symm (he ▸ pv.2.2.2.2)
      have cp : G.common x z p.1 :=
        ⟨pv.1,pv.2.2.1,he ▸ Graph.rev pv.2.2.2.1⟩
      exact False.elim (hk x hx z hzv hxz a b p.1 hab (hn a ha) (hn b hb)
        (cm a ha) (cm b hb) cp)

theorem candidates_lower [DecidableEq V] (hk : G.commonBound) (hx : x ∈ G.vertices)
    (hp : Packing G c x ls) :
    sumBy (free G c x ls) G.degree ≤
      (candidates G c x ls).length + (free G c x ls).length + ls.length := by
  let us := free G c x ls
  let zs := ls.map Prod.snd
  have hle : sumBy us G.degree ≤
      sumBy us (fun u => (outlets G x ls u).length + zs.countP (G.adj u) + 1) :=
    sumBy_le (fun u _ => outlet_degree u)
  have hsum : sumBy us (fun u => zs.countP (G.adj u)) ≤ ls.length := by
    simp only [countP_sumBy]
    rw [sumBy_flip]
    have he : sumBy zs (fun z => sumBy us (fun y => bit (G.adj y z))) =
        sumBy zs (fun z => us.countP (G.adj z)) := by
      apply sumBy_congr
      intro z _
      rw [countP_sumBy]
      exact sumBy_congr (fun u _ => congrArg bit (G.symmetric u z))
    rw [he]
    have hv : sumBy zs (fun z => us.countP (G.adj z)) ≤ sumBy zs (fun _ => 1) :=
      sumBy_le (fun _ hz => old_leaf_free_count hk hx hp hz)
    simpa [sumBy_const,zs] using hv
  rw [sumBy_add, sumBy_add, sumBy_const, Nat.one_mul, ← candidates_length] at hle
  dsimp only [us] at hle hsum
  omega

end Spider
