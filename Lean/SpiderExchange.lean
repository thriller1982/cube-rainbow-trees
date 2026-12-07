module

public import SpiderPacking

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u}
variable {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}

def free (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V)) : List V :=
  (G.neighbors x).filter fun u => decide (c x u ∉ used c x ls)

theorem mem_free {u : V} :
    u ∈ free G c x ls ↔ u ∈ G.neighbors x ∧ c x u ∉ used c x ls := by
  simp [free, List.mem_filter]

theorem free_nodup (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V)) :
    (free G c x ls).Nodup :=
  nodupFilter (G.neighbors_nodup x)

structure Candidate (G : Graph V) (c : V → V → Nat) (x : V)
    (ls : List (Leg V)) (p : Leg V) : Prop where
  valid : p.Valid G x
  freshStem : c x p.1 ∉ used c x ls
  freshLeaf : p.2 ∉ ls.map Prod.snd

theorem Candidate.free {p : Leg V} (hp : Candidate G c x ls p) :
    p.1 ∈ free G c x ls :=
  mem_free.mpr ⟨Graph.neighbor_iff.mpr ⟨hp.valid.1,hp.valid.2.2.1⟩,hp.freshStem⟩

theorem Candidate.apart {p q : Leg V} {kept : List (Leg V)}
    (hp : Candidate G c x ls p) (hsub : kept ⊆ ls) (hq : q ∈ kept)
    (freshTip : c p.1 p.2 ∉ used c x kept) : p.Apart c x q := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    apply hp.freshStem
    rw [e]
    exact stem_mem (hsub hq)
  · intro e
    exact hp.freshLeaf (List.mem_map.mpr ⟨q,hsub hq,e.symm⟩)
  · intro k hk hq'
    have hm : k ∈ used c x kept := mem_used.mpr ⟨q,hq,hq'⟩
    simp only [Leg.colors, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with e | e
    · exact hp.freshStem (e ▸ (mem_used.mpr ⟨q,hsub hq,hq'⟩))
    · exact freshTip (e ▸ hm)

theorem Maximum.tip_used {p : Leg V} (hm : Maximum G c x ls)
    (hp : Candidate G c x ls p) : c p.1 p.2 ∈ used c x ls := by
  classical
  apply Classical.byContradiction
  intro hf
  have hh := hm.1.cons hp.valid (fun _ hq => hp.apart (fun _ h => h) hq hf)
  have hh' := hm.2 (p :: ls) hh
  simp only [List.length_cons] at hh'
  omega

theorem used_mono {l₁ l₂ : List (Leg V)} (h : l₁ ⊆ l₂) :
    used c x l₁ ⊆ used c x l₂ := by
  intro k hk
  obtain ⟨p,hp,hk⟩ := mem_used.mp hk
  exact mem_used.mpr ⟨p,h hp,hk⟩

theorem Packing.erase_color_absent [DecidableEq V] {old : Leg V}
    (h : Packing G c x ls) (hOld : old ∈ ls) {k : Nat} (hk : k ∈ old.colors c x) :
    k ∉ used c x (ls.erase old) := by
  intro hm
  obtain ⟨p,hp,hk'⟩ := mem_used.mp hm
  have hn : old ≠ p := fun e => h.leg_nodup.not_mem_erase (e.symm ▸ hp)
  have ha := pairwiseOfMembers Leg.Apart.symm h.apart hOld (List.mem_of_mem_erase hp) hn
  exact ha.2.2 k hk hk'

theorem remove_add_one [DecidableEq V] {old p : Leg V}
    (h : Packing G c x ls) (hold : old ∈ ls) (hp : Candidate G c x ls p)
    (htip : c p.1 p.2 ∈ old.colors c x) :
    Packing G c x (p :: ls.erase old) :=
  (h.sublist List.erase_sublist).cons hp.valid
    (fun _ hq => hp.apart List.erase_subset hq (h.erase_color_absent hold htip))

theorem replace_same_size [DecidableEq V] {old p : Leg V}
    (h : Maximum G c x ls) (hold : old ∈ ls) (hp : Candidate G c x ls p)
    (htip : c p.1 p.2 ∈ old.colors c x) :
    Maximum G c x (p :: ls.erase old) := by
  refine ⟨remove_add_one h.1 hold hp htip, ?_⟩
  intro qs hqs
  have hh := h.2 qs hqs
  have hp0 : 0 < ls.length := by
    cases ls with
    | nil => simp at hold
    | cons => simp
  simp only [List.length_cons, List.length_erase_of_mem hold]
  omega

theorem Maximum.no_two_for_one [DecidableEq V] {old p q : Leg V}
    (hm : Maximum G c x ls) (hc : Proper G c) (hx : x ∈ G.vertices)
    (hold : old ∈ ls) (hp : Candidate G c x ls p) (hq : Candidate G c x ls q)
    (hpc : c p.1 p.2 ∈ old.colors c x) (hqc : c q.1 q.2 ∈ old.colors c x)
    (hcol : c p.1 p.2 ≠ c q.1 q.2) (hjoint : p.1 ≠ q.1) (hleaf : p.2 ≠ q.2) :
    False := by
  have hstem : c x p.1 ≠ c x q.1 := fun e =>
    hjoint (hc.2 x hx p.1 hp.valid.1 q.1 hq.valid.1 hp.valid.2.2.1 hq.valid.2.2.1 e)
  have hap : p.Apart c x q := by
    refine ⟨hjoint,hleaf,?_⟩
    intro k hpk hqk
    simp only [Leg.colors, List.mem_cons, List.not_mem_nil, or_false] at hpk hqk
    rcases hpk with ep | ep <;> rcases hqk with eq | eq
    · exact hstem (ep.symm.trans eq)
    · exact hp.freshStem (ep ▸ (eq.symm ▸ (mem_used.mpr ⟨old,hold,hqc⟩)))
    · exact hq.freshStem (eq ▸ (ep.symm ▸ (mem_used.mpr ⟨old,hold,hpc⟩)))
    · exact hcol (ep.symm.trans eq)
  have hpack := (remove_add_one hm.1 hold hq hqc).cons hp.valid (by
    intro other ho
    rcases List.mem_cons.mp ho with ho | ho
    · exact ho.symm ▸ hap
    · exact hp.apart List.erase_subset ho (hm.1.erase_color_absent hold hpc))
  have hl := hm.2 _ hpack
  simp only [List.length_cons, List.length_erase_of_mem hold] at hl
  omega

theorem length_filter_split {A : Type u} (p : A → Bool) (xs : List A) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true,List.length_cons] <;> omega

def spent (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V)) : List V :=
  (G.neighbors x).filter fun u => decide (c x u ∈ used c x ls)

theorem mem_spent {u : V} :
    u ∈ spent G c x ls ↔ u ∈ G.neighbors x ∧ c x u ∈ used c x ls := by
  simp [spent, List.mem_filter]

theorem stem_inj {p q : V} (hc : Proper G c) (hx : x ∈ G.vertices)
    (hp : p ∈ G.neighbors x) (hq : q ∈ G.neighbors x)
    (e : c x p = c x q) : p = q :=
  hc.2 x hx p (Graph.neighbor_iff.mp hp).1 q (Graph.neighbor_iff.mp hq).1
    (Graph.neighbor_iff.mp hp).2 (Graph.neighbor_iff.mp hq).2 e

theorem free_add_spent (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V)) :
    (free G c x ls).length + (spent G c x ls).length = G.degree x := by
  rw [G.degree_eq_length]
  unfold free spent
  have ee : ∀ u : V, (!(decide (c x u ∉ used c x ls))) =
      decide (c x u ∈ used c x ls) := by
    intro u
    by_cases h : c x u ∈ used c x ls <;> simp [h]
  rw [← show (fun u : V => !(decide (c x u ∉ used c x ls))) =
    (fun u : V => decide (c x u ∈ used c x ls)) from funext ee]
  exact length_filter_split (fun u => decide (c x u ∉ used c x ls)) (G.neighbors x)

theorem spent_length_le (hc : Proper G c) (hx : x ∈ G.vertices) :
    (spent G c x ls).length ≤ (used c x ls).length :=
  lengthInj (nodupFilter (G.neighbors_nodup x)) (c x)
    (fun _ h => (mem_spent.mp h).2)
    (fun _ hp _ hq e => stem_inj hc hx (mem_spent.mp hp).1 (mem_spent.mp hq).1 e)

theorem free_length_lower (hc : Proper G c) (hx : x ∈ G.vertices) :
    G.degree x ≤ (free G c x ls).length + 2 * ls.length := by
  have h := spent_length_le (ls := ls) hc hx
  rw [used_length] at h
  have h' := free_add_spent G c x ls
  omega

theorem used_in_root_of_eq (hc : Proper G c) (hx : x ∈ G.vertices)
    (he : (free G c x ls).length + 2 * ls.length = G.degree x)
    {k : Nat} (hk : k ∈ used c x ls) :
    ∃ u ∈ G.neighbors x, c x u = k := by
  classical
  apply Classical.byContradiction
  intro hn
  have hl : (spent G c x ls).length ≤ ((used c x ls).erase k).length :=
    lengthInj (nodupFilter (G.neighbors_nodup x)) (c x)
      (fun u hu => (List.mem_erase_of_ne (fun e => hn ⟨u,(mem_spent.mp hu).1,e⟩)).mpr
        (mem_spent.mp hu).2)
      (fun _ hu _ hv e => stem_inj hc hx (mem_spent.mp hu).1 (mem_spent.mp hv).1 e)
  rw [List.length_erase_of_mem hk, used_length] at hl
  have h' := free_add_spent G c x ls
  have hpos : 0 < (used c x ls).length := by
    cases h : used c x ls with
    | nil => simp [h] at hk
    | cons => simp
  rw [used_length] at hpos
  omega

end Spider
