module

public import SpiderCandidates

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u} [DecidableEq V]
variable {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}

def colorClass (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V))
    (k : Nat) : List (Leg V) :=
  (candidates G c x ls).filter fun p => decide (c p.1 p.2 = k)

theorem mem_colorClass {p : Leg V} {k : Nat} :
    p ∈ colorClass G c x ls k ↔ Candidate G c x ls p ∧ c p.1 p.2 = k := by
  simp [colorClass,List.mem_filter,mem_candidates]

theorem class_nodup (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V)) (k : Nat) :
    (colorClass G c x ls k).Nodup :=
  nodupFilter candidates_nodup

omit [DecidableEq V] in
theorem same_joint_color (hc : Proper G c) {p q : Leg V}
    (hp : p.Valid G x) (hq : q.Valid G x) (he : p.1 = q.1)
    (hcol : c p.1 p.2 = c q.1 q.2) : p = q := by
  have hh : G.Adj p.1 q.2 :=
    show G.adj p.1 q.2 = true from congrArg (fun y => G.adj y q.2) he |>.trans hq.2.2.2.1
  have hc' : c p.1 p.2 = c p.1 q.2 :=
    hcol.trans (congrArg (fun y => c y q.2) he).symm
  exact Prod.ext he
    (hc.2 p.1 hp.1 p.2 hp.2.1 q.2 hq.2.1 hp.2.2.2.1 hh hc')

omit [DecidableEq V] in
theorem same_leaf_color (hc : Proper G c) {p q : Leg V}
    (hp : p.Valid G x) (hq : q.Valid G x) (he : p.2 = q.2)
    (hcol : c p.1 p.2 = c q.1 q.2) : p = q := by
  have hh : G.Adj q.1 p.2 :=
    show G.adj q.1 p.2 = true from (congrArg (G.adj q.1) he).trans hq.2.2.2.1
  have hc' : c p.2 p.1 = c p.2 q.1 :=
    (hc.1 p.1 hp.1 p.2 hp.2.1 hp.2.2.2.1).symm.trans
      (hcol.trans ((congrArg (c q.1) he).symm.trans (hc.1 q.1 hq.1 p.2 hp.2.1 hh)))
  exact Prod.ext
    (hc.2 p.2 hp.2.1 p.1 hp.1 q.1 hq.1 (Graph.rev hp.2.2.2.1) (Graph.rev hh) hc') he

theorem colorClass_le_free (hc : Proper G c) (k : Nat) :
    (colorClass G c x ls k).length ≤ (free G c x ls).length :=
  lengthInj (class_nodup _ _ _ _ _) Prod.fst
    (fun _ h => (mem_colorClass.mp h).1.free)
    (fun _ hp _ hq e => same_joint_color hc (mem_colorClass.mp hp).1.valid
      (mem_colorClass.mp hq).1.valid e ((mem_colorClass.mp hp).2.trans (mem_colorClass.mp hq).2.symm))

theorem colors_hit {old p q : Leg V} (hm : Maximum G c x ls) (hc : Proper G c)
    (hx : x ∈ G.vertices) (hold : old ∈ ls)
    (hp : Candidate G c x ls p) (hq : Candidate G c x ls q)
    (hpc : c p.1 p.2 ∈ old.colors c x) (hqc : c q.1 q.2 ∈ old.colors c x)
    (hneq : c p.1 p.2 ≠ c q.1 q.2) : p.1 = q.1 ∨ p.2 = q.2 := by
  by_cases h : p.1 = q.1
  · exact Or.inl h
  · by_cases h' : p.2 = q.2
    · exact Or.inr h'
    · exact False.elim (hm.no_two_for_one hc hx hold hp hq hpc hqc hneq h h')

theorem opposite_class_le_two {old p : Leg V} {k : Nat}
    (hm : Maximum G c x ls) (hc : Proper G c) (hx : x ∈ G.vertices)
    (hold : old ∈ ls) (hp : Candidate G c x ls p)
    (hpc : c p.1 p.2 ∈ old.colors c x) (hk : k ∈ old.colors c x)
    (hneq : c p.1 p.2 ≠ k) : (colorClass G c x ls k).length ≤ 2 := by
  let f (z : Leg V) : Nat := if z.1 = p.1 then 0 else 1
  have key (z : Leg V) (hz : z ∈ colorClass G c x ls k) : z.1 = p.1 ∨ z.2 = p.2 := by
    obtain ⟨h,he⟩ := mem_colorClass.mp hz
    rcases colors_hit hm hc hx hold hp h hpc (he.symm ▸ hk) (he.symm ▸ hneq) with e | e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hlen := lengthInj (class_nodup G c x ls k) (ys := [0,1]) f (by
    intro z _
    unfold f
    split <;> simp) (by
    intro u hu v hv e
    obtain ⟨hup,hue⟩ := mem_colorClass.mp hu
    obtain ⟨hvp,hve⟩ := mem_colorClass.mp hv
    have same := hue.trans hve.symm
    by_cases h1 : u.1 = p.1
    · by_cases h2 : v.1 = p.1
      · exact same_joint_color hc hup.valid hvp.valid (h1.trans h2.symm) same
      · simp [f,h1,h2] at e
    · by_cases h2 : v.1 = p.1
      · simp [f,h1,h2] at e
      · exact same_leaf_color hc hup.valid hvp.valid
          (((key u hu).resolve_left h1).trans ((key v hv).resolve_left h2).symm) same)
  exact hlen

omit [DecidableEq V] in
theorem cross {p q z : Leg V} (h1 : p.1 ≠ q.1) (h2 : p.2 ≠ q.2)
    (hp : p.1 = z.1 ∨ p.2 = z.2) (hq : q.1 = z.1 ∨ q.2 = z.2) :
    z = (p.1,q.2) ∨ z = (q.1,p.2) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact False.elim (h1 (hp.trans hq.symm))
  · exact Or.inl (Prod.ext hp.symm hq.symm)
  · exact Or.inr (Prod.ext hq.symm hp.symm)
  · exact False.elim (h2 (hp.trans hq.symm))

theorem two_members {A : Type u} {ys : List A} (nd : ys.Nodup) (h : 2 ≤ ys.length) :
    ∃ p ∈ ys, ∃ q ∈ ys, p ≠ q := by
  cases ys with
  | nil => simp at h
  | cons p ys =>
    cases ys with
    | nil => simp at h
    | cons q qs =>
      exact ⟨p,List.mem_cons_self,q,by simp,
        fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩

theorem two_colors_no_four {old : Leg V} {a b : Nat}
    (hm : Maximum G c x ls) (hc : Proper G c) (hk : G.commonBound)
    (hx : x ∈ G.vertices) (hold : old ∈ ls) (ha : a ∈ old.colors c x)
    (hb : b ∈ old.colors c x) (hab : a ≠ b)
    (hla : 2 ≤ (colorClass G c x ls a).length)
    (hlb : 2 ≤ (colorClass G c x ls b).length) : False := by
  obtain ⟨p,hp,q,hq,hpq⟩ := two_members (class_nodup G c x ls a) hla
  obtain ⟨z,hz,w,hw,hzw⟩ := two_members (class_nodup G c x ls b) hlb
  obtain ⟨pp,pc⟩ := mem_colorClass.mp hp
  obtain ⟨qp,qc⟩ := mem_colorClass.mp hq
  obtain ⟨zp,zc⟩ := mem_colorClass.mp hz
  obtain ⟨wp,wc⟩ := mem_colorClass.mp hw
  have hpq1 : p.1 ≠ q.1 := fun e => hpq (same_joint_color hc pp.valid qp.valid e (pc.trans qc.symm))
  have hpq2 : p.2 ≠ q.2 := fun e => hpq (same_leaf_color hc pp.valid qp.valid e (pc.trans qc.symm))
  have hit {p z : Leg V} (hp : Candidate G c x ls p) (hz : Candidate G c x ls z)
      (hp' : c p.1 p.2 = a) (hz' : c z.1 z.2 = b) : p.1 = z.1 ∨ p.2 = z.2 :=
    colors_hit hm hc hx hold hp hz (hp'.symm ▸ ha) (hz'.symm ▸ hb) (by simpa [hp',hz'] using hab)
  have fz := cross hpq1 hpq2 (hit pp zp pc zc) (hit qp zp qc zc)
  have fw := cross hpq1 hpq2 (hit pp wp pc wc) (hit qp wp qc wc)
  have c0 : G.common p.1 q.1 x :=
    ⟨hx,Graph.rev pp.valid.2.2.1,Graph.rev qp.valid.2.2.1⟩
  have clash {l m : Leg V} (hl : Candidate G c x ls l) (hr : Candidate G c x ls m)
      (el : l = (p.1,q.2)) (er : m = (q.1,p.2)) : False := by
    subst l
    subst m
    exact hk p.1 pp.valid.1 q.1 qp.valid.1 hpq1 x p.2 q.2
      (Ne.symm pp.valid.2.2.2.2) (Ne.symm qp.valid.2.2.2.2) hpq2 c0
      ⟨pp.valid.2.1,pp.valid.2.2.2.1,hr.valid.2.2.2.1⟩
      ⟨qp.valid.2.1,hl.valid.2.2.2.1,qp.valid.2.2.2.1⟩
  rcases fz with h | h <;> rcases fw with h' | h'
  · exact hzw (h.trans h'.symm)
  · exact clash zp wp h h'
  · exact clash wp zp h' h
  · exact hzw (h.trans h'.symm)

end Spider
