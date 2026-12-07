module

public import SpiderBlocks

@[expose] public section

namespace Spider
open Finite

universe u
variable {V : Type u} [DecidableEq V]
variable {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}

def blockSize (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V))
    (p : Leg V) : Nat :=
  (colorClass G c x ls (c x p.1)).length + (colorClass G c x ls (c p.1 p.2)).length

theorem block_bound {old : Leg V} (hm : Maximum G c x ls) (hc : Proper G c)
    (hk : G.commonBound) (hx : x ∈ G.vertices) (hold : old ∈ ls) :
    blockSize G c x ls old ≤ max (free G c x ls).length 3 := by
  let a := c x old.1
  let b := c old.1 old.2
  have ha : a ∈ old.colors c x := by simp [a,Leg.colors]
  have hb : b ∈ old.colors c x := by simp [b,Leg.colors]
  have hab : a ≠ b := Leg.Valid.stem_ne_tip hc hx (hm.1.valid old hold)
  change (colorClass G c x ls a).length + (colorClass G c x ls b).length ≤ _
  cases ea : colorClass G c x ls a with
  | nil =>
    have h := colorClass_le_free (x := x) (ls := ls) hc b
    simp only [List.length_nil, Nat.zero_add]
    omega
  | cons p ps =>
    cases eb : colorClass G c x ls b with
    | nil =>
      have h := colorClass_le_free (x := x) (ls := ls) hc a
      rw [ea] at h
      simp only [List.length_nil, Nat.add_zero]
      omega
    | cons q qs =>
      have memp : p ∈ colorClass G c x ls a := by simp [ea]
      have memq : q ∈ colorClass G c x ls b := by simp [eb]
      obtain ⟨hp,ep⟩ := mem_colorClass.mp memp
      obtain ⟨hq,eq⟩ := mem_colorClass.mp memq
      have hla := opposite_class_le_two hm hc hx hold hq (eq.symm ▸ hb) ha
        (eq.symm ▸ (Ne.symm hab))
      have hlb := opposite_class_le_two hm hc hx hold hp (ep.symm ▸ ha) hb (ep.symm ▸ hab)
      rw [ea] at hla
      rw [eb] at hlb
      by_cases h : 2 ≤ (p :: ps).length ∧ 2 ≤ (q :: qs).length
      · exact False.elim (two_colors_no_four hm hc hk hx hold ha hb hab
          (ea.symm ▸ h.1) (eb.symm ▸ h.2))
      · omega

def Shared (G : Graph V) (c : V → V → Nat) (x : V) (ls : List (Leg V))
    (old : Leg V) : Prop :=
  ∃ p q : Leg V, Candidate G c x ls p ∧ Candidate G c x ls q ∧
    p.1 ≠ q.1 ∧ p.2 = q.2 ∧ c p.1 p.2 ∈ old.colors c x ∧ c q.1 q.2 ∈ old.colors c x

theorem shared_of_classes {old : Leg V} {a b : Nat}
    (hm : Maximum G c x ls) (hc : Proper G c) (hx : x ∈ G.vertices)
    (hold : old ∈ ls) (ha : a ∈ old.colors c x) (hb : b ∈ old.colors c x)
    (hab : a ≠ b) (hla : 2 ≤ (colorClass G c x ls a).length)
    (hlb : 0 < (colorClass G c x ls b).length) : Shared G c x ls old := by
  obtain ⟨p,hp,q,hq,hpq⟩ := two_members (class_nodup G c x ls a) hla
  have hn : colorClass G c x ls b ≠ [] := by
    intro e
    simp [e] at hlb
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨pp,pc⟩ := mem_colorClass.mp hp
  obtain ⟨qp,qc⟩ := mem_colorClass.mp hq
  obtain ⟨zp,zc⟩ := mem_colorClass.mp hz
  have hpq1 : p.1 ≠ q.1 := fun e => hpq (same_joint_color hc pp.valid qp.valid e (pc.trans qc.symm))
  have hpq2 : p.2 ≠ q.2 := fun e => hpq (same_leaf_color hc pp.valid qp.valid e (pc.trans qc.symm))
  have ha' : c p.1 p.2 ∈ old.colors c x := pc.symm ▸ ha
  have hq' : c q.1 q.2 ∈ old.colors c x := qc.symm ▸ ha
  have hz' : c z.1 z.2 ∈ old.colors c x := zc.symm ▸ hb
  have hitp := colors_hit hm hc hx hold pp zp ha' hz' (by simpa [pc,zc] using hab)
  have hitq := colors_hit hm hc hx hold qp zp hq' hz' (by simpa [qc,zc] using hab)
  rcases cross hpq1 hpq2 hitp hitq with e | e
  · subst z
    exact ⟨q,(p.1,q.2),qp,zp,Ne.symm hpq1,rfl,hq',hz'⟩
  · subst z
    exact ⟨p,(q.1,p.2),pp,zp,hpq1,rfl,ha',hz'⟩

theorem block_shared {old : Leg V} (hm : Maximum G c x ls) (hc : Proper G c)
    (hx : x ∈ G.vertices) (hold : old ∈ ls) (hfree : (free G c x ls).length = 2)
    (hb : 2 < blockSize G c x ls old) : Shared G c x ls old := by
  let a := c x old.1
  let b := c old.1 old.2
  have ha : a ∈ old.colors c x := by simp [a,Leg.colors]
  have hb' : b ∈ old.colors c x := by simp [b,Leg.colors]
  have hab : a ≠ b := Leg.Valid.stem_ne_tip hc hx (hm.1.valid old hold)
  have hla := colorClass_le_free (x := x) (ls := ls) hc a
  have hlb := colorClass_le_free (x := x) (ls := ls) hc b
  rw [hfree] at hla hlb
  change 2 < (colorClass G c x ls a).length + (colorClass G c x ls b).length at hb
  by_cases h : 2 ≤ (colorClass G c x ls a).length
  · exact shared_of_classes hm hc hx hold ha hb' hab h (by omega)
  · exact shared_of_classes hm hc hx hold hb' ha (Ne.symm hab) (by omega) (by omega)

theorem member_of_two {xs : List V} (hl : xs.length = 2)
    {p q z : V} (hp : p ∈ xs) (hq : q ∈ xs) (hz : z ∈ xs) (hne : p ≠ q) :
    z = p ∨ z = q := by
  by_cases h1 : z = p
  · exact Or.inl h1
  · by_cases h2 : z = q
    · exact Or.inr h2
    · exfalso
      have hnd : [z,p,q].Nodup := by simp [List.nodup_cons,h1,h2,hne]
      have sub : [z,p,q] ⊆ xs := by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with e | e | e <;> subst a
        · exact hz
        · exact hp
        · exact hq
      have hh := lengthSubset hnd sub
      rw [hl] at hh
      contradiction

theorem shared_unique {old other : Leg V} (hp : Packing G c x ls) (hk : G.commonBound)
    (hx : x ∈ G.vertices) (hold : old ∈ ls) (hother : other ∈ ls)
    (hfree : (free G c x ls).length = 2)
    (hl : Shared G c x ls old) (hr : Shared G c x ls other) : old = other := by
  obtain ⟨p,q,pp,qp,hpq,hl,pc,qc⟩ := hl
  obtain ⟨u,v,up,vp,huv,hr,uc,vc⟩ := hr
  have commonAt {p q : Leg V} (pp : Candidate G c x ls p) (qp : Candidate G c x ls q)
      (e : p.2 = q.2) : G.common p.1 q.1 p.2 :=
    ⟨pp.valid.2.1,pp.valid.2.2.2.1,e.symm ▸ qp.valid.2.2.2.1⟩
  have same {u v : Leg V} (up : Candidate G c x ls u) (vp : Candidate G c x ls v)
      (hr : u.2 = v.2) (eu : u.1 = p.1) (ev : v.1 = q.1) : p = u := by
    refine Prod.ext eu.symm ?_
    apply Classical.byContradiction
    intro ne
    have common0 : G.common p.1 q.1 x :=
      ⟨hx,Graph.rev pp.valid.2.2.1,Graph.rev qp.valid.2.2.1⟩
    have common2 : G.common p.1 q.1 u.2 := by
      have hh := commonAt up vp hr
      rw [eu,ev] at hh
      exact hh
    exact hk p.1 pp.valid.1 q.1 qp.valid.1 hpq x p.2 u.2
      (Ne.symm pp.valid.2.2.2.2) (Ne.symm up.valid.2.2.2.2) ne
      common0 (commonAt pp qp hl) common2
  have excl (h : c p.1 p.2 ∈ other.colors c x) : old = other := by
    apply Classical.byContradiction
    intro ne
    exact (pairwiseOfMembers Leg.Apart.symm hp.apart hold hother ne).2.2 _ pc h
  rcases member_of_two hfree pp.free qp.free up.free hpq with eu | eu
  · rcases member_of_two hfree pp.free qp.free vp.free hpq with ev | ev
    · exact False.elim (huv (eu.trans ev.symm))
    · exact excl ((same up vp hr eu ev).symm ▸ uc)
  · rcases member_of_two hfree pp.free qp.free vp.free hpq with ev | ev
    · exact excl ((same vp up hr.symm ev eu).symm ▸ vc)
    · exact False.elim (huv (eu.trans ev.symm))

theorem count_color_nodup (xs : List Nat) (k : Nat) (h : xs.Nodup) :
    xs.countP (fun n => decide (n = k)) = if k ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    rw [List.countP_cons, ih hs]
    by_cases e : n = k
    · subst n
      simp [hn]
    · simp [e, Ne.symm e]

theorem blocks_sum (hm : Maximum G c x ls) (hc : Proper G c) (hx : x ∈ G.vertices) :
    sumBy ls (blockSize G c x ls) = (candidates G c x ls).length := by
  let cand := candidates G c x ls
  let f (old p : Leg V) : Nat := bit (decide (c p.1 p.2 = c x old.1)) +
    bit (decide (c p.1 p.2 = c old.1 old.2))
  have blockEq (old : Leg V) : blockSize G c x ls old = sumBy cand (f old) := by
    unfold blockSize colorClass f
    rw [sumBy_add, sumBy_bit, sumBy_bit]
  rw [sumBy_congr (fun old _ => blockEq old), sumBy_flip]
  have countFor (p : Leg V) (qs : List (Leg V)) :
      sumBy qs (fun old => f old p) = (used c x qs).countP (fun k => decide (c p.1 p.2 = k)) := by
    induction qs with
    | nil => rfl
    | cons old qs ih =>
      rw [used_cons, sumBy_cons, ih, List.countP_append]
      simp only [f, Leg.colors, List.countP_cons, List.countP_nil, bit]
      omega
  have one (p : Leg V) (hp : p ∈ cand) : sumBy ls (fun old => f old p) = 1 := by
    rw [countFor]
    have eqPred : (fun k => decide (c p.1 p.2 = k)) =
        (fun k => decide (k = c p.1 p.2)) := by
      funext k
      by_cases h : k = c p.1 p.2 <;> simp [h,eq_comm]
    rw [eqPred, count_color_nodup _ _ (hm.1.used_nodup hc hx)]
    simp [hm.tip_used (mem_candidates.mp hp)]
  rw [sumBy_congr one, sumBy_const, Nat.one_mul]

theorem sumBy_erase {A : Type u} [DecidableEq A] (f : A → Nat) {xs : List A} {a : A}
    (ha : a ∈ xs) : sumBy xs f = sumBy (xs.erase a) f + f a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases e : x = a
    · subst x
      simp [Nat.add_comm]
    · have h' : ¬ (x == a) = true := by simpa using e
      rw [List.erase_cons_tail h', sumBy_cons, sumBy_cons,
        ih ((List.mem_cons.mp ha).resolve_left (Ne.symm e))]
      omega

theorem sumBy_at_most_one_extra {A : Type u} [DecidableEq A] {xs : List A} (nd : xs.Nodup)
    (f : A → Nat) (b : Nat) (bound : ∀ a ∈ xs, f a ≤ b+1)
    (unique : ∀ a ∈ xs, ∀ c ∈ xs, b < f a → b < f c → a = c) :
    sumBy xs f ≤ b * xs.length + 1 := by
  classical
  by_cases h : ∃ a ∈ xs, b < f a
  · obtain ⟨a,ha,hh⟩ := h
    have low : ∀ c ∈ xs.erase a, f c ≤ b := by
      intro c hc
      apply Nat.le_of_not_gt
      intro h'
      have e := unique a ha c (List.mem_of_mem_erase hc) hh h'
      exact nd.not_mem_erase (e.symm ▸ hc)
    have hsum : sumBy (xs.erase a) f ≤ sumBy (xs.erase a) (fun _ => b) := sumBy_le low
    have hbal := bound a ha
    rw [sumBy_const, List.length_erase_of_mem ha] at hsum
    rw [sumBy_erase f ha]
    have he : xs.length = xs.length-1+1 := by
      cases xs with
      | nil => simp at ha
      | cons => simp
    have hp : b * xs.length = b * (xs.length-1) + b := by
      exact (congrArg (fun n => b*n) he).trans (Nat.mul_succ _ _)
    rw [hp]
    omega
  · have hsum : sumBy xs f ≤ sumBy xs (fun _ => b) :=
      sumBy_le (fun a ha => Nat.le_of_not_gt (fun h' => h ⟨a,ha,h'⟩))
    rw [sumBy_const] at hsum
    omega

/-- The two inequalities from the local ordinary-edge count. -/
theorem local_bounds (hm : Maximum G c x ls) (hc : Proper G c) (hk : G.commonBound)
    (hx : x ∈ G.vertices) :
    (3 ≤ (free G c x ls).length →
      sumBy (free G c x ls) G.degree ≤
        ls.length * (free G c x ls).length + (free G c x ls).length + ls.length) ∧
    ((free G c x ls).length = 2 →
      sumBy (free G c x ls) G.degree ≤ 3 * ls.length + 3) := by
  let q := (free G c x ls).length
  have hcount : ∀ p ∈ ls, blockSize G c x ls p ≤ max q 3 :=
    fun p hp => block_bound hm hc hk hx hp
  have lower := candidates_lower hk hx hm.1
  have eq := blocks_sum hm hc hx
  constructor
  · intro hq
    have hle : sumBy ls (blockSize G c x ls) ≤ sumBy ls (fun _ => q) :=
      sumBy_le (fun p hp => by
        have h := hcount p hp
        rw [Nat.max_eq_left hq] at h
        exact h)
    rw [eq,sumBy_const,Nat.mul_comm] at hle
    dsimp only [q] at hle
    omega
  · intro hq
    have hh := sumBy_at_most_one_extra hm.1.leg_nodup (blockSize G c x ls) 2
      (fun p hp => by
        have h := hcount p hp
        change q = 2 at hq
        rw [hq] at h
        exact h)
      (fun a ha b hb pa pb => shared_unique hm.1 hk hx ha hb hq
        (block_shared hm hc hx ha hq pa) (block_shared hm hc hx hb hq pb))
    rw [eq] at hh
    rw [hq] at lower
    omega

end Spider
