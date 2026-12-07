import SpiderGreedy

namespace Spider
open Finite

universe u
variable {V : Type u} [DecidableEq V]
variable {G : Graph V} {c : V → V → Nat} {x : V} {ls : List (Leg V)}

theorem sumBy_filter {A : Type u} (xs : List A) (p : A → Bool) (f : A → Nat) :
    sumBy (xs.filter p) f = sumBy xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, sumBy_cons]
    split <;> simp [sumBy_cons,ih]

theorem sumBy_filter_le {A : Type u} (xs : List A) (p : A → Bool) (f : A → Nat) :
    sumBy (xs.filter p) f ≤ sumBy xs f := by
  rw [sumBy_filter]
  exact sumBy_le (fun _ _ => by split <;> omega)

theorem sumBy_one_le {A : Type u} [DecidableEq A] (f : A → Nat)
    {xs : List A} {a : A} (ha : a ∈ xs) : f a ≤ sumBy xs f := by
  rw [sumBy_erase f ha]
  omega

theorem sumBy_two_le {A : Type u} [DecidableEq A] (f : A → Nat)
    {xs : List A} {a b : A} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    f a + f b ≤ sumBy xs f := by
  rw [sumBy_erase f ha]
  have hb' := sumBy_one_le f ((List.mem_erase_of_ne (Ne.symm hne)).mpr hb)
  omega

theorem sumBy_three_le {A : Type u} [DecidableEq A] (f : A → Nat)
    {xs : List A} {a b c : A} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : f a + f b + f c ≤ sumBy xs f := by
  rw [sumBy_erase f ha]
  have hh := sumBy_two_le f ((List.mem_erase_of_ne (Ne.symm hab)).mpr hb)
    ((List.mem_erase_of_ne (Ne.symm hac)).mpr hc) hbc
  omega

def weight (G : Graph V) (r : Nat) (u : V) : Nat := 2*r-1-G.degree u

def received (G : Graph V) (r : Nat) (x : V) : Nat :=
  sumBy (G.neighbors x) (weight G r)

omit [DecidableEq V] in
theorem receipt_flip (G : Graph V) (r k : Nat) :
    sumBy G.vertices (fun x => if k ≤ G.degree x then received G r x else 0) =
    sumBy G.vertices (fun y => (highNeighbors G y k).length * weight G r y) := by
  let f (x y : V) : Nat := if k ≤ G.degree x ∧ G.adj x y = true then weight G r y else 0
  have eq1 (u : V) : (if k ≤ G.degree u then received G r u else 0) =
      sumBy G.vertices (f u) := by
    by_cases h : k ≤ G.degree u
    · simp only [h, if_true, received, Graph.neighbors, sumBy_filter, f, true_and, Graph.Adj]
    · simp only [h, if_false, f, false_and, sumBy_const, Nat.zero_mul]
  have eq2 (y : V) : sumBy G.vertices (fun u => f u y) =
      (highNeighbors G y k).length * weight G r y := by
    have hh : highNeighbors G y k = G.vertices.filter (fun u =>
        decide (k ≤ G.degree u ∧ G.adj u y = true)) := by
      unfold highNeighbors Graph.neighbors
      rw [List.filter_filter]
      apply congrArg (fun p => G.vertices.filter p)
      funext u
      rw [G.symmetric y u]
      by_cases h : k ≤ G.degree u <;> cases b : G.adj u y <;> simp [h,b,Graph.Adj]
    rw [hh]
    have he := sumBy_filter G.vertices (fun u => decide (k ≤ G.degree u ∧ G.adj u y = true))
      (fun _ => weight G r y)
    rw [sumBy_const, Nat.mul_comm] at he
    simpa [f] using he.symm
  rw [sumBy_congr (fun u _ => eq1 u), sumBy_flip]
  exact sumBy_congr (fun y _ => eq2 y)

omit [DecidableEq V] in
theorem payment_bound {r a : Nat} (hr : 1 ≤ r)
    (hmin : ∀ y ∈ G.vertices, r ≤ G.degree y)
    (few : ∀ y ∈ G.vertices, r+a ≤ G.degree y →
      (highNeighbors G y (2*r+a)).length ≤ r-1)
    {y : V} (hy : y ∈ G.vertices) :
    (highNeighbors G y (2*r+a)).length * weight G r y ≤ (r-1)*(2*r+a-1-G.degree y) := by
  by_cases h : r+a ≤ G.degree y
  · have hw : weight G r y ≤ 2*r+a-1-G.degree y := by unfold weight; omega
    exact Nat.mul_le_mul (few y hy h) hw
  · by_cases hw : 2*r-1 ≤ G.degree y
    · have e : weight G r y = 0 := by unfold weight; omega
      simp [e]
    · let d := G.degree y
      let e := d-r
      have hdy := hmin y hy
      have de : d = r+e := by dsimp [d,e]; omega
      have he : e ≤ r-1 := by dsimp [d,e]; omega
      have he' : e+(r-1-e) = r-1 := by omega
      have hdeg : (highNeighbors G y (2*r+a)).length ≤ d := by
        change _ ≤ G.degree y
        rw [G.degree_eq_length]
        exact List.length_filter_le _ _
      have hw' : weight G r y = r-1-e := by
        unfold weight
        change 2*r-1-d = r-1-e
        omega
      have hh := Nat.mul_le_mul_right (weight G r y) hdeg
      have hle : d * weight G r y ≤ r*(r-1) := by
        rw [de,hw']
        have hprod : r*(r-1) = r*e + r*(r-1-e) := by
          exact (congrArg (fun z => r*z) he').symm.trans (Nat.mul_add _ _ _)
        have hw'' : e*(r-1-e) ≤ e*r := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul, hprod, Nat.mul_comm r e]
        omega
      have hcap : r ≤ 2*r+a-1-d := by omega
      exact Nat.le_trans hh (Nat.le_trans hle (by
        rw [Nat.mul_comm r (r-1)]
        exact Nat.mul_le_mul_left _ hcap))

theorem free_excess {r : Nat} (hm : Maximum G c x ls) (hc : Proper G c)
    (hk : G.commonBound) (hx : x ∈ G.vertices)
    (mn : ∀ y ∈ G.vertices, r ≤ G.degree y) (ht : ls.length ≤ r-1)
    (hr : 1 ≤ r) (hq : 3 ≤ (free G c x ls).length) :
    sumBy (free G c x ls) (fun u => G.degree u-r) ≤ r-1 := by
  let us := free G c x ls
  let q := us.length
  have eqSum : sumBy us G.degree = r*q + sumBy us (fun u => G.degree u-r) := by
    have h : sumBy us G.degree = sumBy us (fun u => r+(G.degree u-r)) := by
      apply sumBy_congr
      intro u hu
      have h := mn u (Graph.neighbor_iff.mp (mem_free.mp hu).1).1
      omega
    rw [h,sumBy_add,sumBy_const]
  have hh := (local_bounds hm hc hk hx).1 hq
  change sumBy us G.degree ≤ ls.length*q+q+ls.length at hh
  rw [eqSum, ← Nat.succ_mul] at hh
  have hm' : ls.length.succ*q ≤ r*q := Nat.mul_le_mul_right q (by omega)
  change sumBy us (fun u => G.degree u-r) ≤ r-1
  omega

theorem two_free_degrees {r : Nat} (hm : Maximum G c x ls) (hc : Proper G c)
    (hk : G.commonBound) (hx : x ∈ G.vertices)
    (mn : ∀ y ∈ G.vertices, r ≤ G.degree y) (ht : ls.length ≤ r-1)
    (hr : 1 ≤ r) {u v : V} (hu : u ∈ free G c x ls) (hv : v ∈ free G c x ls) (hn : u ≠ v) :
    G.degree u + G.degree v ≤ 3*r := by
  let us := free G c x ls
  have hq : 2 ≤ us.length :=
    lengthSubset (by simp [List.nodup_cons,hn] : [u,v].Nodup)
      (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with e | e <;> subst w
          · exact hu
          · exact hv)
  by_cases h : 3 ≤ us.length
  · have hh := free_excess hm hc hk hx mn ht hr h
    have h2 := sumBy_two_le (fun u => G.degree u-r) hu hv hn
    dsimp only at h2
    have hu' := mn u (Graph.neighbor_iff.mp (mem_free.mp hu).1).1
    have hv' := mn v (Graph.neighbor_iff.mp (mem_free.mp hv).1).1
    omega
  · have he : us.length = 2 := by omega
    have hh := (local_bounds hm hc hk hx).2 he
    have h2 := sumBy_two_le G.degree hu hv hn
    omega

end Spider
