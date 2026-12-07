import SpiderTheorem

namespace Spider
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
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,ih j,rfl⟩)

theorem directions_nodup (n : Nat) : (directions n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, nodupMapOn ih (fun _ _ _ _ h => Fin.succ_inj.mp h)⟩
    intro h
    obtain ⟨i,_,he⟩ := List.mem_map.mp h
    have hh := congrArg Fin.val he
    simp at hh

def enabled (n m : Nat) : List (Fin n) :=
  (directions n).filter (fun i => decide (i.val < m))

theorem mem_enabled {n m : Nat} {i : Fin n} :
    i ∈ enabled n m ↔ i.val < m := by
  simp [enabled, mem_directions]

theorem enabled_nodup (n m : Nat) : (enabled n m).Nodup :=
  nodupFilter (directions_nodup n)

theorem enabled_length (n m : Nat) : (enabled n m).length = min n m := by
  induction n generalizing m with
  | zero => simp [enabled, directions]
  | succ n ih =>
    cases m with
    | zero =>
      simp [enabled]
    | succ m =>
      unfold enabled
      simp only [directions, List.filter_cons, Fin.val_zero, Nat.zero_lt_succ,
        if_true, List.length_cons, List.filter_map, List.length_map,
        Function.comp_def, Fin.val_succ, Nat.succ_lt_succ_iff]
      simp
      change (enabled n m).length + 1 = min (n+1) (m+1)
      rw [ih]
      omega

def prepend {n : Nat} (b : Bool) (x : Word n) : Word (n+1) :=
  Fin.cases b x

def tail {n : Nat} (x : Word (n+1)) : Word n := fun i => x i.succ

theorem head_prepend {n : Nat} (b : Bool) (x : Word n) :
    prepend b x 0 = b := by simp [prepend]

theorem tail_prepend {n : Nat} (b : Bool) (x : Word n) :
    tail (prepend b x) = x := by
  funext i
  simp [tail, prepend]

theorem prepend_eta {n : Nat} (x : Word (n+1)) :
    prepend (x 0) (tail x) = x := by
  funext i
  refine Fin.cases (i := i) ?_ (fun j => ?_)
  · simp [prepend]
  · simp [prepend, tail]

def words : (n : Nat) → List (Word n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (words n).map (prepend false) ++ (words n).map (prepend true)

theorem mem_words {n : Nat} (x : Word n) : x ∈ words n := by
  induction n with
  | zero =>
    have e : x = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    rw [e]
    exact List.mem_cons_self _ _
  | succ n ih =>
    have hh := ih (tail x)
    have h := prepend_eta x
    cases hb : x 0 with
    | false =>
      rw [hb] at h
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨tail x,hh,h⟩))
    | true =>
      rw [hb] at h
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨tail x,hh,h⟩))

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

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

def flip {n : Nat} (i : Fin n) (x : Word n) : Word n :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem flip_at {n : Nat} (i : Fin n) (x : Word n) :
    flip i x i = !(x i) := by simp [flip]

theorem flip_other {n : Nat} {i j : Fin n} (h : j ≠ i) (x : Word n) :
    flip i x j = x j := by simp [flip,h]

theorem flip_involutive {n : Nat} (i : Fin n) (x : Word n) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem flip_diff {n : Nat} (i : Fin n) (x : Word n) : flip i x i ≠ x i := by
  rw [flip_at]
  cases x i <;> decide

theorem flip_ne {n : Nat} (i : Fin n) (x : Word n) : flip i x ≠ x :=
  fun h => flip_diff i x (congrFun h i)

theorem flip_index_inj {n : Nat} {i j : Fin n} {x : Word n}
    (h : flip i x = flip j x) : i = j := by
  by_cases eq : i = j
  · exact eq
  · have hh := congrFun h i
    rw [flip_other eq] at hh
    exact False.elim (flip_diff i x hh)

theorem double_diff_left {n : Nat} {i j : Fin n} (h : i ≠ j) (x : Word n) :
    flip j (flip i x) i ≠ x i := by
  rw [flip_other h]
  exact flip_diff i x

theorem double_diff_right {n : Nat} {i j : Fin n} (h : i ≠ j) (x : Word n) :
    flip j (flip i x) j ≠ x j := by
  rw [flip_at, flip_other (Ne.symm h)]
  cases x j <;> decide

theorem double_same_outside {n : Nat} {i j l : Fin n} (hi : l ≠ i) (hj : l ≠ j)
    (x : Word n) : flip j (flip i x) l = x l := by
  rw [flip_other hj, flip_other hi]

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
  simp [adjacent, List.any_eq_true, mem_enabled, sameBits_iff]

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

end Cube
end Spider
