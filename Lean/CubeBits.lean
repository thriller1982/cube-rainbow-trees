module

public import SpiderTheorem

@[expose] public section

namespace Spider
namespace Cube
open Finite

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
        List.filter_map,
        Function.comp_def, Fin.val_succ, Nat.succ_lt_succ_iff]
      simp
      simpa only [enabled] using ih m

theorem prepend_eta {n : Nat} (x : Word (n+1)) :
    prepend (x 0) (tail x) = x := by
  funext i
  refine Fin.cases (i := i) ?_ (fun j => ?_)
  · simp [prepend]
  · simp [prepend, tail]

theorem mem_words {n : Nat} (x : Word n) : x ∈ words n := by
  induction n with
  | zero =>
    have e : x = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    rw [e]
    exact List.mem_cons_self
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

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem flip_other {n : Nat} {i j : Fin n} (h : j ≠ i) (x : Word n) :
    flip i x j = x j := by simp [flip,h]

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

end Cube
end Spider
