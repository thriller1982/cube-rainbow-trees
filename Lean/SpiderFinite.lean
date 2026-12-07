module

public import Init

@[expose] public section

namespace Spider
namespace Finite

universe u v
variable {A : Type u} {B : Type v}

theorem nodupFilter {p : A → Bool} {xs : List A} (h : xs.Nodup) :
    (xs.filter p).Nodup :=
  List.Nodup.sublist (List.filter_sublist) h

theorem pairwiseOfMembers {R : A → A → Prop} (symm : ∀ {x y}, R x y → R y x)
    {xs : List A} (h : xs.Pairwise R) {x y : A} (hx : x ∈ xs) (hy : y ∈ xs)
    (hne : x ≠ y) : R x y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with ex | ex
    · subst x
      rcases List.mem_cons.mp hy with ey | ey
      · exact False.elim (hne ey.symm)
      · exact ha y ey
    · rcases List.mem_cons.mp hy with ey | ey
      · subst y
        exact symm (ha x ex)
      · exact ih htail ex ey

theorem nodupMapOn {f : A → B} {xs : List A} (h : xs.Nodup)
    (inject : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y, hy, hey⟩ := List.mem_map.mp hm
      have : y = x := inject y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hey
      exact hx (this ▸ hy)
    · exact ih hxs (fun y hy z hz => inject y (List.mem_cons_of_mem _ hy) z
        (List.mem_cons_of_mem _ hz))

theorem lengthSubset [DecidableEq A] {xs ys : List A} (hx : xs.Nodup)
    (h : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hx
    have hm : x ∈ ys := h List.mem_cons_self
    have hs : xs ⊆ ys.erase x := by
      intro y hy
      have hyx : y ≠ x := fun e => hn (e ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (h (List.mem_cons_of_mem _ hy))
    have hb := ih hd hs
    rw [List.length_erase_of_mem hm] at hb
    have hp : 0 < ys.length := by
      cases ys with
      | nil => simp at hm
      | cons => simp
    simp only [List.length_cons]
    omega

theorem lengthInj [DecidableEq B] {xs : List A} {ys : List B} (hx : xs.Nodup)
    (f : A → B) (hf : ∀ x ∈ xs, f x ∈ ys)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ ys.length := by
  have hh : xs.map f ⊆ ys := by
    intro b hb
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hb
    exact e ▸ hf a ha
  have h := lengthSubset (nodupMapOn hx hi) hh
  simpa only [List.length_map] using h

def sumBy (xs : List A) (f : A → Nat) : Nat := (xs.map f).sum

@[simp] theorem sumBy_nil (f : A → Nat) : sumBy [] f = 0 := rfl
@[simp] theorem sumBy_cons (x : A) (xs : List A) (f : A → Nat) :
    sumBy (x :: xs) f = f x + sumBy xs f := rfl

theorem sumBy_add (xs : List A) (f g : A → Nat) :
    sumBy xs (fun x => f x + g x) = sumBy xs f + sumBy xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumBy_cons, ih]; omega

theorem sumBy_const (xs : List A) (n : Nat) :
    sumBy xs (fun _ => n) = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumBy_cons, List.length_cons, Nat.mul_succ, ih]; omega

theorem sumBy_le {xs : List A} {f g : A → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumBy xs f ≤ sumBy xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sumBy_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumBy_congr {xs : List A} {f g : A → Nat}
    (h : ∀ x ∈ xs, f x = g x) : sumBy xs f = sumBy xs g :=
  Nat.le_antisymm (sumBy_le (fun x hx => Nat.le_of_eq (h x hx)))
    (sumBy_le (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem sumBy_mul (xs : List A) (f : A → Nat) (k : Nat) :
    sumBy xs (fun x => k * f x) = k * sumBy xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumBy_cons, ih, Nat.mul_add]

theorem sumBy_flip (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumBy xs (fun x => sumBy ys (f x)) =
    sumBy ys (fun y => sumBy xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [sumBy_nil]; rw [sumBy_const]; simp
  | cons x xs ih =>
    simp only [sumBy_cons, sumBy_add]
    rw [ih]

def bit (p : Bool) : Nat := if p then 1 else 0

theorem countP_sumBy (p : A → Bool) (xs : List A) :
    xs.countP p = sumBy xs (fun x => bit (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, sumBy_cons, ih]
    cases p x <;> simp [bit, Nat.add_comm]

theorem countPErase [DecidableEq A] {xs : List A} {x : A} (hx : x ∈ xs)
    (p : A → Bool) : xs.countP p = (xs.erase x).countP p + bit (p x) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp only [List.erase_cons_head, List.countP_cons]
      cases p x <;> rfl
    · have h' : ¬ (y == x) = true := by simpa using h
      rw [List.erase_cons_tail h', List.countP_cons, List.countP_cons]
      rw [ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))]
      omega

end Finite
end Spider
