/-!
# Sum of a list and append

Defines `MyList.sum` on `List Nat` and proves `sum (xs ++ ys) = sum xs + sum ys`
by induction on `xs`.
-/
namespace MyList
/- recursive sum function that sums up elements in a list-/
/- aka sum of a list of natural numbers -/
def sum : List Nat → Nat
  | []      => 0
  | x :: xs => x + sum xs

-- Sanity checks on concrete lists
example : sum [] = 0 := by decide
example : sum [1, 2, 3] = 6 := by decide

/-Theorem + what it should prove: -/
/- The sum of an appended list is the sum of the parts -/
theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => -- first case: xs is an empty list
    rw [List.nil_append]
    rw [sum, Nat.zero_add] -- no need for 'rfl' because Lean is automatically doing that alr
  | cons x xs ih => -- second case: there is at least one element in the list (hence the 'x' at the beginning representing a term)
    simp [sum]
    rw [ih]
    rw [Nat.add_assoc]

/- Claude's version: -/
theorem sum_append_claude (xs ys : List Nat) :
    sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

end MyList

#print axioms MyList.sum_append
