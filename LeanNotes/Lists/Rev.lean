namespace MyList

variable {α : Type}

def rev : List α → List α
  | []      => []
  | x :: xs => rev xs ++ [x]

-- rev (rev xs ++ [x]) = x :: xs → need a helper lemma to prove rev_rev
theorem rev_append (xs ys: List α) : rev (xs ++ ys) = rev (ys) ++ rev (xs) := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih => simp [rev, ih]

theorem rev_rev (xs: List α) : rev (rev xs) = xs := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih => simp [rev, rev_append, ih]

/- Claude's version: -/
theorem rev_append_claude (xs ys : List α) :
    rev (xs ++ ys) = rev ys ++ rev xs := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih => simp [rev, ih]

theorem rev_rev_claude (xs : List α) : rev (rev xs) = xs := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih => simp [rev, rev_append, ih]

end MyList

#print axioms MyList.rev_append
#print axioms MyList.rev_rev
