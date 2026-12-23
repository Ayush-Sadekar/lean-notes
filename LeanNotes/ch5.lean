theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  by apply And.intro
     exact hp
     apply And.intro
     exact hq
     exact hp -- using apply and exact instead of the old ways
-- using 'apply' gives us 'tactic states' (or cases) so we can see what goals are left to prove

-- you can also specify which case you're doing first
theorem testCases (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case right => -- right case first, which is q ∧ p
    apply And.intro
    case left => exact hq
    case right => exact hp
  case left => exact hp

example (α : Type) : ∀ x : α, x = x := by
  intro x
  exact Eq.refl x

example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  repeat assumption


-- SPLIT: most important tactic for software, because it deals with how to split on if/else cases
-- if either of the params are equal to 5, then return the value of the second param (y)
-- if none of the params == 5, then return 1
def f (x y z : Nat) : Nat :=
  match x, y, z with
  | 5, _, _ => y
  | _, 5, _ => y
  | _, _, 5 => y
  | _, _, _ => 1

example (x y z : Nat) : x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w → f x y w = 1 := by
  intros
  simp [f]
  split
  . contradiction -- if x == 5, but we know that's not true by assumption
  . contradiction -- if y == 5, but we know that's not true by assumption
  . contradiction -- if w == 5, but we know that's not true bc z == w and z ≠ 5
  . rfl -- for anything else, the output is one, which is what we're trying to prove. 1 == 1; use rfl tactic
