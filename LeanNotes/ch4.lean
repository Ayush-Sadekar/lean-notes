example (α : Type) (p q : α → Prop) : (∀ x : α, p x ∧ q x) → (∀ x : α, q x) :=
  fun h:∀ x : α, p x ∧ q x => fun t:α => (h t).right
-- exercising my ability to understand how the ∀ works
-- when a prop/some statement is dependent on a specific type, it becomes ∀ x:α, prop; which can also just be p→q where q depends on p's type

-- trying out calculational proof. Very much reminds me of the interface for NNG
variable (a b c d e : Nat)
theorem T
    (h1 : a = b)
    (h2 : b = c + 1)
    (h3 : c = d)
    (h4 : e = 1 + d) :
    a = e :=
    calc
      a = e := by rw [h1, h2, h3, Nat.add_comm, h4] -- feels like doing a trig proof ugh
      -- make sure to write 'by' before using 'rw'

variable (x y : Nat)

example : (x + y) * (x + y) = x * x + y * x + x * y + y * y :=
  calc
    _ = x * x + y * x + x * y + y * y := by rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, ←Nat.add_assoc]
-- so when I start with a 'by rw' clause, it sets up the goal/hypothesis/whatever! So the InfoView is the exact same as the NNG interface

variable (α : Type) (p q : α → Prop)

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  Exists.elim h
    fun w => fun hw => ⟨w, hw.right, hw.left⟩ -- idk why this specific format but ok
    -- these two lambda funcs are unfolding the 'h' input

-- Ch4 exercises
-- ∀ (universal quantifier) practice
variable (α : Type) (p q : α → Prop)

example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  Iff.intro
    (fun h:∀ x:α, p x ∧ q x => And.intro (fun a => (h a).left) (fun a => (h a).right))
    (fun h: (∀ x, p x) ∧ (∀ x, q x) => fun a => And.intro (h.left a) (h.right a))
-- didn't know I could introduce lambdas within the "And.intro"

example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
  fun h => fun hp => fun a => h a (hp a)

example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
  fun h => Or.elim h
    (fun hp => fun a => Or.inl (hp a))
    (fun hq => fun a => Or.inr (hq a))
/- this only works one way, because if you tried proving the other side,
you can't prove that either case works for ALL values of x. -/

-- #2
open Classical
variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : α → ((∀ x : α, r) ↔ r) :=
  fun a => Iff.intro
    (fun h => h a) -- for this one, we have a:α because we know 'r' holds for any a:α
    (fun hr => fun _ => hr) -- here, r doesn't depend on any element of type α. that's why we don't need it in the proof

example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r :=
  Iff.intro
    (Or.elim (em r)
      (fun hr => fun h => Or.inr hr) -- because I did the exclusive middle first, I had to reintroduce the 'h' twice, which is the 'original input' that I usually deal with on these proofs
      (fun hnr => fun h => Or.inl (fun a => Or.elim (h a) (fun hp => hp) (fun hr => absurd hr hnr)))
    )
    (fun h => Or.elim h (fun hp => fun a => Or.inl (hp a)) (fun hr => fun a => Or.inr hr))

-- proving this was pretty easy
example : (∀ x, r → p x) ↔ (r → ∀ x, p x) :=
  Iff.intro
    (fun h => fun hr => fun a => (h a) hr)
    (fun h => fun a => fun hr => (h hr) a)

variable (men : Type) (barber : men)
variable (shaves : men → men → Prop)

example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
  sorry
