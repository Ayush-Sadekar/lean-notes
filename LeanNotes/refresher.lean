variable (p q r : Prop)
example (h : p ∨ q) : q ∨ p :=
  Or.elim h
    (
      fun hp:p => Or.intro_right q hp
    )
    (
      fun hq:q => Or.intro_left p hq
    )

-- more clean and efficient, I am understanding how these things are unfolding
example : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (fun hpq => And.intro hpq.right hpq.left)
    (fun hqp => And.intro hqp.right hqp.left)

-- I'm tuff with it RAHH
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  Iff.intro
    (fun h : (p ∧ q) ∧ r => And.intro h.left.left (And.intro h.left.right h.right))
    (fun h : p ∧ (q ∧ r) => And.intro (And.intro h.left h.right.left) h.right.right)

-- for these, remember to use Or.elim to break apart and deal with each prop separated by the ∨
example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  Iff.intro
    (fun h : (p ∨ q) ∨ r => Or.elim h
      (fun hpq : (p ∨ q) => Or.elim hpq
        (fun hp:p => Or.inl hp)
        (fun hq:q => Or.inr (Or.inl hq))
      )
      (fun hr:r => Or.inr (Or.inr hr))
    )
    (fun h : p ∨ (q ∨ r) => Or.elim h
      (fun hp:p => Or.inl (Or.inl hp))
      (fun hqr: (q ∨ r) => Or.elim hqr (fun hq:q => Or.inl (Or.inr hq)) (fun hr:r => Or.inr hr))
    )

example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    (fun h: p ∧ (q ∨ r) =>
      Or.elim h.right
        (fun hq:q => Or.inl (And.intro h.left hq))
        (fun hr:r => Or.inr (And.intro h.left hr))

    )
    (fun h: (p ∧ q) ∨ (p ∧ r) => Or.elim h
      (fun hpq: p ∧ q => And.intro hpq.left (Or.inl hpq.right))
      (fun hpr: p ∧ r => And.intro hpr.left (Or.inr hpr.right))
    )

example : (p → (q → r)) ↔ (p ∧ q → r) :=
  Iff.intro
    (fun h: p → (q → r) => fun hpq => h hpq.left hpq.right)
    (fun h: p ∧ q → r => fun hp:p => fun hq:q => h (And.intro hp hq) )

example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) :=
  Iff.intro
    (fun h: (p ∨ q) → r => And.intro
      (fun hp:p => h (Or.inl hp))
      (fun hq:q => h (Or.inr hq))
    )
    (fun h: (p → r) ∧ (q → r) =>
      fun hpq: p ∨ q => Or.elim hpq
        (fun hp:p => h.left hp)
        (fun hq:q => h.right hq)
    )


-- whenever I see negations, rewrite as if prop → false
example : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (fun h: (p ∨ q) → False => And.intro
      (fun hp:p => h (Or.inl hp))
      (fun hq:q => h (Or.inr hq))
    )
    (fun h: (p → False) ∧ (q → False) => fun hpq => Or.elim hpq
      (fun hp:p => h.left hp)
      (fun hq:q => h.right hq)
    )

-- always start cases with that left-most assumption
example : (p → q) → (¬q → ¬p) :=
-- (p → q) → ((q -> false) -> (p->false))
  fun h => fun hq => fun hp => hq (h hp)
