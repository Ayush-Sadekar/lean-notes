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
