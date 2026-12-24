namespace MyTree

variable {α : Type}

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

variable {α : Type}

def size : Tree α → Nat
  | .leaf => 0
  | .node l _ r => size l + 1 + size r -- recursive function

def mirror : Tree α → Tree α
  | .leaf => .leaf
  | .node l x r => .node (mirror r) x (mirror l)

theorem size_mirror (t : Tree α) : size (mirror t) = size t := by
  induction t with
  | leaf => simp [mirror] -- reduces to size (leaf) = size (leaf); 'simp' reduces automatically
  | node l x r ihl ihr => simp [mirror, size, ihr, ihl]; omega
  -- using 'omega' reduces all the annoying commutative/associative rewrites, I will be using this!

theorem size_mirror_claude (t : Tree α) : size (mirror t) = size t := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>
    simp only [mirror, size]
    rw [ihl, ihr]
    omega

end MyTree

#print axioms MyTree.size_mirror
