/-!
# A path in the cube as a list of numbers, and a check that a machine can run

The registry Leaps in Bounds states the snake-in-the-box problem with Mathlib: a snake of length
`L` in the `n`-dimensional cube is a family of `L + 1` different vertices, two of which differ in
exactly one coordinate exactly when they are next to each other in the family. A coil is the same
around a cycle. Every problem of this goal is stated with the registry's predicates, and with
nothing of this file.

This file gives a way to write a snake or a coil down and a check of it that Lean's kernel can
evaluate. The problems `bridge_snake` and `bridge_coil` say that a list which passes the check is a
snake or a coil in the registry's sense. Until somebody has proved them, nothing rests on this file.

The conventions:

* **A vertex of the `n`-cube is a number below `2 ^ n`**: coordinate `i` is bit `i` of the number.
* **A snake or a coil is the list of its vertices in order.** A snake of length `L` has `L + 1`
  entries. A coil of length `L` has `L` entries, and its last entry is next to its first.
* **A set of vertices is one number**: vertex `v` is in the set when bit `v` of the number is set.
* **A list passes as a snake** (`okSnake`) when its entries are different vertices of the cube,
  when each entry differs from the next in exactly one coordinate, when the first and the last
  entry have at most one neighbour among the entries, and every entry has at most two.
* **A list passes as a coil** (`okCoil`) when its entries are different vertices of the cube, at
  least three of them, when each differs from the next in exactly one coordinate and the last from
  the first, and every entry has at most two neighbours among the entries.

Why "at most" is enough: an entry in the middle of a snake has the entry before it and the entry
after it as neighbours, and these are different. If it has at most two neighbours among the
entries, it has no third, and that is what "no shortcut" means.

Nothing here needs Mathlib.
-/

namespace Snake

/-- Puts vertex `v` into the set `m`. `none` when `v` is no vertex of the `n`-cube, or is in the
set already, or something went wrong before. -/
def add (n : Nat) (m : Option Nat) (v : Nat) : Option Nat :=
  match m with
  | none => none
  | some m => if v < 2 ^ n && !m.testBit v then some (m ||| 1 <<< v) else none

/-- The entries of a list as a set. `none` when an entry is no vertex of the `n`-cube or comes
twice. -/
def maskOf (n : Nat) (vs : List Nat) : Option Nat := vs.foldl (add n) (some 0)

/-- `a` and `b` differ in exactly one of the coordinates below `n`. -/
def step (n a b : Nat) : Bool := (List.range n).any fun i => a ^^^ b == 1 <<< i

/-- Each entry is one step from the next. -/
def chain (n : Nat) : List Nat → Bool
  | a :: b :: rest => step n a b && chain n (b :: rest)
  | _ => true

/-- How many of the `n` neighbours of vertex `v` are in the set `m`. -/
def near (n m v : Nat) : Nat := ((List.range n).filter fun i => m.testBit (v ^^^ 1 <<< i)).length

/-- The list is a snake in the `n`-cube, of length one less than its number of entries. -/
def okSnake (n : Nat) (vs : List Nat) : Bool :=
  match maskOf n vs with
  | none => false
  | some m =>
    decide (2 ≤ vs.length) && chain n vs
      && decide (near n m (vs.headD 0) ≤ 1) && decide (near n m (vs.getLastD 0) ≤ 1)
      && vs.all fun v => decide (near n m v ≤ 2)

/-- The list is a coil in the `n`-cube, of length its number of entries. -/
def okCoil (n : Nat) (vs : List Nat) : Bool :=
  match maskOf n vs with
  | none => false
  | some m =>
    decide (3 ≤ vs.length) && chain n vs && step n (vs.getLastD 0) (vs.headD 0)
      && vs.all fun v => decide (near n m v ≤ 2)

-- The conventions above, each checked.
-- A set as a number: {0, 1, 3} is 1 + 2 + 8.
example : maskOf 2 [0, 1, 3] = some 11 := by decide
-- An entry twice, and an entry that is no vertex of the square.
example : maskOf 2 [0, 1, 0] = none := by decide
example : maskOf 2 [0, 4] = none := by decide
-- One step: 5 and 7 differ in coordinate 1 only. 5 and 6 differ in two. 1 and 9 differ in
-- coordinate 3, which the 3-cube does not have.
example : step 3 5 7 = true := by decide
example : step 3 5 6 = false := by decide
example : step 3 1 9 = false := by decide
example : step 4 1 9 = true := by decide
-- The square: 0 - 1 - 3 is a snake of length 2, and no snake there is longer, because the fourth
-- vertex 2 is next to both ends.
example : okSnake 2 [0, 1, 3] = true := by decide
example : okSnake 2 [0, 1, 3, 2] = false := by decide
-- In the 3-cube 0 - 1 - 3 - 7 - 6 is a snake of length 4.
example : okSnake 3 [0, 1, 3, 7, 6] = true := by decide
-- 0 - 1 - 3 - 2 - 6 is a path, and 2 is next to 0: a shortcut, so it is no snake.
example : okSnake 3 [0, 1, 3, 2, 6] = false := by decide
-- A jump of two coordinates in the middle.
example : okSnake 3 [0, 1, 7, 6] = false := by decide
-- One vertex alone is not offered as a snake here.
example : okSnake 3 [0] = false := by decide
-- The same snake is no coil: its last entry is not next to its first.
example : okCoil 3 [0, 1, 3, 7, 6] = false := by decide
-- The coil of length 6 in the 3-cube, and the square as the coil of length 4.
example : okCoil 3 [0, 1, 3, 7, 6, 4] = true := by decide
example : okCoil 2 [0, 1, 3, 2] = true := by decide
-- A cycle through all eight vertices of the 3-cube has shortcuts.
example : okCoil 3 [0, 1, 3, 2, 6, 7, 5, 4] = false := by decide
-- A coil is no snake: its two ends are next to each other.
example : okSnake 3 [0, 1, 3, 7, 6, 4] = false := by decide

end Snake
