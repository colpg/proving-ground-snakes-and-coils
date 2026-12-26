import LeapsInBounds.Statements.SnakeInTheBox
import Snake.Defs

/-!
# One named statement per problem

Written by the maintainer's generator. Every statement uses `LowerBound` or `CoilLowerBound` of the registry Leaps in
Bounds, whose file is copied unchanged into `LeapsInBounds/Statements/`. The two bridges also use this goal's own
check, `Snake.okSnake` and `Snake.okCoil`.
-/

/-- A list of numbers that passes this goal's check for snakes in the n-cube is a snake in the registry's sense, of length one less than its number of entries, so the longest snake in the n-cube is at least that long. -/
abbrev Snake.bridge_snake.Statement : Prop :=
  ∀ (n : Nat) (vs : List Nat), Snake.okSnake n vs = true →
    ∀ L, L + 1 ≤ vs.length → LeapsInBounds.SnakeInTheBox.LowerBound n L

/-- A list of numbers that passes this goal's check for coils in the n-cube is a coil in the registry's sense, of length its number of entries, so the longest coil in the n-cube is at least that long. -/
abbrev Snake.bridge_coil.Statement : Prop :=
  ∀ (n : Nat) (vs : List Nat), Snake.okCoil n vs = true →
    ∀ L, L ≤ vs.length → LeapsInBounds.SnakeInTheBox.CoilLowerBound n L

/-- Some snake in the 3-dimensional cube has length at least 4. The path through the vertices 0, 1, 3, 7, 6 is one. -/
abbrev Snake.small_snake.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 3 4

/-- Some coil in the 3-dimensional cube has length at least 6. The cycle through the vertices 0, 1, 3, 7, 6, 4 is one. -/
abbrev Snake.small_coil.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 3 6

/-- Some snake in the 9-dimensional cube has length at least 192. The longest one known has length 191. -/
abbrev Snake.snake_9_gt_191.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 9 192

/-- Some snake in the 10-dimensional cube has length at least 380. The longest one known has length 379. -/
abbrev Snake.snake_10_gt_379.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 10 380

/-- Some snake in the 11-dimensional cube has length at least 751. The longest one known has length 750. -/
abbrev Snake.snake_11_gt_750.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 11 751

/-- Some snake in the 12-dimensional cube has length at least 1481. The longest one known has length 1480. -/
abbrev Snake.snake_12_gt_1480.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 12 1481

/-- Some snake in the 13-dimensional cube has length at least 2947. The longest one known has length 2946. -/
abbrev Snake.snake_13_gt_2946.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 13 2947

/-- Some coil in the 9-dimensional cube has length at least 193. The longest one known has length 192. -/
abbrev Snake.coil_9_gt_192.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 9 193

/-- Some coil in the 10-dimensional cube has length at least 375. The longest one known has length 374. -/
abbrev Snake.coil_10_gt_374.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 10 375

/-- Some coil in the 11-dimensional cube has length at least 741. The longest one known has length 740. -/
abbrev Snake.coil_11_gt_740.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 11 741

/-- Some coil in the 12-dimensional cube has length at least 1469. The longest one known has length 1468. -/
abbrev Snake.coil_12_gt_1468.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 12 1469

/-- Some coil in the 13-dimensional cube has length at least 2933. The longest one known has length 2932. -/
abbrev Snake.coil_13_gt_2932.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 13 2933

/-- Some snake in the 13-dimensional cube has length at least 2951. The longest one known has length 2950. -/
abbrev Snake.snake_13_gt_2950.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 13 2951

/-- Some snake in the 12-dimensional cube has length at least 1497. The longest one known has length 1496. -/
abbrev Snake.snake_12_gt_1496.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 12 1497

/-- Some snake in the 13-dimensional cube has length at least 2987. The longest one known has length 2986. -/
abbrev Snake.snake_13_gt_2986.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.LowerBound 13 2987

/-- Some coil in the 12-dimensional cube has length at least 1481. The longest one known has length 1480. -/
abbrev Snake.coil_12_gt_1480.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 12 1481

/-- Some coil in the 13-dimensional cube has length at least 2957. The longest one known has length 2956. -/
abbrev Snake.coil_13_gt_2956.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 13 2957

/-- Some coil in the 12-dimensional cube has length at least 1485. The longest one known has length 1484. -/
abbrev Snake.coil_12_gt_1484.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 12 1485

/-- Some coil in the 13-dimensional cube has length at least 2973. The longest one known has length 2972. -/
abbrev Snake.coil_13_gt_2972.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 13 2973

/-- Some coil in the 11-dimensional cube has length at least 745. The longest one known has length 744. -/
abbrev Snake.coil_11_gt_744.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 11 745

/-- Some coil in the 12-dimensional cube has length at least 1489. The longest one known has length 1488. -/
abbrev Snake.coil_12_gt_1488.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 12 1489

/-- Some coil in the 13-dimensional cube has length at least 2977. The longest one known has length 2976. -/
abbrev Snake.coil_13_gt_2976.Statement : Prop :=
  LeapsInBounds.SnakeInTheBox.CoilLowerBound 13 2977

/-- In every dimension and for every even number L, a coil of length at least L + 1 gives a snake of length at least L. -/
abbrev Snake.coil_peel_even.Statement : Prop :=
  ∀ n L : ℕ, L % 2 = 0 →
    LeapsInBounds.SnakeInTheBox.CoilLowerBound n (L+1) →
    LeapsInBounds.SnakeInTheBox.LowerBound n L
