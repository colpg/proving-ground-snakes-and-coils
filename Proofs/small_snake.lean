import Snake.Statements
import Proofs.bridge_snake

/-! The path 0, 1, 3, 7, 6 in the 3-cube passes the goal's check, so `bridge_snake` gives a snake of length 4. -/

theorem Snake.small_snake : Snake.small_snake.Statement :=
  Snake.bridge_snake 3 [0, 1, 3, 7, 6] (by decide) 4 (by decide)
