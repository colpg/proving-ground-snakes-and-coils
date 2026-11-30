import Snake.Statements
import Proofs.bridge_coil

/-! The cycle 0, 1, 3, 7, 6, 4 in the 3-cube passes the goal's check, so `bridge_coil` gives a coil of length 6. -/

theorem Snake.small_coil : Snake.small_coil.Statement :=
  Snake.bridge_coil 3 [0, 1, 3, 7, 6, 4] (by decide) 6 (by decide)
