import Snake.Statements

theorem ProvingGround.Cuts.snake_nine_by_coil
    (h1 : Snake.coil_9_gt_192.Statement) (h2 : Snake.coil_peel_even.Statement) :
    Snake.snake_9_gt_191.Statement :=
  h2 9 192 (by decide) h1
