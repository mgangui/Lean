theorem x_neg_smaller_than_y_pos (x y : Int) (hx : x < 0) (hy : 0 < y) : x < y := by
  let z : Int := 0

  -- x < 0 -> x < z (pues z = 0)
  have hxz : x < z := hx

  -- y > 0 -> y > z (pues z = 0)
  have hzy : z < y := hy

  -- por transitividad: x < y
  exact Int.lt_trans hxz hzy
