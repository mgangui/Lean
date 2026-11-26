import Mathlib

-- ℕ → ℤ : even n ↦ n/2, odd n ↦ -(n+1)/2
def f (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

-- ℤ → ℕ : z ≥ 0 ↦ 2z, z < 0 ↦ 2|z| - 1
def g (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * z.natAbs - 1

theorem g_f (n : ℕ) : g (f n) = n := by
  unfold f g
  split_ifs <;> omega

theorem f_g (z : ℤ) : f (g z) = z := by
  unfold f g
  split_ifs <;> omega

theorem N_equiv_Z : Nonempty (ℕ ≃ ℤ) :=
  ⟨{ toFun := f, invFun := g, left_inv := g_f, right_inv := f_g }⟩
