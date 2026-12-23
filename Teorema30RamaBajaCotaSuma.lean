import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic

namespace CuadradosMagicos3x3

private theorem abs_le_de_divisibilidad {m n : ℤ} (h : m ∣ n) (hn : n ≠ 0) :
    |m| ≤ |n| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero h hn)

/-- Teorema #30 del Índice Maestro de MILO (`rama_baja_cota_suma`,
    `FORMAL/CotasRamaBaja.lean`, líneas 18–22, N1–N2 / Base). -/
theorem rama_baja_cota_suma (R f R1 M S : ℤ)
    (h_M : R + f * R1 = 2 * M) (h_M_ne : M ≠ 0) (h_dvd : S ∣ M) :
    2 * |S| ≤ |R + f * R1| := by
  rw [h_M, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_le_de_divisibilidad h_dvd h_M_ne) (by decide)

#print axioms rama_baja_cota_suma

end CuadradosMagicos3x3
