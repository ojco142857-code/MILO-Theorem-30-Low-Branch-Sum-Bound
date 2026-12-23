import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Teorema30RamaBajaCotaSuma

namespace MILO.Teorema30Verificado

/-- Motor 1: Criterio exacto de igualdad y salto arquimediano en múltiplos propios.
    Si R + f * R1 = 2 * M con M ≠ 0 y S ∣ M, entonces:
    (a) 2 * |S| = |R + f * R1| ↔ |S| = |M|;
    (b) si |S| < |M| (múltiplo propio), entonces 4 * |S| ≤ |R + f * R1|. -/
theorem cota_suma_igualdad_y_salto_30 (R f R1 M S : ℤ)
    (h_M : R + f * R1 = 2 * M) (h_M_ne : M ≠ 0) (h_dvd : S ∣ M) :
    (2 * |S| = |R + f * R1| ↔ |S| = |M|) ∧
    (|S| < |M| → 4 * |S| ≤ |R + f * R1|) := by
  have h2M : |R + f * R1| = 2 * |M| := by
    rw [h_M, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
  constructor
  · rw [h2M]; omega
  · intro hlt
    obtain ⟨k, hk⟩ := h_dvd
    have hk_ne : k ≠ 0 := fun h => h_M_ne (by rw [hk, h, mul_zero])
    have habs : |M| = |S| * |k| := by rw [hk, abs_mul]
    have hk_ge2 : 2 ≤ |k| := by
      have hk_pos : 1 ≤ |k| := by
        have := abs_pos.mpr hk_ne; omega
      by_contra h1
      have hkeq : |k| = 1 := by omega
      rw [hkeq, mul_one] at habs
      omega
    have hS0 : 0 ≤ |S| := abs_nonneg S
    have h2S : 2 * |S| ≤ |M| := by
      rw [habs]
      nlinarith
    omega

/-- Motor 2: Acoplamiento con la desigualdad triangular sobre R + f * R1 y la cota |R| < P. -/
theorem cota_suma_triangulo_y_norma_30 (R f R1 M S P : ℤ)
    (h_M : R + f * R1 = 2 * M) (h_M_ne : M ≠ 0) (h_dvd : S ∣ M) (h_R_lt : |R| < P) :
    2 * |S| ≤ |R| + |f| * |R1| ∧ 2 * |S| < P + |f| * |R1| := by
  have hbase := CuadradosMagicos3x3.rama_baja_cota_suma R f R1 M S h_M h_M_ne h_dvd
  have htri : |R + f * R1| ≤ |R| + |f| * |R1| := by
    calc |R + f * R1| ≤ |R| + |f * R1| := abs_add_le R (f * R1)
      _ = |R| + |f| * |R1| := by rw [abs_mul]
  exact ⟨le_trans hbase htri, by linarith⟩

/-- Motor 3: Puente completo desde la divisibilidad cruzada M * T = sgn * H * S
    (Teorema #29) hasta la cota de suma del Teorema #30. -/
theorem puente_divisibilidad_a_cota_30 (R f R1 M T H S sgn : ℤ)
    (h_M : R + f * R1 = 2 * M) (h_M_ne : M ≠ 0)
    (h_eq : M * T = sgn * H * S) (h_cop : IsCoprime S T) :
    S ∣ M ∧ 2 * |S| ≤ |R + f * R1| := by
  have h_dvd : S ∣ M := by
    have hST : S ∣ M * T := ⟨sgn * H, by rw [h_eq]; ring⟩
    exact h_cop.dvd_of_dvd_mul_right hST
  exact ⟨h_dvd, CuadradosMagicos3x3.rama_baja_cota_suma R f R1 M S h_M h_M_ne h_dvd⟩

/-- Motor 4: Cadena completa de la rama baja hasta la cota cuadrática I² < 2 P (P − f |R1| + B). -/
theorem puente_cadena_rama_baja_30 (R I P f R1 M S B : ℤ)
    (hf : 0 < f) (hP : 0 < P)
    (h_M : R + f * R1 = 2 * M) (h_M_ne : M ≠ 0) (h_dvd : S ∣ M)
    (h_B : |R + f * R1| ≤ B) (h_norm : R ^ 2 + I ^ 2 = P ^ 2) (h_R_lt : |R| < P) :
    2 * |S| ≤ B ∧ f * |R1| - B ≤ |R| ∧ I ^ 2 < 2 * P * (P - f * |R1| + B) := by
  have h1 := CuadradosMagicos3x3.rama_baja_cota_suma R f R1 M S h_M h_M_ne h_dvd
  have h2 : f * |R1| - B ≤ |R| := by
    have h_tri : |f * R1| ≤ |R + f * R1| + |R| := by
      have regrouped : R + f * R1 + (-R) = f * R1 := by ring
      simpa only [regrouped, abs_neg] using abs_add_le (R + f * R1) (-R)
    rw [abs_mul, abs_of_pos hf] at h_tri
    omega
  have h3 : I ^ 2 < 2 * P * (P - f * |R1| + B) := by
    have h_I_sq : I ^ 2 = (P - |R|) * (P + |R|) := by
      calc I ^ 2 = P ^ 2 - R ^ 2 := by linarith
        _ = P ^ 2 - |R| ^ 2 := by rw [sq_abs]
        _ = (P - |R|) * (P + |R|) := by ring
    have ha : 0 < P - |R| := by omega
    have hb : P + |R| < 2 * P := by omega
    have hc : P - |R| ≤ P - f * |R1| + B := by omega
    calc I ^ 2 = (P - |R|) * (P + |R|) := h_I_sq
      _ < (P - |R|) * (2 * P) := mul_lt_mul_of_pos_left hb ha
      _ ≤ (P - f * |R1| + B) * (2 * P) := mul_le_mul_of_nonneg_right hc (by omega)
      _ = 2 * P * (P - f * |R1| + B) := mul_comm _ _
  exact ⟨le_trans h1 h_B, h2, h3⟩

/-- Motor 5: Necesidad de las hipótesis y testigos de optimalidad del Teorema #30. -/
theorem necesidad_y_testigos_teorema_30 :
    ((-2 : ℤ) + 1 * 2 = 2 * 0 ∧ (5 : ℤ) ∣ 0 ∧ ¬ (2 * |(5 : ℤ)| ≤ |(-2 : ℤ) + 1 * 2|)) ∧
    ((4 : ℤ) + 1 * 2 = 2 * 3 ∧ (3 : ℤ) ≠ 0 ∧ ¬ ((4 : ℤ) ∣ 3) ∧ ¬ (2 * |(4 : ℤ)| ≤ |(4 : ℤ) + 1 * 2|)) ∧
    ((7 : ℤ) + 3 * 1 = 2 * 5 ∧ 2 * |(5 : ℤ)| = |(7 : ℤ) + 3 * 1|) ∧
    ((17 : ℤ) + 3 * 1 = 2 * 10 ∧ 4 * |(5 : ℤ)| = |(17 : ℤ) + 3 * 1|) := by
  decide

/-- Teorema Maestro del paquete #30: unifica el Teorema #30 oficial (`rama_baja_cota_suma`)
    con el salto en múltiplos propios, el puente desde divisibilidad cruzada y la cadena completa
    de la rama baja. -/
theorem teorema_30_maestro :
    (∀ R f R1 M S : ℤ, R + f * R1 = 2 * M → M ≠ 0 → S ∣ M →
      2 * |S| ≤ |R + f * R1| ∧ (|S| < |M| → 4 * |S| ≤ |R + f * R1|)) ∧
    (∀ R f R1 M T H S sgn : ℤ, R + f * R1 = 2 * M → M ≠ 0 →
      M * T = sgn * H * S → IsCoprime S T → S ∣ M ∧ 2 * |S| ≤ |R + f * R1|) ∧
    (∀ R I P f R1 M S B : ℤ, 0 < f → 0 < P → R + f * R1 = 2 * M → M ≠ 0 → S ∣ M →
      |R + f * R1| ≤ B → R ^ 2 + I ^ 2 = P ^ 2 → |R| < P →
      2 * |S| ≤ B ∧ f * |R1| - B ≤ |R| ∧ I ^ 2 < 2 * P * (P - f * |R1| + B)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R f R1 M S hM hne hdvd
    exact ⟨CuadradosMagicos3x3.rama_baja_cota_suma R f R1 M S hM hne hdvd,
           (cota_suma_igualdad_y_salto_30 R f R1 M S hM hne hdvd).2⟩
  · intro R f R1 M T H S sgn hM hne heq hcop
    exact puente_divisibilidad_a_cota_30 R f R1 M T H S sgn hM hne heq hcop
  · intro R I P f R1 M S B hf hP hM hne hdvd hB hnorm hlt
    exact puente_cadena_rama_baja_30 R I P f R1 M S B hf hP hM hne hdvd hB hnorm hlt

#print axioms CuadradosMagicos3x3.rama_baja_cota_suma
#print axioms cota_suma_igualdad_y_salto_30
#print axioms cota_suma_triangulo_y_norma_30
#print axioms puente_divisibilidad_a_cota_30
#print axioms puente_cadena_rama_baja_30
#print axioms necesidad_y_testigos_teorema_30
#print axioms teorema_30_maestro

end MILO.Teorema30Verificado
