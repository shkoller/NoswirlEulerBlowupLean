import EulerBlowup.InitialHolder
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Radial integrability estimates for the three-dimensional Biot–Savart kernel. -/

namespace EulerBlowup
open MeasureTheory Set

theorem integrable_truncated_inverse_square (A : ℝ) :
    Integrable (fun x : Space => if ‖x‖ ≤ A then (‖x‖ ^ 2)⁻¹ else 0) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r : ℝ => if r ≤ A then (r ^ 2)⁻¹ else 0)).2
  have h : Integrable ((Ioc 0 A).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  apply h.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases ha : r ≤ A
  · simp [Set.indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr', ha⟩), ha, hr'.ne']
  · simp [ha]

theorem integrable_exterior_inverse_fourth {A : ℝ} (hA : 0 < A) :
    Integrable (fun x : Space => if A < ‖x‖ then (‖x‖ ^ 4)⁻¹ else 0) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r : ℝ => if A < r then (r ^ 4)⁻¹ else 0)).2
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA).integrable_indicator
    measurableSet_Ioi
  apply h.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases ha : A < r
  · simp only [Set.indicator_of_mem (show r ∈ Ioi A from ha), if_pos ha, finrank_euclideanSpace_fin,
      Nat.reduceSub, smul_eq_mul]
    rw [Real.rpow_neg hr'.le]
    norm_num
    field_simp
  · simp [ha]

end EulerBlowup
