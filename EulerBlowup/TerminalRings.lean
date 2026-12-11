import EulerBlowup.CoarseContinuation
import EulerBlowup.TransportedVolume

/-! Summation of the fine velocities when the true clock is bounded away from zero. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- An upper ring is contained in [R,2R] × [Z,2Z], so its cylindrical volume
radius is at most 3Z, uniformly in the index. -/
theorem transportedRingVolumeRadius_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ) :
    transportedRingVolumeRadius α χ n ≤ 3*initialZ α n := by
  let R := initialR α n
  let Z := initialZ α n
  let A := upperRing α χ n
  let D := Icc R (2*R) ×ˢ Icc Z (2*Z)
  have hR : 0 < R := initialR_pos α hp hα n
  have hZ : 0 < Z := initialZ_pos α n
  have hrz : R ≤ Z := initialR_le_initialZ α hp hα n
  have hsub : A ⊆ D := fun y hy => ⟨⟨(upperRing_radial_bounds hp hα hy).1.le,(upperRing_radial_bounds hp hα hy).2.le⟩,
    ⟨(upperRing_axial_bounds hy).1.le,(upperRing_axial_bounds hy).2.le⟩⟩
  have hc : IsCompact A := isCompact_upperRing χ n hp hα
  have hm : volume.real D = R*Z := by
    dsimp [D,Measure.real]
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal (by linarith)]
    ring
  have hvol := measureReal_mono (μ := volume) hsub ((isCompact_Icc.prod isCompact_Icc).measure_ne_top)
  rw [hm] at hvol
  have hi : (∫ Y in A, Y.1) ≤ (2*R)*(R*Z) := by
    have h := integral_mono_ae (f := fun Y : Plane => Y.1) (g := fun _ => 2*R) (μ := volume.restrict A) (continuous_fst.continuousOn.integrableOn_compact hc)
      (continuousOn_const.integrableOn_compact hc : IntegrableOn (fun _ : Plane => 2*R) A volume)
      ((ae_restrict_mem hc.measurableSet).mono fun y hy => (hsub hy).1.2)
    rw [setIntegral_const,smul_eq_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hvol (by positivity)).trans_eq (mul_comm ..))
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity [initialZ_pos α n])
  rw [transportedRingVolumeRadius_cube χ hp hα]
  change 2*Real.pi*(∫ Y in A, Y.1) ≤ (3*Z)^3
  calc
    _ ≤ 2*Real.pi*((2*R)*(R*Z)) := mul_le_mul_of_nonneg_left hi (by positivity [Real.pi_pos])
    _ ≤ 2*4*((2*Z)*(Z*Z)) := mul_le_mul (by linarith [Real.pi_lt_four])
      (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hrz hZ.le) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ ≤ _ := by nlinarith [show 0 ≤ Z^3 by positivity]

/-- On a terminal interval with J ≥ ε > 0, the fine radial bound and
the individual volume bound imply a uniformly summable series of velocities.
The finite earlier family is bounded by integrating the particle equation. -/
theorem terminalRingBounds_of_euler_series {α T ε : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (k : ℕ) {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α (Ico 0 T) u₀ u p)
    (hf : IsMeridionalFlowOn (Ico 0 T) u φ)
    (J : ℝ → ℝ) (Jring : ℕ → ℝ → ℝ) (hε : 0 < ε) (hj : ∀ t ∈ Ico 0 T, ε ≤ J t)
    (hc : ∀ n ≥ k, ∀ t ∈ Ico 0 T, J t ≤ Jring n t)
    (hr : ∀ n ≥ k, ∀ t ∈ Ico 0 T, ∀ Y ∈ upperRing α χ n, (φ Y t).1 ≤ 4*initialR α n/(Jring n t)^2)
    (w : ℕ → Space → ℝ → Space) (hs : ∀ t ∈ Ico 0 T, ∀ x, HasSum (fun n => w n x t) (u x t))
    (hw : ∀ n, ∀ t ∈ Ico 0 T, ∀ ρ : ℝ, (∀ Y ∈ upperRing α χ n, (φ Y t).1 ≤ ρ) →
      ∀ x, ‖w n x t‖ ≤ initialR α n ^ (α-1)*ρ*transportedRingVolumeRadius α χ n) :
    TerminalRingBounds α χ T φ J Jring k := by
  let a := fun n => initialR α n ^ (α-1)*transportedRingVolumeRadius α χ n
  have hR (n : ℕ) := initialR_pos α hp hα n
  have hA (n : ℕ) := transportedRingVolumeRadius_pos χ hp hα n
  have hρ (n : ℕ) (hn : k ≤ n) (t : ℝ) (ht : t ∈ Ico 0 T) (y : Plane) (hy : y ∈ upperRing α χ n) :
      (φ y t).1 ≤ 4*initialR α n/ε^2 := (hr n hn t ht y hy).trans (div_le_div_of_nonneg_left
    (by positivity [hR n]) (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le ((hj t ht).trans (hc n hn t ht)) _))
  have hv (n : ℕ) (hn : k ≤ n) (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) :
      ‖w n x t‖ ≤ (12/ε^2)*(1/2:ℝ)^n := by
    let R := initialR α n
    let Z := initialZ α n
    have hZ : Z ≤ 1 := (initialZ_le_geometric α hp hα n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hRα : R^α ≤ 1 := Real.rpow_le_one (hR n).le ((initialR_le_initialZ α hp hα n).trans hZ) hp.le
    calc
      _ ≤ R^(α-1)*(4*R/ε^2)*transportedRingVolumeRadius α χ n := hw n t ht _ (hρ n hn t ht) x
      _ = (4/ε^2)*(R^α*transportedRingVolumeRadius α χ n) := by
        dsimp only [R]; rw [Real.rpow_sub_one (hR n).ne']; field_simp [(hR n).ne']
      _ ≤ (4/ε^2)*(1*(3*Z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hRα (transportedRingVolumeRadius_le χ hp hα n) (hA n).le zero_le_one) (by positivity)
      _ ≤ _ := by
        rw [show 4/ε^2*(1*(3*Z)) = (12/ε^2)*Z by ring]
        exact mul_le_mul_of_nonneg_left (initialZ_le_geometric α hp hα n) (by positivity)
  have htail (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) :
      ‖u x t-∑ n ∈ Finset.range k, w n x t‖ ≤ 24/ε^2 := by
    have hg : HasSum (fun n : ℕ => (12/ε^2)*(1/2:ℝ)^n) (24/ε^2) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (12/ε^2) using 1
      ring
    apply ((hasSum_nat_add_iff' k).mpr (hs t ht x)).norm_le_of_bounded hg
    intro n
    exact (hv (n+k) (Nat.le_add_left k n) t ht x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n k)) (by positivity))
  refine ⟨terminal_coarse_euler_bound χ hp hα k he hf (a := a) (fun n _ => mul_nonneg
    (Real.rpow_nonneg (hR n).le _) (hA n).le) w (by positivity) htail ?_,hr,hc⟩
  intro n _ t ht ρ hρ' x
  simpa [a,mul_right_comm] using hw n t ht ρ hρ' x

end
end EulerBlowup
