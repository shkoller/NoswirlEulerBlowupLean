import EulerBlowup.LateRadiusScales
import EulerBlowup.StageInduction
import EulerBlowup.ActiveRingMass
import EulerBlowup.FirstRingAngle

/-! The stopping times, the support estimate needed at the terminal time,
and the labels that give the lower bound on the axial strain. -/
namespace EulerBlowup
open Set Real MeasureTheory Filter
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Four improved geometric inequalities in (BA2), in zero-based indexing. -/
def stageSupportBound (α : ℝ) (χ : RingCutoff) (φ : Plane → ℝ → Plane) (j : ℕ) (s : ℝ) : Prop :=
  ∀ k, max j 1≤k → ∀ Y∈upperRing α χ k,
    let J := ringClock (labelStrain (ringMeasure α χ) φ) k s
    let Z := initialZ α k
    let F := supportClockFloor α k
    J^2*(φ Y s).1 ≤ 4*initialR α k ∧ (φ Y s).1 ≤ 4*F*Z ∧
      meridionalRadius (φ Y s) ≤ 4*max (J^2) F*Z ∧
      (-log J ≤ (1-3*beta α)*lambda α*((2:ℝ)^k-1) → J^2*Z/4 ≤ (φ Y s).2)

/-- The mass bound used in the single-index duration proof. -/
def stageGoodMass (α : ℝ) (χ : RingCutoff) (φ : Plane → ℝ → Plane) (j : ℕ) (s : ℝ) : Prop :=
  let J := ringClock (labelStrain (ringMeasure α χ) φ) j s
  initialR α j^(1+α)*initialZ α j/64 ≤ (ringMeasure α χ j).real
    (activeLabels φ s (initialR α j) (initialZ α j) J)

/-- At zero the bounds hold for every positive index, including the fixed
radial bound that is uniform as the clocks decrease. -/
theorem stageSupportBound_initial {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {φ : Plane → ℝ → Plane} (h0 : ∀ Y, φ Y 0=Y) : stageSupportBound α χ φ 0 0 := by
  intro k hk Y hy
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=k) (by omega)
  have hR := initialR_pos α hp hα (n+1)
  have hZ := initialZ_pos α (n+1)
  let F := supportClockFloor α (n+1)
  have hF : 0<F := exp_pos _
  have hr := (upperRing_radial_bounds hp hα hy).2
  have hz := upperRing_axial_bounds hy
  have hd : (0:ℝ) ≤ (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1)) :=
    mul_nonneg (by unfold beta;linarith) (mul_nonneg (lambda_pos α hp hα).le
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
  have hfix := early_fixed_radius_lt hp hα n (J:=1) (by norm_num)
    (by simpa only [log_one,neg_zero] using hd) (by simpa only [one_mul] using (show Y.1<3*initialR α (n+1) by linarith only [hr,hR]))
  have hn : meridionalRadius Y ≤ Y.1+Y.2 := by
    apply (sq_le_sq₀ (show 0 ≤ meridionalRadius Y from norm_nonneg _) (add_nonneg hy.1.le hy.2.1.le)).mp
    rw [meridionalRadius_sq];nlinarith only [mul_nonneg hy.1.le hy.2.1.le]
  have hscale := initialR_le_initialZ α hp hα (n+1)
  have hm := le_max_left (1:ℝ) F
  have hx := mul_le_mul_of_nonneg_right hm hZ.le
  have he : exp (-100:ℝ)≤1 := exp_le_one_iff.mpr (by norm_num)
  have hf := mul_le_mul_of_nonneg_right he (mul_nonneg hF.le hZ.le)
  change Y.1 < exp (-100:ℝ)*F*initialZ α (n+1) at hfix
  simp only [ringClock_initial,h0,one_pow,one_mul,log_one,neg_zero]
  change _ ∧ _≤4*F*_ ∧ _≤4*max 1 F*_ ∧ _
  refine ⟨by linarith only [hr,hR],by nlinarith only [hfix,hf,mul_pos hF hZ],
    by nlinarith only [hn,hr,hz.2,hscale,hx],fun _ => by linarith only [hz.1,hZ]⟩

end
end EulerBlowup
