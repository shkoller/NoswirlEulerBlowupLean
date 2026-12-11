import EulerBlowup.StageAngularApplication
import EulerBlowup.ConeMass

/-! The measure of the angular transition sector in Section 6, Step 5c. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem cutoff_squared_strain {R Z m α P W : ℝ} (hR : 0<R) (hZ : 0<Z) (hP : 0<P)
    (hm : R^(1+α)*Z/16 ≤ m) (hW : W ≤ R^(α-1)*(3*π*R^2*Z)^(1/3:ℝ)/2) :
    let ζ := (R^2*Z)^(1/3:ℝ)*P^(-(1/2:ℝ))
    ζ^2*W/m ≤ 24/P := by
  let ζ := (R^2*Z)^(1/3:ℝ)*P^(-(1/2:ℝ))
  have hζ : 0 < ζ := by dsimp [ζ];positivity
  have hM : 0 < m := (show 0 < R^(1+α)*Z/16 by positivity).trans_le hm
  have he : ζ^2 = (R^2*Z)^(2/3:ℝ)*P⁻¹ := by
    dsimp [ζ];rw [mul_pow,← Real.rpow_two ((R^2*Z)^_),←Real.rpow_two (P^_),
      ←Real.rpow_mul (by positivity),←Real.rpow_mul hP.le]
    norm_num [Real.rpow_neg_one]
  have hroot : (3*π)^(1/3:ℝ) ≤ 3 := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ 3*π)
      (show 3*π ≤ (3:ℝ)^3 by linarith [Real.pi_lt_four]) (by norm_num : 0≤(1/3:ℝ))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3)] at h; norm_num at h; exact h
  have hprod : (R^2*Z)^(2/3:ℝ)*(R^2*Z)^(1/3:ℝ) = R^2*Z := by rw [←Real.rpow_add (by positivity)];norm_num
  have hRp : R^(α-1)*R^2=R^(1+α) := by rw [←Real.rpow_two,←Real.rpow_add hR]; congr 1;ring
  change ζ^2*W/m ≤ _
  rw [div_le_div_iff₀ hM hP]
  calc _ ≤ ζ^2*(R^(α-1)*(3*π*R^2*Z)^(1/3:ℝ)/2)*P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (sq_nonneg _)) hP.le
       _ = (3*π)^(1/3:ℝ)*(R^(1+α)*Z)/2 := by
           rw [he,show 3*π*R^2*Z = (3*π)*(R^2*Z) by ring,Real.mul_rpow (by positivity : 0≤3*π) (by positivity : 0≤R^2*Z)]
           calc _ = (3*π)^(1/3:ℝ)*R^(α-1)*((R^2*Z)^(2/3:ℝ)*(R^2*Z)^(1/3:ℝ))/2 := by field_simp
                _ = _ := by rw [hprod,←hRp];ring
       _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hroot (show 0 ≤ R^(1+α)*Z by positivity),hm]

/-- Multiplication by nine times the threshold still leaves a factor below
10⁻¹⁶. This is the mass estimate used for the linear exterior velocity. -/
theorem euler_stage_angular_cone_mass {α b s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    (hclock : -Real.log (ringClock (labelStrain (ringMeasure α χ) φ) n s) ≤ lambda α*((2:ℝ)^n-1)+1e-40)
    (henergy : let μ := ringMeasure α χ n
      ringClock (labelStrain (ringMeasure α χ) φ) n s ^ 4 *
        (2*π*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) ≤ 600*initialR α n^(3+α)*μ.real univ) :
    let μ := ringMeasure α χ n
    9*(lambda α*((2:ℝ)^(n+1)-1))*
      (μ.real {Y | 2*(φ Y s).2 ≤ (φ Y s).1 ∧ (φ Y s).1 ≤ 4*(φ Y s).2}/μ.real univ) < 1e-16 := by
  let R := initialR α n
  let Z := initialZ α n
  let μ := ringMeasure α χ n
  let m := μ.real univ
  let A := {Y | 2*(φ Y s).2 ≤ (φ Y s).1 ∧ (φ Y s).1 ≤ 4*(φ Y s).2}
  let L := lambda α*((2:ℝ)^(n+1)-1)
  let P := (10:ℝ)^22*L
  let J := ringClock (labelStrain (ringMeasure α χ) φ) n s
  let W := -labelStrain (ringMeasure α χ) φ n s/2
  let E := 2*π*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)
  let ζ := (R^2*Z)^(1/3:ℝ)*P^(-(1/2:ℝ))
  have hR : 0<R := initialR_pos α hp hα n
  have hZ : 0<Z := initialZ_pos α n
  have hL : 0<L := mul_pos (lambda_pos α hp hα) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)))
  have hP : 0<P := by dsimp [P];positivity
  have hζ : 0<ζ := by dsimp [ζ];positivity
  have hm : R^(1+α)*Z/16 ≤ m := ringMeasure_mass_lower α χ n hp hα
  have hm₀ : 0<m := (show 0<R^(1+α)*Z/16 by positivity).trans_le hm
  have hgeom := meridionalFlow_image he hn hf hs.1 ((Icc_subset_Icc_right hs.2).trans hI)
    (fun t ht => hplane t (Icc_subset_Icc_right hs.2 ht))
  have hvol := (labelStrain_transport_volume_le χ hp hα n s (fun y _ => (hf.2.1 s (hI hs)).differentiable one_ne_zero y) hgeom.2.1.injOn
    (fun y hy => hgeom.2.2.mapsTo ⟨hy.1,hy.2.1⟩) (fun y _ => euler_meridional_volume he hn hf hI y hs)).2
  have hW : W ≤ R^(α-1)*(3*π*R^2*Z)^(1/3:ℝ)/2 := div_le_div_of_nonneg_right (hvol.trans (mul_le_mul_of_nonneg_left
    (initialRingVolumeRadius_le_cubeRoot χ hp hα n) (Real.rpow_nonneg hR.le _))) (by norm_num)
  have hnear := cutoff_squared_strain hR hZ hP hm hW
  change ζ^2*W/m ≤ 24/P at hnear
  have hfar := angular_energy_coefficient hR hZ hP (ringClock_pos _ n s) hm henergy (angular_clock_scale hp hα n (ringClock_pos ..) hclock)
  let D := 4*sqrt 600*exp (2*1e-40)*P^(-(13/12:ℝ))
  change ζ^(-(1/2:ℝ))*sqrt E/m ≤ D at hfar
  have hM := euler_ring_cone_mass χ hp hα n he hn hf hI hs hplane hζ
  change μ.real A ≤ 3*ζ^2*W + 84*ζ^(-(1/2:ℝ))*sqrt E at hM
  have htotal : μ.real A/m ≤ 72/P + 84*D :=
    (div_le_div_of_nonneg_right hM hm₀.le).trans (by simp only [div_eq_mul_inv] at hnear hfar ⊢;linarith only [hnear,hfar])
  have hnum := angular_stage_constant hp hα n
  change 1400000000*(16*P^(-(3/2:ℝ))+D)*L < 1e-13 at hnum
  have hnum' : 1400000000*(D*L) < 1e-13 := by
    nlinarith only [hnum,mul_nonneg (Real.rpow_nonneg hP.le (-(3/2:ℝ))) hL.le]
  have hLp : L/P = 1/(10:ℝ)^22 := by dsimp [P];field_simp
  change 9*L*(μ.real A/m) < _
  calc _ ≤ 9*L*(72/P+84*D) := mul_le_mul_of_nonneg_left htotal (by positivity)
       _ = 648*(L/P)+756*(D*L) := by ring
       _ < _ := by rw [hLp];linarith only [hnum']

end
end EulerBlowup
