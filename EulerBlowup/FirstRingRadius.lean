import EulerBlowup.FirstAxialBootstrap
import EulerBlowup.RingVelocityMass

/-! Radius of the first transported vortex ring on the closed trial interval. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem euler_first_ring_radius {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t ∈ Icc 0 b, ∀ Y ∈ Upper, q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrad : ∀ t ∈ Icc 0 b, ∀ k > 0, ∀ Y ∈ upperRing α χ k,
      (φ Y t).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (hcap : b ≤ 2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b) (Y : Plane) (hY : Y∈upperRing α χ 0) :
    ‖meridionalEmbedding (φ Y s)‖ < 600*((10:ℝ)^22*lambda α)^16 := by
  let K := Icc (0:ℝ) b
  let P := (10:ℝ)^22*lambda α
  let R := initialR α 0
  let B := 50*((10:ℝ)^22*lambda α*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1))
  let X := fun t => meridionalEmbedding (φ Y t)
  have hR : 0<R := initialR_pos α hp hα 0
  have hR₁ : R ≤ 1 := by simpa using initialR_le_initialZ α hp hα 0
  have hβ : beta α ≤ 1 := by unfold beta;linarith
  have hL := lambda_pos α hp hα
  have hP : 1≤P := one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith [beta_mul_lambda_ge α hp hα,mul_le_of_le_one_left hL.le hβ])
  have hB : 0≤B := by dsimp [B];norm_num;positivity
  have hCB : (2*P^8)*B < exp (-100:ℝ) := first_ring_finer_duration hp hα
  have plane (t : ℝ) (h : t∈K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t h];exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom (t) (h:t∈K) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => plane t' (Icc_subset_Icc_right h.2 h'))
  let d := fun t => meridionalEmbedding ((u (X t) t) 0,(u (X t) t) 2)
  have dX (t : ℝ) (h : t∈K) : HasDerivWithinAt X (d t) K t :=
    meridionalEmbedding.hasFDerivAt.comp_hasDerivWithinAt t (by simpa only [X,meridionalEmbedding_coords] using (hf.2.2 t (hI h) Y).mono hI)
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ (fun t h => (dX t h).continuousWithinAt.norm)
  let M := ‖X v‖
  have hM : 0≤M := norm_nonneg _
  have hco (x : Plane) : (meridionalEmbedding x) 0=x.1 := by simp [meridionalEmbedding_coords]
  have hspeed (t : ℝ) (h : t∈K) : ‖d t‖ ≤ 11*sqrt M+11+B := by
    have G := geom t h
    let W := transportedRingVelocity α χ (φ · t) (q t) 0 (X t)
    have htB : ‖u (X t) t-W‖ ≤ B := by
      rw [congrFun (hrep t h) (X t)]
      exact first_ring_other_velocity χ hp hα (hq t h).1 (hq t h).2.1 (hq t h).2.2
        ((hf.2.1 t (hI h)).differentiable one_ne_zero) G.2.1 G.2.2.mapsTo G.2.2.surjOn
        (fun y => euler_meridional_volume he hn hf hI y h) (ht t h) (hrad t h) (X t)
    have hpY (y : Plane) (hy : y∈upperRing α χ 0) := G.2.2.mapsTo (show y∈Upper from ⟨hy.1,hy.2.1⟩)
    have hW := transportedRingVelocity_radial_scale χ hp hα 0 (hq t h).1 (hq t h).2.1 (hq t h).2.2
      (fun y _ => (hf.2.1 t (hI h)).differentiable one_ne_zero y) G.2.1.injOn (fun y hy => hpY y hy)
      (fun y _ => euler_meridional_volume he hn hf hI y h) (fun y hy => ht t h y ⟨hy.1,hy.2.1⟩)
      (φ Y t) (show 0<(φ Y t).1 from (hpY Y hY).1).le
    simp only [initialZ_zero,one_mul,one_rpow,mul_one] at hW
    have hrM : (φ Y t).1 ≤ M := by
      apply (le_abs_self _).trans
      rw [←hco (φ Y t)]
      exact (PiLp.norm_apply_le (X t) 0).trans (hmax h)
    have hb₁ : R^α ≤1 := rpow_le_one hR.le hR₁ hp.le
    have hb₂ : R^(α+1/3) ≤1 := rpow_le_one hR.le hR₁ (by linarith)
    have HW : ‖W‖ ≤ 11*sqrt M+11 := hW.trans (by
      change 11*R^α*sqrt (φ Y t).1+11*R^(α+1/3) ≤ _
      nlinarith only [mul_le_mul hb₁ (sqrt_le_sqrt hrM) (sqrt_nonneg _) zero_le_one,hb₂])
    have H := norm_add_le (u (X t) t-W) W
    rw [sub_add_cancel] at H
    have hd : ‖d t‖ ≤ ‖u (X t) t‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [d,meridionalEmbedding_coords,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
      positivity
    linarith only [hd,H,htB,HW]
  have hM' := norm_image_sub_le_of_norm_deriv_le_segment' dX (fun t ht' => hspeed t (Ico_subset_Icc_self ht')) v hv
  have h0 : ‖X 0‖ ≤ 4 := by
    have hr := (upperRing_radial_bounds hp hα hY).2.le
    have hz := (upperRing_axial_bounds hY).2.le
    rw [initialZ_zero] at hz
    have hr' : Y.1 ≤ 2 := by linarith
    change ‖meridionalEmbedding (φ Y 0)‖ ≤ _
    rw [hf.1 Y]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).mp
    simp [meridionalEmbedding_coords,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    nlinarith only [pow_le_pow_left₀ (show 0<Y.1 from hY.1).le hr' 2,pow_le_pow_left₀ (show 0<Y.2 from hY.2.1).le hz 2]
  have H := norm_add_le (X v-X 0) (X 0)
  rw [sub_add_cancel] at H
  have hlen := (mul_le_mul_of_nonneg_left (hv.2.trans hcap) (show 0≤11*sqrt M+11+B by positivity))
  have hCB' : (2*P^8)*B ≤ 1 := hCB.le.trans (exp_le_one_iff.mpr (by norm_num))
  have H' : M ≤ 4+22*P^8*sqrt M+22*P^8+1 := by
    rw [sub_zero] at hM'
    linarith only [H,h0,hM',hlen,hCB']
  have hpow₁ : 1 ≤ P^16 := one_le_pow₀ hP
  have hpow₂ : P^8 ≤ P^16 := pow_le_pow_right₀ hP (by norm_num)
  apply (hmax hs).trans_lt
  change M < 600*P^16
  nlinarith only [H',sq_nonneg (sqrt M-22*P^8),sq_sqrt hM,hpow₁,hpow₂]
end
end EulerBlowup
