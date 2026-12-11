import EulerBlowup.CoarseClockStage
import EulerBlowup.VelocitySeries

/-! The sum of velocities induced by strictly finer vortex rings at a bootstrap time. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "P[" α "," n "]" => ((10:ℝ)^22 * lambda α * ((2:ℝ)^(n+1)-1))

private def finerVelocityBound (α : ℝ) (n : ℕ) : ℝ :=
  25 * (P[α,n])^(2/3-2*α) * Real.exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^n-1))

private theorem finerVelocity_nonneg {α : ℝ} (hp : 0 < α) (hα : α < 1/3) (n : ℕ) :
    0 ≤ finerVelocityBound α n := by
  unfold finerVelocityBound
  have hpow := one_lt_pow₀ (by norm_num : (1:ℝ)<2) (Nat.succ_ne_zero n)
  positivity [lambda_pos α hp hα,sub_pos.mpr hpow]

private theorem finerVelocity_succ {α : ℝ} (hp : 0 < α) (hα : α < 1/3) (n : ℕ) :
    finerVelocityBound α (n+1) ≤ (1/2)*finerVelocityBound α n := by
  let d := 15*beta α/α+2-7*beta α
  have hl := lambda_pos α hp hα
  have hb := beta_pos α hα
  have hβ : beta α ≤ 1/16 := by unfold beta; linarith
  have hd : 1 ≤ d := by dsimp [d]; linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<15) hb) hp]
  have hlbig : 76800 ≤ lambda α := (beta_mul_lambda_ge α hp hα).trans (mul_le_of_le_one_left hl.le (by linarith))
  have hpow : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hP : 0 < P[α,n] := mul_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)))
  have hPn : 0 ≤ P[α,n+1] := mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hratio : P[α,n+1] ≤ 3*P[α,n] := by
    calc _ ≤ ((10:ℝ)^22*lambda α)*(3*((2:ℝ)^(n+1)-1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [pow_succ,pow_succ]; linarith
         _ = _ := by ring
  have hp' : 0 ≤ 2/3-2*α := by linarith
  have hfac := Real.rpow_le_rpow hPn hratio hp'
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hP.le] at hfac
  have hf : (3:ℝ)^(2/3-2*α) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (show 2/3-2*α ≤ 1 by linarith)
  have hinc : 6 ≤ Real.exp (d*lambda α*(2:ℝ)^n) := by
    have h₁ := mul_le_mul_of_nonneg_right hd hl.le
    have h₂ := le_mul_of_one_le_right (show 0≤d*lambda α by positivity [zero_le_one.trans hd]) hpow
    linarith [Real.add_one_le_exp (d*lambda α*(2:ℝ)^n)]
  have hdec : Real.exp (-d*lambda α*(2:ℝ)^n) ≤ 1/6 := by
    rw [show -d*lambda α*(2:ℝ)^n = -(d*lambda α*(2:ℝ)^n) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) hinc
  have heq : -d*lambda α*((2:ℝ)^(n+1)-1) = -d*lambda α*((2:ℝ)^n-1)+ -d*lambda α*(2:ℝ)^n := by rw [pow_succ];ring
  unfold finerVelocityBound; change 25*_ * Real.exp (-d*lambda α*((2:ℝ)^(n+1)-1)) ≤ _
  rw [heq,Real.exp_add]
  have hh := mul_le_mul (hfac.trans (mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hP.le _))) hdec (Real.exp_pos _).le (by positivity)
  calc _ = (25*Real.exp (-d*lambda α*((2:ℝ)^n-1))) *
            ((P[α,n+1])^(2/3-2*α)*Real.exp (-d*lambda α*(2:ℝ)^n)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
       _ = _ := by dsimp [d];ring

private theorem finerVelocity_geometric {α : ℝ} (hp : 0<α) (hα : α < 1/3) (n i : ℕ) : finerVelocityBound α (n+1+i) ≤ (1/2:ℝ)^i*finerVelocityBound α (n+1) := by

  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    apply (finerVelocity_succ hp hα (n+1+i)).trans
    calc _ ≤ (1/2)*((1/2:ℝ)^i*finerVelocityBound α (n+1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
         _ = _ := by ring

/-- The radial bootstrap bounds the velocity at every Cartesian observation point. -/
theorem finer_ring_velocity {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ y : Plane, DifferentiableAt ℝ φ y) (hi : Function.Injective φ)
    (hpos : ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y : Plane, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    (ht : ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), q (φ y).1 (φ y).2 = (φ y).1/y.1*initialVorticity α χ y.1 y.2)
    (hrad : ∀ y ∈ upperRing α χ n,
      (φ y).1 ≤ 5*Real.exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))*initialZ α n)
    (x : Space) : ‖transportedRingVelocity α χ φ q n x‖ ≤
      25*(P[α,n])^(2/3-2*α)*Real.exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^n-1)) := by
  let R := initialR α n
  let Z := initialZ α n
  let E := lambda α*((2:ℝ)^n-1)
  let ρ := 5*Real.exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))*Z
  have hR : 0<R := initialR_pos α hp hα n
  have hZ : 0<Z := initialZ_pos α n
  have hρ : 0≤ρ := by dsimp [ρ];positivity
  have H := transportedRingVelocity_bound χ hp hα hc hsp ho n (fun y _ => hd y) hi.injOn
    (fun y hy => hpos y ⟨hy.1,hy.2.1⟩) (fun y _ => hj y) (fun y hy => ht y ⟨hy.1,hy.2.1⟩) hrad x
  have V := mul_le_mul_of_nonneg_left (initialRingVolumeRadius_le_cubeRoot χ hp hα n) (mul_nonneg (Real.rpow_nonneg hR.le (α-1)) hρ)
  apply H.trans (V.trans ?_)
  have co := coarse_strain_scale_eq hp hα n
  change R^(α-1)*(3*Real.pi*R^2*Z)^(1/3:ℝ)/2 = _ at co
  have hcoef : (3*Real.pi)^(1/3:ℝ) ≤ 5 := by
    have H' := Real.rpow_le_rpow (by positivity : 0 ≤ 3*Real.pi) (show 3*Real.pi ≤ (5:ℝ)^3 by linarith [Real.pi_lt_four]) (by norm_num : 0≤(1/3:ℝ))
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤5)] at H'; norm_num at H' ; exact H'
  have heq : ρ*Real.exp (beta α*lambda α*((2:ℝ)^n-1)) = 5*Real.exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^n-1)) := by
    dsimp [ρ,Z,initialZ]
    rw [mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add]
    congr 2;ring
  let X := (P[α,n])^(2/3-2*α)
  have hX : 0≤X := Real.rpow_nonneg (mul_nonneg (by positivity [lambda_pos α hp hα]) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) _
  change R^(α-1)*ρ*(3*Real.pi*R^2*Z)^(1/3:ℝ) ≤ _
  calc _ = 2*ρ*(R^(α-1)*(3*Real.pi*R^2*Z)^(1/3:ℝ)/2) := by ring
       _ = (3*Real.pi)^(1/3:ℝ)*X*(ρ*Real.exp (beta α*lambda α*((2:ℝ)^n-1))) := by rw [co];dsimp [X];ring
       _ ≤ _ := by
         rw [heq]
         change _ ≤ 25*X*_
         have H' := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hX (Real.exp_pos (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^n-1))).le)
         linarith only [H']

/-- With the radial part of BA2 at every source index above n, the entire
tail is absolutely summable uniformly in the Cartesian observation point. -/
theorem finer_velocity_sum {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ y : Plane, DifferentiableAt ℝ φ y) (hi : Function.Injective φ)
    (hpos : ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y : Plane, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    (ht : ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), q (φ y).1 (φ y).2 = (φ y).1/y.1*initialVorticity α χ y.1 y.2)
    (hrad : ∀ k > n, ∀ y ∈ upperRing α χ k,
      (φ y).1 ≤ 5*Real.exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (x : Space) :
    let v := fun i => transportedRingVelocity α χ φ q (n+1+i) x
    Summable (fun i => ‖v i‖) ∧ ‖∑' i, v i‖ ≤ ∑' i, ‖v i‖ ∧ ∑' i, ‖v i‖ ≤
      50*(P[α,(n+1)])^(2/3-2*α)*Real.exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1)) := by
  let v := fun i => transportedRingVelocity α χ φ q (n+1+i) x
  have each (k : ℕ) (hk : n < k) : ‖transportedRingVelocity α χ φ q k x‖ ≤ finerVelocityBound α k :=
    finer_ring_velocity χ hp hα k hc hsp ho hd hi hpos hj ht (hrad k hk) x
  have bound (i : ℕ) : ‖v i‖ ≤ (1/2:ℝ)^i*finerVelocityBound α (n+1) := (each _ (by omega)).trans (finerVelocity_geometric hp hα n i)
  have series := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_right (finerVelocityBound α (n+1))
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg (v i)) bound series
  refine ⟨hn,norm_tsum_le_tsum_norm hn,(hn.tsum_le_tsum bound series).trans_eq ?_⟩
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  unfold finerVelocityBound
  ring
/-- The same majorant also controls the sum of spatial suprema. The
observation point in each supremum can vary with the source index. -/
theorem finer_velocity_sum_spatial_suprema {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ y : Plane, DifferentiableAt ℝ φ y) (hi : Function.Injective φ)
    (hpos : ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y : Plane, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    (ht : ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), q (φ y).1 (φ y).2 = (φ y).1/y.1*initialVorticity α χ y.1 y.2)
    (hrad : ∀ k > n, ∀ y ∈ upperRing α χ k,
      (φ y).1 ≤ 5*Real.exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    : let M := fun i : ℕ => ⨆ x : Space, ‖transportedRingVelocity α χ φ q (n+1+i) x‖
      Summable M ∧ ∑' i, M i ≤ 50*(P[α,(n+1)])^(2/3-2*α)*
        Real.exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1)) := by
  let M := fun i : ℕ => ⨆ x : Space, ‖transportedRingVelocity α χ φ q (n+1+i) x‖
  have H (i : ℕ) (x : Space) : ‖transportedRingVelocity α χ φ q (n+1+i) x‖ ≤ finerVelocityBound α (n+1+i) :=
    finer_ring_velocity χ hp hα _ hc hsp ho hd hi hpos hj ht (hrad _ (by omega)) x
  have pos (i : ℕ) : 0 ≤ M i := (norm_nonneg (transportedRingVelocity α χ φ q (n+1+i) 0)).trans
    (le_ciSup (show BddAbove (Set.range fun x => ‖transportedRingVelocity α χ φ q (n+1+i) x‖) from
      ⟨_,Set.forall_mem_range.mpr (H i)⟩) 0)
  have bound (i : ℕ) : M i ≤ (1/2:ℝ)^i*finerVelocityBound α (n+1) :=
    (ciSup_le (H i)).trans (finerVelocity_geometric hp hα n i)
  have series := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_right (finerVelocityBound α (n+1))
  have hn := Summable.of_nonneg_of_le pos bound series
  refine ⟨hn,(hn.tsum_le_tsum bound series).trans_eq ?_⟩
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  unfold finerVelocityBound
  ring

end
end EulerBlowup
