import EulerBlowup.AxialFlowError
import EulerBlowup.EulerContinuity

/-! Early particle bounds on the closed active ring. -/
namespace EulerBlowup

open Set MeasureTheory Real Filter
open scoped Topology

noncomputable section

local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem close_uniform_barrier {A : Set Plane} {b a c : ℝ}
    {f : Plane → ℝ → ℝ} (hA : IsCompact A)
    (hc : ContinuousOn (fun p : Plane × ℝ => f p.1 p.2) (A ×ˢ Icc 0 b))
    (hinit : ∀ y∈A, f y 0 < a) (hca : c ≤ a)
    (himprove : ∀ s∈Icc 0 b, (∀ t∈Icc 0 s, ∀ y∈A, f y t ≤ a) →
      ∀ y∈A, f y s < c) :
    ∀ s∈Icc 0 b, ∀ y∈A, f y s < c := by
  let S := A ×ˢ Icc 0 b
  let B := S ∩ (fun p : Plane × ℝ => f p.1 p.2) ⁻¹' Ici a
  have hB : IsCompact B := (hA.prod isCompact_Icc).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (hA.prod isCompact_Icc).isClosed isClosed_Ici) inter_subset_left
  have hclear : ∀ s∈Icc 0 b, ∀ y∈A, f y s < a := by
    by_contra! H
    obtain ⟨t, ht, y, hy, hy'⟩ := H
    obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn ⟨(y,t), ⟨hy,ht⟩, hy'⟩ continuous_snd.continuousOn
    have hs : p.2∈Icc 0 b := hp.1.2
    have hprior (v : ℝ) (hv : v∈Icc 0 p.2) (z : Plane) (hz : z∈A) : f z v ≤ a := by
      by_contra! hv'
      have hcont : ContinuousOn (f z) (Icc 0 v) :=
        hc.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun w hw => ⟨hz, ⟨hw.1,hw.2.trans (hv.2.trans hs.2)⟩⟩)
      obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hv.1 hcont
        (show a ∈ Icc (f z 0) (f z v) from ⟨(hinit z hz).le,hv'.le⟩)
      have hwlt : w < v := lt_of_le_of_ne hw.2 (by
        intro e
        exact (ne_of_lt hv') (e ▸ hw').symm)
      have hwB : (z,w) ∈ B := ⟨⟨hz,⟨hw.1,hw.2.trans (hv.2.trans hs.2)⟩⟩,hw'.ge⟩
      exact (not_lt_of_ge (hmin hwB)) (hwlt.trans_le hv.2)
    exact (not_lt_of_ge (show a ≤ f p.1 p.2 from hp.2))
      ((himprove p.2 hs hprior p.1 hp.1.1).trans_le hca)
  exact fun s hs => himprove s hs (fun t ht y hy => (hclear t ⟨ht.1,ht.2.trans hs.2⟩ y hy).le)

/-- Integrate a one-sided bound whose clock term has primitive `-log J`. -/
private theorem integrate_clock_comparison {b c e : ℝ} {f df L dL g : ℝ → ℝ}
    (hb : 0 ≤ b) (hf : ContinuousOn f (Icc 0 b)) (hL : ContinuousOn L (Icc 0 b))
    (hdf : ContinuousOn df (Icc 0 b)) (hdL : ContinuousOn dL (Icc 0 b))
    (hf' : ∀ t∈Ioo 0 b, HasDerivAt f (df t) t)
    (hL' : ∀ t∈Ioo 0 b, HasDerivAt L (dL t) t)
    (hg : IntervalIntegrable g volume 0 b)
    (hbound : ∀ t∈Ioo 0 b, df t ≤ c*dL t + e + g t) :
    f b - f 0 ≤ c*(L b - L 0) + e*b + ∫ t in (0:ℝ)..b, g t := by
  have hi := hdf.intervalIntegrable_of_Icc (μ:=volume) hb
  have hj := hdL.intervalIntegrable_of_Icc (μ:=volume) hb
  have h₂ : IntervalIntegrable (fun t => c*dL t + e) volume 0 b :=
    (hj.const_mul c).add intervalIntegrable_const
  have H := intervalIntegral.integral_mono_on_of_le_Ioo hb hi (h₂.add hg) hbound
  rw [intervalIntegral.integral_add h₂ hg,
    intervalIntegral.integral_add (hj.const_mul c) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm b e,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hf hf' hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hL hL' hj] at H
  exact H

/-- A common numerical upper bound for the errors in the particle equations. -/
theorem flow_error_small_exp : exp (-103:ℝ) < 0.0001 := by
  rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
  have h := quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 51.5)
  rw [show (103:ℝ)=51.5+51.5 by norm_num, exp_add]
  exact lt_of_lt_of_le (by norm_num : (0.0001:ℝ)⁻¹ < (1+51.5+51.5^2/2)^2)
    (by simpa [pow_two] using mul_le_mul h h (by positivity) (exp_pos _).le)

/-- The radial upper bound keeps the nonpositive interior half-strain in
the signed comparison, prior to bounding the radial logarithm. -/
theorem active_radial_flow_upper {α s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ}
    (hd : Differentiable ℝ (φ · s)) (hi : Function.Injective (φ · s))
    (honto : SurjOn (φ · s) Upper Upper) (hpos : MapsTo (φ · s) Upper Upper)
    (hj : ∀ Y, (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap=Y.1)
    (ht : ∀ Y∈Upper, q (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hq : Measurable (Function.uncurry q))
    (J : ℝ) (hJ : 0<J) (hJ₁ : J≤1) (hclock : -log J≤lambda α*((2:ℝ)^(n+1)-1)+1)
    (hfine : ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1 ≤ 5*supportClockFloor α k*initialZ α k)
    (hsource : let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
      let K := 5*C*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      let ρ := stageInteriorRadius α n J
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ),
        ‖y‖<ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    (Y : Plane) (hY : Y∈upperRing α χ (n+1))
    (hobs : meridionalRadius (φ Y s) ≤ 5*max (J^2) (supportClockFloor α (n+1))*initialZ α (n+1)) :
    let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
    let W := ∑ i ∈ Finset.range (n+1), labelStrain (ringMeasure α χ) φ i s
    let T := 2*((10:ℝ)^22*lambda α)^8
    let x := meridionalEmbedding (φ Y s)
    let u := (4*π)⁻¹ • (∫ y, biotIntegrand (azimuthalVorticity q) x y)
    let self := transportedRingVelocity α χ (φ · s) q (n+1) x
    let R := initialR α (n+1)
    J*(u 0+(W/2)*(φ Y s).1) ≤
      (16200/C^2)*(-W/2)*(J*(φ Y s).1) + (exp (-103)/T)*(J*(φ Y s).1+R)
        + exp (-110)/T*R + J*‖self‖ := by
  let Z := initialZ α (n+1)
  let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
  let K := 5*C*(initialR α n^(α-1)*supportClockFloor α n*Z)
  let ρ := stageInteriorRadius α n J
  let T := 2*((10:ℝ)^22*lambda α)^8
  let Φ := (φ · s)
  let x := meridionalEmbedding (Φ Y)
  let r := (Φ Y).1
  let U := (4*π)⁻¹ • (∫ y, biotIntegrand (azimuthalVorticity q) x y)
  let self := transportedRingVelocity α χ Φ q (n+1) x
  let W := ∑ i ∈ Finset.range (n+1), labelStrain (ringMeasure α χ) φ i s
  let D := fun t => {y | ρ≤meridionalRadius (φ y t)}
  let a := coarseHalfStrain α χ φ (n+1) D s
  let extV := reflectedCutVelocity q (coarseExteriorImage α χ Φ n ρ) x
  let intV := reflectedCutVelocity q (coarseInteriorImage α χ Φ n ρ) x
  let v := ∑' i, transportedRingVelocity α χ Φ q (n+1+1+i) x
  let R := initialR α (n+1)
  have hR : 0<R := initialR_pos α hp hα _
  have hR₁ : R≤1 := (initialR_le_initialZ α hp hα _).trans
    ((initialZ_le_geometric α hp hα _).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have hT : 0<T := by dsimp [T]; positivity [lambda_pos α hp hα]
  have hK : 0≤K := by dsimp [K,Z,supportClockFloor]; positivity [initialR_pos α hp hα n, initialZ_pos α (n+1)]
  obtain ⟨hC,hρ,hρ₁,hcut⟩ := stageInteriorRadius_bounds hp hα n hJ hJ₁
  change 24≤C at hC
  have hC' : 0<C := by linarith
  have pos (l) (y) (hy : y∈upperRing α χ l) := hpos (show y∈Upper from ⟨hy.1,hy.2.1⟩)
  have hr : 0<r := (pos _ _ hY).1
  have hball : meridionalRadius (Φ Y) ≤ 2*ρ/C := by
    apply hobs.trans
    apply (le_div_iff₀ hC').mpr
    have h' : 5*max (J^2) (supportClockFloor α (n+1))*Z*C = ρ := by
      rw [mul_comm]; exact hcut.symm
    rw [h']
    linarith
  have coarse := (coarse_normalized_flow_errors χ hp hα n hd hi pos (fun _ _ y _ => hj y)
    (fun _ _ y hy => ht y ⟨hy.1,hy.2.1⟩) hc hs ho hq hρ hK hC hsource hr (pos _ _ hY).2 hball).1
  change extV 0+intV 0+(W/2)*r ≤ (16200/C^2)*a*r+16*K*r*(1+log (ρ/r)) at coarse
  have sa := (coarseHalfStrain_bounds χ hp hα (n+1) φ D s hd.continuous (fun l y hy => (pos l y hy).2)).2
  rw [←Finset.sum_div,Finset.sum_neg_distrib] at sa
  change a≤ -W/2 at sa
  have hlin : (16200/C^2)*a*r ≤ (16200/C^2)*(-W/2)*r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sa (by positivity)) hr.le
  have hlog : r*(1+log (ρ/r)) ≤ (r+R)*(1+log (1/R)) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right 0 _) 1) hr.le).trans
      (radial_log_split hρ hρ₁.le hr.le hR hR₁)
  have hmargin := (stage_interior_flow_errors hp hα n hT.le le_rfl hJ hJ₁ hclock).2.2
  have hcoeff : 16*K*(1+log (1/R)) ≤ exp (-103)/T := by
    have hlog' := log_nonneg ((one_le_div hR).mpr hR₁)
    apply (le_div_iff₀ hT).mpr
    nlinarith only [hmargin, mul_nonneg (mul_nonneg hT.le hK) (show 0≤1+log (1/R) by linarith)]
  have hnonlin : 16*K*r*(1+log (ρ/r)) ≤ (exp (-103)/T)*(r+R) := by
    calc _ = (16*K)*(r*(1+log (ρ/r))) := by ring
      _ ≤ (16*K)*((r+R)*(1+log (1/R))) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (16*K*(1+log (1/R)))*(r+R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have htail := finer_velocity_sum χ hp hα (n+1) hc hs ho hd hi hpos hj ht hfine x
  have htail' := (finer_flow_velocity_margin hp hα (n+1) hJ hclock).1
  have hv : J*v 0 ≤ exp (-110)/T*R := by
    calc J*v 0 ≤ J*‖v‖ := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (PiLp.norm_apply_le v (0:Fin 3))) hJ.le
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hJ₁
      _ ≤ _ := (htail.2.1.trans htail.2.2).trans
        (by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ hT).mpr ((mul_comm _ _).trans_le htail'.le))
  have hself : self 0 ≤ ‖self‖ := (le_abs_self _).trans (PiLp.norm_apply_le self (0:Fin 3))
  have hsplit := congrArg (fun v : Space => v 0)
    (transported_velocity_moving_split χ hp hα n hd.continuous hi honto hc hs ho ht x ρ)
  change U 0 = self 0 + v 0 + extV 0 + intV 0 at hsplit
  change J*(U 0+(W/2)*r) ≤ (16200/C^2)*(-W/2)*(J*r)+(exp (-103)/T)*(J*r+R)+
    exp (-110)/T*R+J*‖self‖
  rw [hsplit]
  have hcoarse : extV 0+intV 0+(W/2)*r ≤ (16200/C^2)*(-W/2)*r+(exp (-103)/T)*(r+R) :=
    coarse.trans (add_le_add hlin hnonlin)
  have hJR : (exp (-103)/T)*(J*R) ≤ (exp (-103)/T)*R :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hR.le hJ₁) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hcoarse hJ.le, hJR, hv, mul_le_mul_of_nonneg_left hself hJ.le]

private theorem early_radius_separation {α J : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ)
    (hJ : 0<J)
    (hclock : -log J ≤ (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1))) :
    supportClockFloor α (n+1) ≤ J^2 ∧
      3*initialR α (n+1) < (1/2)*J^3*initialZ α (n+1) := by
  let b := lambda α*((2:ℝ)^(n+1)-1)
  let β := beta α
  let Z := initialZ α (n+1)
  have hZ : 0<Z := initialZ_pos α _
  have hj : exp (-(1-3*β)*b) ≤ J := by
    rw [←exp_log hJ,exp_le_exp]
    linarith only [hclock]
  have h₂ : 1 ≤ (2:ℝ)^(n+1)-1 := by
    rw [pow_succ]
    linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ)≤2)]
  have hβ := beta_pos α hα
  have hb : 76800 ≤ β*b := by
    have H := (beta_mul_lambda_ge α hp hα).trans
      (le_mul_of_one_le_right (mul_nonneg hβ.le (lambda_pos α hp hα).le) h₂)
    simpa only [β,b,mul_assoc] using H
  constructor
  · unfold supportClockFloor
    rw [show -2*(1-3*beta α)*lambda α*((2:ℝ)^(n+1)-1) =
        (↑(2:ℕ):ℝ)*(-(1-3*β)*b) by dsimp [β,b]; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hj 2
  have h₆ : 6 < exp (9*β*b) := by
    have H := add_one_le_exp (9*β*b)
    linarith only [H,hb]
  have hsmall : exp (-9*β*b) < 1/6 := by
    rw [show -9*β*b = -(9*β*b) by ring, exp_neg]
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<6) h₆
  have hR := (initial_radius_before_threshold hp hα (n+1)).1
  change initialR α (n+1) ≤ Z*exp (-3*b) at hR
  have hexp : exp (-3*b) = exp (-(1-3*β)*b)^3 * exp (-9*β*b) := by
    rw [←exp_nat_mul,←exp_add]
    push_cast
    congr 1
    ring
  rw [hexp] at hR
  have H := pow_le_pow_left₀ (exp_pos _).le hj 3
  nlinarith only [hR, mul_le_mul_of_nonneg_right H (mul_nonneg hZ.le (exp_pos (-9*β*b)).le),
    mul_lt_mul_of_pos_right hsmall (mul_pos (pow_pos hJ 3) hZ)]

/-- Step 4a. The given clock value selects an initial subinterval of the
trial slab. On that entire initial subinterval the radial cylinder closes
uniformly on the compact set of labels, and the normalized axial error is small. -/
theorem euler_early_flow_geometry {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s∈Icc 0 b, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s∈Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (ht : ∀ s∈Icc 0 b, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hclock : ∀ s∈Icc 0 b, -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s)≤lambda α*((2:ℝ)^(n+1)-1)+1)
    (hfine : ∀ s∈Icc 0 b, ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1≤5*supportClockFloor α k*initialZ α k)
    (hsource : ∀ s∈Icc 0 b, let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      let ρ := stageInteriorRadius α n J
      let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ), ‖y‖<ρ ∧ ‖azimuthalVorticity (q s) y‖*ρ ≤ K*cylindricalRadius y)
    (hrad : ∀ s∈Icc 0 b, ∀ Y∈upperRing α χ (n+1),
      meridionalRadius (φ Y s)≤5*max ((ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s)^2)
        (supportClockFloor α (n+1))*initialZ α (n+1))
    (hcap : b≤2*((10:ℝ)^22*lambda α)^8) :
    let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1)
    let R := initialR α (n+1)
    let Z := initialZ α (n+1)
    ∀ s∈Icc 0 b, -log (J s) ≤ (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1)) →
      ∀ Y∈upperRing α χ (n+1),
        J s*(φ Y s).1 < 3*R ∧
        (1/2)*J s^2*Z < (φ Y s).2 ∧ (φ Y s).2 < 2.01*J s^2*Z ∧
        meridionalRadius (φ Y s) < 3*J s^2*Z := by
  let K := Icc (0:ℝ) b
  let A := upperRing α χ (n+1)
  let R := initialR α (n+1)
  let Z := initialZ α (n+1)
  let L := lambda α*((2:ℝ)^(n+2)-1)
  let E := lambda α*((2:ℝ)^(n+1)-1)
  let C := 4000*sqrt L
  let a := 16200/C^2
  let T := 2*((10:ℝ)^22*lambda α)^8
  let W := labelStrain (ringMeasure α χ) φ
  let S := fun t => ∑ i ∈ Finset.range (n+1), W i t
  let J := ringClock W (n+1)
  let Q := fun t => -log (J t)
  let dQ := fun t => -S t/2
  let X := fun y t => meridionalEmbedding (φ y t)
  let U := fun y t => u (X y t) t
  let N := fun y t => J t*(φ y t).1
  let M := fun y t => (φ y t).2/(J t)^2
  let dN := fun y t => J t*((U y t) 0+(S t/2)*(φ y t).1)
  let dM := fun y t => ((U y t) 2-S t*(φ y t).2)/(J t)^2
  let self := fun y t => transportedRingVelocity α χ (φ · t) (q t) (n+1) (X y t)
  have hR : 0<R := initialR_pos α hp hα _
  have hZ : 0<Z := initialZ_pos α _
  have hl := lambda_pos α hp hα
  have hL : 0<L := mul_pos hl (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  have hEL : E≤L := mul_le_mul_of_nonneg_left (sub_le_sub_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (n+1))) _) hl.le
  have hT : 0<T := by dsimp [T]; positivity
  have ha : 0≤a := by dsimp [a]; positivity
  have hcoef : a*L=0.0010125 := by
    dsimp only [a,C]
    rw [mul_pow,sq_sqrt hL.le]
    field_simp; norm_num
  have hj (t : ℝ) : 0<J t := ringClock_pos ..
  have hplane (t) (ht' : t∈K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t ht']
    exact biotSavart_equatorial_zero (hq t ht').2.1 (hq t ht').2.2.1 (hq t ht').2.2.2 r
  have geom (t) (h:t∈K) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  have pos (t) (h:t∈K) (l) (Y) (hY:Y∈upperRing α χ l) := (geom t h).2.2.mapsTo ⟨hY.1,hY.2.1⟩
  have hφ := meridionalFlow_joint_continuous he hf hI
  have hw (i : ℕ) : ContinuousOn (W i) K := (labelStrain_continuousOn_interval χ hp hα i hφ
    (fun y hr hz t ht' => ((geom t ht').2.2.mapsTo ⟨hr,hz⟩).2)).2
  have hS : ContinuousOn S K := continuousOn_finset_sum _ (fun i _ => hw i)
  have hneg (t) (h:t∈K) (i) : W i t≤0 := by
    unfold W labelStrain
    exact neg_nonpos.mpr (integral_nonneg_of_ae ((ringMeasure_ae_mem_upperRing α χ i).mono (fun y hy => by
      have hz : 0<(φ y t).2 := (pos t h i y hy).2
      change 0≤axialKernel (φ y t).1 (φ y t).2
      unfold axialKernel
      positivity)))
  have hdQ₀ (t) (h:t∈K) : 0≤dQ t :=
    div_nonneg (neg_nonneg.mpr (Finset.sum_nonpos fun i _ => hneg t h i)) (by norm_num)
  have hjc : ContinuousOn J K := ringClock_continuousOn_slab (fun i _ => hw i)
  have hQc : ContinuousOn Q K := (hjc.log (fun t _ => (hj t).ne')).neg
  have hdQc : ContinuousOn dQ K := hS.neg.div_const 2
  have hjd (t) (h:t∈Ioo 0 b) : HasDerivAt J (J t*(S t/2)) t :=
    ringClock_hasDerivAt (fun i _ => (hw i).mono Ico_subset_Icc_self) h
  have hQd (t) (h:t∈Ioo 0 b) : HasDerivAt Q (dQ t) t := by
    have H := ((hjd t h).log (hj t).ne').neg
    rw [mul_div_cancel_left₀ _ (hj t).ne'] at H
    simpa only [dQ,neg_div] using H
  have hmono (s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤b) : J t≤J s :=
    ringClock_le_earlier hs hst (fun i _ => (hw i).mono (Icc_subset_Icc_right ht))
      (fun i _ x hx => hneg x ⟨hs.trans hx.1,hx.2.trans ht⟩ i)
  have hj₁ (t) (h : t∈K) : J t≤1 := by simpa [J] using hmono 0 t le_rfl h.1 h.2
  have hQ₀ : Q 0=0 := by simp [Q,J]
  have hN₀ (y : Plane) : N y 0=y.1 := by simp [N,J,hf.1]
  have hM₀ (y : Plane) : M y 0=y.2 := by simp [M,J,hf.1]
  have hNc : ContinuousOn (fun p : Plane × ℝ => N p.1 p.2) (A ×ˢ K) :=
    (hjc.comp continuous_snd.continuousOn (fun _ hp' => hp'.2)).mul
      ((hφ.mono (prod_mono (subset_univ A) Subset.rfl)).fst)
  have hφc (y : Plane) : ContinuousOn (φ y) K :=
    hφ.comp (continuous_const.prodMk continuous_id).continuousOn (fun t h => ⟨mem_univ y,h⟩)
  have hUc (y : Plane) : ContinuousOn (U y) K := by
    apply he.joint_continuity.1.comp
      ((meridionalEmbedding.continuous.comp_continuousOn (hφc y)).prodMk continuous_id.continuousOn)
    exact fun t h => ⟨mem_univ _, hI h⟩
  have hMc (y : Plane) : ContinuousOn (M y) K :=
    ((hφc y).snd.div (hjc.pow 2) (fun t _ => pow_ne_zero 2 (hj t).ne'))
  have hdNc (y : Plane) : ContinuousOn (dN y) K :=
    hjc.mul (((PiLp.continuous_apply 2 _ (0:Fin 3)).comp_continuousOn (hUc y)).add
      ((hS.div_const 2).mul (hφc y).fst))
  have hdMc (y : Plane) : ContinuousOn (dM y) K :=
    (((PiLp.continuous_apply 2 _ (2:Fin 3)).comp_continuousOn (hUc y)).sub (hS.mul (hφc y).snd)).div
      (hjc.pow 2) (fun t _ => pow_ne_zero 2 (hj t).ne')
  have hφd (t : ℝ) (h : t∈Ioo 0 b) (y : Plane) :
      HasDerivAt (φ y) ((U y t) 0,(U y t) 2) t := by
    have H := (hf.2.2 t (hI (Ioo_subset_Icc_self h)) y).mono hI
    simpa only [U,X,meridionalEmbedding_coords] using
      H.hasDerivAt (mem_of_superset (Ioo_mem_nhds h.1 h.2) Ioo_subset_Icc_self)
  have hNd (y : Plane) (t : ℝ) (h : t∈Ioo 0 b) : HasDerivAt (N y) (dN y t) t := by
    convert (hjd t h).mul ((hφd t h y).fst) using 1
    dsimp [dN]
    ring
  have hMd (y : Plane) (t : ℝ) (h : t∈Ioo 0 b) : HasDerivAt (M y) (dM y t) t := by
    have hzd : HasDerivAt (fun v => (φ y v).2) ((U y t) 2) t := (hφd t h y).snd
    convert hzd.div ((hjd t h).pow 2) (pow_ne_zero _ (hj t).ne') using 1
    dsimp [dM]
    field_simp [(hj t).ne']
  have hsmall := flow_error_small_exp
  have hsmall' : exp (-110:ℝ)<0.0001 := (exp_le_exp.mpr (by norm_num : (-110:ℝ)≤ -103)).trans_lt hsmall
  change ∀ s∈K, Q s≤(1-3*beta α)*E → ∀ y∈A,
    N y s<3*R ∧ (1/2)*J s^2*Z<(φ y s).2 ∧ (φ y s).2<2.01*J s^2*Z ∧
      meridionalRadius (φ y s)<3*J s^2*Z
  intro s hs hsearly
  have hsK : s∈K := hs
  have hearly (t : ℝ) (h : t∈Icc 0 s) : Q t≤(1-3*beta α)*E := by
    have H := log_le_log (hj s) (hmono t s h.1 h.2 hs.2)
    exact (neg_le_neg H).trans hsearly
  have hscale (t : ℝ) (h : t∈Icc 0 s) := early_radius_separation hp hα n (hj t) (hearly t h)
  have hQL (t : ℝ) (h : t∈Icc 0 s) : Q t≤L := by
    have hβ := beta_pos α hα
    have hE : 0≤E := mul_nonneg hl.le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    exact ((hearly t h).trans (by nlinarith only [mul_nonneg hβ.le hE] : (1-3*beta α)*E≤E)).trans hEL
  have hQbound (t : ℝ) (h : t∈Icc 0 s) : a*Q t≤0.0010125 :=
    (mul_le_mul_of_nonneg_left (hQL t h) ha).trans_eq hcoef
  have hIc (v : ℝ) (hv : v∈Icc 0 s) : Icc 0 v⊆K := Icc_subset_Icc_right (hv.2.trans hsK.2)
  have hIo (v : ℝ) (hv : v∈Icc 0 s) : Ioo 0 v⊆Ioo 0 b :=
    Ioo_subset_Ioo_right (hv.2.trans hsK.2)
  have hTcap (v : ℝ) (hv : v∈Icc 0 s) : v≤T := (hv.2.trans hsK.2).trans hcap
  have hV (v : ℝ) (hv : v∈Icc 0 s)
      (hr : ∀ t∈Icc 0 v, ∀ y∈A, N y t≤4*R) (y : Plane) :=
    euler_early_cylinder_integrals χ hp hα n he hn hf ((hIc v hv).trans hI)
      (fun t h => hrep t (hIc v hv h)) (fun t h => (hq t (hIc v hv h)).2)
      (fun t h => ht t (hIc v hv h)) (hTcap v hv)
      (fun t h => hearly t (Icc_subset_Icc_right hv.2 h)) hr y (right_mem_Icc.mpr hv.1)
  have hradial : ∀ v∈Icc 0 s, ∀ y∈A, N y v<3*R := by
    apply close_uniform_barrier (isCompact_upperRing χ (n+1) hp hα)
      (hc := hNc.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hs.2))) (a := 4*R)
    · intro y hy
      rw [hN₀]
      exact (upperRing_radial_bounds hp hα hy).2.trans_le (by linarith)
    · linarith
    intro v hv hr y hy
    have H := hV v hv hr y
    change IntervalIntegrable (fun t => J t*‖self y t‖) volume 0 v ∧ _ ∧
      (∫ t in (0:ℝ)..v, J t*‖self y t‖) < exp (-110)*R ∧ _ at H
    let B := (5*exp (-103)+exp (-110))/T
    have hB : 0≤B := by dsimp [B]; positivity
    -- Use the trial cap in the growth term up to the contact time.
    have hd (t : ℝ) (h : t∈Ioo 0 v) : dN y t≤(a*(4*R))*dQ t+B*R+J t*‖self y t‖ := by
      have h' := Ioo_subset_Icc_self h
      have hk := hIc v hv h'
      have G := geom t hk
      have H' := active_radial_flow_upper χ hp hα n ((hf.2.1 t (hI hk)).differentiable one_ne_zero)
        G.2.1 G.2.2.surjOn G.2.2.mapsTo (fun y => euler_meridional_volume he hn hf hI y hk)
        (ht t hk) (hq t hk).2.1 (hq t hk).2.2.1 (hq t hk).2.2.2 (hq t hk).1
        (J t) (hj t) (hj₁ t hk) (hclock t hk) (hfine t hk) (hsource t hk) y hy (hrad t hk y hy)
      dsimp only at H'
      rw [←congrFun (hrep t hk) (X y t)] at H'
      change dN y t≤a*dQ t*N y t+(exp (-103)/T)*(N y t+R)+exp (-110)/T*R+J t*‖self y t‖ at H'
      have hnr := hr t h' y hy
      have H₁ := mul_le_mul_of_nonneg_left hnr (mul_nonneg ha (hdQ₀ t hk))
      have H₂ := mul_le_mul_of_nonneg_left hnr (show 0≤exp (-103)/T by positivity)
      dsimp only [B]
      simp only [div_eq_mul_inv] at H' H₂ ⊢
      nlinarith only [H',H₁,H₂]
    have hc : ContinuousOn (N y) (Icc 0 v) :=
      (hjc.mul (hφc y).fst).mono (hIc v hv)
    have hn := integrate_clock_comparison hv.1 hc
      (hQc.mono (hIc v hv)) ((hdNc y).mono (hIc v hv)) (hdQc.mono (hIc v hv))
      (fun t h => hNd y t (hIo v hv h)) (fun t h => hQd t (hIo v hv h)) H.1 hd
    rw [hN₀, hQ₀, sub_zero] at hn
    have hBT : B*T=5*exp (-103)+exp (-110) := by dsimp [B]; field_simp
    nlinarith only [hn,hR,(upperRing_radial_bounds hp hα hy).2,
      mul_le_mul_of_nonneg_right (hQbound v hv) (show 0≤4*R by positivity),
      mul_le_mul_of_nonneg_left (hTcap v hv) (mul_nonneg hB hR.le),
      congrArg (· * R) hBT, H.2.2.1,
      mul_lt_mul_of_pos_right hsmall hR, mul_lt_mul_of_pos_right hsmall' hR]
  intro y hy
  have hr := hradial s (right_mem_Icc.mpr hs.1) y hy
  have H := hV s (right_mem_Icc.mpr hs.1) (fun t h z hz => (hradial t h z hz).le.trans (by linarith)) y
  change _ ∧ IntervalIntegrable (fun t => (J t)⁻¹^2*‖self y t‖) volume 0 s ∧ _ ∧
    (∫ t in (0:ℝ)..s, (J t)⁻¹^2*‖self y t‖) < exp (-110)*Z at H
  let B := (6*exp (-103)+exp (-110))/T
  have hB : 0≤B := by dsimp [B]; positivity
  have hax (t : ℝ) (h : t∈Ioo 0 s) :
      |dM y t|≤(a*(5*Z))*dQ t+B*Z+(J t)⁻¹^2*‖self y t‖ := by
    have h' := Ioo_subset_Icc_self h
    have hk := hIc s (right_mem_Icc.mpr hs.1) h'
    have G := geom t hk
    have H' := active_axial_flow_error χ hp hα n ((hf.2.1 t (hI hk)).differentiable one_ne_zero)
      G.2.1 G.2.2.surjOn G.2.2.mapsTo (fun y => euler_meridional_volume he hn hf hI y hk)
      (ht t hk) (hq t hk).2.1 (hq t hk).2.2.1 (hq t hk).2.2.2 (hq t hk).1
      (J t) (hj t) (hj₁ t hk) (hclock t hk) (hfine t hk) (hsource t hk) y hy (hrad t hk y hy)
    dsimp only at H'
    rw [←congrFun (hrep t hk) (X y t)] at H'
    change |(U y t) 2-(self y t) 2-S t*(φ y t).2|/(J t)^2 ≤
      (a*dQ t+exp (-103)/T)*M y t + ((exp (-103)+exp (-110))/T)*Z at H'
    -- Before the threshold, the clock square is the larger trial scale.
    have hgeom : M y t≤5*Z := by
      have hh := hrad t hk y hy
      rw [max_eq_left (hscale t h').1] at hh
      apply (div_le_iff₀ (sq_pos_of_pos (hj t))).mpr
      have hr' : (φ y t).2≤meridionalRadius (φ y t) := by
        rw [meridionalRadius_eq_norm_embedding, ←show X y t 2=(φ y t).2 by simp [X,meridionalEmbedding_coords]]
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X y t) (2:Fin 3))
      exact hr'.trans (hh.trans_eq (by ring))
    have htri : |dM y t| ≤ |(U y t) 2-(self y t) 2-S t*(φ y t).2|/(J t)^2 +
        (J t)⁻¹^2*‖self y t‖ := by
      have hcomp : |(self y t) 2|≤‖self y t‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (self y t) (2:Fin 3)
      have H'' := (abs_add_le ((U y t) 2-(self y t) 2-S t*(φ y t).2) ((self y t) 2)).trans
        (add_le_add le_rfl hcomp)
      rw [show (U y t) 2-(self y t) 2-S t*(φ y t).2+(self y t) 2 = (U y t) 2-S t*(φ y t).2 by ring] at H''
      dsimp only [dM]
      rw [abs_div,abs_of_nonneg (sq_nonneg (J t)), inv_pow, inv_mul_eq_div, ←add_div]
      exact div_le_div_of_nonneg_right H'' (sq_nonneg (J t))
    have hlin := mul_le_mul_of_nonneg_left hgeom
      (show 0≤a*dQ t+exp (-103)/T from add_nonneg (mul_nonneg ha (hdQ₀ t hk)) (by positivity))
    dsimp only [B]
    simp only [div_eq_mul_inv] at htri H' hlin ⊢
    nlinarith only [htri,H',hlin]
  have hm₁ := integrate_clock_comparison hs.1 ((hMc y).mono (Icc_subset_Icc_right hs.2))
    (hQc.mono (Icc_subset_Icc_right hs.2)) ((hdMc y).mono (Icc_subset_Icc_right hs.2))
    (hdQc.mono (Icc_subset_Icc_right hs.2)) (fun t h => hMd y t (Ioo_subset_Ioo_right hs.2 h))
    (fun t h => hQd t (Ioo_subset_Ioo_right hs.2 h)) H.2.1
    (fun t h => (le_abs_self _).trans (hax t h))
  have hm₂ := integrate_clock_comparison hs.1 (((hMc y).mono (Icc_subset_Icc_right hs.2)).neg)
    (hQc.mono (Icc_subset_Icc_right hs.2)) (((hdMc y).mono (Icc_subset_Icc_right hs.2)).neg)
    (hdQc.mono (Icc_subset_Icc_right hs.2)) (fun t h => (hMd y t (Ioo_subset_Ioo_right hs.2 h)).neg)
    (fun t h => hQd t (Ioo_subset_Ioo_right hs.2 h)) H.2.1
    (fun t h => (neg_le_abs _).trans (hax t h))
  have hBT : B*T=6*exp (-103)+exp (-110) := by dsimp [B]; field_simp
  have hmargin : (a*(5*Z))*(Q s-Q 0)+(B*Z)*s+(∫ t in (0:ℝ)..s,(J t)⁻¹^2*‖self y t‖) < 0.01*Z := by
    rw [hQ₀,sub_zero]
    nlinarith only [hZ,mul_le_mul_of_nonneg_right (hQbound s (right_mem_Icc.mpr hs.1)) (show 0≤5*Z by positivity),
      mul_le_mul_of_nonneg_left (hs.2.trans hcap) (mul_nonneg hB hZ.le), congrArg (· * Z) hBT,
      H.2.2.2, mul_lt_mul_of_pos_right hsmall hZ, mul_lt_mul_of_pos_right hsmall' hZ]
  have hinit := upperRing_axial_bounds hy
  have hm : (1/2)*Z<M y s ∧ M y s<2.01*Z := by
    rw [hM₀] at hm₁ hm₂
    constructor <;> linarith only [hm₁,hm₂,hmargin,hinit.1,hinit.2,hZ]
  have hupper := (div_lt_iff₀ (sq_pos_of_pos (hj s))).mp hm.2
  have hlower := (lt_div_iff₀ (sq_pos_of_pos (hj s))).mp hm.1
  have hre : (φ y s).1 < (1/2)*J s^2*Z := by
    have H' : (φ y s).1<3*R/J s := (lt_div_iff₀ (hj s)).mpr (by
      simpa only [N, mul_comm (J s)] using hr)
    exact H'.trans ((div_lt_iff₀ (hj s)).mpr (by
      convert (hscale s (right_mem_Icc.mpr hs.1)).2 using 1; ring))
  have hnorm : meridionalRadius (φ y s) ≤ (φ y s).1+(φ y s).2 := by
    have hp' : 0<(φ y s).1 ∧ 0<(φ y s).2 := pos s hsK (n+1) y hy
    apply (sq_le_sq₀ (show 0≤meridionalRadius (φ y s) from norm_nonneg _) (add_nonneg hp'.1.le hp'.2.le)).mp
    rw [meridionalRadius_sq]
    nlinarith only [mul_nonneg hp'.1.le hp'.2.le]
  exact ⟨hradial s (right_mem_Icc.mpr hs.1) y hy, by linarith only [hlower],
    by linarith only [hupper], by nlinarith only [hnorm,hre,hupper,mul_pos (sq_pos_of_pos (hj s)) hZ]⟩

end
end EulerBlowup
