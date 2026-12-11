import EulerBlowup.ActiveGreenEnergy
import EulerBlowup.AngularVelocitySplit
import EulerBlowup.AngularTimeSum
import EulerBlowup.AngularFlux
import EulerBlowup.AngularSelfStage

/-! The one-quarter angular bound on the active vortex ring. -/
namespace EulerBlowup
open Set MeasureTheory Filter Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The five velocity terms at the same time are summed before integration.
The Green bound used for the self-induced term follows from the trial geometry. -/
theorem euler_active_ring_angle {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s∈Icc 0 b, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s∈Icc 0 b, Continuous (azimuthalVorticity (q s)) ∧ HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (ht : ∀ s∈Icc 0 b, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hfine : ∀ s∈Icc 0 b, ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1 ≤ 5*supportClockFloor α k*initialZ α k)
    (hsource : ∀ s∈Icc 0 b, let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      let ρ := stageInteriorRadius α n J
      let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ), ‖y‖<ρ ∧ ‖azimuthalVorticity (q s) y‖*ρ ≤ K*cylindricalRadius y)
    (hrad : ∀ s∈Icc 0 b, ∀ Y∈upperRing α χ (n+1), let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      meridionalRadius (φ Y s)≤5*max (J^2) (supportClockFloor α (n+1))*initialZ α (n+1) ∧ J^2*(φ Y s).1≤5*initialR α (n+1))
    (hcap : b≤2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b)
    (hclock : ∀ t∈Icc 0 b, -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) t) ≤
        lambda α*((2:ℝ)^(n+1)-1)+1e-40)
    (hbT : (b:WithTop ℝ)<T) (hstop : (s:WithTop ℝ)≤thresholdStop α T (nextLabelClock α χ φ) (n+1)) :
    let μ := ringMeasure α χ (n+1)
    μ.real {Y | 4*(φ Y s).2 < (φ Y s).1} < μ.real univ/4 := by
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let m := μ.real univ
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W (n+1)
  let L := lambda α*((2:ℝ)^(n+2)-1)
  let C := 4000*sqrt L
  let K := 5*C*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
  let ρ := fun t => stageInteriorRadius α n (J t)
  let a := coarseHalfStrain α χ φ (n+1) (fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)})
  let X := fun t Y => meridionalEmbedding (φ Y t)
  let g := fun t Y => particleAngularVelocity (φ Y t)
  let Z := fun t => ∫ Y, g t Y (u (X t Y) t) ∂μ
  let self := fun t => ∫ Y, g t Y (transportedRingVelocity α χ (φ · t) (q t) (n+1) (X t Y)) ∂μ
  let fine := fun t => ∫ Y, g t Y (∑' i, transportedRingVelocity α χ (φ · t) (q t) (n+1+1+i) (X t Y)) ∂μ
  let outer := fun t => (∫ Y, g t Y (reflectedCutVelocity (q t) (coarseExteriorImage α χ (φ · t) n (ρ t))
    (X t Y)-exteriorLinear (2*a t) (X t Y)) ∂μ)/m
  let linear := fun t => a t*(∫ Y, 3*((φ Y t).1/(φ Y t).2)*angularMultiplier ((φ Y t).1/(φ Y t).2) ∂μ)/m
  have hsub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have hm : 0<m := lt_of_lt_of_le (by positivity [initialR_pos α hp hα (n+1),initialZ_pos α (n+1)] :
      0 < initialR α (n+1)^(1+α)*initialZ α (n+1)/16) (ringMeasure_mass_lower α χ (n+1) hp hα)
  have hK : 0≤K := by dsimp [K,C,supportClockFloor];positivity [initialR_pos α hp hα n,initialZ_pos α (n+1)]
  have hplane t (h : t∈Icc 0 b) r : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0;rw [hrep t h];exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom t (h : t∈Icc 0 b) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  have hw i : ContinuousOn (W i) (Icc 0 b) := (labelStrain_continuousOn_interval χ hp hα i
    (meridionalFlow_joint_continuous he hf hI) (fun y hr hz t h => ((geom t h).2.2.mapsTo ⟨hr,hz⟩).2)).2
  have hJ := ringClock_continuousOn_slab (n:=n+1) (fun i _ => hw i)
  have hpJ t := ringClock_pos W (n+1) t
  have hρ : ContinuousOn ρ (Icc 0 b) := ((continuousOn_const.mul ((hJ.pow 2).sup continuousOn_const)).mul continuousOn_const)
  have hlb : 76800 ≤ lambda α := (beta_mul_lambda_ge α hp hα).trans
    (mul_le_of_le_one_left (lambda_pos α hp hα).le (by unfold beta;linarith))
  have hclock' t (h : t∈Icc 0 b) : -log (J t) ≤ L := by
    apply (hclock t h).trans
    have H := le_mul_of_one_le_right (lambda_pos α hp hα).le (one_le_pow₀ (n:=n+1) (by norm_num : (1:ℝ)≤2))
    change _ ≤ lambda α*(_-1);rw [show n+2=(n+1)+1 from rfl,pow_succ (2:ℝ) (n+1)];linarith only [H,hlb]
  have hE t (h : t∈Icc 0 b) := (euler_active_green_energy χ hp hα n he hn hf hI hrep hq ht hfine hsource hrad hcap h (hclock' t h)).le
  have hself := euler_angular_self_stage χ hp hα (n+1) he hn hf hI hs hbT hstop hrep hq
    (fun t h Y hy => ht t h Y ⟨hy.1,hy.2.1⟩) (hclock b (right_mem_Icc.mpr (hs.1.trans hs.2))) hE
  have hfin := euler_stage_finer_angular χ hp hα (n+1) he hn hf hI hrep hq ht hfine hcap hs
  have hlin := euler_stage_exterior_linear_angular χ hp hα (n+1) he hn hf hI hs hplane ρ hρ hclock hE
  have hlpos := lambda_pos α hp hα
  have hL : 1 ≤ L := le_trans (by linarith : (1:ℝ)≤lambda α) (le_mul_of_one_le_right hlpos.le (by
    have H := one_le_pow₀ (n:=n+1) (by norm_num : (1:ℝ)≤2)
    rw [show n+2=(n+1)+1 from rfl,pow_succ];linarith))
  have hC : 24≤C := by
    have H : 1≤sqrt L := by rw [←sqrt_one];exact sqrt_le_sqrt hL
    dsimp only [C];linarith
  have hCpos : 0<C := by linarith
  have ρeq t : ρ t=C*(5*max ((J t)^2) (supportClockFloor α (n+1))*initialZ α (n+1)) := by dsimp [ρ,stageInteriorRadius,C,L];ring
  have hρpos t : 0<ρ t := by rw [ρeq];positivity [lt_of_lt_of_le (sq_pos_of_pos (hpJ t)) (le_max_left _ (supportClockFloor α (n+1))),initialZ_pos α (n+1)]
  have hobs t (h : t∈Icc 0 b) Y (hy : Y∈upperRing α χ (n+1)) : meridionalRadius (φ Y t)≤ρ t/C := by
    apply (le_div_iff₀ hCpos).mpr;rw [ρeq,mul_comm C]
    exact mul_le_mul_of_nonneg_right (hrad t h Y hy).1 hCpos.le
  have hout := euler_stage_exterior_error_angular χ hp hα n he hn hf hI hs hrep hq ht ρ hρ (fun t _ => hρpos t)
    (fun t h Y hy => (hobs t h Y hy).trans (by change _≤2*ρ t/C;gcongr;linarith [hρpos t])) (hclock' s hs)
  change IntervalIntegrable self volume 0 s ∧ _ at hself
  change IntervalIntegrable fine volume 0 s ∧ _ at hfin
  change IntervalIntegrable linear volume 0 s ∧ _ at hlin
  have hm' := angular_exit_mass_and_euler_flux_integrable χ hp hα (n+1) he hf (hsub.trans hI) hs.1
    (fun Y hy t h => ((geom t (hsub h)).2.2.mapsTo (show Y∈Upper from ⟨hy.1,hy.2.1⟩)).2)
  simp_rw [mul_comm (u (meridionalEmbedding _) _ 0) (φ _ _).2] at hm'
  have small := interior_angular_time_bound hp hα n hs.1 (hs.2.trans hcap)
  apply angular_mass_lt_quarter_of_split (m:=m) (U:=Z) (W:=self) (V:=fine) (L:=linear) (O:=outer)
    hs.1 hm hm'.1 hm'.2 hself hfin hlin hout.2 small
  intro t h
  have h' := hsub h
  have htI : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right h'.2
  have H := euler_angular_split (a:=a t) χ hp hα n he hn hf h'.1 (htI.trans hI)
    (fun t' h => hplane t' (htI h)) (hrep t h') (hq t h').1 (hq t h').2.1 (hq t h').2.2 (ht t h') (hρpos t) hK
    (hsource t h') (fun Y hy => (hobs t h' Y hy).trans (div_le_div_of_nonneg_left (hρpos t).le (by norm_num) (by linarith)))
    (hout.1 t h')
  dsimp only [linear,outer]
  rw [abs_div,abs_of_pos hm,div_mul_cancel₀ _ hm.ne',abs_div,abs_of_pos hm,div_mul_cancel₀ _ hm.ne']
  exact H

end
end EulerBlowup
