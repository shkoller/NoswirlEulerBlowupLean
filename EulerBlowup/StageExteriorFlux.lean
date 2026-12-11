import EulerBlowup.MovingStrain
import EulerBlowup.StageConeMass

/-! Linear exterior angular velocity on the time-dependent exterior label set. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem linear_multiplier_le (a : ℝ) :
    0 ≤ 3*a*angularMultiplier a ∧ 3*a*angularMultiplier a ≤ (Icc (2:ℝ) 4).indicator (fun _ => 9) a := by
  by_cases ha : a ∈ Icc (2:ℝ) 4
  · have hp := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)
    rw [indicator_of_mem ha]
    have hm : angularMultiplier a ≤ 3/4 := by unfold angularMultiplier; rw [max_eq_right hp]; nlinarith [sq_nonneg (a-3)]
    have h0 : 0 ≤ angularMultiplier a := mul_nonneg (by norm_num) (le_max_left ..)
    exact ⟨by nlinarith [mul_nonneg (show 0 ≤ a by linarith [ha.1]) h0],
      (mul_le_mul_of_nonneg_left hm (by linarith [ha.1])).trans (by linarith [ha.2])⟩
  · have hn : (a-2)*(4-a) ≤ 0 := by
      by_cases h : a ≤ 2
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by have hh : ¬a ≤ 4 := fun h' => ha ⟨(le_of_not_ge h),h'⟩; linarith)
    simp [angularMultiplier, max_eq_left hn, ha]

/-- The contribution of the linear velocity (a r, -2 a z) to angular transport,
divided by the mass of vortex ring n, stays below 10⁻¹⁶. The exterior half-strain
a is recomputed at every integration time using the moving radius ρ. -/
theorem euler_stage_exterior_linear_angular {α b s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 b))
    (hclock : ∀ t ∈ Icc 0 b, -Real.log (ringClock (labelStrain (ringMeasure α χ) φ) n t) ≤ lambda α*((2:ℝ)^n-1)+1e-40)
    (henergy : ∀ t ∈ Icc 0 b, let μ := ringMeasure α χ n
      ringClock (labelStrain (ringMeasure α χ) φ) n t ^ 4 *
        (2*π*(∫ Y, ∫ Y', meridionalGreen (φ Y t) (φ Y' t) ∂μ ∂μ)) ≤ 600*initialR α n^(3+α)*μ.real univ) :
    let μ := ringMeasure α χ n
    let a := coarseHalfStrain α χ φ n (fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)})
    let F := fun t => a t * (∫ Y, 3*((φ Y t).1/(φ Y t).2)*angularMultiplier ((φ Y t).1/(φ Y t).2) ∂μ)/μ.real univ
    IntervalIntegrable F volume 0 s ∧ (∫ t in (0:ℝ)..s, |F t|) < 1e-16 := by
  classical
  let K := Icc (0:ℝ) b
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let m := μ.real univ
  let D := fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)}
  let a := coarseHalfStrain α χ φ n D
  let L := lambda α*((2:ℝ)^(n+1)-1)
  let v := fun t Y => (φ Y t).1/(φ Y t).2
  let g := fun t Y => 3*v t Y*angularMultiplier (v t Y)
  let f := fun t => (∫ Y, g t Y ∂μ)/m
  let F := fun t => a t*f t
  let B := K ×ˢ (univ : Set Plane)
  have hsub : Icc 0 s ⊆ K := Icc_subset_Icc_right hs.2
  have hB : IsClosed B := isClosed_Icc.prod isClosed_univ
  have hc : ContinuousOn (fun z : ℝ × Plane => φ z.2 z.1) B :=
    (meridionalFlow_joint_continuous he hf hI).comp (continuous_snd.prodMk continuous_fst).continuousOn (fun z hz => ⟨mem_univ _, hz.1⟩)
  have hD : MeasurableSet {z : ℝ × Plane | z.2 ∈ D z.1 ∧ z.1 ∈ K} := by
    simpa [B,D,and_comm] using (hB.isClosed_le (hρ.comp continuous_fst.continuousOn (fun z hz => hz.1))
      (continuous_meridionalRadius.continuousOn.comp hc (mapsTo_univ _ _))).measurableSet
  have geom (t) (h : t ∈ K) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  have ha := integral_coarseHalfStrain_le χ hp hα φ n he hf hI D hD
    (fun Y hy hz t ht => ((geom t ht).2.2.mapsTo ⟨hy,hz⟩).2) hs
  have ha₀ (t) (ht : t∈K) : 0 ≤ a t := (coarseHalfStrain_bounds χ hp hα n φ D t (hf.2.1 t (hI ht)).continuous
    (fun _ Y hY => ((geom t ht).2.2.mapsTo ⟨hY.1,hY.2.1⟩).2)).1
  have hm : 0 < m := lt_of_lt_of_le (by positivity [initialR_pos α hp hα n, initialZ_pos α n] : 0 < initialR α n^(1+α)*initialZ α n/16)
    (ringMeasure_mass_lower α χ n hp hα)
  have hl := lambda_pos α hp hα
  have hL : 0 < L := mul_pos hl (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)))
  let Φ := B.piecewise (fun z : ℝ × Plane => φ z.2 z.1) (fun _ => 0)
  have hΦ : Measurable Φ := hc.measurable_piecewise continuousOn_const hB.measurableSet
  let V := fun z => (Φ z).1/(Φ z).2
  have hV : Measurable V := hΦ.fst.div hΦ.snd
  have hG : Measurable (fun z => 3*V z*angularMultiplier (V z)) :=
    (hV.const_mul _).mul (angularMultiplier_continuous.measurable.comp hV)
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Icc 0 s)) := by
    apply (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div_const m |>.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := s))] with t ht
    simp [V,Φ,show ∀ y : Plane, (t,y)∈B from fun _ => ⟨hsub ht,mem_univ _⟩,f,g,v]
  have hbound (t) (ht : t∈K) : 0 ≤ f t ∧ f t ≤ 1e-16/L := by
    let A := {Y | 2*(φ Y t).2 ≤ (φ Y t).1 ∧ (φ Y t).1 ≤ 4*(φ Y t).2}
    have hA : MeasurableSet A := by
      have h := (hf.2.1 t (hI ht)).continuous.measurable
      exact (measurableSet_le (h.snd.const_mul 2) h.fst).inter (measurableSet_le h.fst (h.snd.const_mul 4))
    let H := A.indicator (fun _ => (9:ℝ))
    have hi : Integrable H μ := (integrable_const _).indicator hA
    have hdom : ∀ᵐ Y ∂μ, g t Y ≤ H Y := by
      filter_upwards [ringMeasure_ae_mem_upperRing α χ n] with Y hY
      have hz := ((geom t ht).2.2.mapsTo ⟨hY.1,hY.2.1⟩).2
      have eq : v t Y ∈ Icc (2:ℝ) 4 ↔ Y∈A := and_congr (le_div_iff₀ hz) (div_le_iff₀ hz)
      obtain h | h := em (Y∈A)
      · simpa only [g,H,indicator_of_mem h,indicator_of_mem (eq.mpr h)] using (linear_multiplier_le (v t Y)).2
      · simpa only [g,H,indicator_of_notMem h,indicator_of_notMem (fun h' => h (eq.mp h'))] using (linear_multiplier_le (v t Y)).2
    have hgi : Integrable (g t) μ := by
      apply hi.mono' ?_ ?_
      · have h := (hf.2.1 t (hI ht)).continuous.measurable
        exact (((h.fst.div h.snd).const_mul 3).mul (angularMultiplier_continuous.measurable.comp (h.fst.div h.snd))).aestronglyMeasurable
      · filter_upwards [hdom] with Y hY
        rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g t Y from (linear_multiplier_le _).1)]
    have hgi' : ∫ Y, g t Y ∂μ ≤ 9*μ.real A := by
      calc _ ≤ ∫ Y, H Y ∂μ := integral_mono_ae hgi hi hdom
           _ = _ := by simp [H, integral_indicator hA, smul_eq_mul, mul_comm]
    have hsector := euler_stage_angular_cone_mass χ hp hα n he hn hf hI ht hplane (hclock t ht) (henergy t ht)
    change 9*L*(μ.real A/m) < _ at hsector
    exact ⟨div_nonneg (integral_nonneg fun Y => (linear_multiplier_le _).1) hm.le,
      (div_le_div_of_nonneg_right hgi' hm.le).trans ((le_div_iff₀ hL).mpr (by linarith only [show (9*μ.real A/m)*L = 9*L*(μ.real A/m) by ring,hsector]))⟩
  have hai := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp ha.1
  have hi : IntervalIntegrable F volume 0 s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    apply (hai.mul_const (1e-16/L)).mono' (hai.aestronglyMeasurable.mul hfmeas) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := s))] with t ht
    change ‖a t*f t‖ ≤ a t*(1e-16/L)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha₀ _ (hsub ht)) (hbound _ (hsub ht)).1)]
    exact mul_le_mul_of_nonneg_left (hbound _ (hsub ht)).2 (ha₀ _ (hsub ht))
  have hβ : beta α ≤ 1/16 := by unfold beta; linarith
  have hll : 76800 ≤ lambda α := (beta_mul_lambda_ge α hp hα).trans (mul_le_of_le_one_left hl.le (by linarith))
  have hprev : -Real.log (ringClock (labelStrain (ringMeasure α χ) φ) n s) < L := by
    have hgap := le_mul_of_one_le_right hl.le (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ)≤2))
    dsimp [L];rw [pow_succ];linarith only [hclock s hs,hgap,hll]
  have hFi : (∫ t in (0:ℝ)..s, |F t|) < 1e-16 := by
    calc _ ≤ ∫ t in (0:ℝ)..s, a t * (1e-16/L) := intervalIntegral.integral_mono_on hs.1 hi.abs (ha.1.mul_const _) (by
           intro t ht; change |a t*f t| ≤ a t*(1e-16/L); rw [abs_of_nonneg (mul_nonneg (ha₀ t (hsub ht)) (hbound t (hsub ht)).1)]
           exact mul_le_mul_of_nonneg_left (hbound t (hsub ht)).2 (ha₀ t (hsub ht)))
         _ < _ := by rw [intervalIntegral.integral_mul_const]; exact (mul_lt_mul_of_pos_right (ha.2.trans_lt hprev) (by positivity : 0 < 1e-16/L)).trans_eq (by field_simp)
  simpa only [F,f,a,D,m,g,v,mul_div_assoc] using And.intro hi hFi

end
end EulerBlowup
