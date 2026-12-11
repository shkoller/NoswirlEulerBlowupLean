import EulerBlowup.MaterialEdge
import EulerBlowup.CylindricalVolume
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The circulation per unit label area for the image of a small rectangle.
Only first spatial derivatives of the velocity and flow occur. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

private def dotMap (x : Plane) : Plane →L[ℝ] ℝ :=
  x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem dotMap_apply (x y : Plane) : dotMap x y = planeDot x y := rfl

private theorem continuous_dot {X : Type*} [TopologicalSpace X] {f g : X → Plane}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => planeDot (f x) (g x) :=
  (hf.fst.mul hg.fst).add (hf.snd.mul hg.snd)

private theorem segment_difference {f : Plane → Plane} (hc : ContDiff ℝ 1 f) (a d : Plane) :
    f (a+d)-f a = ∫ t in (0:ℝ)..1, fderiv ℝ f (a+t • d) d := by
  have hd t : HasDerivAt (fun t:ℝ => f (a+t • d)) (fderiv ℝ f (a+t • d) d) t := by
    simpa using ((hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add a))
  have hC : Continuous fun t:ℝ => (fderiv ℝ f (a+t • d)) d :=
    ((hc.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hC.intervalIntegrable 0 1)).symm

private def averagedDerivative (f : Plane → Plane) (a : Plane) (h : ℝ) (w : Plane) : Plane :=
  ∫ τ in (0:ℝ)..1, fderiv ℝ f (a+(τ*h) • w) w

private theorem averagedDerivative_continuous {f : Plane → Plane} (hf : ContDiff ℝ 1 f) (a : Plane) :
    Continuous fun x : ℝ × Plane => averagedDerivative f a x.1 x.2 := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous fun p : (ℝ × Plane) × ℝ => fderiv ℝ f (a+(p.2*p.1.1) • p.1.2) p.1.2
  exact ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (by fun_prop)

private theorem edge_increment {f : Plane → Plane} (hf : ContDiff ℝ 1 f) (a w : Plane) (h : ℝ) :
    f (a+h • w) = f a+h • averagedDerivative f a h w := by
  have e := segment_difference hf a (h • w)
  simp only [smul_smul,map_smul, intervalIntegral.integral_smul] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

/-- The quadratic remainder of one material edge, after its constant
velocity contribution has been removed. The expression extends to h=0. -/
private def edgeRemainder (v Φ : Plane → Plane) (a c d : Plane) (h : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, planeDot (averagedDerivative (v ∘ Φ) a h (c+t • d))
    (fderiv ℝ Φ (a+h • (c+t • d)) d)

private theorem edgeRemainder_continuous {v Φ : Plane → Plane} (hv : ContDiff ℝ 1 v)
    (hΦ : ContDiff ℝ 1 Φ) (a c d : Plane) : Continuous (edgeRemainder v Φ a c d) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous fun p : ℝ × ℝ => planeDot (averagedDerivative (v ∘ Φ) a p.1 (c+p.2 • d))
    (fderiv ℝ Φ (a+p.1 • (c+p.2 • d)) d)
  apply continuous_dot
  · exact (averagedDerivative_continuous (hv.comp hΦ) a).comp (continuous_fst.prodMk (by fun_prop))
  · exact ((hΦ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const

private theorem edge_expansion {v Φ : Plane → Plane} (hv : ContDiff ℝ 1 v)
    (hΦ : ContDiff ℝ 1 Φ) (a c d : Plane) (h : ℝ) :
    materialEdge v Φ (a+h • c) (h • d) =
      planeDot (v (Φ a)) (Φ ((a+h • c)+h • d)-Φ (a+h • c)) + h^2*edgeRemainder v Φ a c d h := by
  let f := v ∘ Φ
  let p := fun t:ℝ => a+h • (c+t • d)
  let X := fun t:ℝ => fderiv ℝ Φ (p t) d
  let A := fun t:ℝ => averagedDerivative f a h (c+t • d)
  have hp t : (a+h • c)+t • h • d = p t := by
    dsimp only [p]; rw [smul_add,smul_smul,smul_smul,mul_comm h t,add_assoc]
  have hx : Continuous X := ((hΦ.continuous_fderiv one_ne_zero).comp (by dsimp [p]; fun_prop)).clm_apply continuous_const
  have ha : Continuous A := (averagedDerivative_continuous (hv.comp hΦ) a).comp
    (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))
  have e t : planeDot (v (Φ ((a+h • c)+t • h • d))) ((fderiv ℝ Φ ((a+h • c)+t • h • d)) (h • d)) =
      planeDot (f a) (h • X t)+h^2*planeDot (A t) (X t) := by
    rw [hp, map_smul]
    change planeDot (f (a+h • (c+t • d))) (h • X t) = _
    have H : f (a+h • (c+t • d)) = f a+h • A t := edge_increment (hv.comp hΦ) a (c+t • d) h
    rw [H]
    dsimp [planeDot,A];ring
  have he := segment_difference hΦ (a+h • c) (h • d)
  simp only [hp,map_smul] at he
  have intX : IntervalIntegrable (fun t => h • X t) volume 0 1 :=
    (continuous_const.smul hx).intervalIntegrable 0 1
  unfold materialEdge
  simp_rw [e]
  have h₁ : IntervalIntegrable (fun t => planeDot (f a) (h • X t)) volume 0 1 :=
    (continuous_dot continuous_const (continuous_const.smul hx)).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t => h^2*planeDot (A t) (X t)) volume 0 1 :=
    (continuous_const.mul (continuous_dot ha hx)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul]
  congr 1
  exact ((dotMap (f a)).intervalIntegral_comp_comm intX).trans
    (congrArg (dotMap (f a)) he.symm)

private theorem edgeRemainder_zero (v Φ : Plane → Plane) (a c d : Plane) :
    edgeRemainder v Φ a c d 0 =
      planeDot (fderiv ℝ (v ∘ Φ) a c) (fderiv ℝ Φ a d) +
      (∫ t in (0:ℝ)..1,t) * planeDot (fderiv ℝ (v ∘ Φ) a d) (fderiv ℝ Φ a d) := by
  simp only [edgeRemainder,averagedDerivative,mul_zero,zero_smul,add_zero,
    intervalIntegral.integral_const,sub_zero,one_smul,map_add,map_smul]
  have e (x y z : Plane) (t : ℝ) :
      planeDot (x+t • y) z = planeDot x z+t*planeDot y z := by dsimp [planeDot];ring
  simp_rw [e]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const,intervalIntegral.integral_const]
  · simp
  · exact continuous_const.intervalIntegrable 0 1
  · exact (continuous_id.mul continuous_const).intervalIntegrable 0 1

private def horizontal : Plane := (1,0)
private def vertical : Plane := (0,1)

private def rectangleRemainder (v Φ : Plane → Plane) (a : Plane) (h : ℝ) : ℝ :=
  edgeRemainder v Φ a 0 horizontal h + edgeRemainder v Φ a horizontal vertical h -
    edgeRemainder v Φ a vertical horizontal h - edgeRemainder v Φ a 0 vertical h

private theorem rectangle_expansion {v Φ : Plane → Plane} (hv : ContDiff ℝ 1 v)
    (hΦ : ContDiff ℝ 1 Φ) (a : Plane) (h : ℝ) :
    materialRectangle v Φ a h = h^2*rectangleRemainder v Φ a h := by
  have he : h • horizontal = (h,0) := by simp [horizontal,Prod.smul_mk]
  have hd : h • vertical = (0,h) := by simp [vertical,Prod.smul_mk]
  have e₁ := edge_expansion hv hΦ a 0 horizontal h
  have e₂ := edge_expansion hv hΦ a horizontal vertical h
  have e₃ := edge_expansion hv hΦ a vertical horizontal h
  have e₄ := edge_expansion hv hΦ a 0 vertical h
  simp only [smul_zero,add_zero,he,hd] at e₁ e₂ e₃ e₄
  have corner : a+(0,h)+(h,0) = a+(h,0)+(0,h) := by abel
  simp only [materialRectangle,rectangleRemainder,e₁,e₂,e₃,e₄,corner,planeDot,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem rectangleRemainder_zero (v Φ : Plane → Plane) (a : Plane) :
    rectangleRemainder v Φ a 0 =
      planeDot (fderiv ℝ (v ∘ Φ) a horizontal) (fderiv ℝ Φ a vertical) -
      planeDot (fderiv ℝ (v ∘ Φ) a vertical) (fderiv ℝ Φ a horizontal) := by
  simp only [rectangleRemainder,edgeRemainder_zero,map_zero,planeDot,Prod.fst_zero,Prod.snd_zero]
  ring

private theorem plane_curl_pullback (B A : Plane →L[ℝ] Plane) :
    planeDot (B (A horizontal)) (A vertical) - planeDot (B (A vertical)) (A horizontal) =
      ((B horizontal).2-(B vertical).1)*LinearMap.det A.toLinearMap := by
  have coords (x : Plane) : B x = x.1 • B horizontal + x.2 • B vertical := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [horizontal,vertical]
  rw [meridional_det,coords (A horizontal),coords (A vertical)]
  dsimp [planeDot,horizontal,vertical]
  ring

/-- The counterclockwise material circulation divided by the initial rectangle area.
The vorticity component in cylindrical conventions has the opposite sign. -/
theorem materialRectangle_div_area {v Φ : Plane → Plane} (hv : ContDiff ℝ 1 v)
    (hΦ : ContDiff ℝ 1 Φ) (a : Plane) :
    Tendsto (fun h : ℝ => materialRectangle v Φ a h/h^2) (𝓝[>] 0)
      (𝓝 (((fderiv ℝ v (Φ a) (1,0)).2-(fderiv ℝ v (Φ a) (0,1)).1) *
        LinearMap.det (fderiv ℝ Φ a).toLinearMap)) := by
  have hc : Continuous (rectangleRemainder v Φ a) :=
    (((edgeRemainder_continuous hv hΦ a 0 horizontal).add
      (edgeRemainder_continuous hv hΦ a horizontal vertical)).sub
      (edgeRemainder_continuous hv hΦ a vertical horizontal)).sub
      (edgeRemainder_continuous hv hΦ a 0 vertical)
  have hlim := (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [rectangleRemainder_zero,fderiv_comp a (hv.differentiable one_ne_zero _) (hΦ.differentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,plane_curl_pullback] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [rectangle_expansion hv hΦ]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (ne_of_gt hh))).symm

end
end EulerBlowup
