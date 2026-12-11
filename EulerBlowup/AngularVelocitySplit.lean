import EulerBlowup.GreenVirialSource
import EulerBlowup.StageInteriorAngular
import EulerBlowup.StageExteriorError

/-! Signed angular velocity after the moving coarser cut. -/
namespace EulerBlowup
open Set MeasureTheory Filter Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

def particleAngularVelocity (x : Plane) (v : Space) : ℝ :=
  angularMultiplier (x.1/x.2)*((x.2*v 0-x.1*v 2)/x.2^2)

private theorem angular_add (x : Plane) (v w : Space) :
    particleAngularVelocity x (v+w) = particleAngularVelocity x v+particleAngularVelocity x w := by
  simp only [particleAngularVelocity,PiLp.add_apply];ring

private theorem angular_linear {x : Plane} (hz : 0<x.2) (a : ℝ) :
    particleAngularVelocity x (exteriorLinear (2*a) (meridionalEmbedding x)) =
      a*(3*(x.1/x.2)*angularMultiplier (x.1/x.2)) := by
  rw [exteriorLinear_meridional]
  simp only [particleAngularVelocity,meridionalEmbedding_coords]
  change _*((x.2*((2*a/2)*x.1)-x.1*(-(2*a)*x.2))/x.2^2)=_
  field_simp [hz.ne'];ring

/-- The radius in the moving cut is fixed only for this identity at time s.
The interior term is estimated after all the velocity terms are reassembled. -/
theorem euler_angular_split {α s ρ a K : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3) (n : ℕ)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hs : 0≤s) (hI : Icc 0 s ⊆ I)
    (hplane : ∀ t∈Icc 0 s, ∀ r, u (meridionalEmbedding (r,0)) t 2=0)
    (hrep : (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)
    (hc : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y∈Upper, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hρ : 0<ρ) (hK : 0≤K)
    (hsource : ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ),
      ‖y‖<ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    (hx : ∀ Y∈upperRing α χ (n+1), meridionalRadius (φ Y s)≤ρ/2) :
    let μ := ringMeasure α χ (n+1)
    let X := fun Y => meridionalEmbedding (φ Y s)
    let F := fun Y => particleAngularVelocity (φ Y s)
    let W := fun Y => transportedRingVelocity α χ (φ · s) q (n+1) (X Y)
    let V := fun Y => ∑' i, transportedRingVelocity α χ (φ · s) q (n+1+1+i) (X Y)
    let B := coarseExteriorImage α χ (φ · s) n ρ
    let O := fun Y => reflectedCutVelocity q B (X Y)-exteriorLinear (2*a) (X Y)
    Integrable (fun Y => F Y (O Y)) μ →
    (∫ Y, F Y (u (X Y) s) ∂μ) ≤ |∫ Y, F Y (W Y) ∂μ| + |∫ Y, F Y (V Y) ∂μ| +
      |a*(∫ Y, 3*((φ Y s).1/(φ Y s).2)*angularMultiplier ((φ Y s).1/(φ Y s).2) ∂μ)| +
      |∫ Y, F Y (O Y) ∂μ| + 260*K*μ.real univ := by
  intro μ X F W V B O hO
  let Φ := (φ · s)
  let U := fun Y => u (X Y) s
  let iV := fun Y => reflectedCutVelocity q (coarseInteriorImage α χ Φ n ρ) (X Y)
  let lV := fun Y => exteriorLinear (2*a) (X Y)
  let θ := fun Y => 3*((Φ Y).1/(Φ Y).2)*angularMultiplier ((Φ Y).1/(Φ Y).2)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  have hsi := hI (right_mem_Icc.mpr hs)
  have hφ := hf.2.1 s hsi
  have G := meridionalFlow_image he hn hf hs hI hplane
  have pos Y (hY : Y∈upperRing α χ (n+1)) := G.2.2.mapsTo (show Y∈Upper from ⟨hY.1,hY.2.1⟩)
  have hX : Continuous X := meridionalEmbedding.continuous.comp hφ.continuous
  have hW : Continuous W := by
    have hsource' := transported_isolatedRing_source_contDiff χ hp hα (n+1) hφ G.2.1 pos
      (fun Y _ => euler_meridional_volume he hn hf hI Y (right_mem_Icc.mpr hs)) (fun Y hY => ht Y ⟨hY.1,hY.2.1⟩) ho
    dsimp only [W];rw [transportedRingVelocity_eq_isolated χ hp hα (n+1) hφ.continuous]
    exact (isolated_biotSavart_contDiff hsource'.1 hsource'.2).continuous.comp hX
  have integ (w : Plane → Space) (hw : Continuous w) : Integrable (fun Y => F Y (w Y)) μ := by
    let A := upperRing α χ (n+1)
    have hr := hφ.continuous.fst.continuousOn (s:=A)
    have hz := hφ.continuous.snd.continuousOn (s:=A)
    have hz' (Y) (hy : Y∈A) := (show 0<(Φ Y).2 from (pos Y hy).2).ne'
    have cw (i : Fin 3) := ((PiLp.continuous_apply 2 _ i).comp hw).continuousOn (s:=A)
    have hh := (angularMultiplier_continuous.comp_continuousOn (hr.div hz hz')).mul
      (((hz.mul (cw 0)).sub (hr.mul (cw 2))).div (hz.pow 2) (fun Y hy => pow_ne_zero 2 (hz' Y hy)))
    have H := hh.integrableOn_compact (μ:=μ) (isCompact_upperRing χ (n+1) hp hα)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (ringMeasure_ae_mem_upperRing α χ (n+1))] at H
  have hU := integ U ((he.space_regular s hsi).1.1.continuous.comp hX)
  have hself := integ W hW
  have hlin := integ lV ((exteriorLinear (2*a)).continuous.comp hX)
  have hinner := interior_angular_integral χ hp hα n hφ.continuous hc hsp ho hρ hK hsource
    (fun Y hy => ⟨(pos Y hy).1,(pos Y hy).2,hx Y hy⟩)
  change Integrable (fun Y => F Y (iV Y)) μ ∧ |∫ Y,F Y (iV Y) ∂μ|≤260*K*μ.real univ at hinner
  have split Y : F Y (U Y) = F Y (W Y)+F Y (O Y)+F Y (lV Y)+F Y (iV Y)+F Y (V Y) := by
    have hh := transported_velocity_moving_split χ hp hα n hφ.continuous G.2.1 G.2.2.surjOn hc hsp ho ht (X Y) ρ
    rw [←congrFun hrep (X Y)] at hh
    have e : U Y=W Y+O Y+lV Y+iV Y+V Y := by
      change u (X Y) s = _;rw [hh]
      change W Y+V Y+reflectedCutVelocity q B (X Y)+iV Y=W Y+(reflectedCutVelocity q B (X Y)-lV Y)+lV Y+iV Y+V Y
      abel
    dsimp only [F];rw [e];simp only [angular_add]
  have hV : Integrable (fun Y => F Y (V Y)) μ := by
    apply ((((hU.sub hself).sub hO).sub hlin).sub hinner.1).congr
    exact Filter.Eventually.of_forall (fun Y => by simp only [Pi.sub_apply];rw [split];ring)
  have E := integral_congr_ae (μ:=μ) (Filter.Eventually.of_forall split)
  have e₁ := integral_add (((hself.add hO).add hlin).add hinner.1) hV
  have e₂ := integral_add ((hself.add hO).add hlin) hinner.1
  have e₃ := integral_add (hself.add hO) hlin
  simp only [Pi.add_apply] at e₁ e₂ e₃
  rw [e₁,e₂,e₃,integral_add hself hO] at E
  have elin : (∫ Y,F Y (lV Y) ∂μ) = a*∫ Y, θ Y ∂μ := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact (ringMeasure_ae_mem_upperRing α χ (n+1)).mono (fun Y hy => angular_linear (pos Y hy).2 a)
  rw [elin] at E
  change (∫ Y,F Y (U Y) ∂μ) ≤ _;rw [E]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _))
    ((le_abs_self _).trans hinner.2)) (le_abs_self _)).trans_eq (by dsimp only [θ,Φ];ring)

end
end EulerBlowup
