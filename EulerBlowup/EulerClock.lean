import EulerBlowup.AxisDivergence
import EulerBlowup.ClockGeometry
import EulerBlowup.FlowVariation

/-! The meridional determinant and the axial Euler strain. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

local notation "Plane" => ℝ × ℝ
def meridionalProjection : Space →L[ℝ] Plane :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))

theorem plane_jacobian_derivative {D : ℝ → Plane →L[ℝ] Plane} {I : Set ℝ} {s : ℝ}
    {B : Plane →L[ℝ] Plane} (hd : HasDerivWithinAt D (B.comp (D s)) I s) :
    HasDerivWithinAt (fun t => LinearMap.det (D t).toLinearMap)
      (((B (1,0)).1 + (B (0,1)).2) * LinearMap.det (D s).toLinearMap) I s := by
  have h (v : Plane) : HasDerivWithinAt (fun t => D t v) (B (D s v)) I s := by
    simpa using hd.clm_apply (hasDerivWithinAt_const s I v)
  have ha (v : Plane) : HasDerivWithinAt (fun t => (D t v).1) (B (D s v)).1 I s := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h v)
  have hb (v : Plane) : HasDerivWithinAt (fun t => (D t v).2) (B (D s v)).2 I s := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h v)
  have h' := ((ha (1,0)).mul (hb (0,1))).sub ((ha (0,1)).mul (hb (1,0)))
  have hB (v : Plane) : B v = v.1 • B (1,0) + v.2 • B (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  simp only [meridional_det]
  convert h' using 1
  simp only [hB (D s (1,0)), hB (D s (0,1)), Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem meridionalEmbedding_coords (p : Plane) :
    meridionalEmbedding p = WithLp.toLp 2 ![p.1,0,p.2] := by
  ext i
  fin_cases i <;> simp [meridionalEmbedding,PiLp.add_apply,PiLp.smul_apply]

theorem meridionalFlow_variational {I : Set ℝ} {α T : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (hEuler : ClassicalEulerOn α I u₀ u p)
    (hflow : IsMeridionalFlowOn I u φ) (hI : Icc 0 T ⊆ I)
    (hcφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 T))
    (hcDφ : ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (φ · q.2) q.1) (univ ×ˢ Icc 0 T))
    (y : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => fderiv ℝ (φ · s) y)
      ((meridionalProjection.comp ((fderiv ℝ (u · t) (meridionalEmbedding (φ y t))).comp
        meridionalEmbedding)).comp (fderiv ℝ (φ · t) y)) (Icc 0 T) t := by
  let v := fun (y : Plane) s => meridionalProjection (u (meridionalEmbedding y) s)
  let B := fun (y : Plane) s => meridionalProjection.comp
    ((fderiv ℝ (u · s) (meridionalEmbedding y)).comp meridionalEmbedding)
  have hv (y : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) : HasFDerivAt (v · s) (B y s) y :=
    meridionalProjection.hasFDerivAt.comp y
      (((hEuler.space_regular s (hI hs)).1.1.differentiable one_ne_zero _).hasFDerivAt.comp y
        meridionalEmbedding.hasFDerivAt)
  have hpar := (meridionalEmbedding.continuous.comp_continuousOn hcφ).prodMk continuous_snd.continuousOn
  have hm : MapsTo (fun q : Plane × ℝ => (meridionalEmbedding (φ q.1 q.2), q.2))
      (univ ×ˢ Icc 0 T) (univ ×ˢ I) := fun _ h => ⟨mem_univ _,hI h.2⟩
  obtain ⟨hvel,hDvel⟩ := hEuler.joint_continuity
  have hcv : ContinuousOn (fun q : Plane × ℝ => v (φ q.1 q.2) q.2) (univ ×ˢ Icc 0 T) :=
    meridionalProjection.continuous.comp_continuousOn (hvel.comp hpar hm)
  have hcB : ContinuousOn (fun q : Plane × ℝ => B (φ q.1 q.2) q.2) (univ ×ˢ Icc 0 T) :=
    continuousOn_const.clm_comp ((hDvel.comp hpar hm).clm_comp continuousOn_const)
  have hDc : ContinuousOn (fun q : Plane × ℝ => (fderiv ℝ (v · q.2) (φ q.1 q.2)).comp
      (fderiv ℝ (φ · q.2) q.1)) (univ ×ˢ Icc 0 T) :=
    (hcB.clm_comp hcDφ).congr (fun q hq => by rw [(hv _ _ hq.2).fderiv])
  have hode (y : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (φ y) (v (φ y s) s) (Icc 0 T) s := by
    simpa [v,meridionalProjection,meridionalEmbedding_coords] using (hflow.2.2 s (hI hs) y).mono hI
  have hvtime (y : Plane) : ContinuousOn (fun s => v (φ y s) s) (Icc 0 T) :=
    hcv.comp (f := fun s : ℝ => (y,s)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨mem_univ _,hs⟩)
  have h := flow_variational_eq (E := Plane) (u := v) (F := φ) (T := T) hflow.1 hode
    (fun y s hs => (hv (φ y s) s hs).differentiableAt)
    (fun y s hs => (hflow.2.1 s (hI hs)).differentiable one_ne_zero y) hvtime hDc y t ht
  rw [(hv (φ y t) t ht).fderiv] at h
  exact h

/-- The clock equation at every time, including the initial time via the right derivative.
Only the particle equation, regularity of the flow, no swirl and incompressibility enter. -/
theorem eulerClock_hasDerivWithinAt {I : Set ℝ} {α T : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (hEuler : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hflow : IsMeridionalFlowOn I u φ) (hI : Icc 0 T ⊆ I)
    (hcφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 T))
    (hcDφ : ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (φ · q.2) q.1) (univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (ho : φ (0,0) t = (0,0)) :
    HasDerivWithinAt (meridionalClock φ) (meridionalClock φ t *
      (fderiv ℝ (u · t) 0 (EuclideanSpace.single 2 1) 2)/2) (Icc 0 T) t := by
  let B := fun (y : Plane) s => meridionalProjection.comp
    ((fderiv ℝ (u · s) (meridionalEmbedding y)).comp meridionalEmbedding)
  have hvar' := meridionalFlow_variational hEuler hflow hI hcφ hcDφ (0,0) ht
  rw [ho] at hvar'
  change HasDerivWithinAt (fun s => fderiv ℝ (φ · s) (0,0))
    ((B (0,0) t).comp (fderiv ℝ (φ · t) (0,0))) (Icc 0 T) t at hvar'
  have htrace := axial_derivative_of_noSwirl (hI ht) hn 0
    ((hEuler.space_regular t (hI ht)).1.1.differentiable one_ne_zero _) (hEuler.divergence_free t (hI ht) _)
  have hs : (B (0,0) t (1,0)).1 + (B (0,0) t (0,1)).2 =
      (fderiv ℝ (u · t) 0 (EuclideanSpace.single 2 1) 2)/2 := by
    simp [B,meridionalProjection,meridionalEmbedding]
    have hz : (EuclideanSpace.single (2 : Fin 3) (0:ℝ) : Space) = 0 := by ext i; simp
    rw [hz] at htrace
    change (fderiv ℝ (u · t) 0 (EuclideanSpace.single 0 1) 0) +
      (fderiv ℝ (u · t) 0 (EuclideanSpace.single 2 1) 2) = _
    linarith
  have h := plane_jacobian_derivative hvar'
  rw [hs] at h
  convert h using 1
  dsimp [meridionalClock]
  ring

end
end EulerBlowup
