import EulerBlowup.EulerClock
import EulerBlowup.IntegratedClock
import EulerBlowup.AxialCompression

/-! The time integral of the Euler axial strain and the sign of the initial clock derivative. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ

@[simp] theorem meridionalClock_initial {φ : Plane → ℝ → Plane}
    (h : ∀ Y, φ Y 0 = Y) : meridionalClock φ 0 = 1 := by
  simp [meridionalClock,h]

theorem ClassicalEulerOn.continuousOn_axial_strain {α : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (h : ClassicalEulerOn α I u₀ u p) :
    ContinuousOn (fun s => fderiv ℝ (u · s) 0 axialUnitVector 2) I := by
  have hD := h.joint_continuity.2.comp (f := fun s : ℝ => ((0 : Space),s))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨mem_univ _,hs⟩)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
    (hD.clm_apply (continuousOn_const (c := axialUnitVector)))

/-- The signed determinant of the actual meridional flow is the exponential
of half the integral of the axial Euler strain. -/
theorem eulerClock_eq_exp_axial_strain {I : Set ℝ} {α t : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (h : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (ht : 0 ≤ t) (hI : Icc 0 t ⊆ I)
    (hc : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 t))
    (hd : ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (φ · q.2) q.1) (univ ×ˢ Icc 0 t))
    (ho : ∀ s ∈ Icc 0 t, φ (0,0) s = (0,0)) :
    meridionalClock φ t = Real.exp ((∫ s in (0:ℝ)..t, fderiv ℝ (u · s) 0 axialUnitVector 2)/2) :=
  clock_eq_exp_axial_integral ht (h.continuousOn_axial_strain.mono hI)
    (meridionalClock_initial hf.1) (fun s hs => eulerClock_hasDerivWithinAt h hn hf hI hc hd hs (ho s hs))

/-- At the initial time the actual prescribed velocity gives a strictly negative
right derivative on every positive time interval of classical existence. -/
theorem eulerClock_initial_derivative_negative {I : Set ℝ} {α b : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (h : ClassicalEulerOn α I (initialVelocity α χ) u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hb : 0 < b) (hI : Icc 0 b ⊆ I)
    (hc : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hd : ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (φ · q.2) q.1) (univ ×ˢ Icc 0 b)) :
    derivWithin (meridionalClock φ) (Icc 0 b) 0 < 0 := by
  have h0 := left_mem_Icc.mpr hb.le
  have h' := eulerClock_hasDerivWithinAt h hn hf hI hc hd h0 (hf.1 (0,0))
  rw [h'.derivWithin (uniqueDiffOn_Icc hb _ h0),meridionalClock_initial hf.1,one_mul,
    show (u · 0) = initialVelocity α χ from funext h.initial]
  exact div_neg_of_neg_of_pos (initialVelocity_axial_strictly_negative χ hp hα) (by norm_num)

end
end EulerBlowup
