import EulerBlowup.ClassicalBreakdown
import EulerBlowup.AzimuthalCurl
import EulerBlowup.TransportedSupport
import EulerBlowup.ClockContinuation

/-! The clock bound and collapse for a physical Euler solution with the symmetries of the datum. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

private theorem equatorial_zero_of_reflection {v : Space → Space}
    (H : ∀ x, v (reflectAxial x) = reflectAxial (v x)) (r : ℝ) :
    v (meridionalEmbedding (r,0)) 2 = 0 := by
  have h := congrArg (fun x : Space => x 2) (H (meridionalEmbedding (r,0)))
  simpa [meridionalEmbedding_coords,reflectAxial] using (show _ from eq_zero_of_neg_eq (by
    simpa [meridionalEmbedding_coords,reflectAxial] using h.symm))

/-- The full transported azimuthal curl, its compact support and parity follow
from Euler and the reflection symmetries, at the regularity of Kelvin circulation. -/
theorem euler_physical_vorticity {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (hz : ∀ s∈classicalTimes T, ∀ x, u (reflectAxial x) s = reflectAxial (u x s))
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b)) :
    let q := fun s r z => meridionalCurl (u · s) (r,z)
    (∀ s∈classicalTimes T, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2) ∧
    (∀ s∈classicalTimes T, velocityCurl (u · s) = azimuthalVorticity (q s)) ∧
    ∀ s∈classicalTimes T, Measurable (Function.uncurry (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z := by
  have slab (b : ℝ) (h:b∈classicalTimes T) : Icc 0 b ⊆ classicalTimes T :=
    fun _ hs => ⟨hs.1,(WithTop.coe_le_coe.mpr hs.2).trans_lt h.2⟩
  have transport s (hs:s∈classicalTimes T) (Y : Plane) (hy:Y∈Upper) := (meridionalCurl_transport he hn hf
    (slab s hs) (hP s hs) Y hy.1 (right_mem_Icc.mpr hs.1)).trans (congrArg
    (fun q => (φ Y s).1/Y.1*q) (meridionalCurl_initial χ hp hα Y hy.1))
  refine ⟨transport,fun t ht => noSwirl_velocityCurl hn ht ((he.space_regular t ht).1.1.differentiable one_ne_zero),?_⟩
  intro s hs
  have odd := meridionalCurl_odd ((he.space_regular s hs).1.1.differentiable one_ne_zero) (hz s hs)
  have img := meridionalFlow_image he hn hf hs.1 (slab s hs) (fun t ht => equatorial_zero_of_reflection (v := (u · t)) (hz t (slab s hs ht)))
  have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).continuous.comp
    (he.space_regular s hs).1.curl_regular.1).comp meridionalEmbedding.continuous
  exact ⟨hc.measurable,transportedVorticity_hasCompactSupport χ hp hα (hf.2.1 s hs).continuous
    odd img.2.2.surjOn (transport s hs),odd⟩

/-- Geometric finite lifetime for the prescribed datum with no vorticity transport
or continuation hypothesis. The lifespan is allowed to be infinite in the premises. -/
theorem symmetricEuler_finite_lifespan {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (hz : ∀ s∈classicalTimes T, ∀ x, u (reflectAxial x) s = reflectAxial (u x s))
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    {β₀ : ℝ} (hβ : 0<β₀) (hβ' : β₀<(1-3*α)/32) :
    ∃ C : ℝ, 0<C ∧ (∀ t∈classicalTimes T, 0<meridionalClock φ t^β₀ ∧
      meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t) ∧ T ≤ ((2/(β₀*C):ℝ):WithTop ℝ) ∧ T ≠ ⊤ := by
  obtain ⟨ht,hcurl,hvort⟩ := euler_physical_vorticity χ hp hα he hn hf hz hP
  exact euler_finite_lifespan_of_transport χ hp hα hT he hn hf ht hcurl hvort hβ hβ'

/-- At an endpoint satisfying the BKM alternative the actual determinant vanishes.
The limiting determinant excludes every classical extension, including one of different symmetry. -/
theorem symmetricEuler_clock_collapse {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (hz : ∀ s∈classicalTimes T, ∀ x, u (reflectAxial x) s = reflectAxial (u x s))
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (hbkm : ∀ b:ℝ, T=↑b → (∫⁻ s in Ico 0 b, eLpNorm (velocityCurl (u · s)) ⊤ volume)=⊤) :
    ∃ b : ℝ, T=↑b ∧ 0<b ∧ IsMaximalAt α b (initialVelocity α χ) u ∧
      Tendsto (meridionalClock φ) (𝓝[<] b) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0<β₀ → β₀<(1-3*α)/32 → ∃ C : ℝ, 0<C ∧ b≤2/(β₀*C) ∧
      ∀ t∈Ico 0 b, 0<meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  obtain ⟨ht,hcurl,hvort⟩ := euler_physical_vorticity χ hp hα he hn hf hz hP
  obtain ⟨b,rfl,hpos,hclock,rates⟩ := euler_clock_zero_of_transport χ hp hα hT he hn hf ht hcurl hvort hbkm
  simp only [classicalTimes_coe] at he hn hf hz
  have slab s (hs:s∈Ico 0 b) : Icc 0 s ⊆ Ico 0 b := fun _ h => ⟨h.1,h.2.trans_lt hs.2⟩
  exact ⟨b,rfl,hpos,isMaximalAt_of_clock_zero hpos he hn hf (fun s hs =>
    meridionalFlow_joint_continuous he hf (slab s hs)) (fun s hs =>
    meridionalFlow_derivative_joint_continuous he hf (slab s hs)) (fun s hs =>
    (meridionalFlow_image he hn hf hs.1 (slab s hs) (fun t ht =>
      equatorial_zero_of_reflection (v := (u · t)) (hz t (slab s hs ht)))).1) hclock,hclock,rates⟩

end
end EulerBlowup
