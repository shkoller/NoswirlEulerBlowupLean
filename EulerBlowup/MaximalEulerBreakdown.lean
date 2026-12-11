import EulerBlowup.WeakEulerOverlap
import EulerBlowup.SymmetricBreakdown
import EulerBlowup.EulerDatumSymmetry
import EulerBlowup.MeridionalFlowExistence
import EulerBlowup.TransportedEulerRegularity
import EulerBlowup.HolderExponentRestriction

/-! Finite-time blowup from local Euler well-posedness and the continuation alternative. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem ClassicalEulerOn.restrict {α : ℝ} {I S : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hs : S ⊆ I) : ClassicalEulerOn α S u₀ u p :=
  ⟨he.initial,fun t ht => he.space_regular t (hs ht),fun t ht ε hε =>
    (nhdsWithin_mono t hs) (he.path_continuous t (hs ht) ε hε),
    fun t ht => he.pressure_differentiable t (hs ht),fun t ht => he.divergence_free t (hs ht),
    fun t ht x => (he.euler t (hs ht) x).mono hs⟩

private theorem larger_classical_time {T : WithTop ℝ} {t : ℝ} (ht : t∈classicalTimes T) :
    ∃ b : ℝ, t<b ∧ (b:WithTop ℝ)<T := by
  cases T using WithTop.recTopCoe with
  | top => exact ⟨t+1,by linarith,WithTop.coe_lt_top _⟩
  | coe a =>
    have lt := WithTop.coe_lt_coe.mp ht.2
    exact ⟨(t+a)/2,by linarith,WithTop.coe_lt_coe.mpr (by linarith)⟩

/-- On a possibly infinite interval, overlap uniqueness propagates both
symmetries of the datum. The classical velocity determines a C¹ label flow. -/
theorem euler_datum_symmetries_and_flow_at_exponent {α γ : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3) (hγ : 0<γ)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn γ (classicalTimes T) (initialVelocity α χ) u p)
    (hu : ∀ b : ℝ, 0<b → (b:WithTop ℝ)≤T → UniqueTestedVelocityOnOverlap γ b (initialVelocity α χ) u)
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1) (univ ×ˢ Icc 0 b)) :
    NoSwirlOn (classicalTimes T) u ∧
      (∀ s∈classicalTimes T, ∀ x, u (reflectAxial x) s = reflectAxial (u x s)) ∧
      ∃ φ, IsMeridionalFlowOn (classicalTimes T) u φ := by
  have hI (s : ℝ) (hs:s∈classicalTimes T) (c d δ a : ℝ) (hc : c^2+d^2=1) (hd : δ^2=1) (ha : a^2=1) (x : Space) :
      u (exteriorOrthogonal c d δ a x) s = exteriorOrthogonal c d δ a (u x s) := by
    obtain ⟨b,hb,hbT⟩ := larger_classical_time hs
    have sub : Ico 0 b ⊆ classicalTimes T := fun _ ht' => ⟨ht'.1,(WithTop.coe_lt_coe.mpr ht'.2).trans hbT⟩
    have hbp := hs.1.trans_lt hb
    exact orthogonal_symmetry_of_tested_unique hbp (he.restrict sub) (hu b hbp hbT.le)
      (fun d hd => hP d (sub hd))
      (exteriorOrthogonalEquiv c d δ a hc hd ha) (initialVelocity_orthogonal χ hp hα c d δ a hc hd ha) s ⟨hs.1,hb⟩ x
  have eq (x:Space) : exteriorOrthogonal 1 0 1 (-1) x = reflectAxial x := by
    ext i;fin_cases i <;> simp [exteriorOrthogonal,reflectAxial]
  refine ⟨noSwirl_of_horizontal_symmetry (fun s hs c d δ hc hd => hI s hs c d δ 1 hc hd (by norm_num)),fun s hs x =>
    by simpa only [eq] using hI s hs 1 0 1 (-1) (by norm_num) (by norm_num) (by norm_num) x,?_⟩
  apply he.exists_meridionalFlow hγ ⟨le_rfl,hT⟩ (fun _ hs => hs.1)
  intro s hs
  obtain ⟨b,hb,hbT⟩ := larger_classical_time hs
  exact ⟨b,hb,fun _ ht => ⟨ht.1,(WithTop.coe_le_coe.mpr ht.2).trans_lt hbT⟩⟩

theorem euler_datum_symmetries_and_flow {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hu : ∀ b : ℝ, 0<b → (b:WithTop ℝ)≤T → UniqueTestedVelocityOnOverlap α b (initialVelocity α χ) u)
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1) (univ ×ˢ Icc 0 b)) :
    NoSwirlOn (classicalTimes T) u ∧
      (∀ s∈classicalTimes T, ∀ x, u (reflectAxial x) s = reflectAxial (u x s)) ∧
      ∃ φ, IsMeridionalFlowOn (classicalTimes T) u φ :=
  euler_datum_symmetries_and_flow_at_exponent χ hp hα hp hT he hu hP

/-- Given a solution with local uniqueness and the BKM alternative, all
geometric hypotheses of the blowup theorem follow from its explicit datum. -/
theorem maximalEuler_breakdown {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hu : ∀ b : ℝ, 0<b → (b:WithTop ℝ)≤T → UniqueTestedVelocityOnOverlap α b (initialVelocity α χ) u)
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (hbkm : ∀ b:ℝ, T=↑b → (∫⁻ s in Ico 0 b, eLpNorm (velocityCurl (u · s)) ⊤ volume)=⊤) :
    ∃ (b : ℝ) (φ : ℝ × ℝ → ℝ → ℝ × ℝ), T=↑b ∧ 0<b ∧
      ClassicalEulerOn α (Ico 0 b) (initialVelocity α χ) u p ∧
      IsMaximalAt α b (initialVelocity α χ) u ∧ UniqueTestedVelocityOnOverlap α b (initialVelocity α χ) u ∧
      NoSwirlOn (Ico 0 b) u ∧ IsMeridionalFlowOn (Ico 0 b) u φ ∧
      Tendsto (meridionalClock φ) (𝓝[<] b) (𝓝 0) ∧ ∀ β₀ : ℝ, 0<β₀ → β₀<(1-3*α)/32 →
        ∃ C : ℝ, 0<C ∧ ∀ t∈Ico 0 b, 0<meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  obtain ⟨hn,hz,φ,hf⟩ := euler_datum_symmetries_and_flow χ hp hα hT he hu hP
  obtain ⟨b,rfl,hb,hm,hclock,hr⟩ := symmetricEuler_clock_collapse χ hp hα hT he hn hf hz hP hbkm
  simp only [classicalTimes_coe] at he hn hf
  refine ⟨b,φ,rfl,hb,he,hm,hu b hb le_rfl,hn,hf,hclock,?_⟩
  intro β₀ hβ hβ'
  obtain ⟨C,hC,_,h⟩ := hr β₀ hβ hβ'
  exact ⟨C,hC,h⟩

/-- The exact-exponent estimates on compact slabs give the full classical
topology on the open lifespan, including at time zero. -/
theorem euler_upgrades_holder_on_lifespan {α γ : ℝ} (χ : RingCutoff)
    (hp : 0<α) (hα : α<1/3) (hγ : 0<γ)
    {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (he : ClassicalEulerOn γ (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (hz : ∀ t∈classicalTimes T, ∀ x, u (reflectAxial x) t=reflectAxial (u x t))
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b)) :
    ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p := by
  have hI b (hb : b∈classicalTimes T) : Icc 0 b ⊆ classicalTimes T := fun _ h => ⟨h.1,(WithTop.coe_le_coe.mpr h.2).trans_lt hb.2⟩
  have slab b (hb:b∈classicalTimes T) : ClassicalEulerOn α (Icc 0 b) (initialVelocity α χ) u p :=
    euler_upgrades_holder_on_slab χ hp hα hγ he hn hf (hI _ hb)
      (fun s hs r => by
        have eq := congrArg (fun v : Space => v 2) (hz s (hI _ hb hs) (meridionalEmbedding (r,0)))
        have eq' : u (meridionalEmbedding (r,0)) s 2 = -u (meridionalEmbedding (r,0)) s 2 := by
          simpa [meridionalEmbedding_coords,reflectAxial] using eq
        linarith) (hP b hb)
  refine ⟨he.initial,fun s hs => (slab s hs).space_regular s (right_mem_Icc.mpr hs.1),?_,
    he.pressure_differentiable,he.divergence_free,he.euler⟩
  intro t ht ε hε
  obtain ⟨b,htb,hbT⟩ := larger_classical_time ht
  have near : Icc 0 b ∈ 𝓝[classicalTimes T] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with s hs hs'
    exact ⟨hs.1,hs'.le⟩
  exact (nhdsWithin_le_of_mem near) ((slab b ⟨ht.1.trans htb.le,hbT⟩).path_continuous t ⟨ht.1,htb.le⟩ ε hε)

/-- A local Euler solution at a positive lower exponent suffices for the full
α conclusion, provided it has overlap uniqueness and the physical endpoint
alternative. The improvement at the original exponent uses the explicit datum. -/
theorem maximalEuler_breakdown_of_lower_exponent {α γ : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3) (hγ : 0<γ) (hγα : γ≤α)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn γ (classicalTimes T) (initialVelocity α χ) u p)
    (hu : ∀ b : ℝ, 0<b → (b:WithTop ℝ)≤T → UniqueTestedVelocityOnOverlap γ b (initialVelocity α χ) u)
    (hP : ∀ b∈classicalTimes T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (hbkm : ∀ b:ℝ, T=↑b → (∫⁻ s in Ico 0 b, eLpNorm (velocityCurl (u · s)) ⊤ volume)=⊤) :
    ∃ (b : ℝ) (φ : ℝ × ℝ → ℝ → ℝ × ℝ), T=↑b ∧ 0<b ∧
      ClassicalEulerOn α (Ico 0 b) (initialVelocity α χ) u p ∧
      IsMaximalAt α b (initialVelocity α χ) u ∧ UniqueTestedVelocityOnOverlap α b (initialVelocity α χ) u ∧
      NoSwirlOn (Ico 0 b) u ∧ IsMeridionalFlowOn (Ico 0 b) u φ ∧
      Tendsto (meridionalClock φ) (𝓝[<] b) (𝓝 0) ∧ ∀ β₀ : ℝ, 0<β₀ → β₀<(1-3*α)/32 →
        ∃ C : ℝ, 0<C ∧ ∀ t∈Ico 0 b, 0<meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  obtain ⟨hn,hz,φ,hf⟩ := euler_datum_symmetries_and_flow_at_exponent χ hp hα hγ hT he hu hP
  have reg := euler_upgrades_holder_on_lifespan χ hp hα hγ he hn hf hz hP
  apply maximalEuler_breakdown χ hp hα hT reg _ hP hbkm
  intro b hb hbT S v p' hS hv
  exact hu b hb hbT S v p' hS (hv.lowerExponent hγ.le hγα)

end
end EulerBlowup
