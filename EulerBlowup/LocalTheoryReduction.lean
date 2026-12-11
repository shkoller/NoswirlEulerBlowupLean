import EulerBlowup.EulerRestart
import EulerBlowup.PhysicalContinuationEstimate

/-! Reduction of the blowup theorem to quantitative short-time existence
and uniqueness for the incompressible Euler equation on three-space. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

/-- The local PDE statement required for the construction. A uniform time
for bounded divergence-free data is needed only for compactly supported curl.
The local solution is required at a smaller exponent than the initial datum. -/
def EulerLocalWellPosedness (α γ : ℝ) : Prop :=
  ∀ K : ℝ, 0<K → ∃ δ : ℝ, 0<δ ∧ ∀ v : Space → Space,
    ContDiff ℝ 1 v → MemLp v 2 volume → HasCompactSupport (velocityCurl v) →
    (∀ x, (fderiv ℝ v x).trace ℝ Space=0) →
    eLpNorm v 2 volume ≤ ENNReal.ofReal K →
    (∀ x, ‖v x‖≤K ∧ ‖fderiv ℝ v x‖≤K) →
    (∀ x y, ‖fderiv ℝ v x-fderiv ℝ v y‖≤K*‖x-y‖^α) →
    ∃ e : EulerSolutionInterval γ v, δ≤e.stop

/-- The local lifespan may depend on a common ball supporting the curl.
A finite BKM integral supplies one such ball for all restart data. -/
def EulerLocalWellPosednessOnBall (α γ : ℝ) : Prop :=
  ∀ K S : ℝ, 0<K → 0<S → ∃ δ : ℝ, 0<δ ∧ ∀ v : Space → Space,
    ContDiff ℝ 1 v → MemLp v 2 volume → tsupport (velocityCurl v) ⊆ closedBall 0 S →
    (∀ x, (fderiv ℝ v x).trace ℝ Space=0) →
    eLpNorm v 2 volume ≤ ENNReal.ofReal K →
    (∀ x, ‖v x‖≤K ∧ ‖fderiv ℝ v x‖≤K) →
    (∀ x y, ‖fderiv ℝ v x-fderiv ℝ v y‖≤K*‖x-y‖^α) →
    ∃ e : EulerSolutionInterval γ v, δ≤e.stop

/-- Deduce finite-time blowup from the local Euler theorem at γ=α/2 in Cartesian variables. -/
theorem finiteTimeBlowup_of_localWellPosednessOnBall (α : ℝ) (hp : 0<α) (hα : α<1/3)
    (χ : RingCutoff) (localWP : EulerLocalWellPosednessOnBall α (α/2)) :
    let u₀ := initialVelocity α χ
    IsHolderVelocity α u₀ ∧ MemLp u₀ 2 volume ∧
    velocityCurl u₀ = cartesianInitialVorticity α χ ∧ HasCompactSupport (velocityCurl u₀) ∧
    ∃ (T : ℝ) (u : Space → ℝ → Space) (p : Space → ℝ → ℝ) (φ : ℝ × ℝ → ℝ → ℝ × ℝ),
      0<T ∧ ClassicalEulerOn α (Ico 0 T) u₀ u p ∧ IsMaximalAt α T u₀ u ∧
      UniqueTestedVelocityOnOverlap α T u₀ u ∧ NoSwirlOn (Ico 0 T) u ∧ IsMeridionalFlowOn (Ico 0 T) u φ ∧
      Tendsto (meridionalClock φ) (𝓝[<] T) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0<β₀ → β₀<(1-3*α)/32 → ∃ C : ℝ, 0<C ∧ ∀ t∈Ico 0 T,
        0<meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  dsimp only
  let u₀ := initialVelocity α χ
  let γ := α/2
  have hγ : 0<γ := half_pos hp
  obtain ⟨holder,h₂,curl,support⟩ := initialVelocity_main_data χ hp hα
  refine ⟨holder,h₂,curl,support,?_⟩
  obtain ⟨hcOne,N,hN,grad,hh⟩ := holder
  let E := (eLpNorm u₀ 2 volume).toReal
  let K := 1+N+E
  have hE : 0≤E := ENNReal.toReal_nonneg
  have hK : 0<K := by dsimp only [K];linarith
  have nK : N≤K := by dsimp only [K];linarith
  obtain ⟨_,_,make⟩ := localWP K 3 hK (by norm_num)
  have en : eLpNorm u₀ 2 volume ≤ ENNReal.ofReal K := by
    rw [←ENNReal.ofReal_toReal h₂.2.ne]
    apply ENNReal.ofReal_le_ofReal;change E≤K;dsimp only [K];linarith
  obtain ⟨e,_⟩ := make u₀ hcOne h₂ (by
    rw [curl]
    exact closure_minimal (cartesianInitialVorticity_support_subset_closedBall χ hp hα) isClosed_closedBall) (initialVelocity_divergence_free χ hp hα) en
    (fun x => ⟨((grad x).1).trans nK,((grad x).2).trans nK⟩)
    (fun x y => (hh x y).trans (mul_le_mul_of_nonneg_right nK (Real.rpow_nonneg (norm_nonneg _) _)))
  obtain ⟨T,u,p,hT,he,unique,hP,upper⟩ := maximal_flow_of_local_intervals (show Nonempty (EulerSolutionInterval γ u₀) from ⟨e⟩)
  obtain ⟨hn,hz,φ,hf⟩ := euler_datum_symmetries_and_flow_at_exponent χ hp hα hγ hT he unique hP
  have reg := euler_upgrades_holder_on_lifespan χ hp hα hγ he hn hf hz hP
  have BKM (b : ℝ) (eq:T=↑b) : (∫⁻ s in Ico 0 b, eLpNorm (velocityCurl (u · s)) ⊤ volume)=⊤ := by
    subst T
    have hb := WithTop.coe_lt_coe.mp hT
    simp only [classicalTimes_coe] at reg he hn hf hz hP
    by_contra fin
    obtain ⟨K',S,hK',hS,bnd⟩ := physical_continuation_on_ball χ hp hα reg hn hf hz hP fin
    obtain ⟨δ,hδ,new⟩ := localWP K' S hK' hS
    let a := max 0 (b-δ/2)
    have ha : a∈Ico 0 b := ⟨le_max_left ..,max_lt hb (by linarith)⟩
    have past : b<a+δ := by dsimp only [a];linarith [le_max_right (0:ℝ) (b-δ/2)]
    obtain ⟨next,long⟩ := new (u · a) (reg.space_regular a ha).1.1 (reg.space_regular a ha).2 (bnd a ha).1
      (reg.divergence_free a ha) (bnd a ha).2.1 (bnd a ha).2.2.1 (bnd a ha).2.2.2
    have more : b<a+next.stop := by linarith
    obtain ⟨f,eq⟩ := next.extend he ha (unique b hb le_rfl) hP more
    have contradiction := WithTop.coe_le_coe.mp (upper f)
    rw [eq] at contradiction
    exact more.not_ge contradiction
  obtain ⟨b,F,_,h⟩ := maximalEuler_breakdown_of_lower_exponent χ hp hα hγ
    (show γ≤α by dsimp only [γ];linarith) hT he unique hP BKM
  exact ⟨b,u,p,F,h⟩

/-- Deduce finite-time blowup from the local Euler theorem at γ=α/2 in Cartesian variables. -/
theorem finiteTimeBlowup_of_localWellPosedness (α : ℝ) (hp : 0<α) (hα : α<1/3)
    (χ : RingCutoff) (localWP : EulerLocalWellPosedness α (α/2)) :
    let u₀ := initialVelocity α χ
    IsHolderVelocity α u₀ ∧ MemLp u₀ 2 volume ∧
    velocityCurl u₀ = cartesianInitialVorticity α χ ∧ HasCompactSupport (velocityCurl u₀) ∧
    ∃ (T : ℝ) (u : Space → ℝ → Space) (p : Space → ℝ → ℝ) (φ : ℝ × ℝ → ℝ → ℝ × ℝ),
      0<T ∧ ClassicalEulerOn α (Ico 0 T) u₀ u p ∧ IsMaximalAt α T u₀ u ∧
      UniqueTestedVelocityOnOverlap α T u₀ u ∧ NoSwirlOn (Ico 0 T) u ∧ IsMeridionalFlowOn (Ico 0 T) u φ ∧
      Tendsto (meridionalClock φ) (𝓝[<] T) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0<β₀ → β₀<(1-3*α)/32 → ∃ C : ℝ, 0<C ∧ ∀ t∈Ico 0 T,
        0<meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  apply finiteTimeBlowup_of_localWellPosednessOnBall α hp hα χ
  intro K S hK _
  obtain ⟨δ,hδ,mk⟩ := localWP K hK
  refine ⟨δ,hδ,fun v reg en hs => mk v reg en ?_⟩
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs

end
end EulerBlowup
