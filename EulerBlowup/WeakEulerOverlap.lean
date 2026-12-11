import EulerBlowup.WeakEulerPhysical
import EulerBlowup.EulerIsometries
import EulerBlowup.EulerLifetime

/-! Overlap uniqueness against classical velocities satisfying the tested momentum identity. -/

namespace EulerBlowup
open Set
noncomputable section

/-- Competitors satisfy the classical Euler equation and its integrated
momentum identity against compactly supported solenoidal tests. -/
def UniqueTestedVelocityOnOverlap (α T : ℝ) (u₀ : Space → Space) (u : Space → ℝ → Space) : Prop :=
  ∀ (S : ℝ) (v : Space → ℝ → Space) (p : Space → ℝ → ℝ), 0 < S →
    ClassicalEulerOn α (Ico 0 S) u₀ v p → WeakEulerMomentumOn (Ico 0 S) v →
    ∀ x, EqOn (v x) (u x) (Ico 0 (min S T))

/-- Continuity of the pressure gradient on the initial slabs supplies the
integrated momentum identity on a nonnegative time domain. -/
theorem ClassicalEulerOn.weakEulerMomentumOn_of_initial_slabs
    {α : ℝ} {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (h₀ : ∀ s ∈ I, 0 ≤ s)
    (hP : ∀ b ∈ I, ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1)
      (univ ×ˢ Icc 0 b)) : WeakEulerMomentumOn I u := by
  apply he.weakEulerMomentumOn_of_pressure_gradient_continuousOn_slabs
  intro a b hab hI
  have ha := hI (left_mem_Icc.mpr hab)
  have hb := hI (right_mem_Icc.mpr hab)
  exact (hP b hb).mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_left (h₀ a ha)))

/-- A classical solution on a finite half-open lifespan satisfies tested
momentum if its pressure gradient is jointly continuous on the initial slabs. -/
theorem ClassicalEulerOn.weakEulerMomentumOn_Ico
    {α T : ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α (Ico 0 T) u₀ u p)
    (hP : ∀ b ∈ Ico 0 T, ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1)
      (univ ×ˢ Icc 0 b)) : WeakEulerMomentumOn (Ico 0 T) u :=
  he.weakEulerMomentumOn_of_initial_slabs (fun _ hs => hs.1) hP

/-- The same pressure regularity suffices on the maximal time domain, including
when the endpoint lies at infinity. -/
theorem ClassicalEulerOn.weakEulerMomentumOn_classicalTimes
    {α : ℝ} {T : WithTop ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) u₀ u p)
    (hP : ∀ b ∈ classicalTimes T, ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1)
      (univ ×ˢ Icc 0 b)) : WeakEulerMomentumOn (classicalTimes T) u :=
  he.weakEulerMomentumOn_of_initial_slabs (fun _ hs => hs.1) hP

/-- Overlap uniqueness against tested competitors preserves the orthogonal
symmetries of the datum. The transformed pressure has the required slab regularity. -/
theorem orthogonal_symmetry_of_tested_unique {α b : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (hb : 0 < b)
    (he : ClassicalEulerOn α (Ico 0 b) u₀ u p) (hu : UniqueTestedVelocityOnOverlap α b u₀ u)
    (hP : ∀ a ∈ Ico 0 b, ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1)
      (univ ×ˢ Icc 0 a))
    (O : Space ≃ₗᵢ[ℝ] Space) (h₀ : ∀ x, u₀ (O x) = O (u₀ x)) :
    ∀ s ∈ Ico 0 b, ∀ x, u (O x) s = O (u x s) := by
  have H := he.orthogonal O
  have hi : (fun x => O.symm (u₀ (O x))) = u₀ := funext fun x => by rw [h₀, O.symm_apply_apply]
  rw [hi] at H
  have cp (a : ℝ) (ha : a ∈ Ico 0 b) :
      ContinuousOn (fun z : Space × ℝ => gradient (fun x => p (O x) z.2) z.1)
        (univ ×ˢ Icc 0 a) := by
    have hc : Continuous (fun z : Space × ℝ => (O z.1,z.2)) :=
      (O.continuous.comp continuous_fst).prodMk continuous_snd
    have hmap : MapsTo (fun z : Space × ℝ => (O z.1,z.2)) (univ ×ˢ Icc 0 a) (univ ×ˢ Icc 0 a) :=
      fun _ hz => ⟨mem_univ _,hz.2⟩
    refine (O.symm.continuous.comp_continuousOn ((hP a ha).comp hc.continuousOn hmap)).congr ?_
    intro z hz
    exact orthogonal_gradient O (he.pressure_differentiable z.2 ⟨hz.2.1,hz.2.2.trans_lt ha.2⟩) z.1
  have weak := H.weakEulerMomentumOn_Ico cp
  intro s hs x
  have e := hu b _ _ hb H weak x (show s ∈ Ico 0 (min b b) by simpa using hs)
  exact O.symm_apply_eq.mp e

end
end EulerBlowup
