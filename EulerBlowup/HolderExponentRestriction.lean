import EulerBlowup.Cartesian

/-! Restriction of the exponent in the inhomogeneous Cartesian Euler class. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem smaller_holder_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α γ K : ℝ} (hg : 0≤γ) (hga : γ≤α) (hK : 0≤K)
    {f : E → F} (bnd : ∀ x, ‖f x‖≤K) (hh : ∀ x y, ‖f x-f y‖≤K*‖x-y‖^α) (x y:E) :
    ‖f x-f y‖ ≤ 2*K*‖x-y‖^γ := by
  by_cases h : ‖x-y‖ ≤ 1
  · apply (hh x y).trans
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) h hga
      (fun _ hg' => by linarith)) (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
  · have h₁ : 1≤‖x-y‖^γ := Real.one_le_rpow (le_of_not_ge h) hg
    exact (norm_sub_le _ _).trans ((add_le_add (bnd x) (bnd y)).trans
      ((show K+K=2*K by ring).le.trans (le_mul_of_one_le_right (by linarith) h₁)))

theorem IsHolderVelocity.lowerExponent {α γ : ℝ} (hg : 0≤γ) (hga : γ≤α)
    {u : Space → Space} (h : IsHolderVelocity α u) : IsHolderVelocity γ u := by
  obtain ⟨hd,K,hK,bnd,hh⟩ := h
  exact ⟨hd,2*K,by linarith,fun x => ⟨((bnd x).1).trans (by linarith),((bnd x).2).trans (by linarith)⟩,
    smaller_holder_bound hg hga hK (fun x => (bnd x).2) hh⟩

/-- Every classical competitor at α is a competitor at γ with identical
velocity, time derivative, pressure, and lifespan. -/
theorem ClassicalEulerOn.lowerExponent {α γ : ℝ} (hg : 0≤γ) (hga : γ≤α) {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) : ClassicalEulerOn γ I u₀ u p := by
  refine ⟨he.initial,fun t ht => ⟨(he.space_regular t ht).1.lowerExponent hg hga,(he.space_regular t ht).2⟩,
    ?_,he.pressure_differentiable,he.divergence_free,he.euler⟩
  intro t ht ε hε
  filter_upwards [he.path_continuous t ht (ε/2) (by positivity)] with s h
  obtain ⟨l,bnd,hh⟩ := h
  refine ⟨l.trans_le (ENNReal.ofReal_le_ofReal (by linarith)),fun x => ⟨((bnd x).1).trans (by linarith),((bnd x).2).trans (by linarith)⟩,?_⟩
  intro x y
  have bound := smaller_holder_bound (f:=fun z => fderiv ℝ (u · s) z-fderiv ℝ (u · t) z)
    hg hga (show 0≤ε/2 by linarith) (fun z => (bnd z).2) hh x y
  rwa [show 2*(ε/2)=ε by ring] at bound

end
end EulerBlowup
