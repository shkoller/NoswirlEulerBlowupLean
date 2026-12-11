import EulerBlowup.InverseLabelFlow
import EulerBlowup.TransportHolderContinuity

/-! Cumulative stretching bounds for the forward and inverse meridional ODE. -/

namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology NNReal Interval
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- A time-dependent Grönwall bound using the integrated rate. Right
derivatives are available from the derivatives within the compact slab. -/
theorem norm_le_exp_integral_of_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ → ℝ} {f df : ℝ → E} {b t : ℝ} (hκ : ContinuousOn κ (Icc 0 b))
    (hf : ∀ s ∈ Icc 0 b, HasDerivWithinAt f (df s) (Icc 0 b) s)
    (hbound : ∀ s ∈ Icc 0 b, ‖df s‖ ≤ κ s * ‖f s‖) (ht : t ∈ Icc 0 b) :
    ‖f t‖ ≤ Real.exp (∫ s in (0:ℝ)..t, κ s) * ‖f 0‖ := by
  let g := fun s => ∫ r in (0:ℝ)..s, κ r
  let B := fun ε s => Real.exp (g s + ε*s) * (‖f 0‖+ε)
  have hd (ε s : ℝ) (hs : s ∈ Icc 0 b) :
      HasDerivWithinAt (B ε) ((κ s+ε)*B ε s) (Icc 0 b) s := by
    have hε : HasDerivWithinAt (fun s => ε*s) ε (Icc 0 b) s := by
      simpa only [mul_one] using (hasDerivWithinAt_id s (Icc 0 b)).const_mul ε
    have h := (((derivative_of_primitive_on_slab hs hκ).add hε).exp).mul_const (‖f 0‖+ε)
    convert h using 1
    dsimp [B, g]
    ring
  have hB (ε : ℝ) (hε : 0 < ε) : ‖f t‖ ≤ B ε t := by
    apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
      (fun s hs => (hf s hs).continuousWithinAt)
      (fun s hs => (hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (B := B ε) (B' := fun s => (κ s+ε)*B ε s)
    · simpa [B, g] using le_add_of_nonneg_right (a := ‖f 0‖) hε.le
    · exact fun s hs => (hd ε s hs).continuousWithinAt
    · exact fun s hs => (hd ε s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    · intro s hs heq
      rw [← heq]
      have hpos : 0 < ‖f s‖ := by
        rw [heq]
        exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)
      exact (hbound s (Ico_subset_Icc_self hs)).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hε) hpos)
    · exact ht
  have hcont : Continuous (fun ε => B ε t) := by dsimp [B]; fun_prop
  have hlim := continuousWithinAt_const.closure_le (s := Ioi (0:ℝ))
    (show (0:ℝ) ∈ closure (Ioi 0) by simp [closure_Ioi]) hcont.continuousWithinAt hB
  simpa [B, g] using hlim

/-- The same integrated rate controls the change when time is reversed. -/
theorem norm_initial_le_exp_integral_of_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : ℝ → ℝ} {f df : ℝ → E} {b t : ℝ} (hκ : ContinuousOn κ (Icc 0 b))
    (hf : ∀ s ∈ Icc 0 b, HasDerivWithinAt f (df s) (Icc 0 b) s)
    (hbound : ∀ s ∈ Icc 0 b, ‖df s‖ ≤ κ s * ‖f s‖) (ht : t ∈ Icc 0 b) :
    ‖f 0‖ ≤ Real.exp (∫ s in (0:ℝ)..t, κ s) * ‖f t‖ := by
  have hmap : MapsTo (fun s => t-s) (Icc 0 t) (Icc 0 b) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans ht.2⟩
  have hκ' := hκ.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hf' (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun r => f (t-r)) (-df (t-s)) (Icc 0 t) s := by
    simpa using (hf (t-s) (hmap hs)).scomp s ((hasDerivAt_id s).const_sub t).hasDerivWithinAt hmap
  have hb' (s : ℝ) (hs : s ∈ Icc 0 t) : ‖-df (t-s)‖ ≤ κ (t-s) * ‖f (t-s)‖ := by
    simpa only [norm_neg] using hbound _ (hmap hs)
  have h := norm_le_exp_integral_of_deriv_bound hκ' hf' hb' (right_mem_Icc.mpr ht.1)
  change ‖f (t-t)‖ ≤ Real.exp (∫ s in (0:ℝ)..t, κ (t-s)) * ‖f (t-0)‖ at h
  rw [intervalIntegral.integral_comp_sub_left κ t, sub_self, sub_zero] at h
  exact h

private theorem scalar_sign_of_invariant_zero {f : ℝ → ℝ} {b t : ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (hzero : ∀ s ∈ Icc 0 b, f s = 0 ↔ f 0 = 0)
    (ht : t ∈ Icc 0 b) :
    (0 < f t ↔ 0 < f 0) ∧ (f t < 0 ↔ f 0 < 0) := by
  have hf' := hf.mono (Icc_subset_Icc_right ht.2)
  have pos (h : 0 < f 0) : 0 < f t := by
    by_contra! hneg
    obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' ht.1 hf' (show (0:ℝ) ∈ Icc (f t) (f 0)
      from ⟨hneg, h.le⟩)
    exact h.ne' ((hzero s (Icc_subset_Icc_right ht.2 hs)).1 hz)
  have neg (h : f 0 < 0) : f t < 0 := by
    by_contra! hpos
    obtain ⟨s, hs, hz⟩ := intermediate_value_Icc ht.1 hf' (show (0:ℝ) ∈ Icc (f 0) (f t)
      from ⟨h.le, hpos⟩)
    exact h.ne ((hzero s (Icc_subset_Icc_right ht.2 hs)).1 hz)
  refine ⟨⟨?_,pos⟩,⟨?_,neg⟩⟩
  · intro h
    rcases lt_trichotomy (f 0) 0 with hlt | h0 | hgt
    · exact False.elim (h.not_gt (neg hlt))
    · exact False.elim (h.ne' ((hzero t ht).2 h0))
    · exact hgt
  · intro h
    rcases lt_trichotomy (f 0) 0 with hlt | h0 | hgt
    · exact hlt
    · exact False.elim (h.ne ((hzero t ht).2 h0))
    · exact False.elim (h.not_gt (pos hgt))

private theorem component_integrated_distortion {κ f df : ℝ → ℝ} {b t : ℝ}
    (hκ : ContinuousOn κ (Icc 0 b))
    (hf : ∀ s ∈ Icc 0 b, HasDerivWithinAt f (df s) (Icc 0 b) s)
    (hbound : ∀ s ∈ Icc 0 b, ‖df s‖ ≤ κ s * ‖f s‖) (ht : t ∈ Icc 0 b) :
    |f t| ≤ Real.exp (∫ s in (0:ℝ)..t, κ s) * |f 0| ∧
    (0 < f t ↔ 0 < f 0) ∧ (f t < 0 ↔ f 0 < 0) := by
  have hz (s : ℝ) (hs : s ∈ Icc 0 b) : f s = 0 ↔ f 0 = 0 := by
    constructor
    · intro h
      have H := norm_initial_le_exp_integral_of_deriv_bound hκ hf hbound hs
      simp [h] at H
      exact H
    · intro h
      have H := norm_le_exp_integral_of_deriv_bound hκ hf hbound hs
      simp [h] at H
      exact H
  exact ⟨by simpa only [Real.norm_eq_abs] using norm_le_exp_integral_of_deriv_bound hκ hf hbound ht,
    scalar_sign_of_invariant_zero (fun s hs => (hf s hs).continuousWithinAt) hz ht⟩

private theorem meridionalFlow_ode_on_slab {b : ℝ} {I : Set ℝ} {u : Space → ℝ → Space}
    {φ : Plane → ℝ → Plane} (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (x : Plane) (s : ℝ) (hs : s ∈ Icc 0 b) :
    HasDerivWithinAt (φ x) (planeVelocity u (φ x s) s) (Icc 0 b) s := by
  simpa [planeVelocity, meridionalProjection, meridionalEmbedding_coords] using
    (hf.2.2 s (hI hs) x).mono hI

/-- Both spatial separation estimates use the same cumulative stretching
factor. The lower estimate is obtained by reversing the particle ODE. -/
theorem meridionalFlow_biLipschitz_integrated {b t : ℝ} {I : Set ℝ} {u : Space → ℝ → Space}
    {φ : Plane → ℝ → Plane} {κ : ℝ → ℝ} (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hκ : ContinuousOn κ (Icc 0 b))
    (hLip : ∀ s ∈ Icc 0 b, ∀ x y, ‖planeVelocity u x s-planeVelocity u y s‖ ≤ κ s*‖x-y‖)
    (ht : t ∈ Icc 0 b) (x y : Plane) :
    ‖φ x t-φ y t‖ ≤ Real.exp (∫ s in (0:ℝ)..t, κ s)*‖x-y‖ ∧
    ‖x-y‖ ≤ Real.exp (∫ s in (0:ℝ)..t, κ s)*‖φ x t-φ y t‖ := by
  let f := fun s => φ x s-φ y s
  let df := fun s => planeVelocity u (φ x s) s-planeVelocity u (φ y s) s
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivWithinAt f (df s) (Icc 0 b) s :=
    (meridionalFlow_ode_on_slab hf hI x s hs).sub (meridionalFlow_ode_on_slab hf hI y s hs)
  have hb (s : ℝ) (hs : s ∈ Icc 0 b) : ‖df s‖ ≤ κ s*‖f s‖ := hLip s hs _ _
  exact ⟨by simpa only [f, hf.1] using norm_le_exp_integral_of_deriv_bound hκ hd hb ht,
    by simpa only [f, hf.1] using norm_initial_le_exp_integral_of_deriv_bound hκ hd hb ht⟩

/-- The inverse differential, radial lower bound, and signed axial bounds
are controlled by the exponential of the integrated stretching rate. -/
theorem meridionalFlow_inverseBounds_integrated {α b t : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    {κ : ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p) (hα : 0 < α)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hκ : ContinuousOn κ (Icc 0 b)) (hκ₀ : ∀ s ∈ Icc 0 b, 0 ≤ κ s)
    (hLip : ∀ s ∈ Icc 0 b, ∀ x y, ‖planeVelocity u x s-planeVelocity u y s‖ ≤ κ s*‖x-y‖)
    (hcoord : ∀ s ∈ Icc 0 b, ∀ x,
      ‖(planeVelocity u x s).1‖ ≤ κ s*‖x.1‖ ∧ ‖(planeVelocity u x s).2‖ ≤ κ s*‖x.2‖)
    (ht : t ∈ Icc 0 b) :
    let c := Real.exp (∫ s in (0:ℝ)..t, κ s)
    1 ≤ c ∧ MeridionalInverseBounds c (inverseLabelFlow φ · t) := by
  let c := Real.exp (∫ s in (0:ℝ)..t, κ s)
  let A := (inverseLabelFlow φ · t)
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hc : 0 < c := Real.exp_pos _
  have hc₁ : 1 ≤ c := Real.one_le_exp (intervalIntegral.integral_nonneg ht.1 (fun s hs => hκ₀ s (hsub hs)))
  obtain ⟨_, hright, hreg⟩ := meridionalFlow_inverse he hα hf ht.1 (hsub.trans hI)
  have hlip : LipschitzWith ⟨c, hc.le⟩ A := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (meridionalFlow_biLipschitz_integrated hf hI hκ hLip ht (A x) (A y)).2
    rw [show φ (A x) t = x from hright x, show φ (A y) t = y from hright y] at h
    simpa only [dist_eq_norm, NNReal.coe_mk] using h
  have hpath (x : Plane) :
      (|x.1| ≤ c*|(A x).1| ∧ (0 < x.1 ↔ 0 < (A x).1) ∧ (x.1 < 0 ↔ (A x).1 < 0)) ∧
      (|x.2| ≤ c*|(A x).2| ∧ (0 < x.2 ↔ 0 < (A x).2) ∧ (x.2 < 0 ↔ (A x).2 < 0)) := by
    let F := φ (A x)
    let v := fun s => planeVelocity u (F s) s
    have d (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivWithinAt F (v s) (Icc 0 b) s :=
      meridionalFlow_ode_on_slab hf hI (A x) s hs
    have dr (s : ℝ) (hs : s ∈ Icc 0 b) :
        HasDerivWithinAt (fun a => (F a).1) (v s).1 (Icc 0 b) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (d s hs)
    have dz (s : ℝ) (hs : s ∈ Icc 0 b) :
        HasDerivWithinAt (fun a => (F a).2) (v s).2 (Icc 0 b) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (d s hs)
    have fr := component_integrated_distortion hκ dr (fun s hs => (hcoord s hs (F s)).1) ht
    have fz := component_integrated_distortion hκ dz (fun s hs => (hcoord s hs (F s)).2) ht
    have hFt : F t = x := hright x
    have hF₀ : F 0 = A x := hf.1 _
    exact ⟨by simpa only [c, hFt, hF₀] using fr, by simpa only [c, hFt, hF₀] using fz⟩
  refine ⟨hc₁, hreg.differentiable one_ne_zero, fun x => norm_fderiv_le_of_lipschitz ℝ hlip, ?_, ?_, ?_, ?_⟩
  · intro z
    have hsign := (hpath (0,z)).1.2
    exact le_antisymm (le_of_not_gt (fun h => lt_irrefl (0:ℝ) (hsign.1.mpr h)))
      (le_of_not_gt (fun h => lt_irrefl (0:ℝ) (hsign.2.mpr h)))
  · intro r z hr
    have ⟨hbound, _, hsign⟩ := (hpath (r,z)).1
    have hr' : 0 ≤ (A (r,z)).1 := le_of_not_gt (fun h => hr.not_gt (hsign.mpr h))
    rw [abs_of_nonneg hr, abs_of_nonneg hr'] at hbound
    exact (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hbound)
  · intro r z hz
    have ⟨hbound, _, hsign⟩ := (hpath (r,z)).2
    have hz' : 0 ≤ (A (r,z)).2 := le_of_not_gt (fun h => hz.not_gt (hsign.mpr h))
    rw [abs_of_nonneg hz, abs_of_nonneg hz'] at hbound
    exact (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hbound)
  · intro r z hz
    have ⟨hbound, hsign, _⟩ := (hpath (r,z)).2
    have hz' : (A (r,z)).2 ≤ 0 := le_of_not_gt (fun h => hz.not_gt (hsign.mpr h))
    rw [abs_of_nonpos hz, abs_of_nonpos hz'] at hbound
    apply (le_div_iff₀ hc).mpr
    linarith only [hbound, show (A (r,z)).2*c = -(c * -(A (r,z)).2) by ring]

/-- At a given terminal time the cumulative factor bounds every earlier
inverse label map on the same slab. -/
theorem meridionalFlow_inverseBounds_integrated_uniform {α b t : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    {κ : ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p) (hα : 0 < α)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hκ : ContinuousOn κ (Icc 0 b)) (hκ₀ : ∀ s ∈ Icc 0 b, 0 ≤ κ s)
    (hLip : ∀ s ∈ Icc 0 b, ∀ x y, ‖planeVelocity u x s-planeVelocity u y s‖ ≤ κ s*‖x-y‖)
    (hcoord : ∀ s ∈ Icc 0 b, ∀ x,
      ‖(planeVelocity u x s).1‖ ≤ κ s*‖x.1‖ ∧ ‖(planeVelocity u x s).2‖ ≤ κ s*‖x.2‖)
    (ht : t ∈ Icc 0 b) :
    let c := Real.exp (∫ s in (0:ℝ)..t, κ s)
    1 ≤ c ∧ ∀ s ∈ Icc 0 t, MeridionalInverseBounds c (inverseLabelFlow φ · s) := by
  let C := fun a => Real.exp (∫ s in (0:ℝ)..a, κ s)
  have H (s : ℝ) (hs : s ∈ Icc 0 b) :
      1 ≤ C s ∧ MeridionalInverseBounds (C s) (inverseLabelFlow φ · s) :=
    meridionalFlow_inverseBounds_integrated he hα hf hI hκ hκ₀ hLip hcoord hs
  refine ⟨(H t ht).1, ?_⟩
  intro s hs
  have hsI : s ∈ Icc 0 b := ⟨hs.1, hs.2.trans ht.2⟩
  have hi₁ : IntervalIntegrable κ volume 0 s :=
    (hκ.mono (Icc_subset_Icc_right hsI.2)).intervalIntegrable_of_Icc hs.1
  have hst : Icc s t ⊆ Icc 0 b := Icc_subset_Icc hs.1 ht.2
  have hi₂ : IntervalIntegrable κ volume s t :=
    (hκ.mono hst).intervalIntegrable_of_Icc hs.2
  have hCs : 0 < C s := Real.exp_pos _
  have hbound : C s ≤ C t := Real.exp_le_exp.mpr (by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.2 (fun a ha => hκ₀ a (hst ha))))
  have h := (H s hsI).2
  refine ⟨h.differentiable, fun x => (h.derivative_bound x).trans hbound, h.axis,
    fun r z hr => (div_le_div_of_nonneg_left hr hCs hbound).trans (h.radial_lower r z hr),
    fun r z hz => (div_le_div_of_nonneg_left hz hCs hbound).trans (h.axial_lower r z hz), ?_⟩
  intro r z hz
  refine (h.axial_upper r z hz).trans ?_
  simpa only [neg_div, neg_neg] using neg_le_neg (div_le_div_of_nonneg_left (neg_nonneg.mpr hz) hCs hbound)

/-- Spatial sup norm of the Cartesian velocity gradient. -/
def eulerSpatialGradientSup (u : Space → ℝ → Space) (s : ℝ) : ℝ :=
  ⨆ x : Space, ‖fderiv ℝ (u · s) x‖

private theorem classical_gradient_bddAbove {α s : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hs : s ∈ I) : BddAbove (range fun x => ‖fderiv ℝ (u · s) x‖) := by
  obtain ⟨K, _, hK, _⟩ := (he.space_regular s hs).1.2
  exact ⟨K, fun _ ⟨x, hx⟩ => hx ▸ (hK x).2⟩

theorem ClassicalEulerOn.gradient_le_spatialGradientSup {α s : ℝ} {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hs : s ∈ I) (x : Space) :
    ‖fderiv ℝ (u · s) x‖ ≤ eulerSpatialGradientSup u s :=
  le_ciSup (classical_gradient_bddAbove he hs) x

private theorem ClassicalEulerOn.spatialGradientSup_le_add {α s t ε : ℝ} {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (ht : t ∈ I)
    (hε : ∀ x, ‖fderiv ℝ (u · s) x - fderiv ℝ (u · t) x‖ ≤ ε) :
    eulerSpatialGradientSup u s ≤ eulerSpatialGradientSup u t + ε := by
  apply ciSup_le
  intro x
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add (hε x) (he.gradient_le_spatialGradientSup ht x)).trans_eq (add_comm ..))

/-- Strong time continuity of the velocity derivative implies continuity of its spatial sup norm. -/
theorem ClassicalEulerOn.spatialGradientSup_continuousOn {α : ℝ} {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) : ContinuousOn (eulerSpatialGradientSup u) I := by
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.path_continuous t ht (ε/2) (half_pos hε), self_mem_nhdsWithin] with s hs hsI
  have hn (x : Space) : ‖fderiv ℝ (u · s) x - fderiv ℝ (u · t) x‖ ≤ ε/2 := (hs.2.1 x).2
  have h₁ := he.spatialGradientSup_le_add ht hn
  have h₂ := he.spatialGradientSup_le_add (s := t) hsI (fun x => by simpa only [norm_sub_rev] using hn x)
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩).trans_lt (half_lt_self hε)

/-- The embedding and projection convert the Cartesian operator bound to the
operator bound in the signed meridional plane. -/
def meridionalStretchRate (u : Space → ℝ → Space) (s : ℝ) : ℝ :=
  ‖meridionalProjection‖*‖meridionalEmbedding‖*eulerSpatialGradientSup u s

theorem ClassicalEulerOn.meridionalStretchRate_bounds {α b : ℝ} {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0) :
    let κ := meridionalStretchRate u
    ContinuousOn κ (Icc 0 b) ∧ (∀ s ∈ Icc 0 b, 0 ≤ κ s) ∧
      (∀ s ∈ Icc 0 b, ∀ x y, ‖planeVelocity u x s-planeVelocity u y s‖ ≤ κ s*‖x-y‖) ∧
      ∀ s ∈ Icc 0 b, ∀ x,
        ‖(planeVelocity u x s).1‖ ≤ κ s*‖x.1‖ ∧ ‖(planeVelocity u x s).2‖ ≤ κ s*‖x.2‖ := by
  let κ := meridionalStretchRate u
  have hG (s : ℝ) (hs : s ∈ Icc 0 b) : 0 ≤ eulerSpatialGradientSup u s :=
    (norm_nonneg _).trans (he.gradient_le_spatialGradientSup (hI hs) 0)
  have hcont : ContinuousOn κ (Icc 0 b) :=
    continuousOn_const.mul (he.spatialGradientSup_continuousOn.mono hI)
  have hκ (s : ℝ) (hs : s ∈ Icc 0 b) : 0 ≤ κ s := by
    unfold κ meridionalStretchRate
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hG s hs)
  have hLip (s : ℝ) (hs : s ∈ Icc 0 b) (x y : Plane) :
      ‖planeVelocity u x s-planeVelocity u y s‖ ≤ κ s*‖x-y‖ := by
    let G : ℝ≥0 := ⟨eulerSpatialGradientSup u s, hG s hs⟩
    have hu : LipschitzWith G (u · s) := lipschitzWith_of_nnnorm_fderiv_le
      ((he.space_regular s (hI hs)).1.1.differentiable one_ne_zero)
      (fun w => he.gradient_le_spatialGradientSup (hI hs) w)
    unfold planeVelocity
    rw [← map_sub]
    calc
      _ ≤ ‖meridionalProjection‖ * ‖u (meridionalEmbedding x) s-u (meridionalEmbedding y) s‖ :=
        meridionalProjection.le_opNorm _
      _ ≤ ‖meridionalProjection‖ * ((G:ℝ)*‖meridionalEmbedding x-meridionalEmbedding y‖) :=
        mul_le_mul_of_nonneg_left (hu.norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖meridionalProjection‖ * ((G:ℝ)*(‖meridionalEmbedding‖*‖x-y‖)) := by
        rw [← map_sub]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (meridionalEmbedding.le_opNorm _)
          G.coe_nonneg) (norm_nonneg _)
      _ = _ := by dsimp [κ, meridionalStretchRate, G]; ring
  refine ⟨hcont, hκ, hLip, ?_⟩
  intro s hs x
  have haxis (z : ℝ) : (planeVelocity u (0,z) s).1 = 0 := by
    change u (meridionalEmbedding (0,z)) s 0 = 0
    obtain ⟨ur, uz, hu⟩ := hn
    rw [hu s (hI hs)]
    simp [meridionalEmbedding_coords]
  have hz (r : ℝ) : (planeVelocity u (r,0) s).2 = 0 := hplane s hs r
  have hr' := (norm_fst_le (planeVelocity u x s - planeVelocity u (0,x.2) s)).trans (hLip s hs x (0,x.2))
  have hz' := (norm_snd_le (planeVelocity u x s - planeVelocity u (x.1,0) s)).trans (hLip s hs x (x.1,0))
  exact ⟨by simpa [haxis, Prod.norm_def] using hr', by simpa [hz, Prod.norm_def] using hz'⟩

/-- A classical no-swirl Euler flow preserving the equator has the cumulative
inverse bounds with the rate obtained from its actual spatial gradient. -/
theorem meridionalFlow_inverseBounds_gradientSup {α b t : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hα : 0 < α) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    (ht : t ∈ Icc 0 b) :
    let c := Real.exp (∫ s in (0:ℝ)..t, meridionalStretchRate u s)
    1 ≤ c ∧ ∀ s ∈ Icc 0 t, MeridionalInverseBounds c (inverseLabelFlow φ · s) := by
  obtain ⟨hκ, hκ₀, hLip, hcoord⟩ := he.meridionalStretchRate_bounds hn hI hplane
  exact meridionalFlow_inverseBounds_integrated_uniform he hα hf hI hκ hκ₀ hLip hcoord ht

end
end EulerBlowup
