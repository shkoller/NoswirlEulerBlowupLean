import EulerBlowup.FlowSeparation
import EulerBlowup.MaterialEdge
import Mathlib.MeasureTheory.Integral.Prod

/-! First-derivative Kelvin circulation for no-swirl Euler on the signed meridional plane. -/

namespace EulerBlowup
open Set Filter MeasureTheory Asymptotics
open scoped Topology Interval RealInnerProductSpace
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem hasDerivWithinAt_along_path {I : Set ℝ} {t : ℝ}
    {u : Space → ℝ → Space} {γ : ℝ → Space} {v w : Space}
    (ht : t ∈ I) (hγ : HasDerivWithinAt γ w I t)
    (hspace : ∀ s ∈ I, Differentiable ℝ (u · s))
    (htime : HasDerivWithinAt (u (γ t)) v I t)
    (hnear : ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ x,
      ‖fderiv ℝ (u · s) x - fderiv ℝ (u · t) x‖ ≤ ε) :
    HasDerivWithinAt (fun s => u (γ s) s) (v + fderiv ℝ (u · t) (γ t) w) I t := by
  let err := fun s => (u (γ s) s - u (γ s) t) - (u (γ t) s - u (γ t) t)
  have herr : err =o[𝓝[I] t] (fun s => γ s - γ t) := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hnear ε hε, self_mem_nhdsWithin] with s hs hsI
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun x => u x s - u x t) (s := univ)
      (fun x _ => (hspace s hsI x).sub (hspace t ht x))
      (fun x _ => ?_) convex_univ (mem_univ _) (mem_univ _)
    rw [fderiv_fun_sub (hspace s hsI x) (hspace t ht x)]
    exact hs x
  have hzero : HasDerivWithinAt err 0 I t := by
    apply HasDerivWithinAt.of_isLittleO
    simpa [err] using herr.trans_isBigO hγ.hasFDerivWithinAt.isBigO_sub
  have hfixed := (hspace t ht (γ t)).hasFDerivAt.comp_hasDerivWithinAt t hγ
  convert (((htime.add (hfixed.sub_const (u (γ t) t))).add hzero)) using 1
  · funext s
    dsimp [err, Pi.add_apply]
    abel
  · simp

private theorem embed_project_velocity {I : Set ℝ} {u : Space → ℝ → Space}
    (hn : NoSwirlOn I u) {s : ℝ} (hs : s ∈ I) (y : Plane) :
    meridionalEmbedding (meridionalProjection (u (meridionalEmbedding y) s)) =
      u (meridionalEmbedding y) s := by
  have hz : u (meridionalEmbedding y) s 1 = 0 := by
    obtain ⟨ur, uz, hu⟩ := hn
    rw [hu s hs]
    simp [meridionalEmbedding_coords]
  rw [meridionalEmbedding_coords] at hz
  ext i
  fin_cases i <;> simp [meridionalProjection, meridionalEmbedding_coords, hz]

private def projectedVelocity (u : Space → ℝ → Space) (y : Plane) (s : ℝ) : Plane :=
  meridionalProjection (u (meridionalEmbedding y) s)

private def momentumPotential (u : Space → ℝ → Space) (p : Space → ℝ → ℝ)
    (y : Plane) (s : ℝ) : ℝ :=
  planeDot (projectedVelocity u y s) (projectedVelocity u y s) / 2 -
    p (meridionalEmbedding y) s

private def potentialDifferential (u : Space → ℝ → Space) (p : Space → ℝ → ℝ)
    (y : Plane) (s : ℝ) (δ : Plane) : ℝ :=
  let x := meridionalEmbedding y
  let B := fderiv ℝ (u · s) x
  planeDot (projectedVelocity u y s) (meridionalProjection (B (meridionalEmbedding δ))) -
    planeDot (meridionalProjection (gradient (p · s) x)) δ

private theorem pressure_differential {p : Space → ℝ → ℝ} {s : ℝ} {y δ : Plane}
    (hp : DifferentiableAt ℝ (p · s) (meridionalEmbedding y)) :
    fderiv ℝ (p · s) (meridionalEmbedding y) (meridionalEmbedding δ) =
      planeDot (meridionalProjection (gradient (p · s) (meridionalEmbedding y))) δ := by
  have hreal (a b : ℝ) : ⟪a, b⟫ = b * a := rfl
  rw [← inner_gradient_left hp]
  simp [planeDot, PiLp.inner_apply, Fin.sum_univ_three, meridionalEmbedding_coords,
    meridionalProjection, hreal, mul_comm]

private theorem projectedVelocity_along_flow {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (y : Plane) {s : ℝ} (hs : s ∈ Icc 0 b) :
    HasDerivWithinAt (fun t => projectedVelocity u (φ y t) t)
      (-meridionalProjection (gradient (p · s) (meridionalEmbedding (φ y s)))) (Icc 0 b) s := by
  let γ := fun t => meridionalEmbedding (φ y t)
  have hpath : HasDerivWithinAt γ (u (γ s) s) (Icc 0 b) s := by
    have hφ : HasDerivWithinAt (φ y) (projectedVelocity u (φ y s) s) (Icc 0 b) s := by
      simpa [projectedVelocity, meridionalProjection, meridionalEmbedding_coords]
        using (hf.2.2 s (hI hs) y).mono hI
    have h := meridionalEmbedding.hasFDerivAt.comp_hasDerivWithinAt s hφ
    rwa [show meridionalEmbedding (projectedVelocity u (φ y s) s) = u (γ s) s
      from embed_project_velocity hn (hI hs) _] at h
  have h := hasDerivWithinAt_along_path (I := Icc 0 b) hs hpath
    (fun t ht => (he.space_regular t (hI ht)).1.1.differentiable one_ne_zero)
    ((he.euler s (hI hs) (γ s)).mono hI)
    (fun ε hε => nhdsWithin_mono s hI <|
      (he.path_continuous s (hI hs) ε hε).mono fun _ ha x => (ha.2.1 x).2)
  rw [sub_add_cancel] at h
  simpa only [map_neg] using meridionalProjection.hasFDerivAt.comp_hasDerivWithinAt s h

private theorem planeDot_hasDerivWithinAt {S : Set ℝ} {s : ℝ} {f g : ℝ → Plane}
    {f' g' : Plane} (hf : HasDerivWithinAt f f' S s) (hg : HasDerivWithinAt g g' S s) :
    HasDerivWithinAt (fun t => planeDot (f t) (g t))
      (planeDot f' (g s) + planeDot (f s) g') S s := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h := ((L₁.hasFDerivAt.comp_hasDerivWithinAt s hf).mul
    (L₁.hasFDerivAt.comp_hasDerivWithinAt s hg)).add
      ((L₂.hasFDerivAt.comp_hasDerivWithinAt s hf).mul
        (L₂.hasFDerivAt.comp_hasDerivWithinAt s hg))
  convert h using 1
  simp [planeDot, L₁, L₂]
  ring

private theorem material_integrand_hasDerivWithinAt {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hcφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hcDφ : ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (φ · q.2) q.1) (univ ×ˢ Icc 0 b))
    (y d : Plane) {s : ℝ} (hs : s ∈ Icc 0 b) :
    HasDerivWithinAt
      (fun t => planeDot (projectedVelocity u (φ y t) t) (fderiv ℝ (φ · t) y d))
      (potentialDifferential u p (φ y s) s (fderiv ℝ (φ · s) y d)) (Icc 0 b) s := by
  have hvar := (meridionalFlow_variational he hf hI hcφ hcDφ y hs).clm_apply
    (hasDerivWithinAt_const s (Icc 0 b) d)
  simp only [ContinuousLinearMap.comp_apply] at hvar
  convert planeDot_hasDerivWithinAt (projectedVelocity_along_flow he hn hf hI y hs) hvar using 1
  simp [potentialDifferential, planeDot]
  ring

private theorem edge_potential_hasDerivAt {α : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ)
    {s : ℝ} (hs : s ∈ I) (a d : Plane) (r : ℝ) :
    HasDerivAt (fun τ => momentumPotential u p (φ (a + τ • d) s) s)
      (potentialDifferential u p (φ (a + r • d) s) s
        (fderiv ℝ (φ · s) (a + r • d) d)) r := by
  let y := a + r • d
  let z := φ y s
  let δ := fderiv ℝ (φ · s) y d
  let x := meridionalEmbedding z
  have hseg : HasDerivAt (fun τ => a + τ • d) d r := by
    simpa using ((hasDerivAt_id r).smul_const d).const_add a
  have hφ : HasDerivAt (fun τ => φ (a + τ • d) s) δ r := by
    exact (((hf.2.1 s hs).differentiable one_ne_zero y).hasFDerivAt).comp_hasDerivAt_of_eq
      r hseg rfl
  have hx := meridionalEmbedding.hasFDerivAt.comp_hasDerivAt r hφ
  have hp := ((he.pressure_differentiable s hs x).hasFDerivAt.comp_hasDerivAt r hx)
  have hu := ((he.space_regular s hs).1.1.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt r hx
  have hv := meridionalProjection.hasFDerivAt.comp_hasDerivAt r hu
  have hd := (planeDot_hasDerivWithinAt (S := univ) hv.hasDerivWithinAt
    hv.hasDerivWithinAt).hasDerivAt Filter.univ_mem
  change HasDerivAt (fun τ => p (meridionalEmbedding (φ (a + τ • d) s)) s)
    (fderiv ℝ (p · s) x (meridionalEmbedding δ)) r at hp
  rw [pressure_differential (he.pressure_differentiable s hs x)] at hp
  convert (hd.div_const 2).sub hp using 1
  simp [potentialDifferential, projectedVelocity, planeDot, x, y, z, δ]
  ring

private theorem continuousOn_planeDot {A : Type*} [TopologicalSpace A] {S : Set A}
    {f g : A → Plane} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => planeDot (f x) (g x)) S :=
  (hf.fst.mul hg.fst).add (hf.snd.mul hg.snd)

/-- A compact rectangle of segment parameters and times makes the two applications
of the fundamental theorem of calculus compatible through Fubini. -/
private theorem edge_integral_change {b t : ℝ} (ht : t ∈ Icc 0 b)
    {F D : ℝ × ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 b))
    (hD : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 b))
    (htime : ∀ r ∈ Icc 0 1, ∀ s ∈ Icc 0 b, HasDerivWithinAt (fun τ => F (r, τ))
      (D (r, s)) (Icc 0 b) s)
    (hspace : ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 1, HasDerivAt (fun τ => P τ s) (D (r, s)) r) :
    IntervalIntegrable (fun s => P 1 s - P 0 s) volume 0 t ∧
    (∫ r in (0:ℝ)..1, F (r, t)) - (∫ r in (0:ℝ)..1, F (r, 0)) =
      ∫ s in (0:ℝ)..t, P 1 s - P 0 s := by
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have h0 : 0 ∈ Icc 0 b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hDtime (r : ℝ) (hr : r ∈ Icc 0 1) : ContinuousOn (fun s => D (r, s)) (Icc 0 b) :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hr, hs⟩)
  have hDspace (s : ℝ) (hs : s ∈ Icc 0 b) : ContinuousOn (fun r => D (r, s)) (Icc 0 1) :=
    hD.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr, hs⟩)
  have hFspace (s : ℝ) (hs : s ∈ Icc 0 b) : ContinuousOn (fun r => F (r, s)) (Icc 0 1) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr, hs⟩)
  have hin_time (r : ℝ) (hr : r ∈ Icc 0 1) :
      (∫ s in (0:ℝ)..t, D (r, s)) = F (r, t) - F (r, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => (htime r hr s (hsub hs)).continuousWithinAt.mono hsub)
      (fun s hs => (htime r hr s (hsub (mem_Icc_of_Ioo hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (((hDtime r hr).mono hsub).intervalIntegrable_of_Icc ht.1)
  have hin_space (s : ℝ) (hs : s ∈ Icc 0 b) :
      (∫ r in (0:ℝ)..1, D (r, s)) = P 1 s - P 0 s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => P r s)
    · rw [uIcc_of_le h01]
      exact hspace s hs
    · exact (hDspace s hs).intervalIntegrable_of_Icc h01
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  have hfi : Integrable D (μ.prod ν) := by
    rw [show μ.prod ν = ((volume : Measure ℝ).prod volume).restrict (Ioc 0 1 ×ˢ Ioc 0 t)
      from Measure.prod_restrict _ _]
    have hd : IntegrableOn D (Icc 0 1 ×ˢ Icc 0 b) ((volume : Measure ℝ).prod volume) :=
      hD.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hd.mono_set (prod_mono Ioc_subset_Icc_self (Ioc_subset_Icc_self.trans hsub))
  have hpint : IntervalIntegrable (fun s => P 1 s - P 0 s) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
    apply hfi.integral_prod_right.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    rw [← intervalIntegral.integral_of_le h01]
    exact hin_space s (hsub (Ioc_subset_Icc_self hs))
  refine ⟨hpint, ?_⟩
  rw [← intervalIntegral.integral_sub ((hFspace t ht).intervalIntegrable_of_Icc h01)
    ((hFspace 0 h0).intervalIntegrable_of_Icc h01)]
  calc
    (∫ r in (0:ℝ)..1, F (r, t) - F (r, 0)) =
        ∫ r in (0:ℝ)..1, ∫ s in (0:ℝ)..t, D (r, s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h01]
      exact fun r hr => (hin_time r hr).symm
    _ = ∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..1, D (r, s) := by
      simp_rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le h01]
      exact integral_integral_swap hfi
    _ = ∫ s in (0:ℝ)..t, P 1 s - P 0 s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun s hs => hin_space s (hsub hs)

private theorem meridional_materialEdge_change {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hp : ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (a d : Plane) {t : ℝ} (ht : t ∈ Icc 0 b) :
    IntervalIntegrable (fun s => momentumPotential u p (φ (a + d) s) s -
      momentumPotential u p (φ a s) s) volume 0 t ∧
    materialEdge (fun y => meridionalProjection (u (meridionalEmbedding y) t)) (φ · t) a d -
      materialEdge (fun y => meridionalProjection (u (meridionalEmbedding y) 0)) (φ · 0) a d =
        ∫ s in (0:ℝ)..t, momentumPotential u p (φ (a + d) s) s -
          momentumPotential u p (φ a s) s := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc 0 b
  let L := fun q : ℝ × ℝ => (a + q.1 • d, q.2)
  let Y := fun q : ℝ × ℝ => φ (L q).1 q.2
  let W := fun q : ℝ × ℝ => fderiv ℝ (φ · q.2) (L q).1 d
  let X := fun q : ℝ × ℝ => (meridionalEmbedding (Y q), q.2)
  have hcφ := meridionalFlow_joint_continuous he hf hI
  have hcDφ := meridionalFlow_derivative_joint_continuous he hf hI
  have hL : Continuous L := (continuous_const.add (continuous_fst.smul continuous_const)).prodMk
    continuous_snd
  have hm : MapsTo L S (univ ×ˢ Icc 0 b) := fun _ h => ⟨mem_univ _, h.2⟩
  have hY : ContinuousOn Y S := hcφ.comp hL.continuousOn hm
  have hW : ContinuousOn W S := (hcDφ.comp hL.continuousOn hm).clm_apply continuousOn_const
  have hX : ContinuousOn X S :=
    (meridionalEmbedding.continuous.comp_continuousOn hY).prodMk continuousOn_snd
  have hmX : MapsTo X S (univ ×ˢ I) := fun _ h => ⟨mem_univ _, hI h.2⟩
  have hmXp : MapsTo X S (univ ×ˢ Icc 0 b) := fun _ h => ⟨mem_univ _, h.2⟩
  obtain ⟨hu, hDu⟩ := he.joint_continuity
  have hv : ContinuousOn (fun q => projectedVelocity u (Y q) q.2) S :=
    meridionalProjection.continuous.comp_continuousOn (hu.comp hX hmX)
  have hB : ContinuousOn (fun q => meridionalProjection
      ((fderiv ℝ (u · q.2) (X q).1) (meridionalEmbedding (W q)))) S :=
    meridionalProjection.continuous.comp_continuousOn
      ((hDu.comp hX hmX).clm_apply (meridionalEmbedding.continuous.comp_continuousOn hW))
  have hG : ContinuousOn (fun q => meridionalProjection (gradient (p · q.2) (X q).1)) S :=
    meridionalProjection.continuous.comp_continuousOn (hp.comp hX hmXp)
  have hD : ContinuousOn (fun q => potentialDifferential u p (Y q) q.2 (W q)) S :=
    (continuousOn_planeDot hv hB).sub (continuousOn_planeDot hG hW)
  have hedge := edge_integral_change ht (P := fun r s => momentumPotential u p (φ (a + r • d) s) s)
    (continuousOn_planeDot hv hW) hD
    (fun r _ s hs => material_integrand_hasDerivWithinAt he hn hf hI hcφ hcDφ (a + r • d) d hs)
    (fun s hs r _ => edge_potential_hasDerivAt he hf (hI hs) a d r)
  simpa only [one_smul, zero_smul, add_zero, Y, W, L, projectedVelocity, materialEdge] using hedge

/-- Kelvin circulation of each material label rectangle is constant. The pressure
gradient continuity on the compact slab ensures integrability of the exact
differential on each edge and justifies the exchange of segment and time integrals. -/
theorem meridional_materialRectangle_conserved {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hp : ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (a : Plane) (h : ℝ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    materialRectangle (fun y => meridionalProjection (u (meridionalEmbedding y) t)) (φ · t) a h =
      materialRectangle (fun y => meridionalProjection (u₀ (meridionalEmbedding y))) id a h := by
  have hφ₀ : (φ · 0) = id := funext hf.1
  simp only [← he.initial, ← hφ₀]
  let dr : Plane := (h, 0)
  let dz : Plane := (0, h)
  let Q := fun y s => momentumPotential u p (φ y s) s
  let Δ := fun a d s => Q (a + d) s - Q a s
  let E := fun a d s => materialEdge (fun y => meridionalProjection (u (meridionalEmbedding y) s))
    (φ · s) a d
  have hedge (a d : Plane) : IntervalIntegrable (Δ a d) volume 0 t ∧
      E a d t - E a d 0 = ∫ s in (0:ℝ)..t, Δ a d s :=
    meridional_materialEdge_change he hn hf hI hp a d ht
  have hsum : (∫ s in (0:ℝ)..t, Δ a dr s) + (∫ s in (0:ℝ)..t, Δ (a + dr) dz s) -
      (∫ s in (0:ℝ)..t, Δ (a + dz) dr s) - (∫ s in (0:ℝ)..t, Δ a dz s) = 0 := by
    rw [← intervalIntegral.integral_add (hedge a dr).1 (hedge (a + dr) dz).1,
      ← intervalIntegral.integral_sub ((hedge a dr).1.add (hedge (a + dr) dz).1)
        (hedge (a + dz) dr).1,
      ← intervalIntegral.integral_sub (((hedge a dr).1.add (hedge (a + dr) dz).1).sub
        (hedge (a + dz) dr).1) (hedge a dz).1]
    have hcancel : (fun s => Δ a dr s + Δ (a + dr) dz s - Δ (a + dz) dr s - Δ a dz s) = 0 := by
      funext s
      dsimp [Δ]
      rw [add_right_comm a dz dr]
      abel
    rw [hcancel]
    exact intervalIntegral.integral_zero
  change E a dr t + E (a + dr) dz t - E (a + dz) dr t - E a dz t =
    E a dr 0 + E (a + dr) dz 0 - E (a + dz) dr 0 - E a dz 0
  rw [← (hedge a dr).2, ← (hedge (a + dr) dz).2, ← (hedge (a + dz) dr).2,
    ← (hedge a dz).2] at hsum
  linarith

end
end EulerBlowup
