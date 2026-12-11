import EulerBlowup.WeakEulerTests
import EulerBlowup.WeakEulerOrthogonality
import EulerBlowup.EulerContinuity

/-! The integrated solenoidal momentum identity for classical Euler velocities. -/

namespace EulerBlowup
open Set MeasureTheory Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

private theorem integral_pressure_pairing_on_slab {a b : ℝ}
    {p : Space → ℝ → ℝ} {g : Space → Space}
    (cp : ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1) (univ ×ˢ Icc a b))
    (dp : ∀ s ∈ Icc a b, Differentiable ℝ (p · s)) (cg : ContDiff ℝ 1 g)
    (sg : HasCompactSupport g) (dg : ∀ x, (fderiv ℝ g x).trace ℝ Space = 0) :
    (∫ x, ∫ s in Ioc a b, ⟪gradient (p · s) x, g x⟫) = 0 := by
  let F (z : Space × ℝ) := ⟪gradient (p · z.2) z.1, g z.1⟫
  let K := tsupport g
  have hK : IsCompact K := sg
  have cF : ContinuousOn F (univ ×ˢ Icc a b) :=
    cp.inner ((cg.continuous.comp continuous_fst).continuousOn)
  have hF : IntegrableOn F (K ×ˢ Ioc a b) ((volume : Measure Space).prod (volume : Measure ℝ)) :=
    ((cF.mono (Set.prod_mono (subset_univ _) Subset.rfl)).integrableOn_compact
      (hK.prod isCompact_Icc)).mono_set (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hF' : Integrable F ((volume.restrict K).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact hF
  have hzero (x : Space) (hx : x ∉ K) (s : ℝ) : F (x,s) = 0 := by
    have hg : g x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [F, hg]
  have hspace (s : ℝ) (hs : s ∈ Ioc a b) : (∫ x in K, F (x,s)) = 0 := by
    have hs' : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have cgrad : Continuous (gradient (p · s)) := continuousOn_univ.mp
      (cp.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _,hs'⟩))
    have hEq (x : Space) : fderiv ℝ (p · s) x = innerSL ℝ (gradient (p · s) x) :=
      ((dp s hs' x).hasGradientAt.hasFDerivAt).fderiv
    have rp : ContDiff ℝ 1 (p · s) := contDiff_one_iff_fderiv.mpr
      ⟨dp s hs', (funext hEq).symm ▸ ((innerSL ℝ).continuous.comp cgrad)⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x hx s)]
    have hpair (x : Space) : F (x,s) = fderiv ℝ (p · s) x (g x) :=
      inner_gradient_left (dp s hs' x)
    simpa only [hpair] using integral_fderiv_pairing_eq_zero_of_hasCompactSupport rp cg (Or.inr sg) dg
  change (∫ x, ∫ s in Ioc a b, F (x,s)) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
    simp only [hzero x hx, integral_zero])]
  rw [integral_integral_swap (f := fun x s => F (x,s)) hF']
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hspace), integral_zero]

/-- Classical Euler and joint pressure-gradient continuity on each closed
subinterval imply the solenoidal weak momentum identity on the time domain. -/
theorem ClassicalEulerOn.weakEulerMomentumOn_of_pressure_gradient_continuousOn_slabs
    {α : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (h : ClassicalEulerOn α I u₀ u p)
    (cp : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ I →
      ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1) (univ ×ˢ Icc a b)) :
    WeakEulerMomentumOn I u := by
  intro a b hab hI g cg sg dg
  let N (x : Space) (t : ℝ) := fderiv ℝ (u · t) x (u x t)
  let G (x : Space) (t : ℝ) := gradient (p · t) x
  have cP : ContinuousOn (fun z : Space × ℝ => G z.1 z.2) (univ ×ˢ Icc a b) := cp a b hab hI
  have cN : ContinuousOn (fun z : Space × ℝ => N z.1 z.2) (univ ×ˢ I) :=
    h.joint_continuity.2.clm_apply h.joint_continuity.1
  have cNx (x : Space) : ContinuousOn (N x) (Icc a b) :=
    cN.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨mem_univ _,hI hs⟩)
  have cGx (x : Space) : ContinuousOn (G x) (Icc a b) :=
    cP.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨mem_univ _,hs⟩)
  have cUx (x : Space) : ContinuousOn (u x) (Icc a b) :=
    h.joint_continuity.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨mem_univ _,hI hs⟩)
  have iN (x : Space) : IntervalIntegrable (N x) volume a b := (cNx x).intervalIntegrable_of_Icc hab
  have iG (x : Space) : IntervalIntegrable (G x) volume a b := (cGx x).intervalIntegrable_of_Icc hab
  have hpt (x : Space) : u x b-u x a+(∫ s in a..b, N x s) = -(∫ s in a..b, G x s) := by
    have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (u x) (-G x s-N x s) s :=
      (h.euler s (hI (Ioo_subset_Icc_self hs)) x).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hs) (Ioo_subset_Icc_self.trans hI))
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (cUx x) hd ((iG x).neg.sub (iN x))
    have hi : (∫ s in a..b, -G x s-N x s) = (∫ s in a..b, -G x s)-(∫ s in a..b, N x s) :=
      intervalIntegral.integral_sub (iG x).neg (iN x)
    rw [hi, intervalIntegral.integral_neg] at hf
    rw [← hf, sub_add_cancel]
  change (∫ x, ⟪u x b-u x a+(∫ s in a..b, N x s),g x⟫) = 0
  have hf (x : Space) : ⟪∫ s in a..b, G x s,g x⟫ = ∫ s in Ioc a b, ⟪G x s,g x⟫ := by
    rw [intervalIntegral.integral_of_le hab, real_inner_comm]
    exact (integral_inner (iG x).1 (g x)).symm.trans (integral_congr_ae
      (Eventually.of_forall fun _ => real_inner_comm ..))
  simp only [hpt, inner_neg_left, hf, integral_neg]
  rw [integral_pressure_pairing_on_slab cP (fun s hs => h.pressure_differentiable s (hI hs))
    (cg.of_le (by simp)) sg dg, neg_zero]

/-- Joint continuity of the pressure gradient on the time domain suffices for
solenoidal weak momentum testing on all its closed subintervals. -/
theorem ClassicalEulerOn.weakEulerMomentumOn_of_pressure_gradient_continuousOn
    {α : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (h : ClassicalEulerOn α I u₀ u p)
    (cp : ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1) (univ ×ˢ I)) :
    WeakEulerMomentumOn I u :=
  h.weakEulerMomentumOn_of_pressure_gradient_continuousOn_slabs
    (fun _ _ _ hI => cp.mono (Set.prod_mono Subset.rfl hI))

/-- The weak momentum identity restricts to any smaller time domain. -/
theorem WeakEulerMomentumOn.mono {I J : Set ℝ} {u : Space → ℝ → Space}
    (h : WeakEulerMomentumOn I u) (hJI : J ⊆ I) : WeakEulerMomentumOn J u :=
  fun a b hab hJ => h a b hab (hJ.trans hJI)

/-- The weak momentum identity commutes with a translation of time. -/
theorem WeakEulerMomentumOn.translate {I : Set ℝ} {u : Space → ℝ → Space}
    (h : WeakEulerMomentumOn I u) (d : ℝ) :
    WeakEulerMomentumOn ((fun t : ℝ => t+d) ⁻¹' I) (fun x t => u x (t+d)) := by
  intro a b hab hI g cg sg dg
  have hsub : Icc (a+d) (b+d) ⊆ I := by
    intro s hs
    have ht : s-d ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : (s-d)+d ∈ I := hI ht
    simpa only [sub_add_cancel] using hmem
  have htest := h (a+d) (b+d) (by linarith) hsub g cg sg dg
  change (∫ x, ⟪u x (b+d)-u x (a+d)+
    (∫ s in a..b, fderiv ℝ (u · (s+d)) x (u x (s+d))),g x⟫) = 0
  have hi (x : Space) : (∫ s in a..b, fderiv ℝ (u · (s+d)) x (u x (s+d))) =
      ∫ s in (a+d)..(b+d), fderiv ℝ (u · s) x (u x s) :=
    intervalIntegral.integral_comp_add_right (fun s => fderiv ℝ (u · s) x (u x s)) d
  simpa only [hi] using htest

end
end EulerBlowup
