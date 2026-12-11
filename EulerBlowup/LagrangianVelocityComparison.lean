import EulerBlowup.BiotSavartRecovery
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.ODE.Gronwall

/-! Comparison of the Lagrangian representations of a velocity from the same datum.
The spatial gradient separates before estimating the difference. -/
namespace EulerBlowup
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section

/-- The covector in the Weber formula, evaluated at an inverse label map. -/
def weberCovector (v A : Space → Space) (x : Space) : Space :=
  (fderiv ℝ A x).adjoint (v (A x))

/-- Subtracting this explicit scalar gradient eliminates the derivative of
the difference of the inverse maps. Only first derivatives of each map occur. -/
theorem weberCovector_sub_gradient {v A B : Space → Space}
    (hv : Differentiable ℝ v) (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (x : Space) :
    weberCovector v A x - weberCovector v B x -
      gradient (fun y => ⟪v (B y), A y - B y⟫) x =
      (fderiv ℝ A x).adjoint (v (A x) - v (B x)) -
      (fderiv ℝ B x).adjoint ((fderiv ℝ v (B x)).adjoint (A x - B x)) := by
  have hc : DifferentiableAt ℝ (fun y => v (B y)) x := (hv (B x)).comp x (hB x)
  have hd : DifferentiableAt ℝ (fun y => A y - B y) x := (hA x).sub (hB x)
  apply ext_inner_right ℝ
  intro y
  simp only [weberCovector, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  rw [inner_gradient_left (hc.inner ℝ hd), fderiv_inner_apply ℝ hc hd y]
  rw [fderiv_comp' x (hv (B x)) (hB x), (show fderiv ℝ (fun y => A y - B y) x = _ from fderiv_sub (hA x) (hB x))]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, inner_sub_right]
  rw [real_inner_comm (A x) ((fderiv ℝ v (B x)) ((fderiv ℝ B x) y)),
    real_inner_comm (B x) ((fderiv ℝ v (B x)) ((fderiv ℝ B x) y))]
  ring

/-- L² comparison modulo a gradient, for the inverse maps of any two flows
with the same initial velocity. No Hölder derivative of the vorticity enters. -/
theorem weberCovector_difference_L2 {v A B : Space → Space} {K M : ℝ}
    (hv : Differentiable ℝ v) (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K)
    (hM : ∀ x, ‖fderiv ℝ A x‖ ≤ M ∧ ‖fderiv ℝ B x‖ ≤ M) :
    eLpNorm (fun x => weberCovector v A x - weberCovector v B x -
      gradient (fun y => ⟪v (B y), A y - B y⟫) x) 2 volume ≤
      ENNReal.ofReal (2*M*K) * eLpNorm (fun x => A x - B x) 2 volume := by
  have lip (x y : Space) : ‖v x - v y‖ ≤ K * ‖x-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hv z)
      (fun x _ => hK x) (Set.mem_univ x) (Set.mem_univ y)
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall ?_)
  intro x
  rw [weberCovector_sub_gradient hv hA hB x]
  refine (norm_sub_le ..).trans ?_
  have op (L : Space →L[ℝ] Space) (z : Space) : ‖L.adjoint z‖ ≤ ‖L‖ * ‖z‖ := by
    simpa using L.adjoint.le_opNorm z
  calc
    _ ≤ M * (K * ‖A x - B x‖) + M * (K * ‖A x - B x‖) := by
      apply add_le_add
      · exact (op _ _).trans (mul_le_mul ((hM x).1) (lip _ _) (norm_nonneg _) hm)
      · exact (op _ _).trans (mul_le_mul ((hM x).2)
          ((op _ _).trans (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))) (norm_nonneg _) hm)
    _ = _ := by ring


private abbrev VectorL2 := Lp Space 2 (volume : Measure Space)

private def gradientSubspace : Submodule ℝ VectorL2 :=
  Submodule.span ℝ {g | ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧
    ∃ h : MemLp (gradient f) 2 volume, g = h.toLp (gradient f)}

/-- Orthogonal projection onto the finite-energy fields orthogonal to gradients. -/
def lerayProjectionL2 : VectorL2 →L[ℝ] VectorL2 := gradientSubspaceᗮ.starProjection

private instance : gradientSubspaceᗮ.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace gradientSubspaceᗮ

theorem lerayProjectionL2_gradient {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : MemLp (gradient f) 2 volume) : lerayProjectionL2 (hg.toLp _) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff (K := gradientSubspaceᗮ)).mpr
    (gradientSubspace.le_orthogonal_orthogonal
      (Submodule.subset_span (show ∃ g : Space → ℝ, ContDiff ℝ 1 g ∧
        ∃ h : MemLp (gradient g) 2 volume, hg.toLp _ = h.toLp _ from ⟨f,hf,hg,rfl⟩)))

/-- A volume-preserving map with bounded differential pulls back a finite-energy
velocity covector to another L² field. -/
theorem weberCovector_memLp {v A : Space → Space} (hv : Continuous v)
    (h₂ : MemLp v 2 volume) (hA : ContDiff ℝ 1 A) (hvol : MeasurePreserving A volume volume)
    {M : ℝ} (hM : ∀ x, ‖fderiv ℝ A x‖ ≤ M) : MemLp (weberCovector v A) 2 volume := by
  have hc : Continuous (weberCovector v A) :=
    ((ContinuousLinearMap.adjoint.continuous.comp (hA.continuous_fderiv one_ne_zero)).clm_apply
      (hv.comp hA.continuous))
  apply (h₂.comp_measurePreserving hvol).of_le_mul hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  exact ((fderiv ℝ A x).adjoint.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simpa using hM x) (norm_nonneg _))

/-- The elliptically reconstructed velocities depend Lipschitz-continuously
in L² on the two inverse label maps. The constant uses spatial derivatives
of the datum and the individual maps. -/
theorem leray_weber_stability {v A B : Space → Space} {K M : ℝ}
    (hv : ContDiff ℝ 1 v) (h₂ : MemLp v 2 volume) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (volA : MeasurePreserving A volume volume) (volB : MeasurePreserving B volume volume)
    (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K)
    (hM : ∀ x, ‖fderiv ℝ A x‖ ≤ M ∧ ‖fderiv ℝ B x‖ ≤ M)
    (hAB : MemLp (A-B) 2 volume) :
    let a := weberCovector_memLp hv.continuous h₂ hA volA (fun x => (hM x).1)
    let b := weberCovector_memLp hv.continuous h₂ hB volB (fun x => (hM x).2)
    ‖lerayProjectionL2 (a.toLp _) - lerayProjectionL2 (b.toLp _)‖ ≤
      2*M*K * ‖hAB.toLp _‖ := by
  intro a b
  let f := fun x => ⟪v (B x), A x - B x⟫
  have cf : ContDiff ℝ 1 f := (hv.comp hB).inner ℝ (hA.sub hB)
  have cg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (cf.continuous_fderiv one_ne_zero)
  let w := weberCovector v A - weberCovector v B
  have hw : MemLp w 2 volume := a.sub b
  have cmp := weberCovector_difference_L2 (hv.differentiable one_ne_zero)
    (hA.differentiable one_ne_zero) (hB.differentiable one_ne_zero) hK hM
  have hr : MemLp (w-gradient f) 2 volume :=
    ⟨hw.1.sub cg.aestronglyMeasurable,cmp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAB.2)⟩
  have hg : MemLp (gradient f) 2 volume := by
    simpa only [sub_sub_cancel] using hw.sub hr
  have eq : lerayProjectionL2 (hr.toLp _) =
      lerayProjectionL2 (a.toLp _) - lerayProjectionL2 (b.toLp _) := by
    change lerayProjectionL2 ((a.toLp _ - b.toLp _) - hg.toLp _) = _
    rw [map_sub, lerayProjectionL2_gradient cf hg, sub_zero, map_sub]
  rw [←eq]
  refine (Submodule.norm_starProjection_apply_le gradientSubspaceᗮ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAB.2).ne cmp
  have hm := (norm_nonneg _).trans (hM 0).1
  have hk := (norm_nonneg _).trans (hK 0)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ 2*M*K by positivity)] using h


/-- Two inverse maps reconstructed by the Weber formula agree on a closed
slab if their relative displacement, evaluated on the first forward flow,
satisfies its transport equation in L². The velocity time derivative and
pressure do not appear. The derivative below is DB(X)(v_B-v_A)(X). -/
theorem weber_transport_unique {T K M : ℝ} {v : Space → Space}
    {A B X : ℝ → Space → Space} (hv : ContDiff ℝ 1 v) (h₂ : MemLp v 2 volume)
    (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K) (hM : 0 ≤ M)
    (regA : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (A t))
    (regB : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (B t))
    (volA : ∀ t ∈ Icc 0 T, MeasurePreserving (A t) volume volume)
    (volB : ∀ t ∈ Icc 0 T, MeasurePreserving (B t) volume volume)
    (volX : ∀ t ∈ Icc 0 T, MeasurePreserving (X t) volume volume)
    (bound : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (A t) x‖ ≤ M ∧ ‖fderiv ℝ (B t) x‖ ≤ M)
    (mem : ∀ t ∈ Icc 0 T, MemLp (A t - B t) 2 volume)
    (d : ℝ → VectorL2) (initial : d 0 = 0) (cont : ContinuousOn d (Icc 0 T))
    (labels : ∀ t (ht : t ∈ Icc 0 T), d t =
      Lp.compMeasurePreserving (X t) (volX t ht) ((mem t ht).toLp _))
    (motion : ∀ t (ht : t ∈ Ico 0 T),
      let hs := Ico_subset_Icc_self ht
      let a := weberCovector_memLp hv.continuous h₂ (regA t hs) (volA t hs) (fun x => (bound t hs x).1)
      let b := weberCovector_memLp hv.continuous h₂ (regB t hs) (volB t hs) (fun x => (bound t hs x).2)
      ∃ g : VectorL2, HasDerivWithinAt d g (Ici t) t ∧
        g =ᵐ[volume] fun y => fderiv ℝ (B t) (X t y)
          ((lerayProjectionL2 (b.toLp _) - lerayProjectionL2 (a.toLp _)) (X t y))) :
    ∀ t ∈ Icc 0 T, A t = B t := by
  let speed := fun t => if ht : t ∈ Ico 0 T then (motion t ht).choose else 0
  have zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := speed) (K := M * (2*M*K)) cont (fun t ht => by
      simpa only [speed, dif_pos ht] using (motion t ht).choose_spec.1) initial
  have hd : ∀ t ∈ Icc 0 T, d t = 0 := by
    apply zero
    intro t ht
    have hs := Ico_subset_Icc_self ht
    let a := weberCovector_memLp hv.continuous h₂ (regA t hs) (volA t hs) (fun x => (bound t hs x).1)
    let b := weberCovector_memLp hv.continuous h₂ (regB t hs) (volB t hs) (fun x => (bound t hs x).2)
    let V := lerayProjectionL2 (b.toLp _) - lerayProjectionL2 (a.toLp _)
    have pointwise : ∀ᵐ y ∂volume, ‖speed t y‖ ≤ M * ‖V (X t y)‖ := by
      filter_upwards [(motion t ht).choose_spec.2] with y hy
      simp only [speed, dif_pos ht, hy]
      exact ((fderiv ℝ (B t) (X t y)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (bound t hs _).2 (norm_nonneg _))
    have est := eLpNorm_le_mul_eLpNorm_of_ae_le_mul pointwise 2
    change eLpNorm (speed t) 2 volume ≤ ENNReal.ofReal M * eLpNorm ((⇑V) ∘ X t) 2 volume at est
    rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable V) (volX t hs)] at est
    have lin : ‖speed t‖ ≤ M * ‖V‖ := by
      simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using
        ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp V).2).ne est
    have comp := leray_weber_stability hv h₂ (regA t hs) (regB t hs) (volA t hs) (volB t hs)
      hK (bound t hs) (mem t hs)
    change ‖lerayProjectionL2 (a.toLp _) - lerayProjectionL2 (b.toLp _)‖ ≤ _ at comp
    rw [norm_sub_rev] at comp
    rw [labels t hs, Lp.norm_compMeasurePreserving]
    exact lin.trans ((mul_le_mul_of_nonneg_left comp hM).trans_eq
      (mul_assoc _ _ _).symm)
  intro t ht
  have norm_eq := congrArg norm (hd t ht)
  rw [labels t ht, Lp.norm_compMeasurePreserving, norm_zero, norm_eq_zero] at norm_eq
  have hae := (mem t ht).coeFn_toLp.symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun g : VectorL2 => (g : Space → Space)) norm_eq)).trans
      (Lp.coeFn_zero _ _ _))
  exact sub_eq_zero.mp (Measure.eq_of_ae_eq hae ((regA t ht).continuous.sub (regB t ht).continuous)
    continuous_const)

end
end EulerBlowup
