import EulerBlowup.LagrangianPicard
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The Banach space for Picard iteration on the displacement of the Cartesian flow. -/
namespace EulerBlowup
open Set Metric Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section

private abbrev PairOffDiagonal := {p : Space × Space // p.1 ≠ p.2}
private abbrev Gradient := Space →L[ℝ] Space
private abbrev HolderTriple := (Space →ᵇ Space) × (Space →ᵇ Gradient) × (PairOffDiagonal →ᵇ Gradient)

private abbrev tripleGroup : NormedAddCommGroup HolderTriple := inferInstance
private abbrev tripleSpace : @NormedSpace ℝ HolderTriple _ tripleGroup.toSeminormedAddCommGroup :=
  inferInstance
local instance tripleModule : @Module ℝ HolderTriple _ tripleGroup.toAddCommGroup.toAddCommMonoid :=
  tripleSpace.toModule

/-- A displacement, its derivative, and its normalized derivative differences.
The product norm is the maximum of the three supremum norms. The off-diagonal
domain allows the full Hölder class, including nonvanishing small-scale seminorms. -/
def holderDisplacement (α : ℝ) : Submodule ℝ HolderTriple where
  carrier := { j | (∀ x, HasFDerivAt j.1 (j.2.1 x) x) ∧ ∀ p : PairOffDiagonal,
    j.2.1 p.val.1 - j.2.1 p.val.2 = ‖p.val.1-p.val.2‖^α • j.2.2 p }
  zero_mem' := ⟨fun x => hasFDerivAt_const (0 : Space) x, fun _ => by simp⟩
  add_mem' := by
    rintro a b ⟨da,qa⟩ ⟨db,qb⟩
    refine ⟨fun x => (da x).add (db x), fun p => ?_⟩
    change (a.2.1 _ + b.2.1 _) - (a.2.1 _ + b.2.1 _) = _ • (a.2.2 p + b.2.2 p)
    rw [add_sub_add_comm, qa p, qb p, smul_add]
  smul_mem' := by
    rintro c a ⟨da,qa⟩
    refine ⟨fun x => (da x).const_smul c, fun p => ?_⟩
    change c • a.2.1 _ - c • a.2.1 _ = _ • (c • a.2.2 p)
    calc
      _ = c • (a.2.1 p.val.1 - a.2.1 p.val.2) := (smul_sub c _ _).symm
      _ = _ := by rw [qa p, smul_comm c]

set_option synthInstance.maxHeartbeats 100000 in
theorem holderDisplacement_isClosed (α : ℝ) : IsClosed (holderDisplacement α : Set HolderTriple) := by
  letI : FirstCountableTopology HolderTriple := UniformSpace.firstCountableTopology HolderTriple
  apply IsSeqClosed.isClosed
  intro j z mem lim
  rw [nhds_prod_eq] at lim
  have tail := lim.snd
  rw [nhds_prod_eq] at tail
  have hf := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp lim.fst
  have hd := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp tail.fst
  have hq := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp tail.snd
  refine ⟨fun x => hasFDerivAt_of_tendstoUniformly hd (fun n y => (mem n).1 y) hf.tendsto_at x,
    fun p => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hd.tendsto_at p.val.1).sub (hd.tendsto_at p.val.2))
    (tendsto_const_nhds.smul (hq.tendsto_at p))
    (Eventually.of_forall (fun n => (mem n).2 p))

instance (α : ℝ) : NormedAddCommGroup (holderDisplacement α) :=
  @Submodule.normedAddCommGroup ℝ HolderTriple _ _ _ (holderDisplacement α)

instance (α : ℝ) : NormedSpace ℝ (holderDisplacement α) :=
  @Submodule.normedSpace ℝ ℝ _ _ _ HolderTriple _ _ _ _ (holderDisplacement α)

instance (α : ℝ) : CompleteSpace (holderDisplacement α) := (holderDisplacement_isClosed α).completeSpace_coe

/-- Every velocity with the spatial regularity in the theorem statement defines
an element of the displacement Banach space. -/
def displacementOfHolder {α : ℝ} {v : Space → Space} (hv : IsHolderVelocity α v) :
    holderDisplacement α := by
  let K := Classical.choose hv.2
  have size := (Classical.choose_spec hv.2).2.1
  have holder := (Classical.choose_spec hv.2).2.2
  let D := fderiv ℝ v
  let q (p : PairOffDiagonal) := (‖p.val.1-p.val.2‖^α)⁻¹ • (D p.val.1-D p.val.2)
  have pos (p : PairOffDiagonal) : 0 < ‖p.val.1-p.val.2‖^α := Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr p.property)) _
  have dcont : Continuous D := (hv.1.continuous_fderiv (by norm_num))
  have cont : Continuous q := by
    apply Continuous.smul
    · apply Continuous.inv₀
      · exact ((continuous_fst.comp continuous_subtype_val).sub
          (continuous_snd.comp continuous_subtype_val)).norm.rpow_const (fun p => Or.inl
            (norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.property)))
      · exact fun p => (pos p).ne'
    · exact (dcont.comp (continuous_fst.comp continuous_subtype_val)).sub
        (dcont.comp (continuous_snd.comp continuous_subtype_val))
  have bounded (p : PairOffDiagonal) : ‖q p‖ ≤ K := by
    dsimp only [q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos p))]
    calc
      _ ≤ (‖p.val.1-p.val.2‖^α)⁻¹ * (K*‖p.val.1-p.val.2‖^α) :=
        mul_le_mul_of_nonneg_left (holder _ _) (inv_nonneg.mpr (pos p).le)
      _ = K := by field_simp [(pos p).ne']
  refine ⟨(BoundedContinuousFunction.ofNormedAddCommGroup v hv.1.continuous K (fun x => (size x).1),
    BoundedContinuousFunction.ofNormedAddCommGroup D dcont K (fun x => (size x).2),
    BoundedContinuousFunction.ofNormedAddCommGroup q cont K bounded), ?_⟩
  exact ⟨fun x => (hv.1.differentiable one_ne_zero x).hasFDerivAt, fun p =>
    (smul_inv_smul₀ (pos p).ne' _).symm⟩

/-- Evaluation of a displacement is continuous linear in the full Hölder norm. -/
def displacementEval (α : ℝ) (X : Space) : holderDisplacement α →L[ℝ] Space :=
  (BoundedContinuousFunction.evalCLM ℝ X).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (holderDisplacement α).subtypeL)

/-- A local Lipschitz estimate in the displacement norm gives the local
material flow, with the Biot–Savart equation holding at every label. -/
theorem local_flow_of_picard_bound_for_time {α : ℝ} (ω : Space → Space)
    (F : holderDisplacement α → holderDisplacement α) {a K : ℝ≥0} (ha : 0 < a) (B : ℝ≥0) (hB : ‖F 0‖₊ ≤ B)
    (lip : LipschitzOnWith K F (closedBall 0 a))
    (kernel : ∀ f ∈ closedBall (0 : holderDisplacement α) a, ∀ X,
      displacementEval α X (F f) = (4*Real.pi)⁻¹ •
        ∫ Y, picardBiotIntegrand ω f.val.1 X Y) :
    let T : ℝ := (a:ℝ)/(K*a+B+1)
    0 < T ∧ ∃ f : ℝ → holderDisplacement α, f 0 = 0 ∧
      (∀ t ∈ Icc 0 T, f t ∈ closedBall 0 a ∧
        HasDerivWithinAt f (F (f t)) (Icc 0 T) t ∧ ∀ X,
        HasDerivWithinAt (fun s => X + displacementEval α X (f s))
          ((4*Real.pi)⁻¹ • ∫ Y, picardBiotIntegrand ω (f t).val.1 X Y) (Icc 0 T) t) ∧
      ∀ g : ℝ → holderDisplacement α, g 0 = 0 →
        (∀ t ∈ Icc 0 T, g t ∈ closedBall 0 a ∧ HasDerivWithinAt g (F (g t)) (Icc 0 T) t) →
        EqOn f g (Icc 0 T) := by
  let L : ℝ≥0 := K*a + B + 1
  let T : ℝ := (a : ℝ) / L
  have posL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have posT : 0 < T := div_pos (by exact_mod_cast ha) posL
  let init : Icc 0 T := ⟨0, le_rfl, posT.le⟩
  have bound (x : holderDisplacement α) (hx : x ∈ closedBall 0 a) : ‖F x‖ ≤ L := by
    calc
      ‖F x‖ ≤ ‖F x-F 0‖ + ‖F 0‖ := norm_le_norm_sub_add ..
      _ ≤ K*a + ‖F 0‖ := by
        gcongr
        exact (lip.norm_sub_le hx (mem_closedBall_self a.coe_nonneg)).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) K.coe_nonneg)
      _ ≤ (L : ℝ) := by dsimp [L]; linarith [show ‖F 0‖≤(B:ℝ) from hB]
  have pic : IsPicardLindelof (fun _ => F) init 0 a 0 L K :=
    IsPicardLindelof.of_time_independent bound lip (by
      change (L : ℝ)*max (T-0) (0-0) ≤ (a : ℝ)-(0:ℝ≥0)
      simp only [sub_zero,sub_self,max_eq_left posT.le,NNReal.coe_zero]
      dsimp only [T]
      field_simp [posL.ne']
      simp)
  obtain ⟨p,fixed⟩ := @ODE.FunSpace.exists_isFixedPt_next (holderDisplacement α) _ _
    (fun _ => F) 0 T init 0 0 a 0 L K (holderDisplacement_isClosed α).completeSpace_coe pic
    (mem_closedBall_self (by simp))
  let f := p.compProj
  have at0 : f 0 = 0 := by
    change p.compProj init = _
    rw [ODE.FunSpace.compProj_val, ←fixed, ODE.FunSpace.next_apply₀]
  have inBall (t : ℝ) : f t ∈ closedBall 0 a := p.compProj_mem_closedBall pic.mul_max_le
  have ode (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt f (F (f t)) (Icc 0 T) t := by
    apply @ODE.hasDerivWithinAt_picard_Icc (holderDisplacement α) _ _
      (holderDisplacement_isClosed α).completeSpace_coe (fun _ => F) f (closedBall 0 a)
      0 0 T init.property pic.continuousOn_uncurry
      p.continuous_compProj.continuousOn (fun t _ => inBall t) 0 t ht |>.congr_of_mem _ ht
    intro s hs
    change p.compProj s = _
    nth_rw 1 [←fixed]
    rw [ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.next_apply]
  refine ⟨posT,f,at0,fun t ht => ⟨inBall t,ode t ht,fun X => ?_⟩,?_⟩
  · rw [←kernel (f t) (inBall t) X]
    exact ((displacementEval α X).hasFDerivAt.comp_hasDerivWithinAt t (ode t ht)).const_add X
  · intro g g0 hg
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => lip) p.continuous_compProj.continuousOn
      (fun t ht => (ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t _ => inBall t) (fun t ht => (hg t ht).2.continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).1) (at0.trans g0.symm)

theorem local_flow_of_picard_bound {α : ℝ} (ω : Space → Space)
    (F : holderDisplacement α → holderDisplacement α) {a K : ℝ≥0} (ha : 0 < a)
    (lip : LipschitzOnWith K F (closedBall 0 a))
    (kernel : ∀ f ∈ closedBall (0 : holderDisplacement α) a, ∀ X,
      displacementEval α X (F f) = (4*Real.pi)⁻¹ •
        ∫ Y, picardBiotIntegrand ω f.val.1 X Y) :
    ∃ T : ℝ, 0 < T ∧ ∃ f : ℝ → holderDisplacement α, f 0 = 0 ∧
      (∀ t ∈ Icc 0 T, f t ∈ closedBall 0 a ∧
        HasDerivWithinAt f (F (f t)) (Icc 0 T) t ∧ ∀ X,
        HasDerivWithinAt (fun s => X + displacementEval α X (f s))
          ((4*Real.pi)⁻¹ • ∫ Y, picardBiotIntegrand ω (f t).val.1 X Y) (Icc 0 T) t) ∧
      ∀ g : ℝ → holderDisplacement α, g 0 = 0 →
        (∀ t ∈ Icc 0 T, g t ∈ closedBall 0 a ∧ HasDerivWithinAt g (F (g t)) (Icc 0 T) t) →
        EqOn f g (Icc 0 T) := by
  exact ⟨_,local_flow_of_picard_bound_for_time ω F ha ‖F 0‖₊ le_rfl lip kernel⟩

end
end EulerBlowup
