import EulerBlowup.HolderDisplacement
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! Simultaneous uniform and finite-energy integration in the momentum equation. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
set_option maxHeartbeats 1200000
noncomputable section
abbrev EulerVelocityL2 := Lp Space 2 (volume : Measure Space)
private abbrev EnergyPair := (Space →ᵇ Space) × EulerVelocityL2

/-- A bounded continuous representative together with its finite-energy class. -/
def continuousEnergyField : Submodule ℝ EnergyPair where
  carrier := {z | (z.2 : Space → Space)=ᵐ[volume] (z.1 : Space → Space)}
  zero_mem' := Lp.coeFn_zero _ _ _
  add_mem' := by
    intro f g hf hg
    change (f.2 : Space → Space)=ᵐ[volume] _ at hf
    change (g.2 : Space → Space)=ᵐ[volume] _ at hg
    exact (Lp.coeFn_add f.2 g.2).trans (hf.add hg)
  smul_mem' := by
    intro c f hf
    change (f.2 : Space → Space)=ᵐ[volume] _ at hf
    exact (Lp.coeFn_smul c f.2).trans (hf.const_smul c)

theorem continuousEnergyField_isClosed : IsClosed (continuousEnergyField : Set EnergyPair) := by
  apply IsSeqClosed.isClosed
  intro f z hf lim
  have hl := continuous_snd.continuousAt.tendsto.comp lim
  obtain ⟨n,hn,ae⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (continuous_fst.continuousAt.tendsto.comp lim)
  have reps : ∀ᵐ x : Space ∂volume, ∀ k : ℕ, (f k).2 x=(f k).1 x := ae_all_iff.mpr hf
  filter_upwards [ae,reps] with x h h'
  exact tendsto_nhds_unique_of_eventuallyEq h ((hu.tendsto_at x).comp hn.tendsto_atTop)
    (Eventually.of_forall (fun m => h' (n m)))

instance : NormedAddCommGroup continuousEnergyField :=
  @Submodule.normedAddCommGroup ℝ EnergyPair _ _ _ continuousEnergyField

instance : NormedSpace ℝ continuousEnergyField :=
  @Submodule.normedSpace ℝ ℝ _ _ _ EnergyPair _ _ _ _ continuousEnergyField

instance : CompleteSpace continuousEnergyField := continuousEnergyField_isClosed.completeSpace_coe

def continuousEnergyField.eval (x : Space) : continuousEnergyField →L[ℝ] Space :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp ((ContinuousLinearMap.fst ℝ _ _).comp continuousEnergyField.subtypeL)

def continuousEnergyField.toL2 : continuousEnergyField →L[ℝ] EulerVelocityL2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp continuousEnergyField.subtypeL

def continuousEnergyField.ofFunction {v : Space → Space} (c : Continuous v) (h : MemLp v 2 volume)
    (K : ℝ) (bound : ∀ x, ‖v x‖≤K) : continuousEnergyField :=
  ⟨(BoundedContinuousFunction.ofNormedAddCommGroup v c K bound,h.toLp _),h.coeFn_toLp⟩

theorem continuousEnergyField.apply_bound (A : Space →ᵇ (Space →L[ℝ] Space)) (v : continuousEnergyField) :
    MemLp (fun x => A x (v.val.1 x)) 2 volume := by
  have h : MemLp (v.val.1 : Space → Space) 2 volume := (Lp.memLp v.val.2).ae_eq v.property
  exact h.of_le_mul (A.continuous.clm_apply v.val.1.continuous).aestronglyMeasurable
    (Eventually.of_forall (fun x => ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (A.norm_coe_le_norm x) (norm_nonneg _))))

def continuousEnergyField.applyField (A : Space →ᵇ (Space →L[ℝ] Space)) (v : continuousEnergyField) : continuousEnergyField :=
  ofFunction (A.continuous.clm_apply v.val.1.continuous) (apply_bound A v) (‖A‖*‖v.val.1‖)
    (fun x => ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x) (v.val.1.norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg A)))

theorem continuousEnergyField.ext_point {f g : continuousEnergyField}
    (e : ∀ x, f.val.1 x=g.val.1 x) : f=g := by
  apply Subtype.ext
  apply Prod.ext
  · exact DFunLike.ext _ _ e
  · apply Lp.ext
    have h : (f.val.2 : Space → Space)=ᵐ[volume] f.val.1 := f.property
    have k : (g.val.2 : Space → Space)=ᵐ[volume] g.val.1 := g.property
    filter_upwards [h,k] with x a b
    exact a.trans ((e x).trans b.symm)

theorem continuousEnergyField.norm_applyField_le (A : Space →ᵇ (Space →L[ℝ] Space)) (v : continuousEnergyField) :
    ‖applyField A v‖≤‖A‖*‖v‖ := by
  change max ‖(applyField A v).val.1‖ ‖(applyField A v).val.2‖ ≤ ‖A‖*max ‖v.val.1‖ ‖v.val.2‖
  refine max_le ?_ ?_
  · apply (BoundedContinuousFunction.norm_le_of_nonempty (f := (applyField A v).val.1)).mpr
    intro x
    exact ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x)
      ((v.val.1.norm_coe_le_norm x).trans (le_max_left ..)) (norm_nonneg _) (norm_nonneg A))
  · change ‖(apply_bound A v).toLp _‖≤_
    rw [Lp.norm_toLp,Lp.norm_def]
    have rep : (v.val.2 : Space → Space)=ᵐ[volume] v.val.1 := v.property
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (c := ‖A‖) (f := fun x => A x (v.val.1 x))
      (g := fun x => v.val.2 x) (rep.mono (fun x hx => by
        change ‖A x (v.val.1 x)‖≤‖A‖*‖v.val.2 x‖
        rw [hx]; exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ‖v.val.1‖ _) (norm_nonneg A))
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg A)] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp v.val.2).2).ne h

theorem continuousEnergyField.continuous_applyField :
    Continuous (fun z : (Space →ᵇ (Space →L[ℝ] Space)) × continuousEnergyField => applyField z.1 z.2) := by
  suffices h : IsBoundedBilinearMap ℝ (fun z : (Space →ᵇ (Space →L[ℝ] Space)) × continuousEnergyField => applyField z.1 z.2) from h.continuous
  refine ⟨?_,?_,?_,?_,1,zero_lt_one,?_⟩
  · intro a b v; apply ext_point; intro x; rfl
  · intro r a v; apply ext_point; intro x; rfl
  · intro a v w; apply ext_point; intro x; exact (a x).map_add _ _
  · intro r a v; apply ext_point; intro x; exact (a x).map_smul r _
  · intro A v; simpa only [one_mul] using norm_applyField_le A v

end
end EulerBlowup
