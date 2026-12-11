import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! Global solutions of a nonautonomous bounded linear ODE on a compact time slab. -/
namespace EulerBlowup
open Set Filter Metric
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radialTruncation (B : ℝ) (x : E) := (B/max B ‖x‖) • x

private theorem truncation_norm {B : ℝ} (hB : 0<B) (x : E) :
    ‖radialTruncation B x‖≤B ∧ ‖radialTruncation B x‖≤‖x‖ := by
  let m := max B ‖x‖
  have hm : 0<m := hB.trans_le (le_max_left ..)
  have hx : ‖x‖≤m := le_max_right ..; have hb : B≤m := le_max_left ..
  rw [radialTruncation,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hB hm)]
  change B/m*‖x‖≤B ∧ B/m*‖x‖≤‖x‖
  exact ⟨by rw [div_mul_eq_mul_div,div_le_iff₀ hm];gcongr,
    (mul_le_mul_of_nonneg_right ((div_le_one hm).mpr hb) (norm_nonneg x)).trans_eq (one_mul _)⟩

private theorem radialTruncation_lipschitz {B : ℝ} (hB : 0<B) :
    LipschitzWith 2 (radialTruncation (E := E) B) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog hxy : ‖x‖≤‖y‖ generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
  let m := max B ‖x‖
  let n := max B ‖y‖
  have hm : 0<m := hB.trans_le (le_max_left ..)
  have mn : m≤n := max_le_max_left _ hxy
  have hn := hm.trans_le mn
  have delta : n-m ≤ ‖x-y‖ := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · exact (le_max_left ..).trans (le_add_of_nonneg_left (norm_nonneg _))
    · have h := norm_sub_norm_le y x
      rw [norm_sub_rev] at h
      linarith [show ‖x‖≤m from le_max_right ..]
  have eq : radialTruncation B x - radialTruncation B y =
      (B/n) • (x-y) + (B/m-B/n) • x := by
    simp only [radialTruncation,smul_sub,sub_smul,m,n];abel
  have nonneg : 0≤B/m-B/n := sub_nonneg.mpr (div_le_div_of_nonneg_left hB.le hm mn)
  have frac : B/n ≤1 := (div_le_one hn).mpr (le_max_left ..)
  have small : (B/m-B/n)*‖x‖ ≤ ‖x-y‖ := calc
    _ ≤ (B/m-B/n)*m := mul_le_mul_of_nonneg_left (le_max_right ..) nonneg
    _ = (B/n)*(n-m) := by field_simp
    _ ≤ 1*(n-m) := mul_le_mul_of_nonneg_right frac (sub_nonneg.mpr mn)
    _ ≤ _ := by simpa using delta
  rw [dist_eq_norm,dist_eq_norm,eq]
  calc
    _ ≤ ‖(B/n) • (x-y)‖+‖(B/m-B/n) • x‖ := norm_add_le .. 
    _ ≤ _ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hB hn),abs_of_nonneg nonneg,NNReal.coe_ofNat]
      linarith [mul_le_mul_of_nonneg_right frac (norm_nonneg (x-y))]

/-- Existence on the entire prescribed compact interval, without a smallness
restriction on its length. The bound is uniform for all initial vectors. -/
theorem linearODE_on_slab [CompleteSpace E] {b : ℝ} (hb : 0≤b)
    {A : ℝ → E →L[ℝ] E} (hc : ContinuousOn A (Icc 0 b)) {K : ℝ≥0}
    (hK : ∀ s∈Icc 0 b, ‖A s‖ ≤ K) (a : E) :
    ∃ f : ℝ → E, f 0=a ∧ ∀ s∈Icc 0 b, ‖f s‖≤‖a‖*Real.exp (K*s) ∧
      HasDerivWithinAt f (A s (f s)) (Icc 0 b) s := by
  let B := ‖a‖*Real.exp (K*b)+1
  have hB : 0<B := by dsimp [B];positivity
  let v := fun s => A s ∘ radialTruncation B
  let t₀ : Icc 0 b := ⟨0,left_mem_Icc.mpr hb⟩
  let L := K*⟨B,hB.le⟩
  have pic : IsPicardLindelof v t₀ a (L*⟨b,hb⟩) 0 L (K*2) := by
    constructor
    · intro s hs
      exact (((A s).lipschitz.weaken (show ‖A s‖₊≤K from hK s hs)).comp (radialTruncation_lipschitz hB)).lipschitzOnWith
    · intro x _
      exact hc.clm_apply continuousOn_const
    · intro s hs x _
      exact ((A s).le_opNorm _).trans (mul_le_mul (hK s hs) (truncation_norm hB x).1 (norm_nonneg _) K.coe_nonneg)
    · simp [L,t₀,max_eq_left hb]
  obtain ⟨f,h₀,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change f 0=a at h₀
  have hbnd s (hs:s∈Icc 0 b) : ‖f s‖≤‖a‖*Real.exp (K*s) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun s hs => (hd s hs).continuousWithinAt) (fun s hs =>
      (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (show ‖f 0‖≤‖a‖ by rw [h₀]) (ε:=0) (K:=(K:ℝ)) (fun t ht => by
        rw [add_zero]
        exact ((A t).le_opNorm _).trans (mul_le_mul (hK t (Ico_subset_Icc_self ht))
          (truncation_norm hB (f t)).2 (norm_nonneg _) K.coe_nonneg)) s hs
    simpa only [gronwallBound_ε0,sub_zero] using h
  refine ⟨f,h₀,fun s hs => ⟨hbnd s hs,?_⟩⟩
  have he : ‖a‖*Real.exp (K*s) ≤ ‖a‖*Real.exp (K*b) := by gcongr;exact hs.2
  have hinside : ‖f s‖≤B := (hbnd s hs).trans (he.trans (by dsimp [B];linarith))
  simpa only [v,Function.comp_apply,radialTruncation,max_eq_left hinside,div_self hB.ne',one_smul] using hd s hs
end
end EulerBlowup
