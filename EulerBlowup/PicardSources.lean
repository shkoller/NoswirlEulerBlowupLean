import EulerBlowup.PicardRelativeGeometry

/-! The Eulerian divergence and curl of the difference between two material velocities. -/
namespace EulerBlowup
open Set Metric Function
open scoped NNReal Topology
set_option maxHeartbeats 1200000
noncomputable section
private abbrev Op := Space →L[ℝ] Space

/-- The same constant bounds the divergence, curl, and both spatial Hölder
seminorms after division by the distance between the two trial maps. -/
theorem picard_relative_source_bounds {α M : ℝ} (hp : 0<α) (hu : α<1) (hM : 1≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (ω u v : Space → Space) (f g : holderDisplacement α),
    ‖f‖≤1/8 → ‖g‖≤1/8 → ∀ {A : Space → Space}, LeftInverse A (picardTrialMap g) →
    RightInverse A (picardTrialMap g) → LipschitzWith 2 A → Differentiable ℝ A →
    Differentiable ℝ u → Differentiable ℝ v →
    (∀ x, (fderiv ℝ u x).trace ℝ Space = 0) → (∀ x, (fderiv ℝ v x).trace ℝ Space = 0) →
    (∀ x, ‖fderiv ℝ u x‖≤M) → (∀ x, ‖velocityCurl v x‖≤M) →
    (∀ x y, ‖fderiv ℝ u x-fderiv ℝ u y‖≤M*‖x-y‖^α) →
    (∀ x y, ‖velocityCurl v x-velocityCurl v y‖≤M*‖x-y‖^α) →
    (∀ a, velocityCurl u (picardTrialMap f a) = picardVorticityMatrix (fderiv ℝ f.val.1 a) (ω a)) →
    (∀ a, velocityCurl v (picardTrialMap g a) = picardVorticityMatrix (fderiv ℝ g.val.1 a) (ω a)) →
    let w := (u ∘ (picardTrialMap f ∘ A))-v
    (∀ x, ‖(fderiv ℝ w x).trace ℝ Space‖ ≤ C*‖f-g‖ ∧ ‖velocityCurl w x‖≤C*‖f-g‖) ∧
    ∀ x y, ‖(fderiv ℝ w x).trace ℝ Space-(fderiv ℝ w y).trace ℝ Space‖ ≤
      (C*‖f-g‖)*‖x-y‖^α ∧ ‖velocityCurl w x-velocityCurl w y‖≤(C*‖f-g‖)*‖x-y‖^α := by
  obtain ⟨K,hK⟩ := picard_jacobian_multiplier_lipschitz
  let N := 8*(1+(K:ℝ))
  let P := 1+‖picardTraceOfGradient‖+‖curlOfGradient‖
  let C := P*(8*M*N)
  have n : 8≤N := by dsimp [N]; linarith [K.coe_nonneg]
  have nK : 8*(K:ℝ)≤N := by dsimp [N]; linarith
  have p₁ : ‖picardTraceOfGradient‖≤P := by dsimp [P]; linarith [norm_nonneg curlOfGradient]
  have p₂ : 1+‖curlOfGradient‖≤P := by dsimp [P]; linarith [norm_nonneg picardTraceOfGradient]
  have m : 0≤M := by linarith
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ω u v f g hf hg A left right lip da du dv divu divv sizeu sizev holdu holdv cf cg
  let θ := picardTrialMap f ∘ A
  let B := fun x => fderiv ℝ θ x-ContinuousLinearMap.id ℝ Space
  let S := fun x => (LinearMap.det (fderiv ℝ θ x).toLinearMap)⁻¹ • fderiv ℝ θ x-
    ContinuousLinearMap.id ℝ Space
  let e := ‖f-g‖
  have e0 : 0≤e := norm_nonneg _
  have small : e≤1/4 := (norm_sub_le ..).trans (by linarith)
  obtain ⟨b,db⟩ := picard_relative_geometry hp hu f g hg left right lip da
  have bmem (x) : B x ∈ closedBall 0 (1/2) := by
    rw [mem_closedBall_iff_norm,sub_zero]
    exact (b x).trans (by change 2*e≤1/2; linarith)
  have sb (x) : ‖S x‖ ≤ (K:ℝ)*‖B x‖ := by
    have h := hK.norm_sub_le (bmem x) (mem_closedBall_self (by norm_num))
    simpa [S,B,θ] using h
  have ds (x y) : ‖S x-S y‖≤(K:ℝ)*‖fderiv ℝ θ x-fderiv ℝ θ y‖ := by
    simpa [S,B,θ] using hK.norm_sub_le (bmem x) (bmem y)
  have dθ : Differentiable ℝ θ := (differentiable_id.add
    ((holderDisplacement.regular f).differentiable one_ne_zero)).comp da
  have θlip : LipschitzWith 4 θ := by simpa only [show (2:ℝ≥0)*2=4 by norm_num] using (picard_trial_lipschitz f hf).comp lip
  have trans := picard_relative_curl_transport ω u v f g left right da cf cg
  have size (x) : ‖fderiv ℝ u (θ x)‖≤4*M ∧ ‖velocityCurl v x‖≤4*M ∧
      ‖B x‖≤N*e ∧ ‖S x‖≤N*e := by
    refine ⟨(sizeu _).trans (by linarith),(sizev _).trans (by linarith),
      (b x).trans (mul_le_mul_of_nonneg_right (by linarith) e0),?_⟩
    calc
      _ ≤ (K:ℝ)*(2*e) := (sb x).trans (mul_le_mul_of_nonneg_left (b x) K.coe_nonneg)
      _ = (2*(K:ℝ))*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) e0
  have hh (x y) : ‖fderiv ℝ u (θ x)-fderiv ℝ u (θ y)‖≤(4*M)*‖x-y‖^α ∧
      ‖velocityCurl v x-velocityCurl v y‖≤(4*M)*‖x-y‖^α ∧
      ‖fderiv ℝ θ x-fderiv ℝ θ y‖≤(N*e)*‖x-y‖^α ∧ ‖S x-S y‖≤(N*e)*‖x-y‖^α := by
    have scale := Real.rpow_nonneg (norm_nonneg (x-y)) α
    refine ⟨(picard_holder_comp_lipschitz hp.le m holdu θlip x y).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤4) hu.le) m).trans_eq (mul_comm ..)) scale),
      (holdv x y).trans (mul_le_mul_of_nonneg_right (by linarith) scale),
      (db x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n e0) scale),?_⟩
    calc
      _ ≤ (K:ℝ)*((8*e)*‖x-y‖^α) := (ds x y).trans (mul_le_mul_of_nonneg_left (db x y) K.coe_nonneg)
      _ = ((8*(K:ℝ))*e)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nK e0) scale
  have common : P*(2*(4*M)*(N*e))=C*e := by dsimp [C]; ring
  have nonneg : 0≤2*(4*M)*(N*e) := by positivity
  constructor
  · intro x
    obtain ⟨ed,ec⟩ := picard_relative_div_curl (du (θ x)) (dv x) (dθ x) (divu _) (divv _)
    let E := (fderiv ℝ u (θ x)).comp (B x)
    have bound : ‖E‖≤(4*M)*(N*e) := ((fderiv ℝ u (θ x)).opNorm_comp_le _).trans
      (mul_le_mul (size x).1 (size x).2.2.1 (norm_nonneg _) (by positivity))
    have doubled : (4*M)*(N*e)≤2*(4*M)*(N*e) := by nlinarith [mul_nonneg (by positivity : 0≤4*M) (by positivity : 0≤N*e)]
    rw [ed,ec,trans x,←common]
    constructor
    · exact (picardTraceOfGradient.le_opNorm E).trans (mul_le_mul p₁ (bound.trans doubled)
        (norm_nonneg _) ((norm_nonneg picardTraceOfGradient).trans p₁))
    · have vbound := ((S x).le_opNorm (velocityCurl v x)).trans
        (mul_le_mul (size x).2.2.2 (size x).2.1 (norm_nonneg _) (by positivity))
      apply (norm_add_le ..).trans
      calc
        _ ≤ (N*e)*(4*M)+‖curlOfGradient‖*((4*M)*(N*e)) := add_le_add vbound
          ((curlOfGradient.le_opNorm E).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _)))
        _ = (1+‖curlOfGradient‖)*((4*M)*(N*e)) := by ring
        _ ≤ _ := mul_le_mul p₂ doubled (by positivity) ((by positivity : 0≤1+‖curlOfGradient‖).trans p₂)
  · intro x y
    have h := picard_relative_sources_holder du dv dθ divu divv trans size hh x y
    have scale := Real.rpow_nonneg (norm_nonneg (x-y)) α
    rw [←common, mul_assoc]
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right p₁ (mul_nonneg nonneg scale)),
      h.2.trans (mul_le_mul_of_nonneg_right p₂ (mul_nonneg nonneg scale))⟩

end
end EulerBlowup
