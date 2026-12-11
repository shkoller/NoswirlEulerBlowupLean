import EulerBlowup.PicardVelocity

/-! Distortion of two trial maps, measured in their common Eulerian coordinates. -/
namespace EulerBlowup
open Set Metric Function
open scoped NNReal Topology
noncomputable section
private abbrev Op := Space →L[ℝ] Space

theorem picard_trial_gradient {α : ℝ} (f : holderDisplacement α) (x : Space) :
    fderiv ℝ (picardTrialMap f) x = ContinuousLinearMap.id ℝ Space + fderiv ℝ f.val.1 x :=
  ((hasFDerivAt_id x).add ((holderDisplacement.regular f).differentiable one_ne_zero x).hasFDerivAt).fderiv

theorem picard_trial_lipschitz {α : ℝ} (f : holderDisplacement α) (hf : ‖f‖≤1/8) :
    LipschitzWith 2 (picardTrialMap f) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (differentiable_id.add
    ((holderDisplacement.regular f).differentiable one_ne_zero))
  intro x
  change ‖fderiv ℝ (picardTrialMap f) x‖ ≤ 2
  rw [picard_trial_gradient]
  have ident : ‖ContinuousLinearMap.id ℝ Space‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact (norm_add_le ..).trans (by linarith [((holderDisplacement.bounds f).1 x).2])

private theorem inv_gradient_holder {α : ℝ} (hp : 0≤α) (hu : α≤1) (f : holderDisplacement α)
    (hf : ‖f‖≤1/8) {A : Space → Space} (left : LeftInverse A (picardTrialMap f))
    (right : RightInverse A (picardTrialMap f)) (lip : LipschitzWith 2 A) (reg : Differentiable ℝ A)
    (x y : Space) : ‖fderiv ℝ A x-fderiv ℝ A y‖ ≤ 2*‖x-y‖^α := by
  let Φ := picardTrialMap f
  let D := fun z => fderiv ℝ A z
  let M := fun z => fderiv ℝ Φ (A z)
  have df : Differentiable ℝ Φ := differentiable_id.add ((holderDisplacement.regular f).differentiable one_ne_zero)
  have l (z) : (D z).comp (M z) = ContinuousLinearMap.id ℝ Space := by
    have e := fderiv_comp (A z) (reg (Φ (A z))) (df (A z))
    rw [show A ∘ Φ = id from funext left, fderiv_id,show Φ (A z) = z from right z] at e
    exact e.symm
  have r (z) : (M z).comp (D z) = ContinuousLinearMap.id ℝ Space := by
    rw [←fderiv_comp z (df (A z)) (reg z),show Φ ∘ A = id from funext right, fderiv_id]
  have eq : D x-D y = ((D x).comp (M y-M x)).comp (D y) := by
    ext v
    have a := DFunLike.congr_fun (l x) (D y v)
    have b := DFunLike.congr_fun (r y) v
    change D x (M x (D y v)) = D y v at a
    change M y (D y v) = v at b
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,map_sub,b,a]
  have db (z) : ‖D z‖ ≤ 2 := norm_fderiv_le_of_lipschitz ℝ lip
  have diff : ‖M y-M x‖ ≤ (‖f‖*(2:ℝ)^α)*‖x-y‖^α := by
    simpa only [M,Φ,picard_trial_gradient,add_sub_add_left_eq_sub,norm_sub_rev (A y) (A x),
      norm_sub_rev y x, NNReal.coe_ofNat] using
      picard_holder_comp_lipschitz hp (norm_nonneg f) (holderDisplacement.bounds f).2 lip y x
  have scale := Real.rpow_nonneg (norm_nonneg (x-y)) α
  have c : ‖f‖*(2:ℝ)^α ≤ 1/4 := (mul_le_mul hf (Real.rpow_le_self_of_one_le (by norm_num) hu)
    (Real.rpow_nonneg (by norm_num) _) (by norm_num)).trans_eq (by norm_num)
  change ‖D x-D y‖ ≤ _
  rw [eq]
  calc
    _ ≤ ‖(D x).comp (M y-M x)‖*‖D y‖ := ContinuousLinearMap.opNorm_comp_le ..
    _ ≤ (2*((1/4)*‖x-y‖^α))*2 := mul_le_mul (((D x).opNorm_comp_le _).trans
      (mul_le_mul (db _) (diff.trans (mul_le_mul_of_nonneg_right c scale)) (norm_nonneg _) (by norm_num)))
      (db _) (norm_nonneg _) (by positivity)
    _ ≤ 2*‖x-y‖^α := by linarith

/-- Deviation of both the derivative and its Hölder seminorm from the identity
for the relative map Φ ∘ Ψ⁻¹. The constants are uniform on the Picard ball. -/
theorem picard_relative_geometry {α : ℝ} (hp : 0<α) (hu : α<1) (f g : holderDisplacement α)
    (hg : ‖g‖≤1/8) {A : Space → Space} (left : LeftInverse A (picardTrialMap g))
    (right : RightInverse A (picardTrialMap g)) (lip : LipschitzWith 2 A) (reg : Differentiable ℝ A) :
    let θ := picardTrialMap f ∘ A
    (∀ x, ‖fderiv ℝ θ x-ContinuousLinearMap.id ℝ Space‖ ≤ 2*‖f-g‖) ∧
    ∀ x y, ‖fderiv ℝ θ x-fderiv ℝ θ y‖ ≤ (8*‖f-g‖)*‖x-y‖^α := by
  intro θ
  let B := fun x => fderiv ℝ (f-g).val.1 (A x)
  let D := fun x => fderiv ℝ A x
  have eq (x) : fderiv ℝ θ x-ContinuousLinearMap.id ℝ Space = (B x).comp (D x) := by
    dsimp only [θ]
    rw [picard_relative_derivative (Φ := picardTrialMap f) (Ψ := picardTrialMap g) (Ψinv := A) (funext right)
      ((differentiable_id.add ((holderDisplacement.regular f).differentiable one_ne_zero)) (A x))
      ((differentiable_id.add ((holderDisplacement.regular g).differentiable one_ne_zero)) (A x)) (reg x),
      picard_trial_gradient,picard_trial_gradient,add_sub_add_left_eq_sub]
    simp only [B,D,holderDisplacement.derivative]
    rfl
  have bs (x) : ‖B x‖≤‖f-g‖ := ((holderDisplacement.bounds (f-g)).1 _).2
  have ds (x) : ‖D x‖≤2 := norm_fderiv_le_of_lipschitz ℝ lip
  constructor
  · intro x; rw [eq]
    exact ((B x).opNorm_comp_le _).trans ((mul_le_mul (bs x) (ds x) (norm_nonneg _)
      (norm_nonneg _)).trans_eq (mul_comm ..))
  · intro x y
    have scale := Real.rpow_nonneg (norm_nonneg (x-y)) α
    have bd : ‖B x-B y‖≤(2*‖f-g‖)*‖x-y‖^α :=
      (picard_holder_comp_lipschitz hp.le (norm_nonneg _) (holderDisplacement.bounds (f-g)).2 lip x y).trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤2) hu.le) (norm_nonneg _)).trans_eq (mul_comm ..)) scale)
    have e := picard_holder_product_difference (ContinuousLinearMap.compL ℝ Space Space Space)
      (fun _ _ => ContinuousLinearMap.opNorm_comp_le ..) (B x) (B y) (D x) (D y)
      ((bs y).trans (by linarith [norm_nonneg (f-g)] : ‖f-g‖≤2*‖f-g‖)) (ds x) bd
      (inv_gradient_holder hp.le hu.le g hg left right lip reg x y)
    change ‖(B x).comp (D x)-(B y).comp (D y)‖ ≤ _ at e
    rw [←eq x,←eq y,sub_sub_sub_cancel_right] at e
    linarith only [e]

/-- Pulling a velocity back to labels controls its full Hölder norm
uniformly on the ball of trial maps. -/
theorem picard_composition_bounds {α M : ℝ} (hp : 0<α) (hu : α<1) (hM : 0≤M)
    (f : holderDisplacement α) (hf : ‖f‖≤1/8) {u : Space → Space} (reg : ContDiff ℝ 1 u)
    (size : ∀ x, ‖u x‖≤M ∧ ‖fderiv ℝ u x‖≤M)
    (holder : ∀ x y, ‖fderiv ℝ u x-fderiv ℝ u y‖≤M*‖x-y‖^α) :
    let v := u ∘ picardTrialMap f
    ContDiff ℝ 1 v ∧ (∀ x, ‖v x‖≤8*M ∧ ‖fderiv ℝ v x‖≤8*M) ∧
    ∀ x y, ‖fderiv ℝ v x-fderiv ℝ v y‖≤(8*M)*‖x-y‖^α := by
  intro v
  have regΦ : ContDiff ℝ 1 (picardTrialMap f) := contDiff_id.add (holderDisplacement.regular f)
  have lip := picard_trial_lipschitz f hf
  let A := fun x => fderiv ℝ u (picardTrialMap f x)
  let B := fun x => fderiv ℝ (picardTrialMap f) x
  have dv (x) : fderiv ℝ v x = (A x).comp (B x) :=
    fderiv_comp x (reg.differentiable one_ne_zero _) (regΦ.differentiable one_ne_zero _)
  have b (x) : ‖B x‖≤2 := norm_fderiv_le_of_lipschitz ℝ lip
  refine ⟨reg.comp regΦ, fun x => ⟨((size _).1).trans (by linarith), ?_⟩,fun x y => ?_⟩
  · rw [dv]
    exact ((A x).opNorm_comp_le _).trans ((mul_le_mul (size _).2 (b x) (norm_nonneg _)
      hM).trans (by linarith))
  · have scale := Real.rpow_nonneg (norm_nonneg (x-y)) α
    have a : ‖A x-A y‖≤(2*M)*‖x-y‖^α :=
      (picard_holder_comp_lipschitz hp.le hM holder lip x y).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤2) hu.le)
          hM).trans_eq (mul_comm ..)) scale)
    have db : ‖B x-B y‖≤2*‖x-y‖^α := by
      simp only [B,picard_trial_gradient,add_sub_add_left_eq_sub]
      exact ((holderDisplacement.bounds f).2 x y).trans
        (mul_le_mul_of_nonneg_right (hf.trans (by norm_num)) scale)
    rw [dv,dv]
    exact (picard_holder_product_difference (ContinuousLinearMap.compL ℝ Space Space Space)
      (fun _ _ => ContinuousLinearMap.opNorm_comp_le ..) (A x) (A y) (B x) (B y)
      ((size _).2.trans (by linarith : M≤2*M)) (b x) a db).trans_eq (by ring)

/-- Cauchy's formula at the same initial label in two trial maps. -/
theorem picard_relative_curl_transport {α : ℝ} (ω u v : Space → Space)
    (f g : holderDisplacement α) {A : Space → Space}
    (left : LeftInverse A (picardTrialMap g)) (right : RightInverse A (picardTrialMap g))
    (reg : Differentiable ℝ A)
    (cf : ∀ a, velocityCurl u (picardTrialMap f a) = picardVorticityMatrix (fderiv ℝ f.val.1 a) (ω a))
    (cg : ∀ a, velocityCurl v (picardTrialMap g a) = picardVorticityMatrix (fderiv ℝ g.val.1 a) (ω a)) :
    let θ := picardTrialMap f ∘ A
    ∀ x, velocityCurl u (θ x)-velocityCurl v x =
      ((LinearMap.det (fderiv ℝ θ x).toLinearMap)⁻¹ • fderiv ℝ θ x -
      ContinuousLinearMap.id ℝ Space) (velocityCurl v x) := by
  intro θ x
  have df : Differentiable ℝ (picardTrialMap f) := differentiable_id.add
    ((holderDisplacement.regular f).differentiable one_ne_zero)
  have dg : Differentiable ℝ (picardTrialMap g) := differentiable_id.add
    ((holderDisplacement.regular g).differentiable one_ne_zero)
  have eq : θ ∘ picardTrialMap g = picardTrialMap f := funext (fun a => congrArg (picardTrialMap f) (left a))
  have chain := fderiv_comp (A x) ((df.comp reg) (picardTrialMap g (A x))) (dg (A x))
  change fderiv ℝ (θ ∘ picardTrialMap g) (A x) = _ at chain
  rw [eq,right x] at chain
  have cr := cg (A x)
  rw [right x] at cr
  rw [cr,show θ x = picardTrialMap f (A x) from rfl,cf]
  simp only [picardVorticityMatrix,←picard_trial_gradient]
  have push := picard_relative_pushforward (fderiv ℝ θ x) (fderiv ℝ (picardTrialMap g) (A x)) (ω (A x))
  change fderiv ℝ (picardTrialMap f) (A x) = (fderiv ℝ θ x).comp (fderiv ℝ (picardTrialMap g) (A x)) at chain
  simpa only [chain, ContinuousLinearMap.smul_apply] using push

end
end EulerBlowup
