import EulerBlowup.CurlRegularity
import EulerBlowup.SchauderAnnulusKernel
import EulerBlowup.SchauderAnnulusCalculus
import EulerBlowup.CylindricalVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Contracting

/-! Estimates for the velocity in the Picard equation in material labels. -/
namespace EulerBlowup
open Set Metric MeasureTheory Filter
open scoped Topology NNReal
noncomputable section

/-- Uniform variation of the Newton kernel on the two particle separations of
near-identity trial maps. The segment is taken between the two separations. -/
theorem picard_kernel_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d p q : Space, d ≠ 0 →
      ‖p-d‖ ≤ ‖d‖/2 → ‖q-d‖ ≤ ‖d‖/2 →
      ‖newtonGradientKernel p - newtonGradientKernel q‖ ≤ C * (‖d‖^3)⁻¹ * ‖p-q‖ := by
  let S := {z : Space | 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  have compact : IsCompact S := by
    apply (isCompact_closedBall (0 : Space) 2).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [mem_closedBall, dist_zero_right] using hz.2
  have smooth {z : Space} (hz : z ∈ S) : ContDiffAt ℝ 1 newtonGradientKernel z :=
    newtonGradientKernel_contDiffAt_ne (norm_ne_zero_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hz.1).ne')
  obtain ⟨N,hN⟩ := compact.exists_bound_of_continuousOn (f := fderiv ℝ newtonGradientKernel)
    (fun z hz => ((smooth hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
  let C := max 0 N
  refine ⟨C,le_max_left ..,fun d p q hd hp hq => ?_⟩
  let r := ‖d‖
  have hr : 0 < r := norm_pos_iff.mpr hd
  let d' := r⁻¹ • d
  have unit : ‖d'‖ = 1 := by
    simp only [d',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  let B := closedBall d' (1/2)
  have sub : B ⊆ S := by
    intro z hz
    have sep : ‖z-d'‖ ≤ 1/2 := by simpa [B, mem_closedBall, dist_eq_norm] using hz
    have n := abs_le.mp ((abs_norm_sub_norm_le z d').trans sep)
    change 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2
    constructor <;> linarith
  have mem {v : Space} (hv : ‖v-d‖ ≤ r/2) : r⁻¹ • v ∈ B := by
    change dist (r⁻¹ • v) (r⁻¹ • d) ≤ 1/2
    rw [dist_eq_norm, ←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    calc
      _ ≤ r⁻¹ * (r/2) := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hr.le)
      _ = _ := by field_simp
  have h := (convex_closedBall d' (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (smooth (sub hz)).differentiableAt one_ne_zero)
    (fun z hz => (hN z (sub hz)).trans (le_max_right 0 N)) (mem hq) (mem hp)
  rw [newtonGradientKernel_homogeneous (inv_pos.mpr hr),
    newtonGradientKernel_homogeneous (inv_pos.mpr hr), ←smul_sub, ←smul_sub,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_pos (inv_pos.mpr hr)] at h
  change ‖newtonGradientKernel p-newtonGradientKernel q‖ ≤ C*(r^3)⁻¹*‖p-q‖
  replace h : r^2 * ‖newtonGradientKernel p-newtonGradientKernel q‖ ≤ C*(r⁻¹*‖p-q‖) := by
    simpa only [inv_pow, inv_inv, C] using h
  calc
    _ = (r^2)⁻¹ * (r^2 * ‖newtonGradientKernel p-newtonGradientKernel q‖) := by field_simp
    _ ≤ (r^2)⁻¹ * (C*(r⁻¹*‖p-q‖)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- Biot–Savart in material coordinates for the trial map x ↦ x+f(x).
The coefficient is the image of the initial vortex vector. -/
def picardBiotIntegrand (ω f : Space → Space) (a b : Space) : Space :=
  cartesianCrossCLM (ω b + (fderiv ℝ f b) (ω b))
    (newtonGradientKernel ((a-b) + (f a-f b)))

private theorem picard_separation_kernel_norm {d p : Space}
    (hd : d ≠ 0) (h : ‖p-d‖ ≤ ‖d‖/2) :
    ‖newtonGradientKernel p‖ ≤ 4*(‖d‖^2)⁻¹ := by
  have h₀ := norm_pos_iff.mpr hd
  have h₁ := abs_le.mp ((abs_norm_sub_norm_le p d).trans h)
  have hp : 0 < ‖p‖ := by linarith
  rw [newtonGradientKernel,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ = (‖p‖^2)⁻¹ := by field_simp
    _ ≤ ((‖d‖/2)^2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
    _ = _ := by field_simp; norm_num

private theorem picard_displacement_le {f : Space → Space} {K : ℝ}
    (hf : Differentiable ℝ f) (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) (a b : Space) :
    ‖f a-f b‖ ≤ K*‖a-b‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x)
    (fun x _ => hK x) (mem_univ a) (mem_univ b)

/-- The difference of the two singular integrands has an integrable
inverse-square majorant, uniform up to and across the symmetry axis. -/
theorem picard_biot_integrand_diff_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω f g : Space → Space) (K : ℝ),
      Differentiable ℝ f → Differentiable ℝ g →
      (∀ x, ‖fderiv ℝ f x‖ ≤ 1/2 ∧ ‖fderiv ℝ g x‖ ≤ 1/2) →
      (∀ x, ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ K) → ∀ a b,
      ‖picardBiotIntegrand ω f a b - picardBiotIntegrand ω g a b‖ ≤
        C*K*((‖a-b‖^2)⁻¹*‖ω b‖) := by
  obtain ⟨C,hC,kernel⟩ := picard_kernel_difference
  refine ⟨4+2*C,by positivity,fun ω f g K hf hg small diff a b => ?_⟩
  by_cases h : a=b
  · subst b
    simp [picardBiotIntegrand,newtonGradientKernel,cartesianCross]
  let d := a-b
  let p := d+(f a-f b)
  let q := d+(g a-g b)
  let s := ω b + fderiv ℝ f b (ω b)
  let t := ω b + fderiv ℝ g b (ω b)
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  have hk := (norm_nonneg _).trans (diff a)
  have hp : ‖p-d‖ ≤ ‖d‖/2 := by
    simpa [p,one_div,div_eq_mul_inv,mul_comm] using picard_displacement_le hf (fun x => (small x).1) a b
  have hq : ‖q-d‖ ≤ ‖d‖/2 := by
    simpa [q,one_div,div_eq_mul_inv,mul_comm] using picard_displacement_le hg (fun x => (small x).2) a b
  have hab := picard_displacement_le (hf.sub hg) (K:=K) (fun x => by rw [fderiv_sub (hf x) (hg x)]; exact diff x) a b
  have hpq : ‖p-q‖ ≤ K*‖d‖ := by
    simpa only [p,q,add_sub_add_left_eq_sub,Pi.sub_apply,sub_sub_sub_comm,d] using hab
  have hst : ‖s-t‖ ≤ K*‖ω b‖ := by
    change ‖(ω b+_) - (ω b+_)‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact ((fderiv ℝ f b-fderiv ℝ g b).le_opNorm _).trans (mul_le_mul_of_nonneg_right (diff b) (norm_nonneg _))
  have ht : ‖t‖ ≤ 2*‖ω b‖ := by
    have m := ((fderiv ℝ g b).le_opNorm (ω b)).trans (mul_le_mul_of_nonneg_right (small b).2 (norm_nonneg _))
    dsimp only [t]
    linarith [norm_add_le (ω b) (fderiv ℝ g b (ω b)), norm_nonneg (ω b)]
  have kdiff := (kernel d p q hd hp hq).trans (mul_le_mul_of_nonneg_left hpq (by positivity))
  have e : picardBiotIntegrand ω f a b - picardBiotIntegrand ω g a b =
      cartesianCrossCLM (s-t) (newtonGradientKernel p) +
      cartesianCrossCLM t (newtonGradientKernel p-newtonGradientKernel q) := by
    change cartesianCrossCLM s _ - cartesianCrossCLM t _ = _
    rw [map_sub,ContinuousLinearMap.sub_apply,map_sub]
    abel
  rw [e]
  refine (norm_add_le ..).trans ((add_le_add (norm_cartesianCross_le ..) (norm_cartesianCross_le ..)).trans ?_)
  have b₁ := mul_le_mul hst (picard_separation_kernel_norm hd hp) (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))
  have b₂ := mul_le_mul ht kdiff (norm_nonneg _) (by positivity)
  refine (add_le_add b₁ b₂).trans_eq ?_
  have hn := norm_ne_zero_iff.mpr hd
  change _ = (4+2*C)*K*((‖d‖^2)⁻¹*‖ω b‖)
  field_simp

/-- The uniform bound for the change of the Lagrangian velocity uses
the L¹ and supremum norms of the same initial vorticity. -/
theorem picard_material_velocity_uniform_sup {M B : ℝ} (hm : 0≤M) (hB : 0≤B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ω : Space → Space}, Continuous ω → Integrable ω →
      (∀ x, ‖ω x‖≤M) → (∫ x, ‖ω x‖)≤B → ∀ (f g : Space → Space) (K : ℝ),
      ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ x, ‖fderiv ℝ f x‖ ≤ 1/2 ∧ ‖fderiv ℝ g x‖ ≤ 1/2) →
      (∀ x, ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ K) → ∀ a,
      ‖(4*Real.pi)⁻¹ • (∫ b, picardBiotIntegrand ω f a b) -
        (4*Real.pi)⁻¹ • (∫ b, picardBiotIntegrand ω g a b)‖ ≤ L*K := by
  obtain ⟨C,hC,est⟩ := picard_biot_integrand_diff_bound
  let near := fun z : Space => if ‖z‖ ≤ 1 then (‖z‖^2)⁻¹ else 0
  have nearI : Integrable near := integrable_truncated_inverse_square 1
  have nearPos (z : Space) : 0 ≤ near z := by dsimp [near]; split <;> positivity
  let N := M*(∫ z, near z)+B
  have hN : 0 ≤ N := add_nonneg (mul_nonneg hm (integral_nonneg nearPos)) hB
  let c := ‖(4*Real.pi)⁻¹‖
  refine ⟨c*C*N, mul_nonneg (mul_nonneg (norm_nonneg _) hC) hN, fun {ω} hc hi hM hmass f g K hf hg small diff a => ?_⟩
  let major := fun b : Space => M*near (a-b)+‖ω b‖
  have hiNear := (integrable_comp_sub_left near a).mpr nearI
  have hiMajor : Integrable major := (hiNear.const_mul M).add hi.norm
  have majorBound (b : Space) : (‖a-b‖^2)⁻¹*‖ω b‖ ≤ major b := by
    by_cases h : ‖a-b‖ ≤ 1
    · simp only [major, near, if_pos h]
      calc
        _ ≤ (‖a-b‖^2)⁻¹*M := mul_le_mul_of_nonneg_left (hM b) (by positivity)
        _ ≤ _ := by linarith [norm_nonneg (ω b),mul_comm M (‖a-b‖^2)⁻¹]
    · simp only [major, near, if_neg h,mul_zero,zero_add]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_not_ge h)))
  have total : (∫ b, major b) ≤ N := by
    dsimp only [major,N]
    rw [integral_add (hiNear.const_mul M) hi.norm, integral_const_mul, integral_sub_left_eq_self]
    exact add_le_add le_rfl hmass
  have kernelI (p : Space → Space) (reg : ContDiff ℝ 1 p) (sm : ∀ x, ‖fderiv ℝ p x‖ ≤ 1/2) :
      Integrable (picardBiotIntegrand ω p a) := by
    apply (hiMajor.const_mul 8).mono'
    · have co := (reg.continuous_fderiv one_ne_zero).clm_apply hc
      have posCont : Continuous (fun b => (a-b)+(p a-p b)) :=
        (continuous_const.sub continuous_id).add (continuous_const.sub reg.continuous)
      have meas := ((posCont.norm.pow 3).measurable.inv).smul posCont.measurable
      exact (continuous_cartesianCross.measurable.comp
        ((hc.add co).measurable.prodMk meas)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro b
      by_cases eq : a=b
      · subst b
        simp only [picardBiotIntegrand,sub_self,add_zero,newtonGradientKernel,smul_zero,map_zero,norm_zero]
        have positive := (mul_nonneg (by positivity : 0 ≤ (‖a-a‖^2)⁻¹) (norm_nonneg (ω a))).trans (majorBound a)
        exact mul_nonneg (by norm_num) positive
      have sep : ‖((a-b)+(p a-p b))-(a-b)‖ ≤ ‖a-b‖/2 := by
        simpa [one_div,div_eq_mul_inv,mul_comm] using picard_displacement_le (reg.differentiable one_ne_zero) sm a b
      have amp : ‖ω b+(fderiv ℝ p b) (ω b)‖ ≤ 2*‖ω b‖ := by
        have v := ((fderiv ℝ p b).le_opNorm _).trans (mul_le_mul_of_nonneg_right (sm b) (norm_nonneg (ω b)))
        linarith [norm_add_le (ω b) (fderiv ℝ p b (ω b)),norm_nonneg (ω b)]
      apply (norm_cartesianCross_le ..).trans
      calc
        _ ≤ (2*‖ω b‖)*(4*(‖a-b‖^2)⁻¹) := mul_le_mul amp (picard_separation_kernel_norm (sub_ne_zero.mpr eq) sep) (norm_nonneg _) (by positivity)
        _ = 8*((‖a-b‖^2)⁻¹*‖ω b‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (majorBound b) (by norm_num)
  have hk := (norm_nonneg _).trans (diff a)
  rw [←smul_sub, ←integral_sub (kernelI f hf (fun x => (small x).1)) (kernelI g hg (fun x => (small x).2)),norm_smul]
  have e (b : Space) := (est ω f g K (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
    small diff a b).trans (mul_le_mul_of_nonneg_left (majorBound b) (mul_nonneg hC hk))
  have bound := norm_integral_le_of_norm_le (hiMajor.const_mul (C*K)) (Filter.Eventually.of_forall e)
  rw [integral_const_mul] at bound
  replace bound := bound.trans (mul_le_mul_of_nonneg_left total (mul_nonneg hC hk))
  exact ((mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq (by dsimp only [c]; ring))

/-- The constant for a fixed vorticity uses its supremum and integral norms. -/
theorem picard_material_velocity_sup_lipschitz {ω : Space → Space}
    (hc : Continuous ω) (hi : Integrable ω) {M : ℝ} (hM : ∀ x, ‖ω x‖ ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f g : Space → Space) (K : ℝ),
      ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ x, ‖fderiv ℝ f x‖ ≤ 1/2 ∧ ‖fderiv ℝ g x‖ ≤ 1/2) →
      (∀ x, ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ K) → ∀ a,
      ‖(4*Real.pi)⁻¹ • (∫ b, picardBiotIntegrand ω f a b) -
        (4*Real.pi)⁻¹ • (∫ b, picardBiotIntegrand ω g a b)‖ ≤ L*K := by
  obtain ⟨L,hL,est⟩ := picard_material_velocity_uniform_sup ((norm_nonneg _).trans (hM 0))
    (integral_nonneg (fun x => norm_nonneg (ω x)))
  exact ⟨L,hL,est hc hi hM le_rfl⟩

/-- Two-sided invertibility of every trial map used on the Picard ball. -/
theorem picard_trial_bijective {f : Space → Space} {K : ℝ≥0} (hK : K < 1)
    (h : LipschitzWith K f) : Function.Bijective (fun x => x+f x) := by
  have contr (y : Space) : ContractingWith K (fun x => y-f x) := by
    refine ⟨hK,LipschitzWith.of_dist_le_mul (fun x z => ?_)⟩
    simpa only [dist_sub_left] using h.dist_le_mul x z
  have fix (x y : Space) (e : x+f x = y) : Function.IsFixedPt (fun z => y-f z) x := by
    change y-f x=x
    rw [←e,add_sub_cancel_right]
  constructor
  · intro x z eq
    exact (contr (z+f z)).fixedPoint_unique' (fix x _ eq) (fix z _ rfl)
  · intro y
    let x := ContractingWith.fixedPoint _ (contr y)
    have e : y-f x=x := (contr y).fixedPoint_isFixedPt
    exact ⟨x,(sub_eq_iff_eq_add.mp e).symm⟩

/-- The homotopy I+tB stays invertible and starts at determinant one. -/
theorem picard_trial_det_pos {B : Space →L[ℝ] Space} (small : ‖B‖ < 1) :
    0 < LinearMap.det (ContinuousLinearMap.id ℝ Space + B).toLinearMap := by
  let A := fun t : ℝ => ContinuousLinearMap.id ℝ Space + t • B
  let d := fun t => LinearMap.det (A t).toLinearMap
  have continuous : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : d t ≠ 0 := by
    have small_t : ‖t • B‖₊ < 1 := by
      change ‖t • B‖ < 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg B)).trans_eq (one_mul _)).trans_lt small
    have hinj : Function.Injective (A t).toLinearMap :=
      (picard_trial_bijective small_t (t • B).lipschitz).1
    exact fun zero => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp zero) (LinearMap.ker_eq_bot_of_injective hinj)
  have start : d 0 = 1 := by simp [d,A]
  have finish : d 1 = LinearMap.det (ContinuousLinearMap.id ℝ Space + B).toLinearMap := by simp [d,A]
  rw [←finish]
  by_contra! hn
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) continuous.continuousOn
    (show (0:ℝ) ∈ Icc (d 1) (d 0) from ⟨hn,start ▸ zero_le_one⟩)
  exact nz t ht zero

/-- Change variables for a trial map with positive Jacobian. A test which is
linear in the vortex vector absorbs the Jacobian of the vector pushforward. -/
theorem picard_integral_pushforward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ ω Ω : Space → Space} (reg : Differentiable ℝ Φ) (bij : Function.Bijective Φ)
    (pos : ∀ b, 0 < LinearMap.det (fderiv ℝ Φ b).toLinearMap)
    (source : ∀ b, Ω (Φ b) = (LinearMap.det (fderiv ℝ Φ b).toLinearMap)⁻¹ • fderiv ℝ Φ b (ω b))
    (A : Space → Space →L[ℝ] E) :
    (∫ y, A y (Ω y)) = ∫ b, A (Φ b) (fderiv ℝ Φ b (ω b)) := by
  have eq := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun b _ => (reg b).hasFDerivAt.hasFDerivWithinAt) bij.1.injOn (fun y => A y (Ω y))
  rw [image_univ, bij.2.range_eq, setIntegral_univ, setIntegral_univ] at eq
  rw [eq]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro b
  change |LinearMap.det (fderiv ℝ Φ b).toLinearMap| • A (Φ b) (Ω (Φ b)) = _
  rw [source, map_smul, abs_of_pos (pos b), smul_inv_smul₀ (pos b).ne']

/-- Testing the trial vorticity against a spatial gradient gives a single
gradient in labels, including before volume preservation has been proved. -/
theorem picard_pushforward_divergence {Φ ω Ω : Space → Space}
    (reg : ContDiff ℝ 1 Φ) (bij : Function.Bijective Φ)
    (pos : ∀ b, 0 < LinearMap.det (fderiv ℝ Φ b).toLinearMap)
    (source : ∀ b, Ω (Φ b) = (LinearMap.det (fderiv ℝ Φ b).toLinearMap)⁻¹ • fderiv ℝ Φ b (ω b))
    (solenoidal : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ b, fderiv ℝ ψ b (ω b)) = 0)
    {ψ : Space → ℝ} (smooth : ContDiff ℝ 1 ψ) : (∫ y, fderiv ℝ ψ y (Ω y)) = 0 := by
  have d := reg.differentiable one_ne_zero
  rw [picard_integral_pushforward d bij pos source]
  refine (integral_congr_ae (g := fun b => fderiv ℝ (ψ ∘ Φ) b (ω b)) ?_).trans
    (solenoidal (ψ ∘ Φ) (smooth.comp reg))
  apply Eventually.of_forall
  intro b
  change fderiv ℝ ψ (Φ b) (fderiv ℝ Φ b (ω b)) = fderiv ℝ (ψ ∘ Φ) b (ω b)
  rw [fderiv_comp b (smooth.differentiable one_ne_zero _) (d b)]
  rfl

theorem picard_material_integral_eq_eulerian {f ω Ω : Space → Space}
    (reg : Differentiable ℝ f) (bij : Function.Bijective (fun b => b+f b))
    (pos : ∀ b, 0 < LinearMap.det (ContinuousLinearMap.id ℝ Space + fderiv ℝ f b).toLinearMap)
    (source : ∀ b, Ω (b+f b) = (LinearMap.det
        (ContinuousLinearMap.id ℝ Space + fderiv ℝ f b).toLinearMap)⁻¹ • (ω b+fderiv ℝ f b (ω b)))
    (a : Space) : (∫ b, picardBiotIntegrand ω f a b) = ∫ y, biotIntegrand Ω (a+f a) y := by
  let Φ := fun b => b+f b
  have deriv (b) : HasFDerivAt Φ (ContinuousLinearMap.id ℝ Space + fderiv ℝ f b) b :=
    (hasFDerivAt_id b).add (reg b).hasFDerivAt
  let A := fun y => cartesianCrossCLM.flip (newtonGradientKernel (Φ a-y))
  have eq := picard_integral_pushforward (fun b => (deriv b).differentiableAt) bij
    (fun b => by rw [(deriv b).fderiv]; exact pos b)
    (fun b => by rw [(deriv b).fderiv]; exact source b) A
  convert eq.symm using 1
  · apply integral_congr_ae
    exact Eventually.of_forall fun b => by
      dsimp only [A, ContinuousLinearMap.flip_apply]
      rw [(deriv b).fderiv]
      simp only [Φ, picardBiotIntegrand, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        add_sub_add_comm]
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only [A, Φ, ContinuousLinearMap.flip_apply, newtonGradientKernel]
      rw [map_smul]
      rfl

/-- The angular part of the differential of an equivariant trial map is the
radial coordinate ratio. This is why the meridional Picard kernel only
evaluates the trial map at its two labels. -/
theorem picard_angular_factor {F : Space → Space} {Y P : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (meridionalEmbedding Y)) (hR : 0 < Y.1)
    (orbit : (F ∘ cylindricalPoint Y) =ᶠ[𝓝 0] cylindricalPoint P) :
    fderiv ℝ F (meridionalEmbedding Y) (EuclideanSpace.single 1 1) =
      (P.1 / Y.1) • EuclideanSpace.single 1 1 := by
  have diff := hF.hasFDerivAt
  rw [←cylindricalPoint_zero] at diff
  have eq := ((diff.comp_hasDerivAt 0 (cylindricalPoint_deriv Y)).congr_of_eventuallyEq orbit.symm).unique
    (cylindricalPoint_deriv P)
  rw [cylindricalPoint_zero, map_smul] at eq
  calc
    _ = Y.1⁻¹ • (Y.1 • fderiv ℝ F (meridionalEmbedding Y) (EuclideanSpace.single 1 1)) :=
      (inv_smul_smul₀ hR.ne' _).symm
    _ = _ := by rw [eq, smul_smul, div_eq_inv_mul]

/-- For two Eulerian velocities, compare the first one at a displaced point.
The differences of div and curl use only first spatial derivatives. -/
theorem picard_relative_div_curl {u v θ : Space → Space} {x : Space}
    (hu : DifferentiableAt ℝ u (θ x)) (hv : DifferentiableAt ℝ v x)
    (hθ : DifferentiableAt ℝ θ x)
    (du : (fderiv ℝ u (θ x)).trace ℝ Space = 0) (dv : (fderiv ℝ v x).trace ℝ Space = 0) :
    let E := (fderiv ℝ u (θ x)).comp (fderiv ℝ θ x - ContinuousLinearMap.id ℝ Space)
    let w := (u ∘ θ) - v
    (fderiv ℝ w x).trace ℝ Space = E.trace ℝ Space ∧
      velocityCurl w x = velocityCurl u (θ x) - velocityCurl v x + curlOfGradient E := by
  intro E w
  have d : fderiv ℝ w x = fderiv ℝ u (θ x) - fderiv ℝ v x + E := by
    rw [show fderiv ℝ w x = _ from fderiv_sub (hu.comp x hθ) hv, fderiv_comp x hu hθ]
    ext y
    simp only [E, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
    abel_nf
  constructor
  · rw [d]
    change LinearMap.trace ℝ Space (_ - _ + _) = _
    rw [map_add,map_sub,du,dv,sub_self,zero_add]
  · change curlOfGradient (fderiv ℝ w x) = _
    rw [d, map_add,map_sub]
    rfl


private abbrev GradientOp := Space →L[ℝ] Space

/-- The Jacobian factors in the two pushforwards combine into the Jacobian of
the relative map. The two trial maps may have different determinants. -/
theorem picard_relative_pushforward (P Q : Space →L[ℝ] Space) (ω : Space) :
    (LinearMap.det (P.comp Q).toLinearMap)⁻¹ • (P.comp Q) ω -
      (LinearMap.det Q.toLinearMap)⁻¹ • Q ω =
      ((LinearMap.det P.toLinearMap)⁻¹ • P - ContinuousLinearMap.id ℝ Space)
        ((LinearMap.det Q.toLinearMap)⁻¹ • Q ω) := by
  change (LinearMap.det (P.toLinearMap.comp Q.toLinearMap))⁻¹ • P (Q ω) - _ = _
  rw [LinearMap.det_comp, mul_inv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_sub, smul_smul, mul_comm]

private abbrev picardBasis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private theorem picard_det_contDiff : ContDiff ℝ 1 (fun B : GradientOp => LinearMap.det B.toLinearMap) := by
  have entry (i j : Fin 3) : ContDiff ℝ 1 (fun B : GradientOp => LinearMap.toMatrix picardBasis picardBasis B.toLinearMap i j) := by
    change ContDiff ℝ 1 (fun B : GradientOp => (B (EuclideanSpace.single j 1)) i)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j 1 : Space)).contDiff)
  simp_rw [←LinearMap.det_toMatrix picardBasis, Matrix.det_fin_three]
  fun_prop (disch := exact entry _ _)

/-- Quantitative control of the relative vorticity multiplier Dθ/det Dθ − I.
Both the supremum and the Hölder seminorm follow from this single Lipschitz bound. -/
theorem picard_jacobian_multiplier_lipschitz :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun B : GradientOp =>
      (LinearMap.det (ContinuousLinearMap.id ℝ Space+B).toLinearMap)⁻¹ •
        (ContinuousLinearMap.id ℝ Space+B) - ContinuousLinearMap.id ℝ Space)
      (closedBall 0 (1/2)) := by
  let I := ContinuousLinearMap.id ℝ Space
  let F := fun B : GradientOp => (LinearMap.det (I+B).toLinearMap)⁻¹ • (I+B) - I
  let ball := closedBall (0 : GradientOp) (1/2)
  have smooth (B : GradientOp) (hb : B ∈ ball) : ContDiffAt ℝ 1 F B := by
    have small : ‖B‖ < 1 := (by simpa [ball] using hb : ‖B‖ ≤ 1/2).trans_lt (by norm_num)
    have nonzero := (picard_trial_det_pos small).ne'
    have add : ContDiff ℝ 1 (fun B : GradientOp => I+B) := contDiff_const.add contDiff_id
    exact (((picard_det_contDiff.comp add).contDiffAt.inv nonzero).smul add.contDiffAt).sub contDiffAt_const
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : GradientOp) (1/2)).exists_bound_of_continuousOn
    (f := fderiv ℝ F) (fun B hb => ((smooth B hb).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
  let K := M.toNNReal
  refine ⟨K, LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)⟩
  simp only [dist_eq_norm]
  apply (convex_closedBall (0 : GradientOp) (1/2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((smooth z hz).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (hm z hz).trans (Real.le_coe_toNNReal M)) hy hx


/-- Subtract the derivative of Ψ ∘ Ψ⁻¹ before taking Hölder differences. -/
theorem picard_relative_derivative {Φ Ψ Ψinv : Space → Space} {x : Space}
    (inverse : Ψ ∘ Ψinv = id) (dΦ : DifferentiableAt ℝ Φ (Ψinv x))
    (dΨ : DifferentiableAt ℝ Ψ (Ψinv x)) (di : DifferentiableAt ℝ Ψinv x) :
    fderiv ℝ (Φ ∘ Ψinv) x - ContinuousLinearMap.id ℝ Space =
      (fderiv ℝ Φ (Ψinv x)-fderiv ℝ Ψ (Ψinv x)).comp (fderiv ℝ Ψinv x) := by
  have e : (fderiv ℝ Ψ (Ψinv x)).comp (fderiv ℝ Ψinv x) = ContinuousLinearMap.id ℝ Space := by
    rw [←fderiv_comp x dΨ di,inverse,fderiv_id]
  rw [fderiv_comp x dΦ di,←e]
  ext y
  rfl

def picardTraceOfGradient : GradientOp →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => L.trace ℝ Space
      map_add' := fun A B => (LinearMap.trace ℝ Space).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun c A => (LinearMap.trace ℝ Space).map_smul c A.toLinearMap }

theorem picard_holder_product_difference {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    (unitBound : ∀ a b, ‖L a b‖ ≤ ‖a‖*‖b‖)
    (a a' : E) (b b' : F) {N H dist : ℝ}
    (ha : ‖a'‖ ≤ N) (hb : ‖b‖ ≤ H)
    (da : ‖a-a'‖ ≤ N*dist) (db : ‖b-b'‖ ≤ H*dist) :
    ‖L a b-L a' b'‖ ≤ 2*N*H*dist := by
  have split : L a b-L a' b' = L (a-a') b+L a' (b-b') := by
    rw [map_sub,ContinuousLinearMap.sub_apply,map_sub]
    abel
  rw [split]
  calc
    _ ≤ ‖L (a-a') b‖ + ‖L a' (b-b')‖ := norm_add_le ..
    _ ≤ (N*dist)*H + N*(H*dist) := add_le_add
      ((unitBound ..).trans (mul_le_mul da hb (norm_nonneg _) (le_trans (norm_nonneg _) da)))
      ((unitBound ..).trans (mul_le_mul ha db (norm_nonneg _) ((norm_nonneg _).trans ha)))
    _ = _ := by ring

/-- Hölder control of both elliptic sources for the difference of material
velocities. The matrix S represents Dθ / det(Dθ) − I for pushforward
vorticities, including trial maps which do not preserve volume. -/
theorem picard_relative_sources_holder {u v θ : Space → Space} {S : Space → GradientOp}
    {α M H : ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (hθ : Differentiable ℝ θ)
    (du : ∀ x, (fderiv ℝ u x).trace ℝ Space = 0) (dv : ∀ x, (fderiv ℝ v x).trace ℝ Space = 0)
    (transport : ∀ x, velocityCurl u (θ x)-velocityCurl v x = S x (velocityCurl v x))
    (size : ∀ x, ‖fderiv ℝ u (θ x)‖ ≤ M ∧ ‖velocityCurl v x‖ ≤ M ∧
      ‖fderiv ℝ θ x - ContinuousLinearMap.id ℝ Space‖ ≤ H ∧ ‖S x‖ ≤ H)
    (holder : ∀ x y,
      ‖fderiv ℝ u (θ x)-fderiv ℝ u (θ y)‖ ≤ M*‖x-y‖^α ∧
      ‖velocityCurl v x-velocityCurl v y‖ ≤ M*‖x-y‖^α ∧
      ‖fderiv ℝ θ x-fderiv ℝ θ y‖ ≤ H*‖x-y‖^α ∧ ‖S x-S y‖ ≤ H*‖x-y‖^α) :
    let w := (u ∘ θ) - v
    ∀ x y,
      ‖(fderiv ℝ w x).trace ℝ Space-(fderiv ℝ w y).trace ℝ Space‖ ≤
        ‖picardTraceOfGradient‖*(2*M*H*‖x-y‖^α) ∧
      ‖velocityCurl w x-velocityCurl w y‖ ≤
        (1+‖curlOfGradient‖)*(2*M*H*‖x-y‖^α) := by
  intro w x y
  let A := fun z => fderiv ℝ u (θ z)
  let B := fun z => fderiv ℝ θ z-ContinuousLinearMap.id ℝ Space
  let E := fun z => (A z).comp (B z)
  have eq (z : Space) := picard_relative_div_curl (hu (θ z)) (hv z) (hθ z) (du (θ z)) (dv z)
  have hB : ‖B x-B y‖ ≤ H*‖x-y‖^α := by simpa [B] using (holder x y).2.2.1
  have hE : ‖E x-E y‖ ≤ 2*M*H*‖x-y‖^α := picard_holder_product_difference
    (ContinuousLinearMap.compL ℝ Space Space Space) (fun _ _ => ContinuousLinearMap.opNorm_comp_le ..)
    (A x) (A y) (B x) (B y) (size y).1 (size x).2.2.1 (holder x y).1 hB
  have hS : ‖S x (velocityCurl v x)-S y (velocityCurl v y)‖ ≤ 2*H*M*‖x-y‖^α :=
    picard_holder_product_difference (ContinuousLinearMap.id ℝ GradientOp) (fun L z => L.le_opNorm z)
      (S x) (S y) _ _ (size y).2.2.2 (size x).2.1 (holder x y).2.2.2 (holder x y).2.1
  constructor
  · rw [(eq x).1,(eq y).1]
    change ‖picardTraceOfGradient (E x)-picardTraceOfGradient (E y)‖ ≤ _
    rw [←map_sub]
    exact (picardTraceOfGradient.le_opNorm _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  · rw [(eq x).2,(eq y).2,transport x,transport y]
    change ‖(_+curlOfGradient (E x))-(_+curlOfGradient (E y))‖ ≤ _
    rw [add_sub_add_comm,←map_sub]
    refine (norm_add_le ..).trans ((add_le_add hS ((curlOfGradient.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hE (norm_nonneg _)))).trans_eq ?_)
    ring

end
end EulerBlowup
