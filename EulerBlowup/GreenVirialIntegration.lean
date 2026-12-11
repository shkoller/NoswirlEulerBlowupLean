import EulerBlowup.GreenPairEvolution
import EulerBlowup.VelocityDecay
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Flux identities for the meridional Green energy and its linear strain variation. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

def meridionalDr (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x (1,0)
def meridionalDz (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x (0,1)

private theorem meridionalDr_along {f : Plane → ℝ} (hf : Differentiable ℝ f) (r z : ℝ) :
    HasDerivAt (fun t => f (t,z)) (meridionalDr f (r,z)) r :=
  (hf (r,z)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))

private theorem meridionalDz_along {f : Plane → ℝ} (hf : Differentiable ℝ f) (r z : ℝ) :
    HasDerivAt (fun t => f (r,t)) (meridionalDz f (r,z)) z :=
  (hf (r,z)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z r).prodMk (hasDerivAt_id z))

private theorem continuous_meridionalDr {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (meridionalDr f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_meridionalDz {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (meridionalDz f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem integral_rect_meridional_flux {F G : Plane → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hF₀ : ∀ z > 0, F (0,z) = 0) (hG₀ : ∀ r > 0, G (r,0) = 0) {n : ℝ} (hn : 0 ≤ n) :
    (∫ x in Ioc 0 n ×ˢ Ioc 0 n, meridionalDr F x + meridionalDz G x) =
      (∫ z in Ioc 0 n, F (n,z)) + (∫ r in Ioc 0 n, G (r,n)) := by
  let β := (volume : Measure ℝ).restrict (Ioc 0 n)
  have hBox : (volume : Measure Plane).restrict (Ioc 0 n ×ˢ Ioc 0 n) = β.prod β := by
    rw [volume_eq_prod, ← prod_restrict]
  have hfi := ((continuous_meridionalDr hF).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) n ×ˢ Icc (0:ℝ) n))).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hgi := ((continuous_meridionalDz hG).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) n ×ˢ Icc (0:ℝ) n))).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hfi' : Integrable (meridionalDr F) (β.prod β) := hBox ▸ (hfi : Integrable _ _)
  have hgi' : Integrable (meridionalDz G) (β.prod β) := hBox ▸ (hgi : Integrable _ _)
  have hfr : Integrable (fun z : Plane => meridionalDr F z.swap) (β.prod β) := hfi'.swap
  rw [integral_add hfi hgi, hBox, ← integral_prod_swap (meridionalDr F),
    integral_prod _ hfr, integral_prod _ hgi']
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := n))] with z hz
    have hc : Continuous (fun r : ℝ => meridionalDr F (r,z)) :=
      (continuous_meridionalDr hF).comp (continuous_id.prodMk continuous_const)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => meridionalDr_along (hF.differentiable one_ne_zero) r z) (hc.intervalIntegrable 0 n)
    rw [intervalIntegral.integral_of_le hn, hF₀ z hz.1, sub_zero] at he
    exact he
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := n))] with r hr
    have hc : Continuous (fun z : ℝ => meridionalDz G (r,z)) :=
      (continuous_meridionalDz hG).comp (continuous_const.prodMk continuous_id)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => meridionalDz_along (hG.differentiable one_ne_zero) r z) (hc.intervalIntegrable 0 n)
    rw [intervalIntegral.integral_of_le hn, hG₀ r hr.1, sub_zero] at he
    exact he

/-- The meridional divergence integrates to zero when the flux vanishes
at infinity and on the boundary of the quadrant. -/
theorem integral_meridional_flux_zero {F G H : Plane → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hH : IntegrableOn H Upper)
    (hdiv : ∀ x ∈ Upper, H x = meridionalDr F x + meridionalDz G x)
    (hF₀ : ∀ z > 0, F (0,z) = 0) (hG₀ : ∀ r > 0, G (r,0) = 0)
    {C N : ℝ}
    (htail : ∀ n ≥ N, ∀ z ∈ Ioc 0 n, ‖F (n,z)‖ ≤ C/(n^2) ∧ ‖G (z,n)‖ ≤ C/(n^2)) :
    (∫ x in Upper, H x) = 0 := by
  let B := fun n : ℕ => Ioc (0:ℝ) n ×ˢ Ioc (0:ℝ) n
  let μ := (volume : Measure Plane).restrict Upper
  let A := fun n : ℕ => ∫ x in B n, H x
  have hB (n : ℕ) : B n ⊆ Upper := prod_mono Ioc_subset_Ioi_self Ioc_subset_Ioi_self
  have hmeas (n : ℕ) : MeasurableSet (B n) := measurableSet_Ioc.prod measurableSet_Ioc
  have hcover : AECover μ atTop B := by
    refine ⟨?_,hmeas⟩
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioi :
      MeasurableSet Upper)] with p hp
    have hp' : 0 < p.1 ∧ 0 < p.2 := hp
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max p.1 p.2)).mono
      fun n hn => ⟨⟨hp'.1,(le_max_left ..).trans hn⟩,hp'.2,(le_max_right ..).trans hn⟩
  have hlim : Tendsto A atTop (𝓝 (∫ x in Upper, H x)) := by
    apply (hcover.integral_tendsto_of_countably_generated hH).congr
    intro n
    simp only [A,μ,restrict_restrict (hmeas n),inter_eq_left.mpr (hB n)]
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖A n‖ ≤ (2*C)*(n:ℝ)⁻¹ := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop N,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with n hn hn₀
    let T := Ioc (0:ℝ) n
    have hAE : (∫ x in B n, H x) = ∫ x in B n, meridionalDr F x + meridionalDz G x :=
      setIntegral_congr_fun (hmeas n) fun x hx => hdiv x (hB n hx)
    have hm : Integrable (fun _ : ℝ => C/((n:ℝ)^2)) ((volume : Measure ℝ).restrict T) := integrable_const _
    have hfB : ‖∫ z in T, F (n,z)‖ ≤ C/(n:ℝ) := by
      refine (norm_integral_le_of_norm_le hm ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet T from measurableSet_Ioc)] with z hz
        exact (htail n hn z hz).1
      · simp [T,hn₀.le,smul_eq_mul]
        field_simp
    have hgB : ‖∫ z in T, G (z,n)‖ ≤ C/(n:ℝ) := by
      refine (norm_integral_le_of_norm_le hm ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet T from measurableSet_Ioc)] with z hz
        exact (htail n hn z hz).2
      · simp [T,hn₀.le,smul_eq_mul]
        field_simp
    dsimp only [A]
    rw [hAE,integral_rect_meridional_flux hF hG hF₀ hG₀ hn₀.le]
    exact (norm_add_le _ _).trans ((add_le_add hfB hgB).trans_eq (by rw [div_eq_mul_inv]; ring))
  have hzero : Tendsto A atTop (𝓝 0) := by
    have hrate := tendsto_const_nhds (x := 2*C) |>.mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply squeeze_zero_norm' hsmall
    simpa using hrate
  exact tendsto_nhds_unique hlim hzero

private theorem meridionalPartial_mul {f g : Plane → ℝ} {x v : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y*g y) x v = f x*fderiv ℝ g x v+g x*fderiv ℝ f x v := by
  rw [show (fun y => f y*g y) = f*g from rfl, fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

private theorem meridionalPartial_add {f g : Plane → ℝ} {x v : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y+g y) x v = fderiv ℝ f x v+fderiv ℝ g x v := by
  rw [show (fun y => f y+g y) = f+g from rfl, fderiv_add hf hg, ContinuousLinearMap.add_apply]

private theorem meridionalPartial_sub {f g : Plane → ℝ} {x v : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y-g y) x v = fderiv ℝ f x v-fderiv ℝ g x v := by
  rw [show (fun y => f y-g y) = f-g from rfl, fderiv_sub hf hg, ContinuousLinearMap.sub_apply]

private theorem meridionalPartial_const_mul {f : Plane → ℝ} {x v : Plane}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    fderiv ℝ (fun y => c*f y) x v = c*fderiv ℝ f x v := by
  rw [fderiv_const_mul hf c, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem meridionalPartial_sq {f : Plane → ℝ} {x v : Plane}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => f y^2) x v = 2*f x*fderiv ℝ f x v := by
  rw [fderiv_pow 2 hf]
  simp [nsmul_eq_mul,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem virial_meridional_divergence {a b ψ : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hψ : ContDiff ℝ 1 ψ)
    (hrψ : ∀ x ∈ Upper, meridionalDr ψ x = -x.1*b x)
    (hzψ : ∀ x ∈ Upper, meridionalDz ψ x = x.1*a x) {x : Plane} (hx : x ∈ Upper) :
    x.1*meridionalDr a x+a x+x.1*meridionalDz b x = 0 := by
  let D := fun y : Plane =>
    (-y.1*b y) • ContinuousLinearMap.fst ℝ ℝ ℝ + (y.1*a y) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hD : ContDiff ℝ 1 D := by dsimp [D]; fun_prop
  have hDψ (y : Plane) (hy : y ∈ Upper) : fderiv ℝ ψ y = D y := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v.1 • ((1,0):Plane) + v.2 • ((0,1):Plane) = v := by
      ext <;> simp [smul_eq_mul]
    conv_lhs => rw [← hv, map_add, map_smul, map_smul]
    change v.1*meridionalDr ψ y+v.2*meridionalDz ψ y = _
    rw [hrψ y hy,hzψ y hy]
    simp only [D,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,coe_fst',coe_snd']
    ring
  have hopen : IsOpen (Upper : Set Plane) := isOpen_Ioi.prod isOpen_Ioi
  have hcψ : ContDiffOn ℝ 2 ψ Upper := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hopen).mpr
    exact ⟨(hψ.differentiable one_ne_zero).differentiableOn, by simp, hD.contDiffOn.congr hDψ⟩
  have hs := (hcψ x hx).contDiffAt (hopen.mem_nhds hx)
  have hs' := hs.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_num)
    (1,0) (0,1)
  have hDr : meridionalDr ψ =ᶠ[𝓝 x] (fun y => -y.1*b y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hrψ y hy
  have hDz : meridionalDz ψ =ᶠ[𝓝 x] (fun y => y.1*a y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hzψ y hy
  have he (v w : Plane) :
      fderiv ℝ (fun y => fderiv ℝ ψ y v) x w = fderiv ℝ (fderiv ℝ ψ) x w v := by
    exact congrArg (fun D : Plane →L[ℝ] ℝ => D w)
      (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv)
  rw [← he, ← he] at hs'
  change fderiv ℝ (meridionalDz ψ) x (1,0) = fderiv ℝ (meridionalDr ψ) x (0,1) at hs'
  rw [hDr.fderiv_eq,hDz.fderiv_eq] at hs'
  have hda := ha.differentiable one_ne_zero x
  have hdb := hb.differentiable one_ne_zero x
  have hDfst : fderiv ℝ (Prod.fst : Plane → ℝ) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
  rw [meridionalPartial_mul differentiableAt_fst hda, meridionalPartial_mul (show DifferentiableAt ℝ (fun y : Plane => -y.1) x from differentiableAt_fst.neg) hdb,
    fderiv_fun_neg, hDfst] at hs'
  simp only [coe_fst',ContinuousLinearMap.neg_apply,neg_zero,mul_zero,add_zero,mul_one] at hs'
  unfold meridionalDr meridionalDz
  linarith

private def linearVirialFluxR (ν μ : ℝ) (a b : Plane → ℝ) (x : Plane) :=
  (ν/2)*x.1^2*(a x^2-b x^2)+μ*x.1*x.2*a x*b x
private def linearVirialFluxZ (ν μ : ℝ) (a b : Plane → ℝ) (x : Plane) :=
  ν*x.1^2*a x*b x-(μ/2)*x.1*x.2*(a x^2-b x^2)

private theorem linear_virial_flux_pointwise {a b : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (ν μ : ℝ) {x : Plane}
    (hdiv : x.1*meridionalDr a x+a x+x.1*meridionalDz b x = 0) :
    (meridionalDr b x-meridionalDz a x)*(x.1*(μ*x.2*a x-ν*x.1*b x)) -
        x.1*(μ*a x^2+(2*ν-μ)*b x^2)/2 =
      meridionalDr (linearVirialFluxR ν μ a b) x+meridionalDz (linearVirialFluxZ ν μ a b) x := by
  have hda := ha.differentiable one_ne_zero x
  have hdb := hb.differentiable one_ne_zero x
  have hDfst : fderiv ℝ (Prod.fst : Plane → ℝ) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
  have hDsnd : fderiv ℝ (Prod.snd : Plane → ℝ) x = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv
  unfold linearVirialFluxR linearVirialFluxZ meridionalDr meridionalDz at *
  simp (disch := first | assumption | fun_prop) only [meridionalPartial_const_mul, meridionalPartial_add,
    meridionalPartial_sub, meridionalPartial_mul, meridionalPartial_sq,
    hDfst,hDsnd,coe_fst',coe_snd']
  linear_combination -(ν*x.1*a x+μ*x.2*b x)*hdiv

private theorem integrable_plane_exterior_inverse_fourth {A : ℝ} (hA : 0 < A) :
    Integrable (fun x : Plane => if A < ‖x‖ then (‖x‖^4)⁻¹ else 0) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun r : ℝ => if A < r then (r^4)⁻¹ else 0)).2
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hA).integrable_indicator measurableSet_Ioi
  apply h.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases ha : A < r
  · simp only [Set.indicator_of_mem (show r ∈ Ioi A from ha), if_pos ha, Module.finrank_prod,
      Module.finrank_self, Nat.reduceAdd, smul_eq_mul]
    rw [Real.rpow_neg hr'.le]
    norm_num
    field_simp
  · simp [ha]

/-- Inverse fourth-power velocity decay is sufficient for the weighted
meridional kinetic energy. -/
theorem integrable_meridional_kinetic {a : Plane → ℝ} (ha : Continuous a) {C N : ℝ}
    (hN : 1 ≤ N) (hdecay : ∀ x, N ≤ ‖x‖ → ‖a x‖ ≤ C/(‖x‖^4)) :
    Integrable (fun x : Plane => x.1*a x^2) := by
  let K := Metric.closedBall (0:Plane) N
  let F := fun x : Plane => x.1*a x^2
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF : Continuous F := continuous_fst.mul (ha.pow 2)
  have hi := (hF.continuousOn.integrableOn_compact (μ := volume) hK).integrable_indicator hK.measurableSet
  have hout := (integrable_plane_exterior_inverse_fourth (zero_lt_one.trans_le hN)).const_mul (C^2)
  apply hi.norm.add hout |>.mono' hF.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖F x‖ ≤ ‖K.indicator F x‖ + C^2*(if N < ‖x‖ then (‖x‖^4)⁻¹ else 0)
  by_cases hx : x ∈ K
  · have hnx : ‖x‖ ≤ N := by simpa [K, Metric.mem_closedBall] using hx
    simp only [indicator_of_mem hx,if_neg (not_lt.mpr hnx),mul_zero,add_zero]
    rfl
  · have hnx : N < ‖x‖ := lt_of_not_ge (by simpa [K, Metric.mem_closedBall] using hx)
    have hpx : 0 < ‖x‖ := (zero_lt_one.trans_le hN).trans hnx
    have hge : 1 ≤ ‖x‖ := hN.trans hnx.le
    have hz : ‖x.1‖ ≤ ‖x‖ := le_max_left ..
    simp only [indicator_of_notMem hx,if_pos hnx,norm_zero,zero_add,F,norm_mul,norm_pow]
    calc
      _ ≤ ‖x‖*(C/(‖x‖^4))^2 :=
        mul_le_mul hz (pow_le_pow_left₀ (norm_nonneg _) (hdecay x hnx.le) 2) (sq_nonneg _) (norm_nonneg _)
      _ = C^2/(‖x‖^7) := by field_simp [hpx.ne']
      _ ≤ C^2*(‖x‖^4)⁻¹ := by
        rw [← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpx _)
        exact pow_le_pow_right₀ hge (by norm_num)

private theorem linear_virial_flux_bound {a b : Plane → ℝ} {C N : ℝ}
    (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hdecay : ∀ x, N ≤ ‖x‖ → ‖a x‖ ≤ C/(‖x‖^4) ∧ ‖b x‖ ≤ C/(‖x‖^4))
    (ν μ : ℝ) {n z : ℝ} (hn : N ≤ n) (hz : z ∈ Ioc 0 n) :
    ‖linearVirialFluxR ν μ a b (n,z)‖ ≤ (|ν|+|μ|)*C^2/n^2 ∧
      ‖linearVirialFluxZ ν μ a b (z,n)‖ ≤ (|ν|+|μ|)*C^2/n^2 := by
  have hn₁ := hN.trans hn
  have hn₀ : 0 < n := zero_lt_one.trans_le hn₁
  have hz₀ : 0 ≤ z := hz.1.le
  let L := C/n^4
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have htop₁ : ‖((n,z):Plane)‖ = n := by rw [Prod.norm_def]; simp [abs_of_nonneg hn₀.le,abs_of_nonneg hz₀,max_eq_left hz.2]
  have htop₂ : ‖((z,n):Plane)‖ = n := by rw [Prod.norm_def]; simp [abs_of_nonneg hn₀.le,abs_of_nonneg hz₀,max_eq_right hz.2]
  have hpt (x : Plane) (hx : ‖x‖ = n) :
      ‖a x*b x‖ ≤ L^2 ∧ ‖a x^2-b x^2‖ ≤ 2*L^2 := by
    obtain ⟨ha,hb⟩ := hdecay x (hx ▸ hn)
    rw [hx] at ha hb
    constructor
    · rw [norm_mul,pow_two]
      exact mul_le_mul ha hb (norm_nonneg _) hL
    · exact (norm_sub_le _ _).trans (by
        rw [norm_pow,norm_pow,two_mul]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (pow_le_pow_left₀ (norm_nonneg _) hb 2))
  have hj : n*z ≤ n^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hz.2 hn₀.le
  have hj' : z*n ≤ n^2 := by rw [mul_comm z n]; exact hj
  have hzs : z^2 ≤ n^2 := pow_le_pow_left₀ hz₀ hz.2 2
  have hfinal : (|ν|+|μ|)*n^2*L^2 ≤ (|ν|+|μ|)*C^2/n^2 := by
    have h := pow_le_pow_right₀ hn₁ (show 2 ≤ 6 by decide)
    calc
      _ = ((|ν|+|μ|)*C^2)/(n^6) := by dsimp [L]; field_simp [hn₀.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hn₀ _) h
  have hν : 0 ≤ |ν| := abs_nonneg _
  have hμ : 0 ≤ |μ| := abs_nonneg _
  constructor
  · obtain ⟨ha,hb⟩ := hpt (n,z) htop₁
    unfold linearVirialFluxR
    change ‖(ν/2)*n^2*(a (n,z)^2-b (n,z)^2)+μ*n*z*a (n,z)*b (n,z)‖ ≤ _
    rw [show μ*n*z*a (n,z)*b (n,z) = (μ*(n*z))*(a (n,z)*b (n,z)) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg n),abs_of_nonneg hn₀.le,abs_of_nonneg hz₀] at *
    refine ((add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hj hμ) ha (by positivity) (by positivity))).trans_eq ?_).trans hfinal
    ring
  · obtain ⟨ha,hb⟩ := hpt (z,n) htop₂
    unfold linearVirialFluxZ
    change ‖ν*z^2*a (z,n)*b (z,n)-(μ/2)*z*n*(a (z,n)^2-b (z,n)^2)‖ ≤ _
    rw [show ν*z^2*a (z,n)*b (z,n) = (ν*z^2)*(a (z,n)*b (z,n)) by ring,
      show (μ/2)*z*n*(a (z,n)^2-b (z,n)^2) = ((μ/2)*(z*n))*(a (z,n)^2-b (z,n)^2) by ring]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg z),abs_of_nonneg hz₀,abs_of_nonneg hn₀.le] at *
    refine ((add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hzs hν) ha (by positivity) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ |μ|/2)) hb
        (abs_nonneg _) (by positivity))).trans_eq ?_).trans hfinal
    ring

/-- The integrated linear-field identity for a meridional velocity with
cylindrical divergence zero. The boundary terms and the outer flux vanish. -/
theorem meridional_linear_virial {a b f : Plane → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hdiv : ∀ x ∈ Upper, x.1*meridionalDr a x+a x+x.1*meridionalDz b x = 0)
    (hcurl : ∀ x ∈ Upper, f x = meridionalDr b x-meridionalDz a x)
    (hb₀ : ∀ r > 0, b (r,0) = 0) {C N : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hdecay : ∀ x, N ≤ ‖x‖ → ‖a x‖ ≤ C/(‖x‖^4) ∧ ‖b x‖ ≤ C/(‖x‖^4))
    (ν μ : ℝ) (hi : IntegrableOn (fun x => f x*(x.1*(μ*x.2*a x-ν*x.1*b x))) Upper) :
    (∫ x in Upper, f x*(x.1*(μ*x.2*a x-ν*x.1*b x))) =
      (μ/2)*(∫ x in Upper, x.1*a x^2)+((2*ν-μ)/2)*(∫ x in Upper, x.1*b x^2) := by
  let F := linearVirialFluxR ν μ a b
  let G := linearVirialFluxZ ν μ a b
  let H := fun x => f x*(x.1*(μ*x.2*a x-ν*x.1*b x)) -
    ((μ/2)*(x.1*a x^2)+((2*ν-μ)/2)*(x.1*b x^2))
  have hF : ContDiff ℝ 1 F := by unfold F linearVirialFluxR; fun_prop
  have hG : ContDiff ℝ 1 G := by unfold G linearVirialFluxZ; fun_prop
  have hia := (integrable_meridional_kinetic ha.continuous hN (fun x hx => (hdecay x hx).1)).integrableOn (s := Upper)
  have hib := (integrable_meridional_kinetic hb.continuous hN (fun x hx => (hdecay x hx).2)).integrableOn (s := Upper)
  have henergy : IntegrableOn (fun x : Plane => (μ/2)*(x.1*a x^2)+((2*ν-μ)/2)*(x.1*b x^2)) Upper :=
    (hia.const_mul (μ/2)).add (hib.const_mul ((2*ν-μ)/2))
  have hH : IntegrableOn H Upper := hi.sub henergy
  have hpoint (x : Plane) (hx : x ∈ Upper) : H x = meridionalDr F x+meridionalDz G x := by
    rw [show H x = f x*(x.1*(μ*x.2*a x-ν*x.1*b x)) - x.1*(μ*a x^2+(2*ν-μ)*b x^2)/2 by
      dsimp [H]; ring, hcurl x hx]
    exact linear_virial_flux_pointwise ha hb ν μ (hdiv x hx)
  have hF₀ (z : ℝ) (_ : 0 < z) : F (0,z) = 0 := by simp [F,linearVirialFluxR]
  have hG₀ (r : ℝ) (hr : 0 < r) : G (r,0) = 0 := by simp [G,linearVirialFluxZ,hb₀ r hr]
  have h := integral_meridional_flux_zero hF hG hH hpoint hF₀ hG₀
    (fun n hn z hz => linear_virial_flux_bound hC hN hdecay ν μ hn hz)
  unfold H at h
  rw [integral_sub hi henergy, integral_add (hia.const_mul _) (hib.const_mul _),
    integral_const_mul,integral_const_mul] at h
  exact sub_eq_zero.mp h

end
end EulerBlowup
