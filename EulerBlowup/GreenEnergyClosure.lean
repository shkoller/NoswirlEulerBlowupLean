import EulerBlowup.GreenStageVariation
import EulerBlowup.GreenFinerApplication
import EulerBlowup.GreenInteriorEnergy
import EulerBlowup.GreenVirialApplication

/-! Integrating the Green variation using the logarithm of the partial clock. -/
namespace EulerBlowup
open Set MeasureTheory MeasureTheory.Measure Real Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem green_energy_of_clock_slope {n : ℕ} {W : ℕ → ℝ → ℝ} {E V : ℝ → ℝ}
    {b s B L T : ℝ} (hs : s∈Icc 0 b) (hB : 0<B) (hL : 0<L) (hT : 0<T) (hb : b≤T)
    (hw : ∀ i<n, ContinuousOn (W i) (Icc 0 b)) (h0 : E 0 ≤ 80*B)
    (hn : ∀ t∈Icc 0 b, 0≤E t)
    (hc : ContinuousOn E (Icc 0 b)) (hd : ∀ t∈Ioo 0 b, HasDerivAt E (V t) t)
    (hclock : -log (ringClock W n s) ≤ L)
    (hV : ∀ t∈Ioo 0 b, V t ≤ ((178200/(4000*sqrt L)^2)*(-(∑ i∈Finset.range n,W i t)/2)
      + 102*exp (-103)/T)*(E t+B)) : E s < 600*B := by
  let c := 178200/(4000*sqrt L)^2
  let d := 102*exp (-103)/T
  let J := ringClock W n
  let g := fun t => log (E t+B)+c*log (J t)-d*t
  have hp (t) (h : t∈Icc 0 b) : 0<E t+B := add_pos_of_nonneg_of_pos (hn t h) hB
  have hj : ContinuousOn J (Icc 0 b) := ringClock_continuousOn_slab hw
  have hg : ContinuousOn g (Icc 0 b) := (((hc.add continuousOn_const).log (fun t h => (hp t h).ne')).add
    (continuousOn_const.mul (hj.log (fun t _ => (ringClock_pos ..).ne')))).sub (continuousOn_const.mul continuous_id.continuousOn)
  have hdiff (t) (h : t∈Ioo 0 b) : HasDerivAt g (V t/(E t+B)+c*((∑ i∈Finset.range n,W i t)/2)-d) t := by
    have H := ringClock_hasDerivAt (fun i hi => (hw i hi).mono Ico_subset_Icc_self) h
    have hh := H.log (ringClock_pos ..).ne'
    rw [mul_div_cancel_left₀ _ (ringClock_pos ..).ne'] at hh
    simpa only [mul_one] using ((((hd t h).add_const B).log (hp t (Ioo_subset_Icc_self h)).ne').add
      (hh.const_mul c)).sub ((hasDerivAt_id t).const_mul d)
  have hg' : AntitoneOn g (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg
    · rw [interior_Icc];exact fun t ht => (hdiff t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc];intro t ht;rw [(hdiff t ht).deriv]
      have H := (div_le_iff₀ (hp t (Ioo_subset_Icc_self ht))).mpr (hV t ht)
      dsimp only [c,d];linarith only [H]
  have hzero : (0:ℝ)∈Icc 0 b := ⟨le_rfl,hs.1.trans hs.2⟩
  have H := hg' hzero hs hs.1
  dsimp only [g,J] at H
  rw [ringClock_initial,log_one,mul_zero,mul_zero,add_zero,sub_zero] at H
  have hC : (4000*sqrt L)^2=16000000*L := by rw [mul_pow,sq_sqrt hL.le];norm_num
  have hcl : 0≤c := by dsimp [c];positivity
  have hcoef : c*L=0.0111375 := by dsimp [c];rw [hC];field_simp;ring
  have hdt : d*T=102*exp (-103) := by dsimp [d];field_simp
  have hd₀ : 0≤d := by dsimp [d];positivity
  have he : exp (-103:ℝ)<0.001 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    exact lt_of_lt_of_le (by norm_num : (0.001:ℝ)⁻¹ < 1+103+103^2/2)
      (by nlinarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤103)])
  have hlog : log (E s+B) < 1+log (E 0+B) := by
    linarith only [H,mul_le_mul_of_nonneg_left hclock hcl,hcoef,hdt,
      mul_le_mul_of_nonneg_left (hs.2.trans hb) hd₀,he]
  have h := exp_lt_exp.mpr hlog
  rw [exp_add,exp_log (hp s hs),exp_log (hp 0 hzero)] at h
  linarith only [h,mul_le_mul_of_nonneg_right exp_one_lt_three.le (hp 0 hzero).le,h0,hB]

/-- The singular diagonal has zero product mass, so positivity of G off the
diagonal gives positivity of the actual Green integral of the vortex ring. -/
theorem ringGreenEnergy_nonneg {α s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} (hi : Function.Injective (φ · s))
    (hpos : ∀ Y∈upperRing α χ n, 0<(φ Y s).1 ∧ 0<(φ Y s).2) :
    0 ≤ ringGreenEnergy (ringMeasure α χ n) φ s := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  have hm := ringMeasure_ae_mem_upperRing α χ n
  have H : ∀ᵐ P : Plane × Plane ∂μ.prod μ, 0≤meridionalGreen (φ P.1 s) (φ P.2 s) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,Measure.quasiMeasurePreserving_snd.ae hm,ae_label_pair_ne hC] with P hY hZ hne
    exact (meridionalGreen_pos (hpos _ hY).1 (hpos _ hY).2 (hpos _ hZ).1 (hpos _ hZ).2 (fun h => hne (hi h))).le
  exact mul_nonneg (by positivity) (integral_nonneg_of_ae ((ae_ae_of_ae_prod H).mono (fun _ hh => integral_nonneg_of_ae hh)))
end
end EulerBlowup
