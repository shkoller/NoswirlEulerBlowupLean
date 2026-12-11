import EulerBlowup.HolderDisplacement
import EulerBlowup.SchauderQuantitative
import EulerBlowup.BiotSavartRecovery
import EulerBlowup.BiotSavartCurl

/-! The material velocity on the full ball of Hölder displacements. -/
namespace EulerBlowup
open Set Metric MeasureTheory Filter
open scoped NNReal Topology BoundedContinuousFunction
noncomputable section

namespace holderDisplacement

theorem derivative {α : ℝ} (f : holderDisplacement α) (x : Space) :
    fderiv ℝ f.val.1 x = f.val.2.1 x := (f.property.1 x).fderiv

theorem regular {α : ℝ} (f : holderDisplacement α) : ContDiff ℝ 1 (f.val.1 : Space → Space) :=
  contDiff_one_iff_fderiv.mpr ⟨fun x => (f.property.1 x).differentiableAt,
    by simpa only [funext (holderDisplacement.derivative f)] using f.val.2.1.continuous⟩

theorem bounds {α : ℝ} (f : holderDisplacement α) :
    (∀ x, ‖f.val.1 x‖ ≤ ‖f‖ ∧ ‖fderiv ℝ f.val.1 x‖ ≤ ‖f‖) ∧
    ∀ x y, ‖fderiv ℝ f.val.1 x-fderiv ℝ f.val.1 y‖ ≤ ‖f‖*‖x-y‖^α := by
  constructor
  · intro x
    rw [holderDisplacement.derivative f]
    exact ⟨(f.val.1.norm_coe_le_norm x).trans (norm_fst_le f.val),
      (f.val.2.1.norm_coe_le_norm x).trans ((norm_fst_le f.val.2).trans (norm_snd_le f.val))⟩
  · intro x y
    by_cases h : x=y
    · subst y
      simpa only [sub_self,norm_zero] using mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x-x)) α)
    let p := (⟨(x,y),h⟩ : {p : Space × Space // p.1 ≠ p.2})
    rw [holderDisplacement.derivative f,holderDisplacement.derivative f,show f.val.2.1 x - f.val.2.1 y = _ from f.property.2 p,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((f.val.2.2.norm_coe_le_norm p).trans
      ((norm_snd_le f.val.2).trans (norm_snd_le f.val))) (Real.rpow_nonneg (norm_nonneg _) _)

theorem norm_le_of_bounds {α M : ℝ} (f : holderDisplacement α) (hM : 0≤M)
    (size : ∀ x, ‖f.val.1 x‖≤M ∧ ‖fderiv ℝ f.val.1 x‖≤M)
    (hold : ∀ x y, ‖fderiv ℝ f.val.1 x-fderiv ℝ f.val.1 y‖≤M*‖x-y‖^α) : ‖f‖≤M := by
  change max ‖f.val.1‖ (max ‖f.val.2.1‖ ‖f.val.2.2‖) ≤ M
  refine max_le ((BoundedContinuousFunction.norm_le hM).mpr (fun x => (size x).1))
    (max_le ((BoundedContinuousFunction.norm_le hM).mpr (fun x => (derivative f x) ▸ (size x).2))
      ((BoundedContinuousFunction.norm_le hM).mpr (fun p => ?_)))
  have pos := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr p.property)) α
  have e := hold p.val.1 p.val.2
  rw [derivative f,derivative f,f.property.2 p,norm_smul,Real.norm_eq_abs,abs_of_pos pos,mul_comm M] at e
  exact (mul_le_mul_iff_right₀ pos).mp e

end holderDisplacement

/-- The global inverse exists throughout the ball, before solving the ODE. -/
def picardTrialMap {α : ℝ} (f : holderDisplacement α) (x : Space) : Space := x + f.val.1 x

def picardMaterialVelocity {α : ℝ} (ω : Space → Space) (f : holderDisplacement α) (x : Space) : Space :=
  (4*Real.pi)⁻¹ • ∫ y, picardBiotIntegrand ω f.val.1 x y

theorem picard_trial_inverse {α : ℝ} (f : holderDisplacement α) (small : ‖f‖ ≤ 1/8) :
    ∃ A : Space → Space, Function.LeftInverse A (picardTrialMap f) ∧
      Function.RightInverse A (picardTrialMap f) ∧ LipschitzWith 2 A ∧ ContDiff ℝ 1 A := by
  let Φ := picardTrialMap f
  have df := (holderDisplacement.regular f).differentiable one_ne_zero
  have lip : LipschitzWith (1/2) (f.val.1 : Space → Space) :=
    lipschitzWith_of_nnnorm_fderiv_le df (fun x => by
      change ‖fderiv ℝ f.val.1 x‖ ≤ (1:ℝ)/2
      linarith [((holderDisplacement.bounds f).1 x).2])
  have bij := picard_trial_bijective (by norm_num : (1/2:ℝ≥0)<1) lip
  let e : Space ≃ Space := Equiv.ofBijective Φ bij
  have ilip : LipschitzWith 2 (e.symm : Space → Space) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let a := e.symm x
    let b := e.symm y
    have eq : a-b = (x-y)-(f.val.1 a-f.val.1 b) := by
      rw [←e.apply_symm_apply x,←e.apply_symm_apply y]
      change a-b = ((a+f.val.1 a)-(b+f.val.1 b))-(f.val.1 a-f.val.1 b)
      abel
    have h := norm_sub_le (x-y) (f.val.1 a-f.val.1 b)
    rw [←eq] at h
    have est := lip.norm_sub_le a b
    change ‖f.val.1 a-f.val.1 b‖ ≤ (1/2:ℝ)*‖a-b‖ at est
    simp only [dist_eq_norm, NNReal.coe_ofNat]
    change ‖a-b‖ ≤ 2*‖x-y‖
    linarith
  have smooth : ContDiff ℝ 1 Φ := contDiff_id.add (holderDisplacement.regular f)
  let home : Space ≃ₜ Space := ⟨e,smooth.continuous,ilip.continuous⟩
  let L := fun x => ContinuousLinearMap.id ℝ Space + fderiv ℝ f.val.1 x
  have linbij x : Function.Bijective (L x) := by
    have sml : ‖fderiv ℝ f.val.1 x‖₊ < 1 := by
      change ‖fderiv ℝ f.val.1 x‖ < 1
      linarith [((holderDisplacement.bounds f).1 x).2]
    exact picard_trial_bijective sml (fderiv ℝ f.val.1 x).lipschitz
  let D := fun x => ContinuousLinearEquiv.ofBijective (L x)
    (LinearMap.ker_eq_bot_of_injective (linbij x).1) (LinearMap.range_eq_top.mpr (linbij x).2)
  have deriv x : HasFDerivAt (home : Space → Space) (D x : Space →L[ℝ] Space) x :=
    (hasFDerivAt_id x).add (df x).hasFDerivAt
  exact ⟨e.symm,e.symm_apply_apply,e.apply_symm_apply,ilip,home.contDiff_symm deriv smooth⟩

private abbrev LinearVelocity := Space →L[ℝ] Space

def picardVorticityMatrix (B : LinearVelocity) : LinearVelocity :=
  (LinearMap.det (ContinuousLinearMap.id ℝ Space+B).toLinearMap)⁻¹ • (ContinuousLinearMap.id ℝ Space+B)

private theorem picardVorticityMatrix_estimates :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ B ∈ closedBall (0 : LinearVelocity) (1/2), ‖picardVorticityMatrix B‖ ≤ c ∧
      ∀ A ∈ closedBall (0 : LinearVelocity) (1/2), ‖picardVorticityMatrix B-picardVorticityMatrix A‖ ≤ c*‖B-A‖ := by
  obtain ⟨K,hK⟩ := picard_jacobian_multiplier_lipschitz
  have variation (A B : LinearVelocity) (a : A ∈ closedBall 0 (1/2)) (b : B ∈ closedBall 0 (1/2)) :
      ‖picardVorticityMatrix A-picardVorticityMatrix B‖ ≤ K*‖A-B‖ := by
    simpa only [picardVorticityMatrix,sub_sub_sub_cancel_right] using hK.norm_sub_le a b
  refine ⟨1+K,by linarith [K.coe_nonneg],fun B hb => ⟨?_, fun A ha => ?_⟩⟩
  · have e := variation B 0 hb (mem_closedBall_self (by norm_num))
    have bn : ‖B‖ ≤ 1/2 := by simpa using hb
    have at0 : picardVorticityMatrix 0 = ContinuousLinearMap.id ℝ Space := by simp [picardVorticityMatrix]
    rw [sub_zero] at e
    calc
      _ ≤ ‖picardVorticityMatrix B-picardVorticityMatrix 0‖+‖picardVorticityMatrix 0‖ := norm_le_norm_sub_add ..
      _ ≤ K*‖B‖+1 := add_le_add e (at0.symm ▸ ContinuousLinearMap.norm_id_le)
      _ ≤ 1+K := by linarith [mul_le_of_le_one_right K.coe_nonneg (bn.trans (by norm_num : (1:ℝ)/2≤1))]
  · exact (variation B A hb ha).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem picard_holder_comp_lipschitz {E : Type*} [NormedAddCommGroup E]
    {f : Space → E} {A : Space → Space} {α H : ℝ} (hp : 0≤α) (hH : 0≤H)
    (h : ∀ x y, ‖f x-f y‖ ≤ H*‖x-y‖^α) {L : ℝ≥0} (lip : LipschitzWith L A) (x y : Space) :
    ‖f (A x)-f (A y)‖ ≤ (H*(L:ℝ)^α)*‖x-y‖^α := by
  calc
    _ ≤ H*‖A x-A y‖^α := h _ _
    _ ≤ H*((L:ℝ)*‖x-y‖)^α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (lip.norm_sub_le x y) hp) hH
    _ = _ := by rw [Real.mul_rpow L.coe_nonneg (norm_nonneg _), mul_assoc]

/-- The compact vorticity reconstructed at a trial map. The same constant
works for every displacement on the ball. -/
theorem picard_trial_vorticity_bounds {α S H : ℝ} (hp : 0<α) (hH : 0≤H) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (ω : Space → Space), Continuous ω → tsupport ω ⊆ closedBall 0 S →
      (∀ x, ‖ω x‖≤H) → (∀ x y, ‖ω x-ω y‖≤H*‖x-y‖^α) → ∀ f : holderDisplacement α, ‖f‖≤1/8 →
      ∃ Ω : Space → Space, Continuous Ω ∧ tsupport Ω ⊆ closedBall 0 (S+1) ∧
        (∀ x, ‖Ω x‖≤N) ∧ (∀ x y, ‖Ω x-Ω y‖≤N*‖x-y‖^α) ∧
        ∀ x, Ω (picardTrialMap f x) = picardVorticityMatrix (fderiv ℝ f.val.1 x) (ω x) := by
  obtain ⟨c,hc₁,mat⟩ := picardVorticityMatrix_estimates
  have hc₀ : 0≤c := by linarith
  let N := c*H+(2*c*H)*(2:ℝ)^α
  have hN : 0≤N := by dsimp [N]; positivity
  refine ⟨N,hN,fun ω hc supp size hold f sml => ?_⟩
  obtain ⟨A,left,right,lip,_⟩ := picard_trial_inverse f sml
  let B := fun x => fderiv ℝ f.val.1 x
  let m := fun x => picardVorticityMatrix (B x)
  let v := fun x => m x (ω x)
  have small x : B x ∈ closedBall 0 (1/2) := by
    rw [mem_closedBall,dist_zero_right]
    exact ((holderDisplacement.bounds f).1 x).2.trans (sml.trans (by norm_num))
  have vmax x : ‖v x‖ ≤ c*H := ((m x).le_opNorm _).trans
    (mul_le_mul (mat _ (small x)).1 (size x) (norm_nonneg _) hc₀)
  have vholder x y : ‖v x-v y‖ ≤ (2*c*H)*‖x-y‖^α := by
    have scale := Real.rpow_nonneg (norm_nonneg (x-y)) α
    have bdiff : ‖B x-B y‖ ≤ ‖x-y‖^α := ((holderDisplacement.bounds f).2 x y).trans
      (by simpa using mul_le_mul_of_nonneg_right (sml.trans (by norm_num : (1:ℝ)/8≤1)) scale)
    have diff := ((mat _ (small x)).2 _ (small y)).trans (mul_le_mul_of_nonneg_left bdiff hc₀)
    have split : v x-v y = m x (ω x-ω y)+(m x-m y) (ω y) := by
      simp only [v,map_sub,ContinuousLinearMap.sub_apply]; abel
    rw [split]
    refine (norm_add_le ..).trans ((add_le_add (((m x).le_opNorm _).trans
      (mul_le_mul (mat _ (small x)).1 (hold x y) (norm_nonneg _) hc₀))
      (((m x-m y).le_opNorm _).trans (mul_le_mul diff (size y) (norm_nonneg _) (mul_nonneg hc₀ scale)))).trans_eq ?_)
    ring
  have vc : Continuous v := by
    have dc := (holderDisplacement.regular f).continuous_fderiv one_ne_zero
    have pos x := picard_trial_det_pos (B := B x) (by
      exact ((holderDisplacement.bounds f).1 x).2.trans_lt (sml.trans_lt (by norm_num)))
    have cont : Continuous (fun x => ContinuousLinearMap.id ℝ Space+B x) := continuous_const.add dc
    exact (((ContinuousLinearMap.continuous_det.comp cont).inv₀ (fun x => (pos x).ne')).smul
      cont).clm_apply hc
  refine ⟨v ∘ A,vc.comp lip.continuous,?_,fun x => (vmax (A x)).trans ?_,fun x y => ?_,fun x => ?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    have nz : ω (A x) ≠ 0 := by
      intro hz; exact hx (by simp [Function.comp_apply,v,hz])
    have ha : ‖A x‖ ≤ S := by simpa using supp (subset_tsupport ω nz)
    have ex := right x
    change A x + f.val.1 (A x) = x at ex
    rw [mem_closedBall,dist_zero_right,←ex]
    exact (norm_add_le ..).trans (add_le_add ha (((holderDisplacement.bounds f).1 _).1.trans (sml.trans (by norm_num))))
  · exact le_add_of_nonneg_right (by positivity)
  · exact (picard_holder_comp_lipschitz hp.le (by positivity) vholder lip x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hc₀ hH)) (Real.rpow_nonneg (norm_nonneg _) _))
  · simp only [Function.comp_apply,left x,v,m,B]

/-- Eulerian reconstruction at each trial displacement, with one constant
for the full ball. The two curls need only agree in initial labels. -/
theorem picard_trial_reconstruction {α S H : ℝ} (hp : 0<α) (hu : α<1) (hH : 0≤H) :
    ∃ M : ℝ, 1≤M ∧ ∀ (ω : Space → Space), Continuous ω → tsupport ω ⊆ closedBall 0 S →
      (∀ x, ‖ω x‖≤H) → (∀ x y, ‖ω x-ω y‖ ≤ H*‖x-y‖^α) →
      (∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (ω y)) = 0) →
      ∀ f : holderDisplacement α, ‖f‖≤1/8 →
      ∃ u : Space → Space, ContDiff ℝ 1 u ∧ MemLp u 2 volume ∧
        (∀ x, ‖u x‖≤M ∧ ‖fderiv ℝ u x‖≤M ∧ ‖velocityCurl u x‖≤M) ∧
        (∀ x y, ‖fderiv ℝ u x-fderiv ℝ u y‖≤M*‖x-y‖^α ∧
          ‖velocityCurl u x-velocityCurl u y‖≤M*‖x-y‖^α) ∧
        (∀ x, (fderiv ℝ u x).trace ℝ Space = 0) ∧
        (∀ x, velocityCurl u (picardTrialMap f x) = picardVorticityMatrix (fderiv ℝ f.val.1 x) (ω x)) ∧
        picardMaterialVelocity ω f = u ∘ picardTrialMap f := by
  obtain ⟨N,hN,source⟩ := picard_trial_vorticity_bounds (S := S) hp hH
  obtain ⟨C,hC,est⟩ := biotSavart_uniform_holder_estimates hp hu (S+1)
  let M := max 1 (max (C*(N+N)) N)
  have uM : C*(N+N)≤M := (le_max_left ..).trans (le_max_right ..)
  have wM : N≤M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨M,le_max_left ..,fun ω hc supp size hold div f hf => ?_⟩
  obtain ⟨Ω,co,support,sz,hh,transport⟩ := source ω hc supp size hold f hf
  let u := fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand Ω x y
  obtain ⟨reg,bounds,hder⟩ := est co support hN hN sz hh
  have comp : HasCompactSupport Ω := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) support
  obtain ⟨A,left,right,_,_⟩ := picard_trial_inverse f hf
  have bij := Function.bijective_iff_has_inverse.mpr ⟨A,left,right⟩
  have rf := holderDisplacement.regular f
  have dΦ x : HasFDerivAt (picardTrialMap f)
      (ContinuousLinearMap.id ℝ Space+fderiv ℝ f.val.1 x) x :=
    (hasFDerivAt_id x).add (rf.differentiable one_ne_zero x).hasFDerivAt
  have pos x := picard_trial_det_pos (B := fderiv ℝ f.val.1 x)
    (lt_of_le_of_lt ((holderDisplacement.bounds f).1 x).2 (hf.trans_lt (by norm_num)))
  have sol : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (Ω y)) = 0 :=
    fun _ h => picard_pushforward_divergence (Φ := picardTrialMap f) (contDiff_id.add rf) bij
      (fun x => (dΦ x).fderiv.symm ▸ pos x)
      (fun x => by rw [(dΦ x).fderiv]; exact transport x) div h
  change ContDiff ℝ 1 u at reg
  have curl := velocityCurl_biotSavart_of_solenoidal co comp sol reg
  change velocityCurl u = Ω at curl
  have asCurl : velocityCurl (newtonPotential Ω) = u := funext (velocityCurl_newtonPotential co comp)
  refine ⟨u,reg,biotSavart_memLp_two co comp,fun x => ⟨((bounds x).1).trans uM,
    ((bounds x).2).trans uM,curl ▸ (sz x).trans wM⟩,fun x y => ?_,?_,?_,?_⟩
  · rw [curl]
    exact ⟨(hder x y).trans (mul_le_mul_of_nonneg_right uM (Real.rpow_nonneg (norm_nonneg _) _)),
      (hh x y).trans (mul_le_mul_of_nonneg_right wM (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · rw [←asCurl] at reg ⊢
    exact velocityCurl_divergence_free_of_contDiff (newtonPotential_contDiff_one co comp) reg
  · simpa only [curl] using transport
  · funext x
    exact congrArg ((4*Real.pi)⁻¹ • ·) (picard_material_integral_eq_eulerian
      (rf.differentiable one_ne_zero) bij pos transport x)

end
end EulerBlowup
