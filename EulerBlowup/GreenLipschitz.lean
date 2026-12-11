import EulerBlowup.GreenPairEvolution
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The two-endpoint directional derivative of the positive Green function.
Moving both endpoints for a short time multiplies the numerator by at most
(1+tL)^6 and the inverse power of the denominator by at most (1−tL)⁻⁵. -/
namespace EulerBlowup
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

private def orbitPoint (b : Bool) (θ : ℝ) (y : Plane) : Space :=
  WithLp.toLp 2 ![y.1*cos θ,y.1*sin θ,if b then -y.2 else y.2]

private theorem orbit_dist (b : Bool) (θ : ℝ) (x y : Plane) :
    verticalPairDenominator b x y θ = ‖meridionalEmbedding x-orbitPoint b θ y‖^2 := by
  have he : meridionalEmbedding x = WithLp.toLp 2 ![x.1,0,x.2] := by
    ext i;fin_cases i <;> simp [meridionalEmbedding,PiLp.add_apply,PiLp.smul_apply]
  rw [he]
  cases b <;> simp [orbitPoint,verticalPairDenominator,verticalPairHorizontal,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply] <;>
    linear_combination -y.1^2 * Real.sin_sq_add_cos_sq θ

private theorem orbit_move (b : Bool) (θ t : ℝ) (y w : Plane) :
    orbitPoint b θ (y+t • w) = orbitPoint b θ y + t • orbitPoint b θ w := by
  ext i;fin_cases i <;> cases b <;>
    simp [orbitPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

private theorem denominator_move {x y v w : Plane} {L t : ℝ} (ht : 0≤t) (hm : 0<1-t*L)
    (hd : ∀ b θ, ‖meridionalEmbedding v-orbitPoint b θ w‖ ≤
      L*‖meridionalEmbedding x-orbitPoint b θ y‖) (θ : ℝ) {τ : ℝ} (hτ : τ∈Icc 0 1) :
    (1-t*L)^2*greenDenominator x y θ τ ≤ greenDenominator (x+t • v) (y+t • w) θ τ := by
  have hb (b : Bool) : (1-t*L)^2*verticalPairDenominator b x y θ ≤
      verticalPairDenominator b (x+t • v) (y+t • w) θ := by
    rw [orbit_dist,orbit_dist,map_add,map_smul,orbit_move]
    set X := meridionalEmbedding x-orbitPoint b θ y
    set V := meridionalEmbedding v-orbitPoint b θ w
    rw [show meridionalEmbedding x+t • meridionalEmbedding v-(orbitPoint b θ y+t • orbitPoint b θ w) = X+t • V by dsimp [X,V];rw [smul_sub];abel]
    have H := norm_sub_norm_le X (-(t • V))
    rw [sub_neg_eq_add,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at H
    have hl := mul_le_mul_of_nonneg_left (hd b θ) ht
    have hd' : (1-t*L)*‖X‖ ≤ ‖X+t • V‖ := by change t*‖V‖≤t*(L*‖X‖) at hl;linarith only [H,hl]
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _)) hd' 2
  have he (a b : Plane) : greenDenominator a b θ τ =
      (1-τ)*verticalPairDenominator false a b θ+τ*verticalPairDenominator true a b θ := by
    rw [greenDenominator,verticalPairDenominator_reflected];ring
  rw [he,he]
  nlinarith only [mul_le_mul_of_nonneg_left (hb false) (sub_nonneg.mpr hτ.2),
    mul_le_mul_of_nonneg_left (hb true) hτ.1]

private theorem green_compare {x y X Y : Plane} {m M : ℝ}
    (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hxy : x≠y)
    (hX : 0<X.1 ∧ 0<X.2) (hY : 0<Y.1 ∧ 0<Y.2) (hXY : X≠Y)
    (hm : 0<m) (hM : 0≤M)
    (hc : X.1≤M*x.1 ∧ X.2≤M*x.2 ∧ Y.1≤M*y.1 ∧ Y.2≤M*y.2)
    (hD : ∀ θ τ, τ∈Icc 0 1 → m^2*greenDenominator x y θ τ ≤ greenDenominator X Y θ τ) :
    meridionalGreen X Y ≤ M^6/m^5*meridionalGreen x y := by
  let p : ℝ := -(5/2:ℝ)
  have hA : (3/π)*X.1^2*Y.1^2*X.2*Y.2 ≤ M^6*((3/π)*x.1^2*y.1^2*x.2*y.2) := by
    calc
      _ ≤ (3/π)*(M*x.1)^2*(M*y.1)^2*(M*x.2)*(M*y.2) := by
        have hx0 := hX.1.le
        have hz0 := hX.2.le
        have hy0 := hY.1.le
        have hw0 := hY.2.le
        rcases hc with ⟨h₁,h₂,h₃,h₄⟩
        gcongr
        positivity [hx.2, Real.pi_pos]
      _ = _ := by ring
  have hI : greenPowerIntegral p X Y ≤ (m^5)⁻¹*greenPowerIntegral p x y := by
    rw [greenPowerIntegral_eq_setIntegral _ hX.1.le hX.2.le hY.1.le hY.2.le hXY,
      greenPowerIntegral_eq_setIntegral _ hx.1.le hx.2.le hy.1.le hy.2.le hxy,←integral_const_mul]
    apply integral_mono_ae (integrableOn_greenPower _ hX.1.le hX.2.le hY.1.le hY.2.le hXY)
      ((integrableOn_greenPower _ hx.1.le hx.2.le hy.1.le hy.2.le hxy).const_mul _)
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet greenAngularHeight)] with a ha
    have hB := (sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hxy))).trans_le
      (greenDenominator_ge_distance_sq hx.1.le hx.2.le hy.1.le hy.2.le a.1 ha.2.1)
    have H := rpow_le_rpow_of_nonpos (mul_pos (sq_pos_of_pos hm) hB) (hD a.1 a.2 ha.2)
      (show p≤0 by norm_num [p])
    have hpow : (m^2:ℝ)^p = (m^5)⁻¹ := by
      rw [←rpow_natCast_mul hm.le];norm_num [p,Real.rpow_neg hm.le]
    rw [mul_rpow (sq_nonneg _) hB.le,hpow] at H
    calc
      _ ≤ sin a.1^2*((m^5)⁻¹*greenDenominator x y a.1 a.2^p) :=
        mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = _ := by ring
  rw [meridionalGreen_eq_positive_integral hX.1 hX.2 hY.1 hY.2 hXY,
    meridionalGreen_eq_positive_integral hx.1 hx.2 hy.1 hy.2 hxy]
  change _*greenPowerIntegral p X Y ≤ _*(_*greenPowerIntegral p x y)
  calc
    _ ≤ (M^6*((3/π)*x.1^2*y.1^2*x.2*y.2))*((m^5)⁻¹*greenPowerIntegral p x y) :=
      mul_le_mul hA hI (greenPowerIntegral_nonneg _ hX.1.le hX.2.le hY.1.le hY.2.le hXY)
        (by have := hx.2;have := hy.2;positivity)
    _ = _ := by rw [div_eq_mul_inv];ring

private theorem green_upper_slope {x y v w : Plane} {L : ℝ} (hL : 0≤L)
    (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hxy : x≠y)
    (hc : |v.1|≤L*x.1 ∧ |v.2|≤L*x.2 ∧ |w.1|≤L*y.1 ∧ |w.2|≤L*y.2)
    (hd : ∀ b θ, ‖meridionalEmbedding v-orbitPoint b θ w‖ ≤
      L*‖meridionalEmbedding x-orbitPoint b θ y‖) :
    greenSpatialD x y v + greenSpatialD y x w ≤ 11*L*meridionalGreen x y := by
  let X := fun t : ℝ => x+t • v
  let Y := fun t : ℝ => y+t • w
  let g := fun t => meridionalGreen (X t) (Y t)
  let f := fun t : ℝ => (1+t*L)^6/(1-t*L)^5*meridionalGreen x y
  have hX : HasDerivAt X v 0 := by
    simpa [X] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have hY : HasDerivAt Y w 0 := by
    simpa [Y] using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add y)
  have hg : HasDerivAt g (greenSpatialD x y v +greenSpatialD y x w) 0 := by
    have H := meridionalGreen_hasFDerivAt_pair hx hy hxy
    have HH : (X 0,Y 0)=(x,y) := by simp [X,Y]
    rw [←HH] at H
    simpa [g,X,Y] using H.comp_hasDerivAt 0 (hX.prodMk hY)
  have hf : HasDerivAt f (11*L*meridionalGreen x y) 0 := by
    have ha := (hasDerivAt_id (0:ℝ)).mul_const L
    have H := ((((ha.const_add 1).pow 6).div ((ha.const_sub 1).pow 5) (by norm_num)).mul_const (meridionalGreen x y))
    convert H using 1
    simp
    ring_nf
    simp
  apply le_of_tendsto_of_tendsto hg.tendsto_slope_zero_right hf.tendsto_slope_zero_right
  have hm : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t*L<1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)
  have hne : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), X t ≠ Y t :=
    (ContinuousAt.ne_iff_eventually_ne hX.continuousAt hY.continuousAt).mp (by simpa [X,Y] using hxy)
  filter_upwards [nhdsWithin_le_nhds hm,nhdsWithin_le_nhds hne,self_mem_nhdsWithin] with t ht hxy' (ht₀ : 0<t)
  have hcoord {a b : ℝ} (ha : 0<a) (hb : |b|≤L*a) :
      0<a+t*b ∧ a+t*b≤(1+t*L)*a := by
    have hn := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht₀.le
    have hp := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 ht₀.le
    constructor <;> nlinarith only [hn,hp,mul_pos (sub_pos.mpr ht) ha]
  have a := hcoord hx.1 hc.1
  have b := hcoord hx.2 hc.2.1
  have c := hcoord hy.1 hc.2.2.1
  have d := hcoord hy.2 hc.2.2.2
  have HH : g t ≤ f t := green_compare hx hy hxy ⟨a.1,b.1⟩ ⟨c.1,d.1⟩ hxy'
    (sub_pos.mpr ht) (by positivity) ⟨a.2,b.2,c.2,d.2⟩
    (fun θ τ hτ => denominator_move ht₀.le (sub_pos.mpr ht) hd θ hτ)
  have hz : g 0=f 0 := by simp [g,f,X,Y]
  simp only [zero_add,smul_eq_mul,hz]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right HH _) (inv_nonneg.mpr ht₀.le)

/-- A common Lipschitz bound for the two velocities and the reflected velocities
controls the directional derivative at both endpoints by 11 times the Green function. -/
theorem green_pair_lipschitz {x y v w : Plane} {L : ℝ} (hL : 0≤L)
    (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hxy : x≠y)
    (hc : |v.1|≤L*x.1 ∧ |v.2|≤L*x.2 ∧ |w.1|≤L*y.1 ∧ |w.2|≤L*y.2)
    (hd : ∀ b θ, verticalPairDenominator b v w θ ≤ L^2*verticalPairDenominator b x y θ) :
    |greenSpatialD x y v +greenSpatialD y x w| ≤ 11*L*meridionalGreen x y := by
  have hh (b θ) : ‖meridionalEmbedding v-orbitPoint b θ w‖ ≤ L*‖meridionalEmbedding x-orbitPoint b θ y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
    simpa only [orbit_dist,mul_pow] using hd b θ
  have hu := green_upper_slope hL hx hy hxy hc hh
  have hn : ∀ b θ, ‖meridionalEmbedding (-v)-orbitPoint b θ (-w)‖ ≤ L*‖meridionalEmbedding x-orbitPoint b θ y‖ := by
    intro b θ
    have ho : orbitPoint b θ (-w) = -orbitPoint b θ w := by
      ext i;fin_cases i <;> cases b <;> simp [orbitPoint,PiLp.neg_apply]
    simpa only [map_neg,ho,neg_sub_neg, norm_sub_rev (orbitPoint b θ w)] using hh b θ
  have hl := green_upper_slope (v := -v) (w := -w) hL hx hy hxy (by simpa using hc) hn
  simp only [map_neg] at hl
  exact abs_le.mpr ⟨by linarith,hu⟩

/-- For positive endpoints it suffices to control their direct meridional
velocity difference. The axial bounds control the additional 4v_z w_z upon
reflection, and the radial bounds control 2v_r w_r(1−cos θ) upon rotation. -/
theorem green_pair_lipschitz_meridional {x y v w : Plane} {L : ℝ} (hL : 0≤L)
    (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hxy : x≠y)
    (hc : |v.1|≤L*x.1 ∧ |v.2|≤L*x.2 ∧ |w.1|≤L*y.1 ∧ |w.2|≤L*y.2)
    (hd : meridionalRadius (v-w) ≤ L*meridionalRadius (x-y)) :
    |greenSpatialD x y v +greenSpatialD y x w| ≤ 11*L*meridionalGreen x y := by
  apply green_pair_lipschitz hL hx hy hxy hc
  have hprod {a b c d : ℝ} (h₁ : |a|≤L*c) (h₂ : |b|≤L*d) : a*b≤L^2*c*d := by
    calc
      _ ≤ |a*b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ (L*c)*(L*d) := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
      _ = _ := by ring
  have hR := hprod hc.1 hc.2.2.1
  have hZ := hprod hc.2.1 hc.2.2.2
  have H := pow_le_pow_left₀ (show 0≤meridionalRadius (v-w) from norm_nonneg _) hd 2
  rw [mul_pow,meridionalRadius_sq,meridionalRadius_sq] at H
  simp only [Prod.fst_sub,Prod.snd_sub] at H
  intro b θ
  have hθ := mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr (cos_le_one θ))
  cases b <;> simp [verticalPairDenominator,verticalPairHorizontal] <;> nlinarith only [H,hθ,hZ]

/-- The velocity evaluated on the axis has zero radial component, and its
value on the equator has zero axial component. A Lipschitz estimate between
points of the closed quarter disk gives all the endpoint bounds at once. -/
theorem green_directional_derivative_on_ball {V : Plane → Plane} {x y : Plane} {L ρ : ℝ}
    (hL : 0≤L) (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hxy : x≠y)
    (hrx : meridionalRadius x≤ρ) (hry : meridionalRadius y≤ρ)
    (ha : ∀ z, (V (0,z)).1=0) (he : ∀ r, (V (r,0)).2=0)
    (hV : ∀ a b : Plane, 0≤a.1 → 0≤a.2 → 0≤b.1 → 0≤b.2 →
      meridionalRadius a≤ρ → meridionalRadius b≤ρ →
      meridionalRadius (V a-V b) ≤ L*meridionalRadius (a-b)) :
    |greenSpatialD x y (V x) +greenSpatialD y x (V y)| ≤ 11*L*meridionalGreen x y := by
  have haxis (b : Plane) (h : 0<b.1 ∧ 0<b.2) (hb : meridionalRadius b≤ρ) :
      |(V b).1|≤L*b.1 ∧ |(V b).2|≤L*b.2 := by
    have hdist (w : Plane) : |w.1|≤meridionalRadius w ∧ |w.2|≤meridionalRadius w := by
      constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (show 0≤meridionalRadius _ from norm_nonneg _)).mp <;>
        rw [sq_abs,meridionalRadius_sq] <;> nlinarith only [sq_nonneg w.1,sq_nonneg w.2]
    have h1 (r : ℝ) : meridionalRadius (r,0) = |r| := by
      apply (sq_eq_sq₀ (show 0≤meridionalRadius _ from norm_nonneg _) (abs_nonneg _)).mp
      simp [meridionalRadius_sq]
    have h2 (z : ℝ) : meridionalRadius (0,z) = |z| := by
      apply (sq_eq_sq₀ (show 0≤meridionalRadius _ from norm_nonneg _) (abs_nonneg _)).mp
      simp [meridionalRadius_sq]
    have hr := hV b (0,b.2) h.1.le h.2.le le_rfl h.2.le hb (by rw [h2];exact (hdist b).2.trans hb)
    have hz := hV b (b.1,0) h.1.le h.2.le h.1.le le_rfl hb (by rw [h1];exact (hdist b).1.trans hb)
    have r := (hdist (V b-V (0,b.2))).1.trans hr
    have z := (hdist (V b-V (b.1,0))).2.trans hz
    rw [show b-(0,b.2)=(b.1,0) by ext <;> simp,h1,abs_of_pos h.1] at r
    rw [show b-(b.1,0)=(0,b.2) by ext <;> simp,h2,abs_of_pos h.2] at z
    exact ⟨by simpa [ha] using r,by simpa [he] using z⟩
  obtain ⟨xr,xz⟩ := haxis x hx hrx
  obtain ⟨yr,yz⟩ := haxis y hy hry
  exact green_pair_lipschitz_meridional hL hx hy hxy ⟨xr,xz,yr,yz⟩
    (hV x y hx.1.le hx.2.le hy.1.le hy.2.le hrx hry)

end
end EulerBlowup
