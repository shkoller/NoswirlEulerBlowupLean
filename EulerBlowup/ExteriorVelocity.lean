import EulerBlowup.ExteriorSymmetry
import EulerBlowup.ExteriorRemainder
import Mathlib.Analysis.Normed.Operator.Banach

/-! The exterior remainder of the reflected Biot–Savart cut in Cartesian coordinates. -/
namespace EulerBlowup
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))
private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem exteriorProfile_hasFDerivAt {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hq : Continuous (azimuthalVorticity q))
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y)
    {x : Space} (hx : ‖x‖ < ρ) :
    HasFDerivAt (exteriorProfile q B) (exteriorProfileD q B x) x :=
  exteriorAverage_hasFDerivAt measurable_exteriorProfileRadius measurable_exteriorProfileVector
    (measurable_exteriorProfileWeight hq) (integrable_exteriorProfileWeight hB hq hρ hrad)
    hρ (exteriorProfile_ae_parameters hB.measurableSet hρ hrad) hx

private theorem exteriorProfile_bounds {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hq₀ : ∀ y ∈ B, 0 ≤ -q y.1 y.2)
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) {a A : ℝ}
    (ha : a < 1) (hA : 40/(1-a)^7 ≤ A) :
    let m := -exteriorStrain q B
    let L := A*m/ρ^2
    0 ≤ m ∧ 0 ≤ L ∧
    (∀ x, ‖x‖ ≤ a*ρ → |exteriorProfile q B x-m| ≤ (L/2)*‖x‖^2) ∧
    (∀ x, ‖x‖ ≤ a*ρ → ‖exteriorProfileD q B x‖ ≤ L*‖x‖) ∧
    ∀ x y, ‖x‖ ≤ a*ρ → ‖y‖ ≤ a*ρ →
      ‖exteriorProfileD q B x-exteriorProfileD q B y‖ ≤ L*‖x-y‖ := by
  let m := -exteriorStrain q B
  let L := A*m/ρ^2
  have hwn := exteriorProfile_ae_weight_nonneg hB.measurableSet hU hq₀
  have hm : 0 ≤ m := by
    change 0 ≤ -exteriorStrain q B
    rw [← exteriorProfile_mass hB.measurableSet hU]
    exact integral_nonneg_of_ae hwn
  have hAa : 0 ≤ A := (by positivity [sub_pos.mpr ha] : 0 ≤ 40/(1-a)^7).trans hA
  have hcoef : m*((40/(1-a)^7)/ρ^2) ≤ L := by
    calc
      _ = (40/(1-a)^7)*m/ρ^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hm) (sq_nonneg _)
  have hhalf : m*((20/(1-a)^7)/ρ^2) ≤ L/2 := by
    linarith only [hcoef,show m*((20/(1-a)^7)/ρ^2) = (m*((40/(1-a)^7)/ρ^2))/2 by ring]
  have hraw {x y : Space} (hx : ‖x‖ ≤ a*ρ) (hy : ‖y‖ ≤ a*ρ) :=
    exteriorAverage_centered_bounds measurable_exteriorProfileRadius measurable_exteriorProfileVector
      (measurable_exteriorProfileWeight hq) (integrable_exteriorProfileWeight hB hq hρ hrad)
      hwn hρ (exteriorProfile_ae_parameters hB.measurableSet hρ hrad)
      (exteriorProfile_first_moment hB hq hρ hrad) ha hx hy
  have hbounds {x y : Space} (hx : ‖x‖ ≤ a*ρ) (hy : ‖y‖ ≤ a*ρ) :
      ‖exteriorProfile q B x-m‖ ≤ m*((20/(1-a)^7)/ρ^2)*‖x‖^2 ∧
      ‖exteriorProfileD q B x‖ ≤ m*((40/(1-a)^7)/ρ^2)*‖x‖ ∧
      ‖exteriorProfileD q B x-exteriorProfileD q B y‖ ≤ m*((40/(1-a)^7)/ρ^2)*‖x-y‖ := by
    simpa only [m,exteriorProfile,exteriorProfileD,exteriorProfile_mass hB.measurableSet hU] using hraw hx hy
  exact ⟨hm,by positivity,fun x hx => (Real.norm_eq_abs _ ▸ (hbounds hx hx).1).trans
      (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)),
    fun x hx => (hbounds hx hx).2.1.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)),
    fun x y hx hy => (hbounds hx hy).2.2.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))⟩

private theorem exterior_reflectedCut_eq_reconstructed_interior {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) {x : Space}
    (hx : ‖x‖ < ρ) (hr : 0 < cylindricalRadius x) (hz : x 2 ≠ 0) :
    reflectedCutVelocity q B x = exteriorReconstructed (exteriorProfile q B) (exteriorProfileD q B) x := by
  let r := cylindricalRadius x
  let y : Plane := (r,|x 2|)
  let Y := meridionalEmbedding y
  let c := x 0/r
  let s := x 1/r
  let t : ℝ := if 0 ≤ x 2 then 1 else -1
  have ht : t^2=1 := by dsimp [t]; split <;> norm_num
  have hz' : t*|x 2| = x 2 := by
    dsimp [t]
    split_ifs with hh
    · rw [abs_of_nonneg hh,one_mul]
    · rw [abs_of_neg (lt_of_not_ge hh)]
      ring
  have hr' : r ≠ 0 := hr.ne'
  have hcs : c^2+s^2=1 := by
    have hsq : r^2 = x 0^2+x 1^2 := Real.sq_sqrt (by positivity)
    dsimp [c,s]
    rw [div_pow,div_pow,← add_div,← hsq,div_self (pow_ne_zero 2 hr')]
  have hY : exteriorOrthogonal c s 1 t Y = x := by
    ext i
    fin_cases i
    · simpa [Y,y,exteriorOrthogonal,meridionalEmbedding,c] using div_mul_cancel₀ (x 0) hr'
    · simpa [Y,y,exteriorOrthogonal,meridionalEmbedding,s] using div_mul_cancel₀ (x 1) hr'
    · simpa [Y,y,exteriorOrthogonal,meridionalEmbedding] using hz'
  have hW := exterior_reflectedCut_orthogonal hB.measurableSet hq hsp ho c s 1 t
    hcs (by norm_num) ht Y
  rw [hY] at hW
  have hR : exteriorOrthogonal 1 0 (-1) 1 Y = Y := by
    ext i
    fin_cases i <;> simp [Y,y,exteriorOrthogonal,meridionalEmbedding]
  have hno := exterior_reflectedCut_orthogonal hB.measurableSet hq hsp ho 1 0 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) Y
  rw [hR] at hno
  have hn : reflectedCutVelocity q B Y 1 = 0 := by
    have h := congrArg (fun w : Space => w 1) hno
    simp [exteriorOrthogonal] at h
    linarith
  have hy : y ∈ Upper := ⟨hr,abs_pos.mpr hz⟩
  have hyr : meridionalRadius y < ρ := by
    have he : meridionalRadius y = ‖x‖ := by
      rw [← exterior_embedding_norm]
      exact norm_exteriorObservation x
    rwa [he]
  obtain ⟨hR,hZ⟩ := exterior_reflectedCut_profile_components hB hU hq hsp ho hρ hrad hy hyr
  change reflectedCutVelocity q B Y 0 = _ at hR
  change reflectedCutVelocity q B Y 2 = _ at hZ
  rw [hW]
  let U := reflectedCutVelocity q B Y
  let P := exteriorProfile q B Y
  let D := exteriorProfileD q B Y
  ext i
  fin_cases i
  · change c*U 0-1*s*U 1 = ((P+|x 2| * D (e 2))/2)*x 0-((2*P+r*D (e 0))/2)*(x 2*0)
    rw [show U 1 = 0 from hn,show U 0 = r/2*(P+|x 2| * D (e 2)) from hR]
    dsimp [c]
    field_simp [hr']; ring
  · change s*U 0+1*c*U 1 = ((P+|x 2| * D (e 2))/2)*x 1-((2*P+r*D (e 0))/2)*(x 2*0)
    rw [show U 1 = 0 from hn,show U 0 = r/2*(P+|x 2| * D (e 2)) from hR]
    dsimp [s]
    field_simp [hr']; ring
  · change t*U 2 = ((P+|x 2| * D (e 2))/2)*0-((2*P+r*D (e 0))/2)*(x 2*1)
    rw [show U 2 = -(|x 2|/2)*(2*P+r*D (e 0)) from hZ]
    linear_combination -(2*P+r*D (e 0))/2*hz'

private theorem exterior_dense_nonzero (i : Fin 3) : Dense {x : Space | x i ≠ 0} := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp : Function.Surjective p := fun v => ⟨EuclideanSpace.single i v, by simp [p]⟩
  exact (dense_compl_singleton (0:ℝ)).preimage (p.isOpenMap hp)

private theorem exterior_reflectedCut_eq_reconstructed {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hq₀ : ∀ y ∈ B, 0 ≤ -q y.1 y.2)
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) :
    EqOn (reflectedCutVelocity q B)
      (exteriorReconstructed (exteriorProfile q B) (exteriorProfileD q B)) (Metric.ball 0 (ρ/2)) := by
  let T := Metric.ball (0:Space) (ρ/2)
  let S := {x : Space | x 0 ≠ 0} ∩ {x : Space | x 2 ≠ 0}
  let F := exteriorReconstructed (exteriorProfile q B) (exteriorProfileD q B)
  let L₀ := exteriorLinear (-exteriorStrain q B)
  let L := (40/(1-(1/2:ℝ))^7)*(-exteriorStrain q B)/ρ^2
  have hΤ (x : Space) (hx : x ∈ T) : ‖x‖ < ρ/2 := by
    simpa only [T,Metric.mem_ball,dist_zero_right] using hx
  obtain ⟨_,hL,hP,hD,hDD⟩ :=
    exteriorProfile_bounds hB hU hq hq₀ hρ hrad (show (1/2:ℝ)<1 by norm_num) le_rfl
  have hPd (x : Space) (hx : ‖x‖ ≤ ρ/2) :=
    exteriorProfile_hasFDerivAt hB hq hρ hrad (hx.trans_lt (half_lt_self hρ))
  have hLip : LipschitzOnWith ⟨6*L*(ρ/2)^2,by positivity⟩ (fun x => F x-L₀ x) T := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => ?_
    have hre := exteriorReconstructed_lipschitz_bound hL (half_pos hρ).le hPd
      (fun z hz => hP z (by rw [one_div,← div_eq_inv_mul]; exact hz))
      (fun z hz => hD z (by rw [one_div,← div_eq_inv_mul]; exact hz))
      (fun z w hz hw => hDD z w (by rw [one_div,← div_eq_inv_mul]; exact hz)
        (by rw [one_div,← div_eq_inv_mul]; exact hw)) (hΤ x hx).le (hΤ y hy).le
    exact hre
  have hFC : ContinuousOn F T := by
    have heF : (fun x => F x-L₀ x)+⇑L₀ = F := by
      funext x
      exact sub_add_cancel (F x) (L₀ x)
    rw [← heF]
    exact hLip.continuousOn.add L₀.continuous.continuousOn
  have hWC := (exterior_reflectedCut_contDiffOn hB hq hsp hrad).continuousOn.mono (fun x hx =>
    show ‖x-0‖ < ρ by rw [sub_zero]; exact (hΤ x hx).trans (half_lt_self hρ))
  have hs : Dense S := (exterior_dense_nonzero 0).inter_of_isOpen_left (exterior_dense_nonzero 2)
    (isOpen_ne_fun (PiLp.continuous_apply 2 _ _) continuous_const)
  have he : EqOn (reflectedCutVelocity q B) F (T∩S) := by
    intro x hx
    have h0 : x 0 ≠ 0 := hx.2.1
    have hr : 0 < cylindricalRadius x := Real.sqrt_pos.2
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
    exact exterior_reflectedCut_eq_reconstructed_interior hB hU hq hsp ho hρ hrad
      ((hΤ x hx.1).trans (half_lt_self hρ)) hr hx.2.2
  exact he.of_subset_closure hWC hFC inter_subset_left (hs.open_subset_closure_inter Metric.isOpen_ball)

/-- The nonlinear part of the actual exterior cut has a uniform
two-point bound on the slightly larger observation ball. -/
theorem exterior_reflectedCut_error_lipschitz {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hq₀ : ∀ y ∈ B, 0 ≤ -q y.1 y.2)
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y)
    {C₀ : ℝ} (hC : 24 ≤ C₀) {x y : Space} (hx : ‖x‖ ≤ 3*ρ/C₀) (hy : ‖y‖ ≤ 3*ρ/C₀) :
    let W := reflectedCutVelocity q B
    let m := -exteriorStrain q B
    let L := exteriorLinear m
    ‖(W x-L x)-(W y-L y)‖ ≤ (5940/C₀^2)*m*‖x-y‖ := by
  let R := 3*ρ/C₀
  let N := 110*(-exteriorStrain q B)/ρ^2
  have hC₀ : 0 < C₀ := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have h8 : R ≤ (1/8:ℝ)*ρ := by
    apply (div_le_iff₀ hC₀).mpr
    nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hC)]
  have hhalf : (1/8:ℝ)*ρ < ρ/2 := by linarith
  have heq := exterior_reflectedCut_eq_reconstructed hB hU hq hsp ho hq₀ hρ hrad
  have heq' (x : Space) (hx : ‖x‖ < ρ/2) := heq
    (show x ∈ Metric.ball (0:Space) (ρ/2) by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  obtain ⟨_,h110,hP110,hD110,hDD110⟩ := exteriorProfile_bounds hB hU hq hq₀ hρ hrad
    (by norm_num : (1/8:ℝ)<1) (by norm_num : 40/(1-(1/8:ℝ))^7 ≤ 110)
  have herr :
      ‖(reflectedCutVelocity q B x-exteriorLinear (-exteriorStrain q B) x)-
        (reflectedCutVelocity q B y-exteriorLinear (-exteriorStrain q B) y)‖ ≤ 6*N*R^2*‖x-y‖ := by
    rw [heq' x ((hx.trans h8).trans_lt hhalf),heq' y ((hy.trans h8).trans_lt hhalf)]
    exact exteriorReconstructed_lipschitz_bound h110 hR.le
      (fun v hv => exteriorProfile_hasFDerivAt hB hq hρ hrad
        (((hv.trans h8).trans_lt hhalf).trans (half_lt_self hρ)))
      (fun v hv => hP110 v (hv.trans h8)) (fun v hv => hD110 v (hv.trans h8))
      (fun v w hv hw => hDD110 v w (hv.trans h8) (hw.trans h8)) hx hy
  refine herr.trans_eq ?_
  dsimp [N,R]
  field_simp [hρ.ne',hC₀.ne']; ring

/-- Four error bounds for a compact reflected exterior cut. -/
theorem exterior_reflectedCut_remainders {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hq₀ : ∀ y ∈ B, 0 ≤ -q y.1 y.2)
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y)
    {C₀ : ℝ} (hC : 24 ≤ C₀) :
    let W := reflectedCutVelocity q B
    let m := -exteriorStrain q B
    let L := exteriorLinear m
    ContDiffOn ℝ ∞ W (Metric.ball 0 ρ) ∧ HasFDerivAt W L 0 ∧ 0 ≤ m ∧
    ∀ x : Space, ‖x‖ ≤ 2*ρ/C₀ →
      ‖W x-L x‖ ≤ (400/C₀^2)*‖x‖*m ∧
      ‖fderiv ℝ W x-L‖ ≤ (8100/C₀^2)*m ∧
      |(W x-L x) 0| ≤ (8100/C₀^2)*|x 0| * m ∧
      |(W x-L x) 2| ≤ (8100/C₀^2)*|x 2| * m := by
  let W := reflectedCutVelocity q B
  let m := -exteriorStrain q B
  let L := exteriorLinear m
  let F := exteriorReconstructed (exteriorProfile q B) (exteriorProfileD q B)
  have hC₀ : 0 < C₀ := by linarith
  have h12 : 2*ρ/C₀ ≤ (1/12:ℝ)*ρ := by
    apply (div_le_iff₀ hC₀).mpr
    nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hC)]
  have h8 : 3*ρ/C₀ ≤ (1/8:ℝ)*ρ := by
    apply (div_le_iff₀ hC₀).mpr
    nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hC)]
  have hhalf : (1/8:ℝ)*ρ < ρ/2 := by linarith
  have hCdiff := exterior_reflectedCut_contDiffOn hB hq hsp hrad
  have heq := exterior_reflectedCut_eq_reconstructed hB hU hq hsp ho hq₀ hρ hrad
  have heq' (x : Space) (hx : ‖x‖ < ρ/2) : W x = F x :=
    heq (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  obtain ⟨hm,h80,hP80,hD80,_⟩ := exteriorProfile_bounds hB hU hq hq₀ hρ hrad
    (by norm_num : (1/12:ℝ)<1) (by norm_num : 40/(1-(1/12:ℝ))^7 ≤ 80)
  let M := 80*m/ρ^2
  have hval (x : Space) (hx : ‖x‖ ≤ (1/12:ℝ)*ρ) :
      ‖W x-L x‖ ≤ (5*M/4)*‖x‖^3 ∧ |(W x-L x) 0| ≤ (3*M/4)*‖x‖^2*|x 0| ∧
      |(W x-L x) 2| ≤ M*‖x‖^2*|x 2| := by
    rw [heq' x (hx.trans_lt (by linarith))]
    exact exteriorReconstructed_value_bound h80 x
      (by simpa only [norm_exteriorObservation] using hP80 _ ((norm_exteriorObservation x).trans_le hx))
      (by simpa only [norm_exteriorObservation] using hD80 _ ((norm_exteriorObservation x).trans_le hx))
  have hzero : W 0 = 0 := by
    have h := (hval 0 (by rw [norm_zero]; positivity)).1
    simpa only [map_zero,sub_zero,norm_zero,zero_pow (by decide : 3 ≠ 0),mul_zero,norm_le_zero_iff] using h
  have hzeroD : HasFDerivAt W L 0 := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    let C := 5*M/4
    let δ := min ((1/12:ℝ)*ρ) (min 1 (ε/(C+1)))
    have hC' : 0 ≤ C := by dsimp [C]; positivity
    have hδ : 0 < δ := lt_min (by positivity) (lt_min one_pos (div_pos hε (by positivity)))
    filter_upwards [Metric.ball_mem_nhds (0:Space) hδ] with x hx
    have hxδ : ‖x‖ < δ := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hx₀ : ‖x‖ ≤ (1/12:ℝ)*ρ := hxδ.le.trans (min_le_left ..)
    have hx₁ : ‖x‖ ≤ 1 := hxδ.le.trans ((min_le_right ..).trans (min_le_left ..))
    have hxε : ‖x‖ ≤ ε/(C+1) := hxδ.le.trans ((min_le_right ..).trans (min_le_right ..))
    have hxε' : (C+1)*‖x‖ ≤ ε := by
      have h := (le_div_iff₀ (by positivity : 0 < C+1)).mp hxε
      rwa [mul_comm] at h
    simp only [hzero,sub_zero]
    calc
      ‖W x-L x‖ ≤ C*‖x‖^3 := (hval x hx₀).1
      _ ≤ ((C+1)*‖x‖)*‖x‖ := by
        have ha : C*‖x‖ ≤ C+1 := by nlinarith [mul_le_mul_of_nonneg_left hx₁ hC']
        have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x‖)
        linarith only [hb, show C*‖x‖^3 = (C*‖x‖)*‖x‖^2 by ring,
          show (C+1)*‖x‖^2=(C+1)*‖x‖*‖x‖ by ring]
      _ ≤ ε*‖x‖ := mul_le_mul_of_nonneg_right hxε' (norm_nonneg _)
  let R := 3*ρ/C₀
  have herr (x y : Space) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖(W x-L x)-(W y-L y)‖ ≤ (5940/C₀^2)*m*‖x-y‖ :=
    exterior_reflectedCut_error_lipschitz hB hU hq hsp ho hq₀ hρ hrad hC hx hy
  refine ⟨hCdiff,hzeroD,hm,?_⟩
  intro x hx
  have hxr : ‖x‖ < R := hx.trans_lt (div_lt_div_of_pos_right (by linarith) hC₀)
  have hc' : (80*m/ρ^2)*(2*ρ/C₀)^2 = 320*m/C₀^2 := by
    field_simp [hρ.ne',hC₀.ne']; ring
  have hv₀ : M*‖x‖^2 ≤ 320*m/C₀^2 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) h80).trans_eq hc'
  have hb (u : ℝ) (hu : 0 ≤ u) : M*‖x‖^2*u ≤ (8100/C₀^2)*u*m := by
    calc
      _ ≤ (320*m/C₀^2)*u := mul_le_mul_of_nonneg_right hv₀ hu
      _ ≤ (8100/C₀^2)*u*m := by
        calc
          _ = (320:ℝ)*(u*m/C₀^2) := by ring
          _ ≤ 8100*(u*m/C₀^2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := by ring
  obtain ⟨hv,hbr,hbz⟩ := hval x (hx.trans h12)
  refine ⟨?_,?_,?_,hbz.trans (hb _ (abs_nonneg _))⟩
  · refine hv.trans ?_
    calc
      _ = (5/4:ℝ)*(M*‖x‖^2)*‖x‖ := by ring
      _ ≤ (5/4:ℝ)*(320*m/C₀^2)*‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv₀ (by norm_num)) (norm_nonneg _)
      _ = _ := by ring
  · have hxd : DifferentiableAt ℝ W x := (hCdiff.contDiffAt
      (Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0:Space) ρ by
        simpa only [Metric.mem_ball,dist_zero_right] using
          (((hxr.le.trans h8).trans_lt hhalf).trans (half_lt_self hρ))))).differentiableAt (by simp)
    have hb' : ‖fderiv ℝ (fun y => W y-L y) x‖ ≤ (5940/C₀^2)*m := by
      apply norm_fderiv_le_of_lip' ℝ (by positivity)
      have hnb : Metric.ball (0:Space) R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds
        (by simpa only [Metric.mem_ball,dist_zero_right] using hxr)
      filter_upwards [hnb] with y hy
      exact herr y x (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hy).le) hxr.le
    change ‖fderiv ℝ (W-(⇑L)) x‖ ≤ _ at hb'
    rw [fderiv_sub hxd L.differentiableAt,L.fderiv] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) hm)
  · refine hbr.trans ?_
    have hn : 0 ≤ ‖x‖^2*|x 0| := by positivity
    calc
      _ = (3*M/4)*(‖x‖^2*|x 0|) := by ring
      _ ≤ M*(‖x‖^2*|x 0|) := mul_le_mul_of_nonneg_right (by linarith) hn
      _ = M*‖x‖^2*|x 0| := by ring
      _ ≤ _ := hb _ (abs_nonneg _)

theorem exteriorLinear_meridional (m : ℝ) (x : Plane) :
    exteriorLinear m (meridionalEmbedding x) =
      meridionalEmbedding ((m/2)*x.1,-m*x.2) := by
  rw [exteriorLinear_apply]
  ext i
  fin_cases i <;> simp [meridionalEmbedding,exteriorHorizontal,exteriorAxial,
    PiLp.smul_apply,PiLp.sub_apply]

/-- The radial and axial limits at the origin and the corresponding
component errors at any observation point in the meridional half-plane. -/
theorem exterior_reflectedCut_meridional_remainders {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hq₀ : ∀ y ∈ B, 0 ≤ -q y.1 y.2)
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) {C₀ : ℝ} (hC : 24 ≤ C₀) :
    let W := reflectedCutVelocity q B
    let S := exteriorStrain q B
    HasDerivAt (fun r : ℝ => W (meridionalEmbedding (r,0)) 0) (-S/2) 0 ∧
    HasDerivAt (fun z : ℝ => W (meridionalEmbedding (0,z)) 2) S 0 ∧
    ∀ x : Plane, 0 ≤ x.1 → meridionalRadius x ≤ 2*ρ/C₀ →
      |W (meridionalEmbedding x) 0+(x.1/2)*S| ≤ (8100/C₀^2)*x.1*(-S) ∧
      |W (meridionalEmbedding x) 2-x.2*S| ≤ (8100/C₀^2)*|x.2| * (-S) := by
  let W := reflectedCutVelocity q B
  let S := exteriorStrain q B
  obtain ⟨_,hD,_,h⟩ := exterior_reflectedCut_remainders hB hU hq hsp ho hq₀ hρ hrad hC
  have hr : HasDerivAt (fun r : ℝ => meridionalEmbedding (r,0))
      (meridionalEmbedding (1,0)) 0 := by
    have hh := (hasDerivAt_id (0:ℝ)).smul_const ((1,0):Plane)
    have hh' := meridionalEmbedding.hasFDerivAt.comp_hasDerivAt 0 hh
    simpa [Function.comp_def,Prod.smul_mk] using hh'
  have hz : HasDerivAt (fun z : ℝ => meridionalEmbedding (0,z))
      (meridionalEmbedding (0,1)) 0 := by
    have hh := (hasDerivAt_id (0:ℝ)).smul_const ((0,1):Plane)
    have hh' := meridionalEmbedding.hasFDerivAt.comp_hasDerivAt 0 hh
    simpa [Function.comp_def,Prod.smul_mk] using hh'
  have hcoord0 (x : Plane) : meridionalEmbedding x 0 = x.1 := by
    rw [meridionalEmbedding_coords]
    rfl
  have hcoord2 (x : Plane) : meridionalEmbedding x 2 = x.2 := by
    rw [meridionalEmbedding_coords]
    rfl
  have h0 : meridionalEmbedding ((0,0):Plane) = 0 := meridionalEmbedding.map_zero
  have hr' : HasFDerivAt W (exteriorLinear (-S)) (meridionalEmbedding (0,0)) := by
    rw [h0]
    exact hD
  change HasDerivAt (fun r : ℝ => W (meridionalEmbedding (r,0)) 0) (-S/2) 0 ∧
    HasDerivAt (fun z : ℝ => W (meridionalEmbedding (0,z)) 2) S 0 ∧ _
  refine ⟨?_,?_,?_⟩
  · have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).hasFDerivAt.comp_hasDerivAt 0
      (hr'.comp_hasDerivAt 0 hr)
    change HasDerivAt _ (exteriorLinear (-S) (meridionalEmbedding (1,0)) 0) 0 at hd
    simp only [exteriorLinear_meridional,hcoord0,mul_one] at hd
    exact hd
  · have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).hasFDerivAt.comp_hasDerivAt 0
      (hr'.comp_hasDerivAt 0 hz)
    change HasDerivAt _ (exteriorLinear (-S) (meridionalEmbedding (0,1)) 2) 0 at hd
    simp only [exteriorLinear_meridional,hcoord2,neg_neg,mul_one] at hd
    exact hd
  · intro x hx hρx
    obtain ⟨_,_,hR,hZ⟩ := h (meridionalEmbedding x) ((exterior_embedding_norm x).trans_le hρx)
    have heR : exteriorLinear (-S) (meridionalEmbedding x) 0 = -(x.1/2)*S := by
      rw [exteriorLinear_meridional,hcoord0]
      ring
    have heZ : exteriorLinear (-S) (meridionalEmbedding x) 2 = x.2*S := by
      rw [exteriorLinear_meridional,hcoord2]
      ring
    simp only [PiLp.sub_apply,hcoord0,hcoord2] at hR hZ
    rw [heR,neg_mul,sub_neg_eq_add,abs_of_nonneg hx] at hR
    rw [heZ] at hZ
    exact ⟨hR,hZ⟩

end
end EulerBlowup
