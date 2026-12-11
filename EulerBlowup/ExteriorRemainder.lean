import EulerBlowup.ExteriorProfile

/-! Exterior comparison estimates for the Cartesian velocity reconstructed from the profile. -/
namespace EulerBlowup
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology RealInnerProductSpace NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

def exteriorHorizontal (x : Space) : Space := WithLp.toLp 2 ![x 0,x 1,0]
def exteriorAxial (x : Space) : Space := x 2 • e 2
def exteriorObservation (x : Space) : Space := meridionalEmbedding (cylindricalRadius x,|x 2|)

def exteriorLinear (m : ℝ) : Space →L[ℝ] Space :=
  (m/2) • ContinuousLinearMap.id ℝ Space -
    ((3*m)/2) • (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).smulRight (e 2)

theorem exteriorLinear_apply (m : ℝ) (x : Space) :
    exteriorLinear m x = (m/2) • exteriorHorizontal x-m • exteriorAxial x := by
  ext i
  fin_cases i <;> simp [exteriorLinear,exteriorHorizontal,exteriorAxial,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul]; ring

private theorem norm_exteriorHorizontal (x : Space) : ‖exteriorHorizontal x‖ = cylindricalRadius x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ cylindricalRadius x from Real.sqrt_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,exteriorHorizontal,cylindricalRadius,
    Real.sq_sqrt (by positivity : 0 ≤ x 0^2+x 1^2)]

private theorem exterior_radius_square (x : Space) : cylindricalRadius x^2+(x 2)^2 = ‖x‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,cylindricalRadius,
    Real.sq_sqrt (by positivity : 0 ≤ x 0^2+x 1^2)]

private theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

private theorem norm_exteriorAxial (x : Space) : ‖exteriorAxial x‖ = |x 2| := by
  simp [exteriorAxial,norm_smul]

private theorem norm_exteriorHorizontal_sub (x y : Space) :
    ‖exteriorHorizontal x-exteriorHorizontal y‖ ≤ ‖x-y‖ := by
  have h : exteriorHorizontal x-exteriorHorizontal y = exteriorHorizontal (x-y) := by
    ext i
    fin_cases i <;> simp [exteriorHorizontal,PiLp.sub_apply]
  rw [h,norm_exteriorHorizontal]
  apply (sq_le_sq₀ (show 0 ≤ cylindricalRadius (x-y) from Real.sqrt_nonneg _) (norm_nonneg _)).mp
  have hh := exterior_radius_square (x-y)
  nlinarith only [hh,sq_nonneg ((x-y) 2)]

private theorem norm_exteriorAxial_sub (x y : Space) :
    ‖exteriorAxial x-exteriorAxial y‖ ≤ ‖x-y‖ := by
  unfold exteriorAxial
  rw [← sub_smul,norm_smul,norm_e,mul_one]
  exact PiLp.norm_apply_le (x-y) 2

theorem norm_exteriorObservation (x : Space) : ‖exteriorObservation x‖ = ‖x‖ := by
  unfold exteriorObservation
  rw [exterior_embedding_norm]
  apply (sq_eq_sq₀ (show 0 ≤ meridionalRadius _ from norm_nonneg _) (norm_nonneg _)).mp
  rw [meridionalRadius_sq]
  change cylindricalRadius x^2+|x 2|^2 = ‖x‖^2
  rw [sq_abs]
  exact exterior_radius_square x

theorem norm_exteriorObservation_sub (x y : Space) :
    ‖exteriorObservation x-exteriorObservation y‖ ≤ ‖x-y‖ := by
  have hrad : |cylindricalRadius x-cylindricalRadius y| ≤ ‖exteriorHorizontal x-exteriorHorizontal y‖ := by
    rw [← norm_exteriorHorizontal x,← norm_exteriorHorizontal y]
    exact abs_norm_sub_norm_le _ _
  have h : exteriorHorizontal x-exteriorHorizontal y = exteriorHorizontal (x-y) := by
    ext i
    fin_cases i <;> simp [exteriorHorizontal,PiLp.sub_apply]
  rw [h,norm_exteriorHorizontal] at hrad
  unfold exteriorObservation
  rw [← map_sub, exterior_embedding_norm]
  apply (sq_le_sq₀ (show 0 ≤ meridionalRadius _ from norm_nonneg _) (norm_nonneg _)).mp
  rw [meridionalRadius_sq]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hrad 2
  rw [sq_abs] at hh
  have hv := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (x 2) (y 2)) 2
  rw [sq_abs,sq_abs] at hv
  exact (add_le_add hh hv).trans_eq (exterior_radius_square (x-y))

private theorem exterior_coordinate_bounds (x : Space) :
    |x 2| ≤ ‖x‖ ∧ 0 ≤ cylindricalRadius x ∧ cylindricalRadius x ≤ ‖x‖ := by
  refine ⟨PiLp.norm_apply_le x 2,Real.sqrt_nonneg _,?_⟩
  have h0 : exteriorHorizontal 0 = 0 := by ext i; fin_cases i <;> rfl
  simpa only [h0,sub_zero,norm_exteriorHorizontal] using norm_exteriorHorizontal_sub x 0

private theorem exterior_radius_difference (x y : Space) :
    |cylindricalRadius x-cylindricalRadius y| ≤ ‖x-y‖ := by
  rw [← norm_exteriorHorizontal x,← norm_exteriorHorizontal y]
  exact (abs_norm_sub_norm_le _ _).trans (norm_exteriorHorizontal_sub x y)

/-- The reconstructed no-swirl velocity in Cartesian coordinates. -/
def exteriorReconstructed (P : Space → ℝ) (D : Space → Space →L[ℝ] ℝ) (x : Space) : Space :=
  let p := exteriorObservation x
  ((P p+|x 2| * D p (e 2))/2) • exteriorHorizontal x -
    ((2*P p+cylindricalRadius x*D p (e 0))/2) • exteriorAxial x

private def exteriorRadialFactor (P : Space → ℝ) (D : Space → Space →L[ℝ] ℝ) (m : ℝ)
    (x : Space) : ℝ := (P (exteriorObservation x)-m+|x 2| * D (exteriorObservation x) (e 2))/2

private def exteriorAxialFactor (P : Space → ℝ) (D : Space → Space →L[ℝ] ℝ) (m : ℝ)
    (x : Space) : ℝ :=
  (2*(P (exteriorObservation x)-m)+cylindricalRadius x*D (exteriorObservation x) (e 0))/2

private theorem exteriorReconstructed_sub_linear (P : Space → ℝ) (D : Space → Space →L[ℝ] ℝ) (m : ℝ)
    (x : Space) :
    exteriorReconstructed P D x-exteriorLinear m x =
      exteriorRadialFactor P D m x • exteriorHorizontal x -
        exteriorAxialFactor P D m x • exteriorAxial x := by
  rw [exteriorLinear_apply]
  unfold exteriorReconstructed exteriorRadialFactor exteriorAxialFactor
  ext i
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

private theorem exterior_factor_bounds {P : Space → ℝ} {D : Space → Space →L[ℝ] ℝ} {m L : ℝ}
    (hL : 0 ≤ L) (x : Space)
    (hP : |P (exteriorObservation x)-m| ≤ (L/2)*‖x‖^2)
    (hD : ‖D (exteriorObservation x)‖ ≤ L*‖x‖) :
    |exteriorRadialFactor P D m x| ≤ (3*L/4)*‖x‖^2 ∧
      |exteriorAxialFactor P D m x| ≤ L*‖x‖^2 := by
  obtain ⟨hz,hr₀,hr⟩ := exterior_coordinate_bounds x
  have hp : 0 ≤ L*‖x‖ := by positivity
  have hd (i : Fin 3) : |D (exteriorObservation x) (e i)| ≤ L*‖x‖ := by
    have h := (D (exteriorObservation x)).le_opNorm (e i)
    simpa only [norm_e,mul_one] using h.trans (by simpa only [norm_e,mul_one] using hD)
  constructor
  · unfold exteriorRadialFactor
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (2:ℝ) > 0)).mpr
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_abs]
    have hh := mul_le_mul hz (hd 2) (abs_nonneg _) (norm_nonneg _)
    exact (add_le_add hP hh).trans_eq (by ring)
  · unfold exteriorAxialFactor
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (2:ℝ) > 0)).mpr
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hr₀]
    have hh := mul_le_mul hr (hd 0) (abs_nonneg _) (norm_nonneg _)
    exact (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num)) hh).trans_eq (by ring)

/-- The value error and its two component estimates follow from the quadratic
Taylor bound for the profile. -/
theorem exteriorReconstructed_value_bound {P : Space → ℝ} {D : Space → Space →L[ℝ] ℝ}
    {m L : ℝ} (hL : 0 ≤ L) (x : Space)
    (hP : |P (exteriorObservation x)-m| ≤ (L/2)*‖x‖^2)
    (hD : ‖D (exteriorObservation x)‖ ≤ L*‖x‖) :
    let V := exteriorReconstructed P D x-exteriorLinear m x
    ‖V‖ ≤ (5*L/4)*‖x‖^3 ∧ |V 0| ≤ (3*L/4)*‖x‖^2*|x 0| ∧ |V 2| ≤ L*‖x‖^2*|x 2| := by
  have ⟨hR,hZ⟩ := exterior_factor_bounds hL x hP hD
  have hr₀ : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
  have he : (3/4:ℝ)*cylindricalRadius x+|x 2| ≤ (5/4:ℝ)*‖x‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh := exterior_radius_square x
    have hZ' := sq_abs (x 2)
    nlinarith only [hh,hZ',sq_nonneg (cylindricalRadius x-(3/4:ℝ)*|x 2|)]
  change _ ∧ _ ∧ _
  rw [exteriorReconstructed_sub_linear]
  refine ⟨?_,?_,?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs (exteriorRadialFactor ..),
      Real.norm_eq_abs (exteriorAxialFactor ..),norm_exteriorHorizontal,norm_exteriorAxial]
    exact (add_le_add (mul_le_mul_of_nonneg_right hR hr₀)
      (mul_le_mul_of_nonneg_right hZ (abs_nonneg _))).trans (by
      calc
        _ = L*‖x‖^2*((3/4:ℝ)*cylindricalRadius x+|x 2|) := by ring
        _ ≤ L*‖x‖^2*((5/4:ℝ)*‖x‖) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by ring)
  · have hH : exteriorHorizontal x 0 = x 0 := rfl
    have hZ0 : exteriorAxial x 0 = 0 := by simp [exteriorAxial,PiLp.smul_apply]
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hH,hZ0,mul_zero,sub_zero,abs_mul]
    exact mul_le_mul_of_nonneg_right hR (abs_nonneg _)
  · have hH : exteriorHorizontal x 2 = 0 := rfl
    have hZ2 : exteriorAxial x 2 = x 2 := by simp [exteriorAxial,PiLp.smul_apply]
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hH,hZ2,mul_zero,zero_sub,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_right hZ (abs_nonneg _)

private theorem exterior_mul_sub_le (a b c d : ℝ) :
    |a*b-c*d| ≤ |a-c| * |b|+|c| * |b-d| := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])

private theorem exterior_factor_lipschitz {P : Space → ℝ} {D : Space → Space →L[ℝ] ℝ}
    {m L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) {x y : Space} (hy : ‖y‖ ≤ R)
    (hP : |P (exteriorObservation x)-P (exteriorObservation y)| ≤ (L*R)*‖x-y‖)
    (hDx : ‖D (exteriorObservation x)‖ ≤ L*R)
    (hD : ‖D (exteriorObservation x)-D (exteriorObservation y)‖ ≤ L*‖x-y‖) :
    |exteriorRadialFactor P D m x-exteriorRadialFactor P D m y| ≤ 2*L*R*‖x-y‖ ∧
    |exteriorAxialFactor P D m x-exteriorAxialFactor P D m y| ≤ 2*L*R*‖x-y‖ := by
  let X := exteriorObservation x
  let Y := exteriorObservation y
  have hbound (i : Fin 3) : |D X (e i)| ≤ L*R := by
    have hh := (D X).le_opNorm (e i)
    rw [norm_e,mul_one] at hh
    exact hh.trans hDx
  have hdiff (i : Fin 3) : |D X (e i)-D Y (e i)| ≤ L*‖x-y‖ := by
    have hh := (D X-D Y).le_opNorm (e i)
    rw [norm_e,mul_one,ContinuousLinearMap.sub_apply] at hh
    exact hh.trans hD
  have hProd (i : Fin 3) {a b : ℝ} (hab : |a-b| ≤ ‖x-y‖) (hb : |b| ≤ R) :
      |a*D X (e i)-b*D Y (e i)| ≤ 2*L*R*‖x-y‖ := by
    refine (exterior_mul_sub_le ..).trans ?_
    refine (add_le_add (mul_le_mul hab (hbound i) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul hb (hdiff i) (abs_nonneg _) hR)).trans_eq ?_
    ring
  have hz := hProd 2 ((abs_abs_sub_abs_le_abs_sub (x 2) (y 2)).trans
    (show |x 2-y 2| ≤ ‖x-y‖ from PiLp.norm_apply_le (x-y) 2))
    (by simpa only [abs_abs] using (exterior_coordinate_bounds y).1.trans hy)
  have hr := hProd 0 (exterior_radius_difference x y)
    (by simpa only [abs_of_nonneg (show 0 ≤ cylindricalRadius y from Real.sqrt_nonneg _)]
      using (exterior_coordinate_bounds y).2.2.trans hy)
  constructor
  · change |(P X-m+|x 2| * D X (e 2))/2-(P Y-m+|y 2| * D Y (e 2))/2| ≤ _
    rw [show (P X-m+|x 2| * D X (e 2))/2-(P Y-m+|y 2| * D Y (e 2))/2 =
        ((P X-P Y)+(|x 2| * D X (e 2)-|y 2| * D Y (e 2)))/2 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (2:ℝ)>0)).mpr
    exact (abs_add_le _ _).trans ((add_le_add hP hz).trans (by nlinarith [mul_nonneg (mul_nonneg hL hR) (norm_nonneg (x-y))]))
  · change |(2*(P X-m)+cylindricalRadius x*D X (e 0))/2-
      (2*(P Y-m)+cylindricalRadius y*D Y (e 0))/2| ≤ _
    rw [show (2*(P X-m)+cylindricalRadius x*D X (e 0))/2-
        (2*(P Y-m)+cylindricalRadius y*D Y (e 0))/2 =
        (2*(P X-P Y)+(cylindricalRadius x*D X (e 0)-cylindricalRadius y*D Y (e 0)))/2 by ring,
      abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (2:ℝ)>0)).mpr
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num)) hr).trans_eq (by ring))

private theorem exterior_smul_sub_le (a b : ℝ) (x y : Space) :
    ‖a • x-b • y‖ ≤ |a-b| * ‖x‖+|b| * ‖x-y‖ := by
  rw [show a • x-b • y = (a-b) • x+b • (x-y) by
    ext i
    simp only [PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply,smul_eq_mul]
    ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_eq_abs (a-b),Real.norm_eq_abs b])

/-- The reconstructed nonlinear error is Lipschitz on the closed ball. -/
theorem exteriorReconstructed_lipschitz_bound {P : Space → ℝ} {D : Space → Space →L[ℝ] ℝ}
    {m L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hPd : ∀ x, ‖x‖ ≤ R → HasFDerivAt P (D x) x)
    (hP : ∀ x, ‖x‖ ≤ R → |P x-m| ≤ (L/2)*‖x‖^2)
    (hD : ∀ x, ‖x‖ ≤ R → ‖D x‖ ≤ L*‖x‖)
    (hDD : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖D x-D y‖ ≤ L*‖x-y‖)
    {x y : Space} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(exteriorReconstructed P D x-exteriorLinear m x)-
      (exteriorReconstructed P D y-exteriorLinear m y)‖ ≤ 6*L*R^2*‖x-y‖ := by
  have hXR : ‖exteriorObservation x‖ ≤ R := (norm_exteriorObservation x).trans_le hx
  have hYR : ‖exteriorObservation y‖ ≤ R := (norm_exteriorObservation y).trans_le hy
  have hD' : ∀ x, ‖x‖ ≤ R → ‖D x‖ ≤ L*R :=
    fun w hw => (hD w hw).trans (mul_le_mul_of_nonneg_left hw hL)
  have hP' : |P (exteriorObservation x)-P (exteriorObservation y)| ≤ (L*R)*‖x-y‖ := by
    have hb : ∀ z : Space, z ∈ Metric.closedBall (0:Space) R ↔ ‖z‖ ≤ R := by
      simp only [Metric.mem_closedBall,dist_zero_right,implies_true]
    have hh := (convex_closedBall (0:Space) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hPd z ((hb z).mp hz)).hasFDerivWithinAt)
      (fun z hz => hD' z ((hb z).mp hz)) ((hb _).mpr hYR) ((hb _).mpr hXR)
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_exteriorObservation_sub x y) (mul_nonneg hL hR))
  have hdiff := (hDD _ _ hXR hYR).trans (mul_le_mul_of_nonneg_left (norm_exteriorObservation_sub x y) hL)
  obtain ⟨hRlip,hZlip⟩ := exterior_factor_lipschitz hL hR hy hP' (hD' _ hXR) hdiff
  obtain ⟨hRad,hAx⟩ := exterior_factor_bounds hL y
    (by simpa only [norm_exteriorObservation] using hP _ hYR) (by simpa only [norm_exteriorObservation] using hD _ hYR)
  have hRad' : |exteriorRadialFactor P D m y| ≤ L*R^2 := by
    refine hRad.trans ((mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖y‖)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hL))
    linarith
  have hAx' := hAx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hL)
  have hxR : ‖exteriorHorizontal x‖ ≤ R :=
    (norm_exteriorHorizontal x).trans_le ((exterior_coordinate_bounds x).2.2.trans hx)
  have hxZ : ‖exteriorAxial x‖ ≤ R :=
    (norm_exteriorAxial x).trans_le ((exterior_coordinate_bounds x).1.trans hx)
  simp only [exteriorReconstructed_sub_linear]
  rw [show ∀ (a b c d : Space), (a-b)-(c-d) = (a-c)-(b-d) by intros; abel]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (exterior_smul_sub_le ..) (exterior_smul_sub_le ..)).trans ?_
  refine (add_le_add (add_le_add
    (mul_le_mul hRlip hxR (norm_nonneg _) (by positivity))
    (mul_le_mul hRad' (norm_exteriorHorizontal_sub x y) (norm_nonneg _) (by positivity)))
    (add_le_add (mul_le_mul hZlip hxZ (norm_nonneg _) (by positivity))
      (mul_le_mul hAx' (norm_exteriorAxial_sub x y) (norm_nonneg _) (by positivity)))).trans_eq ?_
  ring

end
end EulerBlowup
