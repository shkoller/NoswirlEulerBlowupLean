import EulerBlowup.CartesianDerivative
import EulerBlowup.MeridionalDerivatives
import EulerBlowup.VorticitySize
import EulerBlowup.BiotSavartEnergyContinuity

/-! Strong Hölder continuity of the prescribed transported vorticity on a classical slab. -/

namespace EulerBlowup
open Set Filter Metric
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- Spatial bounds for a meridional inverse label map. The signed axial bounds
include invariance of the equator. -/
structure MeridionalInverseBounds (c : ℝ) (A : Plane → Plane) : Prop where
  differentiable : Differentiable ℝ A
  derivative_bound : ∀ y, ‖fderiv ℝ A y‖ ≤ c
  axis : ∀ z, (A (0,z)).1 = 0
  radial_lower : ∀ r z, 0 ≤ r → r/c ≤ (A (r,z)).1
  axial_lower : ∀ r z, 0 ≤ z → z/c ≤ (A (r,z)).2
  axial_upper : ∀ r z, z ≤ 0 → (A (r,z)).2 ≤ z/c

private theorem MeridionalInverseBounds.equator {c : ℝ} {A : Plane → Plane}
    (hA : MeridionalInverseBounds c A) (r : ℝ) : (A (r,0)).2 = 0 :=
  le_antisymm (by simpa using hA.axial_upper r 0 le_rfl)
    (by simpa using hA.axial_lower r 0 le_rfl)

private theorem MeridionalInverseBounds.abs_axial_lower {c : ℝ} {A : Plane → Plane}
    (hA : MeridionalInverseBounds c A) (r z : ℝ) :
    |z|/c ≤ |(A (r,z)).2| := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz]
    exact (hA.axial_lower r z hz).trans (le_abs_self _)
  · rw [abs_of_neg (lt_of_not_ge hz), neg_div]
    exact (neg_le_neg (hA.axial_upper r z (le_of_not_ge hz))).trans (neg_le_abs _)

private def datumOverRadius (α : ℝ) (χ : RingCutoff) (y : Plane) : ℝ :=
  initialVorticity α χ y.1 y.2 / y.1

private def cylindricalCoordinates (x : Space) : Plane :=
  (cylindricalRadius x, x 2)

/-- Physical vorticity given by the meridional Cauchy formula. The linear
azimuthal factor vanishes on the axis. -/
def transportedDatumVorticity (α : ℝ) (χ : RingCutoff) (A : Plane → Plane) (x : Space) : Space :=
  datumOverRadius α χ (A (cylindricalCoordinates x)) • azimuthalMap x

theorem transportedDatumVorticity_apply (α : ℝ) (χ : RingCutoff) (A : Plane → Plane) (x : Space) :
    transportedDatumVorticity α χ A x =
      let y := A (cylindricalRadius x, x 2)
      (initialVorticity α χ y.1 y.2 / y.1) • WithLp.toLp 2 ![-x 1, x 0, 0] := by
  rw [transportedDatumVorticity, azimuthalMap_apply]
  rfl

@[simp] theorem transportedDatumVorticity_id (α : ℝ) (χ : RingCutoff) :
    transportedDatumVorticity α χ id = cartesianInitialVorticity α χ := by
  funext x
  rw [transportedDatumVorticity_apply]
  rfl

private def datumDerivativeBound (χ : RingCutoff) : ℝ := 2 + 4*χ.derivSup

private theorem datumDerivativeBound_nonneg (χ : RingCutoff) : 0 ≤ datumDerivativeBound χ := by
  unfold datumDerivativeBound
  linarith [χ.derivSup_nonneg]

private theorem initial_scalarDifferentiable {α : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) {y : Plane} (hy : 0 < y.1) :
    DifferentiableAt ℝ (fun p : Plane => initialVorticity α χ p.1 p.2) y :=
  (contDiffAt_initialVorticity (Z := y.2) χ hα hα₁ hy).differentiableAt (by simp)

private theorem datumOverRadius_differentiableAt {α : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) {y : Plane} (hy : 0 < y.1) :
    DifferentiableAt ℝ (datumOverRadius α χ) y := by
  have hf := initial_scalarDifferentiable χ hα hα₁ hy
  have hg : DifferentiableAt ℝ (Prod.fst : Plane → ℝ) y := differentiableAt_fst
  simpa only [datumOverRadius, div_eq_mul_inv] using hf.mul (hg.inv hy.ne')

private theorem datumOverRadius_abs {α : ℝ} (χ : RingCutoff) (hα : 0 < α) (hα₁ : α < 1/3)
    {y : Plane} (hy : 0 < y.1) : |datumOverRadius α χ y| ≤ y.1^(α-1) := by
  rw [datumOverRadius, abs_div, abs_of_pos hy, Real.rpow_sub_one hy.ne']
  exact div_le_div_of_nonneg_right (abs_initialVorticity_le χ hα hα₁ hy.le _) hy.le

private theorem deriv_fst_slice {f : Plane → ℝ} {r z : ℝ}
    (hf : DifferentiableAt ℝ f (r,z)) :
    deriv (fun s => f (s,z)) r = fderiv ℝ f (r,z) (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))).deriv

private theorem deriv_snd_slice {f : Plane → ℝ} {r z : ℝ}
    (hf : DifferentiableAt ℝ f (r,z)) :
    deriv (fun s => f (r,s)) z = fderiv ℝ f (r,z) (0,1) :=
  (hf.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z r).prodMk (hasDerivAt_id z))).deriv

private theorem datumOverRadius_weighted_derivatives {α : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) {r z : ℝ} (hr : 0 < r) :
    |r * deriv (fun s => datumOverRadius α χ (s,z)) r| +
      |z * deriv (fun s => datumOverRadius α χ (r,s)) z| ≤ datumDerivativeBound χ * r^(α-1) := by
  let ωr := fun s => initialVorticity α χ s z
  let ωz := initialVorticity α χ r
  have hf := initial_scalarDifferentiable (y := (r,z)) χ hα hα₁ hr
  have hdr : DifferentiableAt ℝ ωr r := by
    simpa only [ωr, Function.comp_apply, id_eq] using
      (hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))).differentiableAt
  have hdz : DifferentiableAt ℝ ωz z := by
    simpa only [ωz, Function.comp_apply, id_eq] using
      (hf.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z r).prodMk (hasDerivAt_id z))).differentiableAt
  have hr' : r * deriv (fun s => datumOverRadius α χ (s,z)) r =
      (r * deriv ωr r - ωr r) / r := by
    rw [show deriv (fun s => datumOverRadius α χ (s,z)) r =
      (deriv ωr r * r - ωr r * 1) / r^2 from
        (hdr.hasDerivAt.div (hasDerivAt_id r) hr.ne').deriv]
    field_simp
  have hz' : z * deriv (fun s => datumOverRadius α χ (r,s)) z =
      (z * deriv ωz z) / r := by
    rw [show deriv (fun s => datumOverRadius α χ (r,s)) z = deriv ωz z / r from
      (hdz.hasDerivAt.div_const r).deriv]
    ring
  rw [hr', hz', abs_div, abs_div, abs_of_pos hr, ← add_div]
  calc
    _ ≤ (|r * deriv ωr r| + |ωr r| + |z * deriv ωz z|) / r :=
      div_le_div_of_nonneg_right (add_le_add (abs_sub _ _) le_rfl) hr.le
    _ ≤ (datumDerivativeBound χ * r^α) / r := by
      apply div_le_div_of_nonneg_right _ hr.le
      have hw := initialVorticity_weighted_derivatives (Z := z) χ hα hα₁ hr
      have hv := abs_initialVorticity_le χ hα hα₁ hr.le z
      dsimp only [ωr, ωz]
      unfold datumDerivativeBound
      nlinarith [mul_nonneg (show 0 ≤ 1-α by linarith) (Real.rpow_nonneg hr.le α)]
    _ = _ := by rw [Real.rpow_sub_one hr.ne']; ring

private theorem datumRadial_deriv_le {α : ℝ} (χ : RingCutoff) (hα : 0 < α) (hα₁ : α < 1/3)
    {r z : ℝ} (hr : 0 < r) :
    |deriv (fun s => datumOverRadius α χ (s,z)) r| ≤ datumDerivativeBound χ * r^(α-2) := by
  have hw := (le_add_of_nonneg_right (abs_nonneg
    (z * deriv (fun s => datumOverRadius α χ (r,s)) z))).trans
      (datumOverRadius_weighted_derivatives (z := z) χ hα hα₁ hr)
  rw [abs_mul, abs_of_pos hr] at hw
  rw [show α-2 = (α-1)-1 by ring, Real.rpow_sub_one hr.ne', ← mul_div_assoc]
  exact (le_div_iff₀ hr).mpr ((mul_comm _ _).le.trans hw)

private theorem initialVorticity_zero_of_axial_small {α : ℝ} (χ : RingCutoff) (hα : 0 < α)
    (hα₁ : α < 1/3) {r z : ℝ} (hz : 2*|z| ≤ r) : initialVorticity α χ r z = 0 := by
  apply initialVorticity_zero_off_rings
  intro n
  rintro (hu | hl)
  · have hr := (upperRing_radial_bounds hα hα₁ hu).2
    have hZ := (upperRing_axial_bounds hu).1
    rw [abs_of_pos hu.2.1] at hz
    linarith [initialR_le_initialZ α hα hα₁ n]
  · change (r,-z) ∈ upperRing α χ n at hl
    have hr := (upperRing_radial_bounds hα hα₁ hl).2
    have hZ := (upperRing_axial_bounds hl).1
    have hz' : 0 < -z := hl.2.1
    rw [abs_of_neg (by linarith : z < 0)] at hz
    linarith [initialR_le_initialZ α hα hα₁ n]

private theorem datumAxial_deriv_le {α : ℝ} (χ : RingCutoff) (hα : 0 < α) (hα₁ : α < 1/3)
    {r z : ℝ} (hr : 0 < r) :
    |deriv (fun s => datumOverRadius α χ (r,s)) z| ≤ (2*datumDerivativeBound χ) * r^(α-2) := by
  by_cases hz : r/2 ≤ |z|
  · have hw := (le_add_of_nonneg_left (abs_nonneg
      (r * deriv (fun s => datumOverRadius α χ (s,z)) r))).trans
        (datumOverRadius_weighted_derivatives (z := z) χ hα hα₁ hr)
    rw [abs_mul] at hw
    have hh := (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans hw
    rw [show α-2 = (α-1)-1 by ring, Real.rpow_sub_one hr.ne', ← mul_div_assoc]
    apply (le_div_iff₀ hr).mpr
    nlinarith only [hh]
  · have hloc : (fun s => datumOverRadius α χ (r,s)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const (lt_of_not_ge hz)] with s hs
      exact div_eq_zero_iff.mpr (Or.inl (initialVorticity_zero_of_axial_small χ hα hα₁ (by linarith)))
    rw [hloc.deriv_eq]
    simp only [deriv_const, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (datumDerivativeBound_nonneg χ))
      (Real.rpow_nonneg hr.le _)

private theorem opNorm_plane_to_real_le (L : Plane →L[ℝ] ℝ) :
    ‖L‖ ≤ |L (1,0)| + |L (0,1)| := by
  apply L.opNorm_le_bound (by positivity)
  intro y
  have hy : y = y.1 • ((1,0) : Plane) + y.2 • ((0,1) : Plane) := by
    ext <;> simp
  have hL : L y = y.1 * L (1,0) + y.2 * L (0,1) := by
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  have h1 : |y.1| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using (norm_fst_le y)
  have h2 : |y.2| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using (norm_snd_le y)
  exact add_le_add ((mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (mul_comm ..))
    ((mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_eq (mul_comm ..))

private theorem datumOverRadius_fderiv_bound {α : ℝ} (χ : RingCutoff) (hα : 0 < α)
    (hα₁ : α < 1/3) {y : Plane} (hy : 0 < y.1) :
    ‖fderiv ℝ (datumOverRadius α χ) y‖ ≤ (3*datumDerivativeBound χ)*y.1^(α-2) := by
  have hd := datumOverRadius_differentiableAt χ hα hα₁ hy
  refine (opNorm_plane_to_real_le _).trans ?_
  rw [← deriv_fst_slice hd, ← deriv_snd_slice hd]
  exact (add_le_add (datumRadial_deriv_le χ hα hα₁ hy)
    (datumAxial_deriv_le χ hα hα₁ hy)).trans_eq (by ring)

private theorem MeridionalInverseBounds.relative_difference {c η : ℝ} {A B : Plane → Plane}
    (hA : MeridionalInverseBounds c A) (hB : MeridionalInverseBounds c B)
    (hAB : ∀ y, ‖fderiv ℝ A y-fderiv ℝ B y‖ ≤ η) {r z : ℝ} (hr : 0 ≤ r) :
    |(A (r,z)).1-(B (r,z)).1| ≤ η*r ∧ |(A (r,z)).2-(B (r,z)).2| ≤ η*|z| := by
  have h (x y : Plane) : ‖(A x-B x)-(A y-B y)‖ ≤ η*‖x-y‖ := by
    apply convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (f := fun q => A q-B q) (fun q _ => (hA.differentiable q).sub (hB.differentiable q))
      (fun q _ => ?_) (mem_univ y) (mem_univ x)
    rw [fderiv_fun_sub (hA.differentiable q) (hB.differentiable q)]
    exact hAB q
  constructor
  · have hn := (norm_fst_le _).trans (h (r,z) (0,z))
    simpa [Real.norm_eq_abs, Prod.norm_def, hA.axis, hB.axis, abs_of_nonneg hr, max_eq_left hr] using hn
  · have hn := (norm_snd_le _).trans (h (r,z) (r,0))
    simpa [Real.norm_eq_abs, Prod.norm_def, hA.equator, hB.equator] using hn

private theorem datumOverRadius_inverse_difference {α c η : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) (hη : 0 ≤ η) {A B : Plane → Plane}
    (hA : MeridionalInverseBounds c A) (hB : MeridionalInverseBounds c B)
    (hAB : ∀ y, ‖fderiv ℝ A y - fderiv ℝ B y‖ ≤ η) {r z : ℝ} (hr : 0 < r) :
    |datumOverRadius α χ (A (r,z)) - datumOverRadius α χ (B (r,z))| ≤
      (2*datumDerivativeBound χ*c)*η*(r/c)^(α-1) := by
  let a := A (r,z)
  let b := B (r,z)
  let F := datumOverRadius α χ
  let K := datumDerivativeBound χ
  have hK : 0 ≤ K := datumDerivativeBound_nonneg χ
  have hrc : 0 < r/c := div_pos hr hc
  have haR : r/c ≤ a.1 := hA.radial_lower r z hr.le
  have hbR : r/c ≤ b.1 := hB.radial_lower r z hr.le
  have hb : 0 < b.1 := hrc.trans_le hbR
  obtain ⟨hDr, hDz⟩ := hA.relative_difference hB hAB (z := z) hr.le
  have hradLower (R : ℝ) (hR : R ∈ uIcc a.1 b.1) : r/c ≤ R :=
    (le_min haR hbR).trans hR.1
  have hrad : |F (a.1,a.2)-F (b.1,a.2)| ≤ K*c*η*(r/c)^(α-1) := by
    have hd (R : ℝ) (hR : R ∈ uIcc a.1 b.1) :
        DifferentiableAt ℝ (fun s => F (s,a.2)) R := by
      have hg := datumOverRadius_differentiableAt (y := (R,a.2)) χ hα hα₁ (hrc.trans_le (hradLower R hR))
      simpa only [Function.comp_apply, id_eq] using
        (hg.hasFDerivAt.comp_hasDerivAt R ((hasDerivAt_id R).prodMk (hasDerivAt_const R a.2))).differentiableAt
    have hd' (R : ℝ) (hR : R ∈ uIcc a.1 b.1) :
        ‖deriv (fun s => F (s,a.2)) R‖ ≤ K*(r/c)^(α-2) := by
      rw [Real.norm_eq_abs]
      exact (datumRadial_deriv_le χ hα hα₁ (hrc.trans_le (hradLower R hR))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hrc (hradLower R hR) (by linarith)) hK)
    have h := (convex_uIcc a.1 b.1).norm_image_sub_le_of_norm_deriv_le hd hd'
      right_mem_uIcc left_mem_uIcc
    simp only [Real.norm_eq_abs] at h
    calc
      _ ≤ K*(r/c)^(α-2)*|a.1-b.1| := h
      _ ≤ K*(r/c)^(α-2)*(η*r) := mul_le_mul_of_nonneg_left hDr (by positivity)
      _ = _ := by
        rw [show α-2 = (α-1)-1 by ring, Real.rpow_sub_one hrc.ne']
        field_simp
  have hax : |F (b.1,a.2)-F (b.1,b.2)| ≤ K*c*η*(r/c)^(α-1) := by
    by_cases hz : z = 0
    · have he : a.2 = b.2 := by simp [a, b, hz, hA.equator, hB.equator]
      rw [he, sub_self, abs_zero]
      positivity
    have hzc : 0 < |z|/c := div_pos (abs_pos.mpr hz) hc
    have haxLower (Z : ℝ) (hZ : Z ∈ uIcc a.2 b.2) : |z|/c ≤ |Z| := by
      rcases lt_or_gt_of_ne hz with hzn | hzp
      · have hle : Z ≤ z/c := hZ.2.trans
          (max_le (hA.axial_upper r z hzn.le) (hB.axial_upper r z hzn.le))
        rw [abs_of_neg hzn, neg_div]
        exact (neg_le_neg hle).trans (neg_le_abs Z)
      · have hle : z/c ≤ Z := (le_min (hA.axial_lower r z hzp.le)
          (hB.axial_lower r z hzp.le)).trans hZ.1
        exact (abs_of_pos hzp ▸ hle).trans (le_abs_self Z)
    have hd (Z : ℝ) : DifferentiableAt ℝ (fun s => F (b.1,s)) Z := by
      have hg := datumOverRadius_differentiableAt (y := (b.1,Z)) χ hα hα₁ hb
      simpa only [Function.comp_apply, id_eq] using
        (hg.hasFDerivAt.comp_hasDerivAt Z ((hasDerivAt_const Z b.1).prodMk (hasDerivAt_id Z))).differentiableAt
    have hd' (Z : ℝ) (hZ : Z ∈ uIcc a.2 b.2) :
        ‖deriv (fun s => F (b.1,s)) Z‖ ≤ K*(r/c)^(α-1)/(|z|/c) := by
      rw [Real.norm_eq_abs]
      apply (le_div_iff₀ hzc).mpr
      have hw := datumOverRadius_weighted_derivatives (z := Z) χ hα hα₁ hb
      rw [abs_mul Z] at hw
      calc
        _ ≤ |Z| * |deriv (fun s => F (b.1,s)) Z| := by
          exact (mul_le_mul_of_nonneg_left (haxLower Z hZ) (abs_nonneg _)).trans_eq (mul_comm ..)
        _ ≤ K*b.1^(α-1) := (le_add_of_nonneg_left (abs_nonneg _)).trans hw
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hrc hbR (by linarith)) hK
    have h := (convex_uIcc a.2 b.2).norm_image_sub_le_of_norm_deriv_le (fun Z _ => hd Z) hd'
      right_mem_uIcc left_mem_uIcc
    simp only [Real.norm_eq_abs] at h
    calc
      _ ≤ K*(r/c)^(α-1)/(|z|/c)*|a.2-b.2| := h
      _ ≤ K*(r/c)^(α-1)/(|z|/c)*(η*|z|) := mul_le_mul_of_nonneg_left hDz (by positivity)
      _ = _ := by field_simp
  change |F a-F b| ≤ _
  calc
    _ ≤ |F (a.1,a.2)-F (b.1,a.2)| + |F (b.1,a.2)-F (b.1,b.2)| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hrad hax).trans_eq (by ring)

private theorem radial_power_scaling {α r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (r/c)^(α-1)*r = c^(1-α)*r^α := by
  rw [Real.div_rpow hr.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le,
    show -(α-1) = 1-α by ring, mul_right_comm, ← Real.rpow_add_one hr.ne',
    sub_add_cancel, mul_comm]

private theorem transportedDatumVorticity_axis_zero (α : ℝ) (χ : RingCutoff) (A : Plane → Plane)
    {x : Space} (hr : cylindricalRadius x = 0) : transportedDatumVorticity α χ A x = 0 := by
  have h : azimuthalMap x = 0 := norm_eq_zero.mp ((norm_azimuthalMap_apply x).trans hr)
  simp [transportedDatumVorticity, h]

private theorem transportedDatumVorticity_pointwise_difference {α c η : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) (hη : 0 ≤ η) {A B : Plane → Plane}
    (hA : MeridionalInverseBounds c A) (hB : MeridionalInverseBounds c B)
    (hAB : ∀ y, ‖fderiv ℝ A y - fderiv ℝ B y‖ ≤ η) (x : Space) :
    ‖transportedDatumVorticity α χ A x-transportedDatumVorticity α χ B x‖ ≤
      (2*datumDerivativeBound χ*c*c^(1-α))*η*cylindricalRadius x^α := by
  let r := cylindricalRadius x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr.eq_or_lt with hr₀ | hrp
  · have hz : cylindricalRadius x = 0 := hr₀.symm
    rw [transportedDatumVorticity_axis_zero α χ A hz,
      transportedDatumVorticity_axis_zero α χ B hz, hz, Real.zero_rpow hα.ne']
    simp
  · unfold transportedDatumVorticity
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_azimuthalMap_apply]
    calc
      _ ≤ (2*datumDerivativeBound χ*c)*η*(r/c)^(α-1)*r :=
        mul_le_mul_of_nonneg_right (datumOverRadius_inverse_difference χ hα hα₁ hc hη hA hB hAB hrp) hr
      _ = _ := by rw [mul_assoc _ ((r/c)^_) r, radial_power_scaling hrp hc]; ring

private theorem cylindricalCoordinates_lipschitz : LipschitzWith 1 cylindricalCoordinates := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [cylindricalCoordinates, Prod.dist_eq, NNReal.coe_one, one_mul, max_le_iff]
  refine ⟨by simpa using cylindricalRadius_lipschitz.dist_le_mul x y, ?_⟩
  simpa only [dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (x-y) (2 : Fin 3)

private theorem cylindricalRadius_le_norm (x : Space) : cylindricalRadius x ≤ ‖x‖ := by
  have hz : cylindricalRadius 0 = 0 := by simp [cylindricalRadius]
  simpa only [hz, sub_zero] using cylindricalRadius_sub_le x 0

private theorem radius_add_axial_bound (x : Space) : ‖x‖ ≤ cylindricalRadius x + |x 2| := by
  have hr : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hr (abs_nonneg _))).mp
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hn
  have hR : cylindricalRadius x^2 = x 0^2 + x 1^2 := Real.sq_sqrt (by positivity)
  nlinarith only [hn, hR, sq_abs (x 2), mul_nonneg hr (abs_nonneg (x 2))]

/-- A common compact Cartesian support follows from the radial and signed axial
lower bounds for the inverse labels. -/
theorem transportedDatumVorticity_tsupport_subset {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) {A : Plane → Plane}
    (hA : MeridionalInverseBounds c A) :
    tsupport (transportedDatumVorticity α χ A) ⊆ closedBall 0 (4*c) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  let r := cylindricalRadius x
  let y := A (cylindricalCoordinates x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : initialVorticity α χ y.1 y.2 ≠ 0 := fun h => hx (by
    change datumOverRadius α χ y • azimuthalMap x = 0
    simp [datumOverRadius, h])
  obtain ⟨hyR, hyZ⟩ := initialVorticity_support_bounds hα hα₁ hs
  have hR : r ≤ 2*c := (div_le_iff₀ hc).mp ((hA.radial_lower r (x 2) hr).trans hyR)
  have hZ : |x 2| ≤ 2*c := (div_le_iff₀ hc).mp ((hA.abs_axial_lower r (x 2)).trans hyZ)
  rw [mem_closedBall, dist_zero_right]
  exact (radius_add_axial_bound x).trans (by change r+|x 2| ≤ 4*c; linarith)

private theorem radial_derivative_scaling {α r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (r/c)^(α-1) = c^(1-α)*r^(α-1) := by
  rw [Real.div_rpow hr.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le,
    show -(α-1) = 1-α by ring, mul_comm]

private def transportedGradientFactor (α c : ℝ) (χ : RingCutoff) : ℝ :=
  (1 + 3*datumDerivativeBound χ*c^2)*c^(1-α)

private theorem transportedGradientFactor_nonneg (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (χ : RingCutoff) :
    0 ≤ transportedGradientFactor α c χ := by
  unfold transportedGradientFactor
  have := datumDerivativeBound_nonneg χ
  positivity

private theorem transportedDatumVorticity_gradient {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) {A : Plane → Plane}
    (hA : MeridionalInverseBounds c A) {x : Space} (hr : 0 < cylindricalRadius x) :
    DifferentiableAt ℝ (transportedDatumVorticity α χ A) x ∧
    ‖fderiv ℝ (transportedDatumVorticity α χ A) x‖ ≤
      transportedGradientFactor α c χ*cylindricalRadius x^(α-1) := by
  let r := cylindricalRadius x
  let y := cylindricalCoordinates x
  let F := datumOverRadius α χ
  let g := fun w => F (A (cylindricalCoordinates w))
  let K := datumDerivativeBound χ
  have hK : 0 ≤ K := datumDerivativeBound_nonneg χ
  have hrc : 0 < r/c := div_pos hr hc
  have hR : r/c ≤ (A y).1 := hA.radial_lower r (x 2) hr.le
  have hpos : 0 < (A y).1 := hrc.trans_le hR
  have hcoords : DifferentiableAt ℝ cylindricalCoordinates x :=
    (differentiableAt_cylindricalRadius hr).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  have hF := (datumOverRadius_differentiableAt χ hα hα₁ hpos).hasFDerivAt
  have hcomp := (hA.differentiable y).hasFDerivAt.comp x hcoords.hasFDerivAt
  have hg : HasFDerivAt g ((fderiv ℝ F (A y)).comp
      ((fderiv ℝ A y).comp (fderiv ℝ cylindricalCoordinates x))) x := by
    simpa only [g, Function.comp_apply] using hF.comp x hcomp
  have hnormCoord : ‖fderiv ℝ cylindricalCoordinates x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ cylindricalCoordinates_lipschitz (x₀ := x)
  have hnormF : ‖fderiv ℝ F (A y)‖ ≤ (3*K)*(r/c)^(α-2) :=
    (datumOverRadius_fderiv_bound χ hα hα₁ hpos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hrc hR (by linarith)) (by positivity))
  have hnormg : ‖fderiv ℝ g x‖ ≤ (3*K)*(r/c)^(α-2)*c := by
    rw [hg.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hinner := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ A y)
      (fderiv ℝ cylindricalCoordinates x)).trans
        (mul_le_mul (hA.derivative_bound y) hnormCoord (norm_nonneg _) hc.le)
    rw [mul_one] at hinner
    exact mul_le_mul hnormF hinner (norm_nonneg _) (by positivity)
  have habsg : |g x| ≤ (r/c)^(α-1) :=
    (datumOverRadius_abs χ hα hα₁ hpos).trans (Real.rpow_le_rpow_of_nonpos hrc hR (by linarith))
  have hvec := hg.differentiableAt.hasFDerivAt.smul azimuthalMap.hasFDerivAt
  refine ⟨hvec.differentiableAt, ?_⟩
  change ‖fderiv ℝ (g • ⇑azimuthalMap) x‖ ≤ _
  rw [hvec.fderiv]
  calc
    _ ≤ |g x| * ‖azimuthalMap‖ + ‖fderiv ℝ g x‖ * r := by
      simpa only [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
        norm_azimuthalMap_apply] using norm_add_le (g x • azimuthalMap)
          ((fderiv ℝ g x).smulRight (azimuthalMap x))
    _ ≤ (r/c)^(α-1) + ((3*K)*(r/c)^(α-2)*c)*r := by
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) norm_azimuthalMap_le).trans habsg)
        (mul_le_mul_of_nonneg_right hnormg hr.le)
    _ = (1+3*K*c^2)*(r/c)^(α-1) := by
      rw [show α-2=(α-1)-1 by ring, Real.rpow_sub_one hrc.ne' (α-1)]
      field_simp [show r ≠ 0 from hr.ne', hc.ne']
    _ = _ := by rw [radial_derivative_scaling hr hc, ← mul_assoc]; rfl

private theorem transportedDatumVorticity_size {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) {A : Plane → Plane}
    (hA : MeridionalInverseBounds c A) (x : Space) :
    ‖transportedDatumVorticity α χ A x‖ ≤ c^(1-α)*cylindricalRadius x^α := by
  let r := cylindricalRadius x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr.eq_or_lt with hr₀ | hrp
  · have hz : cylindricalRadius x = 0 := hr₀.symm
    rw [transportedDatumVorticity_axis_zero α χ A hz, hz, Real.zero_rpow hα.ne']
    simp
  have hR := hA.radial_lower r (x 2) hr
  have hrc : 0 < r/c := div_pos hrp hc
  have hpos : 0 < (A (cylindricalCoordinates x)).1 := hrc.trans_le hR
  rw [transportedDatumVorticity, norm_smul, Real.norm_eq_abs, norm_azimuthalMap_apply]
  exact (mul_le_mul_of_nonneg_right ((datumOverRadius_abs χ hα hα₁ hpos).trans
    (Real.rpow_le_rpow_of_nonpos hrc hR (by linarith))) hr).trans_eq (radial_power_scaling hrp hc)

/-- The datum-specific physical field is continuous through the axis. -/
theorem transportedDatumVorticity_continuous {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) {A : Plane → Plane}
    (hA : MeridionalInverseBounds c A) : Continuous (transportedDatumVorticity α χ A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hr : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
  rcases hr.eq_or_lt with hr₀ | hrp
  · have hzero := transportedDatumVorticity_axis_zero α χ A hr₀.symm
    rw [ContinuousAt, hzero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (transportedDatumVorticity_size χ hα hα₁ hc hA)
    have h : ContinuousAt (fun w => c^(1-α)*cylindricalRadius w^α) x := (continuous_const.mul
      (cylindricalRadius_lipschitz.continuous.rpow_const (fun _ => Or.inr hα.le))).continuousAt (x := x)
    simpa only [ContinuousAt, hr₀.symm, Real.zero_rpow hα.ne', mul_zero] using h
  · exact (transportedDatumVorticity_gradient χ hα hα₁ hc hA hrp).1.continuousAt

private theorem distance_power {α d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    r^(α-1)*d = (d/r)^(1-α)*d^α := by
  rw [Real.div_rpow hd.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le,
    show -(1-α) = α-1 by ring, mul_right_comm, ← Real.rpow_add hd,
    show 1-α+α = 1 by ring, Real.rpow_one, mul_comm]

/-- The two radius bounds give a Hölder estimate with distinct coefficients
for the gradient contribution and the pointwise-size contribution. -/
private theorem holder_of_radius_bounds {α P G δ : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hP : 0 ≤ P) (hG : 0 ≤ G) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2) {f : Space → Space}
    (hsize : ∀ x, ‖f x‖ ≤ P*cylindricalRadius x^α)
    (hgrad : ∀ x, 0 < cylindricalRadius x → DifferentiableAt ℝ f x ∧
      ‖fderiv ℝ f x‖ ≤ G*cylindricalRadius x^(α-1)) (x y : Space) :
    ‖f x-f y‖ ≤ ((2:ℝ)^(1-α)*G*δ^(1-α) + 2*P*δ^(-α))*‖x-y‖^α := by
  have hnear₀ : 0 ≤ (2:ℝ)^(1-α)*G*δ^(1-α) := by positivity
  have hfar₀ : 0 ≤ 2*P*δ^(-α) := by positivity
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hα.ne']
  have hordered (a b : Space) (hab : a ≠ b) (hrab : cylindricalRadius b ≤ cylindricalRadius a) :
      ‖f a-f b‖ ≤ ((2:ℝ)^(1-α)*G*δ^(1-α) + 2*P*δ^(-α))*‖a-b‖^α := by
    let d := ‖a-b‖
    let r := cylindricalRadius a
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
    have hdα : 0 ≤ d^α := Real.rpow_nonneg hd.le _
    by_cases hnear : d ≤ δ*r
    · have hr : 0 < r := pos_of_mul_pos_right (hd.trans_le hnear) hδ.le
      have hr2 : 0 < r/2 := half_pos hr
      let U := closedBall a (r/2)
      have hdist : d ≤ r/2 := hnear.trans (by linarith [mul_le_mul_of_nonneg_right hδ₁ hr.le])
      have hU (w : Space) (hw : w ∈ U) : r/2 ≤ cylindricalRadius w := by
        rw [show U = closedBall a (r/2) from rfl, mem_closedBall, dist_comm w a, dist_eq_norm] at hw
        linarith [cylindricalRadius_sub_le a w]
      have hDiff (w : Space) (hw : w ∈ U) := (hgrad w (hr2.trans_le (hU w hw))).1
      have hBound (w : Space) (hw : w ∈ U) : ‖fderiv ℝ f w‖ ≤ G*(r/2)^(α-1) :=
        (hgrad w (hr2.trans_le (hU w hw))).2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr2 (hU w hw) (by linarith)) hG)
      have hb : b ∈ U := by simpa only [U, mem_closedBall, dist_comm b a, dist_eq_norm] using hdist
      have hLip := (convex_closedBall a (r/2)).norm_image_sub_le_of_norm_fderiv_le hDiff hBound
        hb (mem_closedBall_self hr2.le)
      have hratio : (d/r)^(1-α) ≤ δ^(1-α) :=
        Real.rpow_le_rpow (div_nonneg hd.le hr.le)
          ((div_le_iff₀ hr).mpr hnear) (by linarith)
      calc
        _ ≤ G*(r/2)^(α-1)*d := hLip
        _ = (2:ℝ)^(1-α)*G*(r^(α-1)*d) := by
          rw [radial_derivative_scaling hr two_pos]
          ring
        _ = (2:ℝ)^(1-α)*G*((d/r)^(1-α)*d^α) := by
          rw [distance_power hd hr]
        _ ≤ ((2:ℝ)^(1-α)*G*δ^(1-α))*d^α := by
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hdα)
            (by positivity : 0 ≤ (2:ℝ)^(1-α)*G)).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hfar₀) hdα
    · have hr_far : r ≤ d/δ := (le_div_iff₀ hδ).mpr (by linarith [lt_of_not_ge hnear])
      have hpow_a : r^α ≤ (d/δ)^α := Real.rpow_le_rpow hr₀ hr_far hα.le
      have hpow_b : cylindricalRadius b^α ≤ (d/δ)^α :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) (hrab.trans hr_far) hα.le
      calc
        _ ≤ ‖f a‖+‖f b‖ := norm_sub_le _ _
        _ ≤ P*(d/δ)^α+P*(d/δ)^α := add_le_add
          ((hsize a).trans (mul_le_mul_of_nonneg_left hpow_a hP))
          ((hsize b).trans (mul_le_mul_of_nonneg_left hpow_b hP))
        _ = (2*P*δ^(-α))*d^α := by
          rw [Real.div_rpow hd.le hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hnear₀) hdα
  rcases le_total (cylindricalRadius y) (cylindricalRadius x) with hy | hx
  · exact hordered x y hxy hy
  · simpa only [norm_sub_rev y x, norm_sub_rev (f y) (f x)] using hordered y x (Ne.symm hxy) hx

/-- Each inverse label map with the stated bounds gives a globally Hölder
physical vorticity at the exponent of the datum. -/
theorem transportedDatumVorticity_holder {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {A : Plane → Plane}, MeridionalInverseBounds c A → ∀ x y,
      ‖transportedDatumVorticity α χ A x - transportedDatumVorticity α χ A y‖ ≤ H*‖x-y‖^α := by
  let P := c^(1-α)
  let G := transportedGradientFactor α c χ
  have hP : 0 ≤ P := Real.rpow_nonneg hc.le _
  have hG : 0 ≤ G := transportedGradientFactor_nonneg α hc.le χ
  refine ⟨(2:ℝ)^(1-α)*G*(1/2)^(1-α) + 2*P*(1/2)^(-α), by positivity, ?_⟩
  intro A hA x y
  exact holder_of_radius_bounds hα (by linarith) hP hG (by norm_num : (0:ℝ)<1/2) le_rfl
    (transportedDatumVorticity_size χ hα hα₁ hc hA)
    (fun _ hr => transportedDatumVorticity_gradient χ hα hα₁ hc hA hr) x y

/-- The spatial Hölder seminorm grows at most cubically in the inverse-map bound. -/
theorem transportedDatumVorticity_holder_polynomial {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 1 ≤ c) {A : Plane → Plane}
    (hA : MeridionalInverseBounds c A) (x y : Space) :
    ‖transportedDatumVorticity α χ A x - transportedDatumVorticity α χ A y‖ ≤
      ((11+12*χ.derivSup)*c^3)*‖x-y‖^α := by
  let P := c^(1-α)
  let G := transportedGradientFactor α c χ
  let K := datumDerivativeBound χ
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hP : 0 ≤ P := Real.rpow_nonneg hc'.le _
  have hG : 0 ≤ G := transportedGradientFactor_nonneg α hc'.le χ
  have hK : 0 ≤ K := datumDerivativeBound_nonneg χ
  have h := holder_of_radius_bounds hα (by linarith) hP hG (by norm_num : (0:ℝ)<1/2) le_rfl
    (transportedDatumVorticity_size χ hα hα₁ hc' hA)
    (fun _ hr => transportedDatumVorticity_gradient χ hα hα₁ hc' hA hr) x y
  have hfirst : (2:ℝ)^(1-α)*G*(1/2)^(1-α) = G := by
    rw [mul_right_comm, ← Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1/2)]
    norm_num
  have hsecond : (1/2:ℝ)^(-α) ≤ 2 := by
    rw [one_div, Real.inv_rpow (by norm_num : (0:ℝ)≤2), ← Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      neg_neg]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : α ≤ 1)
  have hcα : P ≤ c := by
    simpa only [P, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hc (by linarith : 1-α ≤ 1)
  have hc2 : 1 ≤ c^2 := one_le_pow₀ hc
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [hfirst]
  calc
    _ ≤ G + 2*P*2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsecond (by positivity))
    _ = (5+3*K*c^2)*P := by change (1+3*K*c^2)*P + 2*P*2 = _; ring
    _ ≤ (5+3*K*c^2)*c := mul_le_mul_of_nonneg_left hcα (by positivity)
    _ ≤ ((5+3*K)*c^2)*c := by
      apply mul_le_mul_of_nonneg_right _ hc'.le
      linarith
    _ = _ := by dsimp [K, datumDerivativeBound]; ring

/-- Uniform derivative convergence of the inverse labels yields convergence
in the sup norm and in the full Hölder seminorm of the physical vorticity. -/
theorem transportedDatumVorticity_time_holder {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) {I : Set ℝ}
    {A : Plane → ℝ → Plane}
    (hA : ∀ s ∈ I, MeridionalInverseBounds c (A · s))
    (hD : ∀ t ∈ I, ∀ e > 0, ∀ᶠ s in 𝓝[I] t, ∀ y,
      ‖fderiv ℝ (A · s) y - fderiv ℝ (A · t) y‖ ≤ e) :
    let ω := fun s => transportedDatumVorticity α χ (A · s)
    (∀ s ∈ I, Continuous (ω s) ∧ tsupport (ω s) ⊆ closedBall 0 (4*c)) ∧
    ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t,
      (∀ x, ‖ω s x - ω t x‖ ≤ ε) ∧
      ∀ x y, ‖(ω s x - ω t x) - (ω s y - ω t y)‖ ≤ ε*‖x-y‖^α := by
  let ω := fun s => transportedDatumVorticity α χ (A · s)
  have hC (s : ℝ) (hs : s ∈ I) : Continuous (ω s) ∧ tsupport (ω s) ⊆ closedBall 0 (4*c) :=
    ⟨transportedDatumVorticity_continuous χ hα hα₁ hc (hA s hs),
      transportedDatumVorticity_tsupport_subset χ hα hα₁ hc (hA s hs)⟩
  refine ⟨hC, ?_⟩
  intro t ht ε hε
  let P := 2*datumDerivativeBound χ*c*c^(1-α)
  let G := 2*transportedGradientFactor α c χ
  let Q := P*(4*c)^α
  let K := (2:ℝ)^(1-α)*G
  have hP : 0 ≤ P := by dsimp [P]; have := datumDerivativeBound_nonneg χ; positivity
  have hG : 0 ≤ G := mul_nonneg zero_le_two (transportedGradientFactor_nonneg α hc.le χ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hα' : 0 < 1-α := by linarith
  have hlim : Tendsto (fun δ : ℝ => K*δ^(1-α)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_const.mul (continuous_id.rpow_const
      (fun _ => Or.inr hα'.le))).continuousAt (x := (0:ℝ)) (f := fun δ => K*δ^(1-α))
    simpa only [ContinuousWithinAt, Real.zero_rpow hα'.ne', mul_zero] using
      (h.continuousWithinAt (s := Ioi 0))
  have hδupper : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1/2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  obtain ⟨δ, hδε, hδ₁, hδ⟩ := ((hlim.eventually (Iio_mem_nhds (half_pos hε))).and
    (hδupper.and self_mem_nhdsWithin)).exists
  change 0 < δ at hδ
  let L := 2*P*δ^(-α)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let η := ε / (2*(Q+L+1))
  have hden : 0 < 2*(Q+L+1) := by positivity
  have hη : 0 < η := div_pos hε hden
  have hηeq : η*(Q+L+1) = ε/2 := by
    dsimp [η]
    field_simp
  have hηQ : Q*η ≤ ε/2 := by
    rw [mul_comm, ← hηeq]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  have hηL : L*η ≤ ε/2 := by
    rw [mul_comm, ← hηeq]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  filter_upwards [hD t ht η hη, self_mem_nhdsWithin] with s hs hsI
  let f := fun x => ω s x - ω t x
  have hsize (x : Space) : ‖f x‖ ≤ (P*η)*cylindricalRadius x^α :=
    transportedDatumVorticity_pointwise_difference χ hα hα₁ hc hη.le (hA s hsI) (hA t ht) hs x
  have hgrad (x : Space) (hr : 0 < cylindricalRadius x) :
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ G*cylindricalRadius x^(α-1) := by
    have hs' := transportedDatumVorticity_gradient χ hα hα₁ hc (hA s hsI) hr
    have ht' := transportedDatumVorticity_gradient χ hα hα₁ hc (hA t ht) hr
    refine ⟨hs'.1.sub ht'.1, ?_⟩
    change ‖fderiv ℝ (fun x => ω s x-ω t x) x‖ ≤ _
    rw [fderiv_fun_sub hs'.1 ht'.1]
    exact (norm_sub_le _ _).trans ((add_le_add hs'.2 ht'.2).trans_eq (by dsimp [G]; ring))
  constructor
  · intro x
    change ‖f x‖ ≤ ε
    by_cases hx : x ∈ closedBall (0:Space) (4*c)
    · have hxr : cylindricalRadius x ≤ 4*c :=
        (cylindricalRadius_le_norm x).trans (by simpa only [mem_closedBall, dist_zero_right] using hx)
      exact (hsize x).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) hxr hα.le) (mul_nonneg hP hη.le)).trans
          ((show P*η*(4*c)^α = Q*η by dsimp [Q]; ring).le.trans (hηQ.trans (by linarith))))
    · have hzs : ω s x = 0 := by
        by_contra hn
        exact hx ((hC s hsI).2 (subset_tsupport _ hn))
      have hzt : ω t x = 0 := by
        by_contra hn
        exact hx ((hC t ht).2 (subset_tsupport _ hn))
      simp [f, hzs, hzt, hε.le]
  · intro x y
    have hh := holder_of_radius_bounds hα (by linarith) (mul_nonneg hP hη.le) hG hδ hδ₁ hsize hgrad x y
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    change K*δ^(1-α) + 2*(P*η)*δ^(-α) ≤ ε
    rw [show 2*(P*η)*δ^(-α) = L*η by dsimp [L]; ring]
    exact (add_le_add hδε.le hηL).trans_eq (by ring)

/-- On the same slab, the Biot–Savart velocity has the full Hölder and kinetic
energy continuity required by the Euler definition. -/
theorem transportedDatum_biotSavart_continuousVelocityOn {α c : ℝ} (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1/3) (hc : 0 < c) {I : Set ℝ}
    {A : Plane → ℝ → Plane} (hA : ∀ s ∈ I, MeridionalInverseBounds c (A · s))
    (hD : ∀ t ∈ I, ∀ e > 0, ∀ᶠ s in 𝓝[I] t, ∀ y,
      ‖fderiv ℝ (A · s) y - fderiv ℝ (A · t) y‖ ≤ e) :
    ContinuousVelocityOn α I (fun x t => (4*Real.pi)⁻¹ •
      ∫ y, biotIntegrand (transportedDatumVorticity α χ (A · t)) x y) := by
  obtain ⟨hω, ht⟩ := transportedDatumVorticity_time_holder χ hα hα₁ hc hA hD
  obtain ⟨H, hH, hh⟩ := transportedDatumVorticity_holder χ hα hα₁ hc
  exact biotSavart_continuousVelocityOn hα (by linarith)
    (fun s hs => (hω s hs).1) (fun s hs => (hω s hs).2)
    (fun s hs => ⟨H, hH, hh (hA s hs)⟩) ht

end
end EulerBlowup
