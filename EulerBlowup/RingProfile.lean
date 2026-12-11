import EulerBlowup.InitialSupport

/-! Cartesian expressions for a single upper vortex ring and axial reflection. -/

namespace EulerBlowup

noncomputable section

def singleRingVorticity (α : ℝ) (χ : RingCutoff) (a b : ℝ) (x : Space) : Space :=
  ((cylindricalRadius x ^ α *
      (χ.toFun (cylindricalRadius x / a) * χ.toFun (x 2 / b))) / cylindricalRadius x) •
    WithLp.toLp 2 ![-x 1, x 0, 0]

def reflectAxial (x : Space) : Space := WithLp.toLp 2 ![x 0, x 1, -x 2]

@[simp] theorem reflectAxial_zero (x : Space) : reflectAxial x 0 = x 0 := rfl
@[simp] theorem reflectAxial_one (x : Space) : reflectAxial x 1 = x 1 := rfl
@[simp] theorem reflectAxial_two (x : Space) : reflectAxial x 2 = -x 2 := rfl
@[simp] theorem cylindricalRadius_reflectAxial (x : Space) :
    cylindricalRadius (reflectAxial x) = cylindricalRadius x := rfl

theorem norm_reflectAxial_sub (x y : Space) : ‖reflectAxial x - reflectAxial y‖ = ‖x - y‖ := by
  have h := EuclideanSpace.real_norm_sq_eq (reflectAxial x - reflectAxial y)
  have h' := EuclideanSpace.real_norm_sq_eq (x - y)
  rw [Fin.sum_univ_three] at h h'
  change ‖reflectAxial x - reflectAxial y‖ ^ 2 =
    (x 0 - y 0)^2 + (x 1 - y 1)^2 + (-x 2 - -y 2)^2 at h
  change ‖x - y‖ ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2 at h'
  nlinarith [norm_nonneg (reflectAxial x - reflectAxial y), norm_nonneg (x - y)]

end

end EulerBlowup
