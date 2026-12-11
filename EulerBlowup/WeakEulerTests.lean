import EulerBlowup.PicardPressurePrimitive
import EulerBlowup.NewtonCurl

/-! The integrated momentum equation tested against compactly supported solenoidal fields. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

/-- Integrating the Euler acceleration at fixed Cartesian position before testing
against a smooth spatial field eliminates pressure for every solenoidal test. -/
def WeakEulerMomentumOn (I : Set ℝ) (u : Space → ℝ → Space) : Prop :=
  ∀ a b : ℝ, a≤b → Icc a b ⊆ I → ∀ g : Space → Space, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ x, (fderiv ℝ g x).trace ℝ Space=0) →
    (∫ x, ⟪u x b-u x a+(∫ s in a..b, fderiv ℝ (u · s) x (u x s)),g x⟫)=0

/-- A continuous momentum increment annihilating the solenoidal tests is a gradient. -/
theorem exists_potential_of_solenoidal_tests {q : Space → Space} (cq : Continuous q)
    (weak : ∀ g : Space → Space, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ x, (fderiv ℝ g x).trace ℝ Space=0) → (∫ x, ⟪q x,g x⟫)=0) :
    ∃ p : Space → ℝ, ∀ x, HasGradientAt p (q x) x := by
  apply exists_pressure_primitive_of_weak_symmetry cq
  intro ψ test hs i j
  let e (k : Fin 3) : Space := EuclideanSpace.single k 1
  let d (k : Fin 3) := coordinateDerivative k ψ
  have reg (k) : ContDiff ℝ ∞ (d k) := coord_smooth test k
  have sup (k) : HasCompactSupport (d k) := hs.fderiv_apply ℝ (e k)
  let g := fun x => d j x • e i-d i x • e j
  have cg : ContDiff ℝ ∞ g := ((reg j).smul contDiff_const).sub ((reg i).smul contDiff_const)
  have sg : HasCompactSupport g := (sup j).smul_right.sub (sup i).smul_right
  have dv (x) : (fderiv ℝ g x).trace ℝ Space=0 := by
    have der k l := ((reg k).differentiable (by simp) x).hasFDerivAt.smul_const (e l)
    change _=0
    rw [show fderiv ℝ g x = _ from ((der j i).sub (der i j)).fderiv]
    simp only [ContinuousLinearMap.coe_sub, map_sub, ContinuousLinearMap.coe_smulRight,
      LinearMap.trace_smulRight]
    exact sub_eq_zero.mpr (congrFun (coordinateDerivative_comm_smooth test i j) x)
  have it (k l : Fin 3) : Integrable (fun x => q x k * d l x) volume :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp cq).mul (reg l).continuous)).integrable_of_hasCompactSupport (sup l).mul_left
  have expr (x) : ⟪q x,g x⟫=q x i*d j x-q x j*d i x := by
    have coord (l : Fin 3) : ⟪q x,e l⟫=q x l := by
      change inner ℝ (q x) (EuclideanSpace.single l (1:ℝ))=_
      exact (EuclideanSpace.inner_single_right l (1:ℝ) (q x)).trans (by simp)
    simp only [g,inner_sub_right,real_inner_smul_right,coord,mul_comm]
  have eq := weak g cg sg dv
  simp only [expr,integral_sub (it i j) (it j i),sub_eq_zero] at eq
  exact eq

end
end EulerBlowup
