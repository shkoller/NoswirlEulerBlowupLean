import EulerBlowup.PicardSolenoidal
import EulerBlowup.VorticityDivergence

/-! The weak spatial identity relating vortex stretching to the convective acceleration. -/
namespace EulerBlowup
open MeasureTheory Set Filter Function
open scoped Topology ContDiff
noncomputable section

private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem split_vector (v : Space) : v = ∑ i : Fin 3, v i • e i := by
  ext j; fin_cases j <;> simp [e,Fin.sum_univ_three]

private theorem split_test (D : Space →L[ℝ] ℝ) (u : Space) :
    D u = ∑ i : Fin 3, u i * D (e i) := by
  nth_rw 1 [split_vector u]
  simp only [map_sum,map_smul,smul_eq_mul]

private theorem split_diff (D : Space →L[ℝ] Space) (u : Space) (j : Fin 3) :
    D u j = ∑ i : Fin 3, u i * D (e i) j := by
  nth_rw 1 [split_vector u]
  simp [Fin.sum_univ_three]

private def kinetic (v : Space → Space) (x : Space) :=
  (v x 0)^2/2+(v x 1)^2/2+(v x 2)^2/2

private theorem kinetic_derivative {v : Space → Space} (reg : Differentiable ℝ v) (x) (j : Fin 3) :
    coordinateDerivative j (kinetic v) x =
      v x 0 * fderiv ℝ v x (e j) 0 + v x 1 * fderiv ℝ v x (e j) 1 + v x 2 * fderiv ℝ v x (e j) 2 := by
  have dv (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (reg x).hasFDerivAt
  have half (i : Fin 3) := (hasFDerivAt_const ((2:ℝ)⁻¹) x).mul ((dv i).pow 2)
  have hk := ((half 0).add (half 1)).add (half 2)
  change fderiv ℝ (kinetic v) x (e j)=_
  have eq := congrArg (fun L : Space →L[ℝ] ℝ => L (e j)) hk.fderiv
  have qeq : kinetic v=(fun y => ((2:ℝ)⁻¹ * (v y 0)^2+(2:ℝ)⁻¹*(v y 1)^2)+(2:ℝ)⁻¹*(v y 2)^2) := by
    funext y; dsimp [kinetic]; ring
  rw [qeq]
  refine eq.trans ?_
  simp [ContinuousLinearMap.comp_apply]; ring

/-- The pointwise algebra after the divergence-free vortex vector has been
tested against ψ times the i-th component of the velocity. -/
private theorem contraction {v : Space → Space} (hv : Differentiable ℝ v) (x : Space)
    (i : Fin 3) (D : Space →L[ℝ] ℝ) :
    let W := velocityCurl v x
    let drift := fderiv ℝ v x (v x)
    D (v x)*W i - D W*v x i + drift (i+1)*D (e (i+2))-drift (i+2)*D (e (i+1)) =
      coordinateDerivative (i+1) (kinetic v) x * D (e (i+2)) -
      coordinateDerivative (i+2) (kinetic v) x * D (e (i+1)) := by
  intro W drift
  rw [split_test D (v x),split_test D W,kinetic_derivative hv,kinetic_derivative hv]
  dsimp only [drift,W]
  rw [split_diff,split_diff]
  fin_cases i <;> simp [velocityCurl,e,Fin.sum_univ_three] <;> ring

/-- For each coordinate component of the tested vorticity equation the
convective term is the negative of its contribution to the tested curl. -/
theorem picard_convective_curl_test {v : Space → Space} (reg : ContDiff ℝ 1 v)
    (sol : ∀ q : Space → ℝ, ContDiff ℝ 1 q → (∫ x, fderiv ℝ q x (velocityCurl v x))=0)
    (ψ : Space → ℝ) (test : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) (i : Fin 3) :
    let Ω := velocityCurl v
    let c := fun x => fderiv ℝ v x (v x)
    (∫ x, fderiv ℝ ψ x (v x)*Ω x i + ψ x*fderiv ℝ v x (Ω x) i) +
      (componentPairing c (i+1) (coordinateDerivative (i+2) ψ) -
       componentPairing c (i+2) (coordinateDerivative (i+1) ψ))=0 := by
  intro Ω c
  have dr := reg.differentiable one_ne_zero
  have vr (k : Fin 3) : ContDiff ℝ 1 (fun x => v x k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp reg
  have kr : ContDiff ℝ 1 (kinetic v) := ((((vr 0).pow 2).div_const 2).add (((vr 1).pow 2).div_const 2)).add (((vr 2).pow 2).div_const 2)
  have tc : ContDiff ℝ 1 ψ := test.of_le (by simp)
  have dc := tc.continuous_fderiv one_ne_zero
  have wc : Continuous Ω := curlOfGradient.continuous.comp (reg.continuous_fderiv one_ne_zero)
  have cc : Continuous c := (reg.continuous_fderiv one_ne_zero).clm_apply reg.continuous
  have wi (j : Fin 3) : Continuous (fun x => Ω x j) := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp wc
  have ci (j : Fin 3) : Continuous (fun x => c x j) := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cc
  have dq (j k : Fin 3) : Integrable (fun x => c x j * coordinateDerivative k ψ x) :=
    ((ci j).mul (coord_smooth test k).continuous).integrable_of_hasCompactSupport (compact.fderiv_apply ℝ _).mul_left
  have kq (j k : Fin 3) : Integrable (fun x => coordinateDerivative j (kinetic v) x * coordinateDerivative k ψ x) :=
    (((kr.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (coord_smooth test k).continuous).integrable_of_hasCompactSupport
      (compact.fderiv_apply ℝ _).mul_left
  have wv : Integrable (fun x => fderiv ℝ ψ x (v x)*Ω x i) :=
    ((dc.clm_apply reg.continuous).mul (wi i)).integrable_of_hasCompactSupport
      (compact.fderiv ℝ |>.mono (fun x h => by contrapose! h; have he := notMem_support.mp h; simp [he])).mul_right
  have vw : Integrable (fun x => fderiv ℝ ψ x (Ω x)*v x i) :=
    ((dc.clm_apply wc).mul (vr i).continuous).integrable_of_hasCompactSupport
      (compact.fderiv ℝ |>.mono (fun x h => by contrapose! h; have he := notMem_support.mp h; simp [he])).mul_right
  have stretch : Integrable (fun x => ψ x*fderiv ℝ v x (Ω x) i) :=
    (tc.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ((reg.continuous_fderiv one_ne_zero).clm_apply wc))).integrable_of_hasCompactSupport
      compact.mul_right
  have fv (x) : fderiv ℝ (fun y => v y i) x = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ v x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (dr x).hasFDerivAt).fderiv
  have zero := sol (fun x => ψ x*v x i) (tc.mul (vr i))
  have product (x) : fderiv ℝ (fun y => ψ y*v y i) x (Ω x) =
      fderiv ℝ ψ x (Ω x)*v x i+ψ x*fderiv ℝ v x (Ω x) i := by
    rw [fderiv_fun_mul (tc.differentiable one_ne_zero x) ((vr i).differentiable one_ne_zero x),fv]
    simp [smul_eq_mul]; ring
  change (∫ x, fderiv ℝ (fun y => ψ y*v y i) x (Ω x))=0 at zero
  simp_rw [product] at zero
  rw [integral_add vw stretch] at zero
  have kin (j k : Fin 3) := integral_mul_coord kr ((coord_smooth test k).of_le (by simp))
    (compact.fderiv_apply ℝ _) j
  have cancel : (∫ x, coordinateDerivative (i+1) (kinetic v) x * coordinateDerivative (i+2) ψ x) -
      (∫ x, coordinateDerivative (i+2) (kinetic v) x * coordinateDerivative (i+1) ψ x)=0 := by
    have a := kin (i+1) (i+2)
    have b := kin (i+2) (i+1)
    rw [coordinateDerivative_comm_smooth test (i+1) (i+2)] at a
    linarith only [a,b]
  have algebra := integral_congr_ae (μ := volume) (Eventually.of_forall (fun x => contraction dr x i (fderiv ℝ ψ x)))
  change (∫ x, (fderiv ℝ ψ x (v x)*Ω x i-fderiv ℝ ψ x (Ω x)*v x i +
    c x (i+1)*coordinateDerivative (i+2) ψ x)-c x (i+2)*coordinateDerivative (i+1) ψ x) =
    ∫ x, coordinateDerivative (i+1) (kinetic v) x*coordinateDerivative (i+2) ψ x-
      coordinateDerivative (i+2) (kinetic v) x*coordinateDerivative (i+1) ψ x at algebra
  have int₁ := integral_sub ((wv.sub vw).add (dq (i+1) (i+2))) (dq (i+2) (i+1))
  have int₂ := integral_add (wv.sub vw) (dq (i+1) (i+2))
  simp only [Pi.add_apply,Pi.sub_apply] at int₁ int₂
  rw [int₁,int₂,integral_sub wv vw,integral_sub (kq _ _) (kq _ _),cancel] at algebra
  rw [integral_add wv stretch]
  unfold componentPairing
  linarith only [zero,algebra]

end
end EulerBlowup
