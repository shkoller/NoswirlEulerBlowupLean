import EulerBlowup.CurlRegularity

namespace EulerBlowup
open MeasureTheory
noncomputable section

/-- Pointwise curl recovery for a compact weakly divergence-free source. -/
theorem velocityCurl_biotSavart_of_solenoidal {w : Space → Space}
    (hc : Continuous w) (hs : HasCompactSupport w)
    (hsol : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (w y)) = 0)
    (hu : ContDiff ℝ 1 (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand w x y)) :
    velocityCurl (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand w x y) = w := by
  let u := velocityCurl (newtonPotential w)
  have heq : u = fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand w x y :=
    funext (velocityCurl_newtonPotential hc hs)
  rw [←heq] at hu ⊢
  have component (i : Fin 3) : ContDiff ℝ 1 (fun x => u x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hderiv (i j : Fin 3) (x : Space) :
      coordinateDerivative j (fun y => u y i) x = fderiv ℝ u x (EuclideanSpace.single j 1) i :=
    congrArg (fun d : Space →L[ℝ] ℝ => d (EuclideanSpace.single j 1))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv)
  have hcurl (i : Fin 3) (x : Space) : velocityCurl u x i =
      coordinateDerivative (i + 1) (fun y => u y (i + 2)) x -
        coordinateDerivative (i + 2) (fun y => u y (i + 1)) x := by
    simp only [hderiv]
    rfl
  have hcont (i j : Fin 3) : Continuous (coordinateDerivative j (fun y => u y i)) :=
    ((component i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  ext x i
  have hl : Continuous (fun y => velocityCurl u y i) :=
    ((hcont _ _).sub (hcont _ _)).congr (fun y => (hcurl i y).symm)
  have hr : Continuous (fun y => w y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
  apply congrFun (f := fun y => velocityCurl u y i) (g := fun y => w y i) _ x
  apply Measure.eq_of_ae_eq (μ := volume) _ hl hr
  apply ae_eq_of_integral_contDiff_smul_eq hl.locallyIntegrable hr.locallyIntegrable
  intro ψ hψ ht
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hi (l j : Fin 3) : Integrable (fun y => coordinateDerivative j (fun z => u z l) y * ψ y) :=
    ((hcont l j).mul hψ₁.continuous).integrable_of_hasCompactSupport ht.mul_left
  have hp (l j : Fin 3) := integral_mul_coord (component l) hψ₁ ht j
  simp only [smul_eq_mul, mul_comm (ψ _), hcurl, sub_mul]
  rw [integral_sub (hi _ _) (hi _ _), ← neg_eq_iff_eq_neg.mpr (hp _ _),
    ← neg_eq_iff_eq_neg.mpr (hp _ _), neg_sub_neg]
  exact newtonPotential_weak_curl_curl hc hs hsol i hψ ht

end
end EulerBlowup
