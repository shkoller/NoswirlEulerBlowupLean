import EulerBlowup.ExteriorSymmetry
import EulerBlowup.EulerVorticityTransport

/-! The physical azimuthal component of the curl for a no-swirl velocity. -/
namespace EulerBlowup
open Set
noncomputable section
local notation "Plane" => ℝ × ℝ
private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- Curl transforms as an axial vector under rotations and coordinate reflections. -/
theorem velocityCurl_orthogonal {v : Space → Space} (hv : Differentiable ℝ v)
    (c s δ t : ℝ) (hcs : c^2+s^2=1) (hδ : δ^2=1) (ht : t^2=1)
    (heq : ∀ x, v (exteriorOrthogonal c s δ t x) = exteriorOrthogonal c s δ t (v x)) (x : Space) :
    velocityCurl v (exteriorOrthogonal c s δ t x) =
      (δ*t) • exteriorOrthogonal c s δ t (velocityCurl v x) := by
  let O := exteriorOrthogonalEquiv c s δ t hcs hδ ht
  let L := O.toContinuousLinearEquiv.toContinuousLinearMap
  let A := fderiv ℝ v x
  let B := fderiv ℝ v (O x)
  have hfun : v ∘ L = L ∘ v := funext heq
  have hd := congrArg (fun f : Space → Space => fderiv ℝ f x) hfun
  dsimp only at hd
  rw [fderiv_comp x (hv _) L.differentiableAt,L.fderiv,fderiv_comp x L.differentiableAt (hv x),L.fderiv] at hd
  have eq (y : Space) : B y = L (A (O.symm y)) := by
    have h := congrArg (fun C : Space →L[ℝ] Space => C (O.symm y)) hd
    change B (O (O.symm y)) = L (A (O.symm y)) at h
    rwa [O.apply_symm_apply] at h
  have inv (y : Space) : O.symm y = exteriorOrthogonal c (-δ*s) δ t y := rfl
  have i₀ : O.symm (e 0) = c • e 0 + (-δ*s) • e 1 := by
    rw [inv]
    ext i;fin_cases i <;> simp [exteriorOrthogonal,e,PiLp.add_apply,PiLp.smul_apply]
  have i₁ : O.symm (e 1) = s • e 0 + (δ*c) • e 1 := by
    rw [inv]
    ext i;fin_cases i <;> simp [exteriorOrthogonal,e,PiLp.add_apply,PiLp.smul_apply] <;>
      linear_combination s*hδ
  have i₂ : O.symm (e 2) = t • e 2 := by
    rw [inv]
    ext i;fin_cases i <;> simp [exteriorOrthogonal,e,PiLp.smul_apply]
  have d₀ := eq (e 0);have d₁ := eq (e 1);have d₂ := eq (e 2)
  rw [i₀,map_add,map_smul,map_smul] at d₀
  rw [i₁,map_add,map_smul,map_smul] at d₁
  rw [i₂,map_smul] at d₂
  have l (y : Space) : L y = exteriorOrthogonal c s δ t y := rfl
  rw [l] at d₀ d₁ d₂
  ext i
  fin_cases i
  · change B (e 1) 2 - B (e 2) 1 = (δ*t)*(c*(A (e 1) 2-A (e 2) 1)-δ*s*(A (e 2) 0-A (e 0) 2))
    rw [d₁,d₂]
    simp [exteriorOrthogonal,PiLp.smul_apply,PiLp.add_apply]
    linear_combination (s*t*(A (e 2) 0-A (e 0) 2))*hδ
  · change B (e 2) 0 - B (e 0) 2 = (δ*t)*(s*(A (e 1) 2-A (e 2) 1)+δ*c*(A (e 2) 0-A (e 0) 2))
    rw [d₂,d₀]
    simp [exteriorOrthogonal,PiLp.smul_apply,PiLp.add_apply]
    linear_combination -(c*t*(A (e 2) 0-A (e 0) 2))*hδ
  · change B (e 0) 1 - B (e 1) 0 = (δ*t)*(t*(A (e 0) 1-A (e 1) 0))
    rw [d₀,d₁]
    simp [exteriorOrthogonal,PiLp.smul_apply,PiLp.add_apply]
    linear_combination δ*(A (e 0) 1-A (e 1) 0)*hcs - δ*(A (e 0) 1-A (e 1) 0)*ht

private theorem noSwirl_horizontal {I : Set ℝ} {u : Space → ℝ → Space} (hn : NoSwirlOn I u)
    {t : ℝ} (ht : t ∈ I) (c s δ : ℝ) (hcs : c^2+s^2=1) (hδ : δ^2=1) (x : Space) :
    u (exteriorOrthogonal c s δ 1 x) t = exteriorOrthogonal c s δ 1 (u x t) := by
  obtain ⟨ur,uz,hu⟩ := hn
  rw [hu t ht,hu t ht,exteriorOrthogonal_radius c s δ 1 hcs hδ]
  ext i;fin_cases i <;> simp [exteriorOrthogonal] <;> ring

private theorem axisPlane_curl {I : Set ℝ} {u : Space → ℝ → Space} (hn : NoSwirlOn I u)
    {t : ℝ} (ht : t ∈ I) (hv : Differentiable ℝ (u · t)) (Y : Plane) :
    velocityCurl (u · t) (meridionalEmbedding Y) =
      WithLp.toLp 2 ![0,meridionalCurl (u · t) Y,0] := by
  let Ω := velocityCurl (u · t) (meridionalEmbedding Y)
  have fix : exteriorOrthogonal 1 0 (-1) 1 (meridionalEmbedding Y) = meridionalEmbedding Y := by
    ext i;fin_cases i <;> simp [exteriorOrthogonal,meridionalEmbedding_coords]
  have H := velocityCurl_orthogonal hv 1 0 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    (noSwirl_horizontal hn ht _ _ _ (by norm_num) (by norm_num)) (meridionalEmbedding Y)
  rw [fix] at H
  change Ω = _ • exteriorOrthogonal 1 0 (-1) 1 Ω at H
  ext i
  fin_cases i
  · have h := congrArg (fun x : Space => x 0) H
    change Ω 0 = 0
    simp [exteriorOrthogonal] at h
    linarith
  · rfl
  · have h := congrArg (fun x : Space => x 2) H
    change Ω 2 = 0
    simp [exteriorOrthogonal] at h
    linarith

theorem noSwirl_velocityCurl {I : Set ℝ} {u : Space → ℝ → Space} (hn : NoSwirlOn I u)
    {t : ℝ} (ht : t ∈ I) (hv : Differentiable ℝ (u · t)) :
    velocityCurl (u · t) = azimuthalVorticity (fun r z => meridionalCurl (u · t) (r,z)) := by
  funext x
  let r := cylindricalRadius x
  let Y : Plane := (r,x 2)
  let P := meridionalEmbedding Y
  have blk := axisPlane_curl hn ht hv Y
  by_cases hr : r = 0
  · have hsum : x 0^2+x 1^2=0 := by
      calc
        _ = r^2 := (Real.sq_sqrt (by positivity)).symm
        _ = 0 := by simp [hr]
    have h₀ : x 0=0 := by nlinarith [sq_nonneg (x 1)]
    have h₁ : x 1=0 := by nlinarith [sq_nonneg (x 0)]
    have hP : P=x := by ext i;fin_cases i <;> simp [P,Y,meridionalEmbedding_coords,hr,h₀,h₁]
    have fix : exteriorOrthogonal (-1) 0 1 1 x = x := by
      ext i;fin_cases i <;> simp [exteriorOrthogonal,h₀,h₁]
    have H := velocityCurl_orthogonal hv (-1) 0 1 1 (by norm_num) (by norm_num) (by norm_num)
      (noSwirl_horizontal hn ht _ _ _ (by norm_num) (by norm_num)) x
    rw [fix] at H
    have h := congrArg (fun v : Space => v 1) H
    simp [exteriorOrthogonal] at h
    change velocityCurl (u · t) P = _ at blk
    rw [hP] at blk
    rw [blk]
    have hz : meridionalCurl (u · t) Y = 0 := by
      change velocityCurl (u · t) P 1=0
      rw [hP];linarith
    ext i;fin_cases i <;> simp [hz,azimuthalVorticity,show cylindricalRadius x=0 from hr]
  · let c := x 0/r
    let s := x 1/r
    have hcs : c^2+s^2=1 := by
      have hs : r^2 = x 0^2+x 1^2 := Real.sq_sqrt (by positivity)
      dsimp only [c,s];rw [div_pow,div_pow,← add_div,← hs,div_self (pow_ne_zero 2 hr)]
    have hP : exteriorOrthogonal c s 1 1 P = x := by
      ext i;fin_cases i <;> simp [exteriorOrthogonal,P,Y,meridionalEmbedding_coords,c,s,div_mul_cancel₀ _ hr]
    have H := velocityCurl_orthogonal hv c s 1 1 hcs (by norm_num) (by norm_num)
      (noSwirl_horizontal hn ht _ _ _ hcs (by norm_num)) P
    rw [hP] at H
    change velocityCurl (u · t) P = _ at blk
    rw [H,blk]
    ext i;fin_cases i <;> simp [azimuthalVorticity,exteriorOrthogonal,PiLp.smul_apply,c,s,Y,r] <;> ring

/-- Equatorial symmetry of velocity gives odd meridional azimuthal vorticity. -/
theorem meridionalCurl_odd {v : Space → Space} (hv : Differentiable ℝ v)
    (hsym : ∀ x, v (reflectAxial x) = reflectAxial (v x)) (r z : ℝ) :
    meridionalCurl v (r,-z) = -meridionalCurl v (r,z) := by
  have O (x : Space) : exteriorOrthogonal 1 0 1 (-1) x = reflectAxial x := by
    ext i;fin_cases i <;> simp [exteriorOrthogonal,reflectAxial]
  have H := velocityCurl_orthogonal hv 1 0 1 (-1) (by norm_num) (by norm_num) (by norm_num)
    (fun x => by rw [O,O,hsym]) (meridionalEmbedding (r,z))
  have h := congrArg (fun x : Space => x 1) H
  simpa [meridionalCurl,O,meridionalEmbedding_coords,reflectAxial,PiLp.smul_apply] using h

end
end EulerBlowup
