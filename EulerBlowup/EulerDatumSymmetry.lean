import EulerBlowup.EulerIsometries
import EulerBlowup.ExteriorSymmetry
import EulerBlowup.InitialHolder

/-! Orthogonal symmetries of the explicit initial velocity and their persistence by uniqueness. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section

theorem initialVelocity_orthogonal {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (c s δ t : ℝ) (hc : c^2+s^2=1) (hd : δ^2=1) (ht : t^2=1) (x : Space) :
    initialVelocity α χ (exteriorOrthogonal c s δ t x) =
      exteriorOrthogonal c s δ t (initialVelocity α χ x) := by
  have full : reflectedCylindricalRing (univ : Set (ℝ × ℝ)) = univ := rfl
  have rep y : reflectedCutVelocity (initialVorticity α χ) univ y = initialVelocity α χ y := by
    rw [reflectedCutVelocity,full,Measure.restrict_univ]
    rfl
  simpa only [rep] using exterior_reflectedCut_orthogonal (B := univ) MeasurableSet.univ
    (cartesianInitialVorticity_continuous χ hp hα) (cartesianInitialVorticity_hasCompactSupport χ hp hα)
    (initialVorticity_odd α χ) c s δ t hc hd ht x

theorem orthogonal_symmetry_of_unique {α b : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (hb : 0<b)
    (he : ClassicalEulerOn α (Ico 0 b) u₀ u p) (hu : UniqueVelocityOnOverlap α b u₀ u)
    (O : Space ≃ₗᵢ[ℝ] Space) (h₀ : ∀ x, u₀ (O x) = O (u₀ x)) :
    ∀ s ∈ Ico 0 b, ∀ x, u (O x) s = O (u x s) := by
  have H := he.orthogonal O
  have hi : (fun x => O.symm (u₀ (O x))) = u₀ := funext fun x => by rw [h₀,O.symm_apply_apply]
  rw [hi] at H
  intro s hs x
  have e := hu b _ _ hb H x (show s∈Ico 0 (min b b) by simpa using hs)
  exact O.symm_apply_eq.mp e

theorem noSwirl_of_horizontal_symmetry {I : Set ℝ} {u : Space → ℝ → Space}
    (hsym : ∀ t∈I, ∀ c s δ : ℝ, c^2+s^2=1 → δ^2=1 → ∀ x,
      u (exteriorOrthogonal c s δ 1 x) t = exteriorOrthogonal c s δ 1 (u x t)) :
    NoSwirlOn I u := by
  let P := fun r z => meridionalEmbedding (r,z)
  refine ⟨fun r z t => u (P r z) t 0,fun r z t => u (P r z) t 2,?_⟩
  intro t ht x
  let r := cylindricalRadius x
  have hy : u (P r (x 2)) t 1 = 0 := by
    have fix : exteriorOrthogonal 1 0 (-1) 1 (P r (x 2)) = P r (x 2) := by
      ext i;fin_cases i <;> simp [exteriorOrthogonal,P,meridionalEmbedding_coords]
    have H := hsym t ht 1 0 (-1) (by norm_num) (by norm_num) (P r (x 2))
    rw [fix] at H
    have h := congrArg (fun y : Space => y 1) H
    simp [exteriorOrthogonal] at h
    linarith
  by_cases hr : r = 0
  · have eq : x 0^2+x 1^2=0 := by
      calc _ = r^2 := (Real.sq_sqrt (by positivity)).symm
           _ = 0 := by simp [hr]
    have x₀ : x 0=0 := by nlinarith [sq_nonneg (x 1)]
    have x₁ : x 1=0 := by nlinarith [sq_nonneg (x 0)]
    have hP : P r (x 2) = x := by ext i;fin_cases i <;> simp [P,meridionalEmbedding_coords,hr,x₀,x₁]
    have fix : exteriorOrthogonal (-1) 0 1 1 x = x := by ext i;fin_cases i <;> simp [exteriorOrthogonal,x₀,x₁]
    have H := hsym t ht (-1) 0 1 (by norm_num) (by norm_num) x
    rw [fix] at H
    have h := congrArg (fun y : Space => y 0) H
    simp [exteriorOrthogonal] at h
    have ux : u x t 0=0 := by linarith
    change u x t = WithLp.toLp 2 ![u (P r (x 2)) t 0*x 0/r,u (P r (x 2)) t 0*x 1/r,u (P r (x 2)) t 2]
    rw [hP] at hy ⊢
    ext i;fin_cases i <;> simp [x₀,x₁,ux,hy]
  · let c := x 0/r
    let s := x 1/r
    have hs : r^2=x 0^2+x 1^2 := Real.sq_sqrt (by positivity)
    have hcs : c^2+s^2=1 := by dsimp only [c,s];rw [div_pow,div_pow,← add_div,← hs,div_self (pow_ne_zero 2 hr)]
    have hP : exteriorOrthogonal c s 1 1 (P r (x 2)) = x := by
      ext i;fin_cases i <;> simp [exteriorOrthogonal,P,meridionalEmbedding_coords,c,s,div_mul_cancel₀ _ hr]
    have H := hsym t ht c s 1 hcs (by norm_num) (P r (x 2))
    rw [hP] at H
    change u x t = WithLp.toLp 2 ![u (P r (x 2)) t 0*x 0/r,u (P r (x 2)) t 0*x 1/r,u (P r (x 2)) t 2]
    rw [H]
    ext i;fin_cases i <;> simp [exteriorOrthogonal,hy,c,s] <;> ring

/-- On any interval of uniqueness, both the cylindrical and equatorial symmetries
follow from the Biot–Savart initial datum. -/
theorem euler_datum_symmetries {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (hb : 0<b)
    (he : ClassicalEulerOn α (Ico 0 b) (initialVelocity α χ) u p)
    (hu : UniqueVelocityOnOverlap α b (initialVelocity α χ) u) :
    NoSwirlOn (Ico 0 b) u ∧ ∀ s∈Ico 0 b, ∀ x, u (reflectAxial x) s = reflectAxial (u x s) := by
  have H (c s δ t : ℝ) (hc : c^2+s^2=1) (hd : δ^2=1) (ht : t^2=1) :=
    orthogonal_symmetry_of_unique hb he hu (exteriorOrthogonalEquiv c s δ t hc hd ht)
      (initialVelocity_orthogonal χ hp hα c s δ t hc hd ht)
  refine ⟨noSwirl_of_horizontal_symmetry (fun s hs c d δ hc hd => H c d δ 1 hc hd (by norm_num) s hs),?_⟩
  have O (x : Space) : exteriorOrthogonal 1 0 1 (-1) x = reflectAxial x := by
    ext i;fin_cases i <;> simp [exteriorOrthogonal,reflectAxial]
  intro s hs x
  simpa only [show (exteriorOrthogonalEquiv 1 0 1 (-1) (by norm_num) (by norm_num) (by norm_num) : Space → Space) =
    exteriorOrthogonal 1 0 1 (-1) from rfl,O] using H 1 0 1 (-1) (by norm_num) (by norm_num) (by norm_num) s hs x

end
end EulerBlowup
