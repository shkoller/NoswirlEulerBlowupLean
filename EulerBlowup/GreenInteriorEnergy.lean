import EulerBlowup.GreenInteriorApplication

/-! Integrating the interior velocity contribution to the Green first variation. -/
namespace EulerBlowup
open Set MeasureTheory MeasureTheory.Measure Real
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The singular disk term is integrated before the estimate is normalized by
the initial vorticity integral. All quantities refer to the same moving cut. -/
theorem coarseInterior_green_integral {α ρ K δ c : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : Continuous φ)
    (hd : ∀ Y∈upperRing α χ (n+1), DifferentiableAt ℝ φ Y)
    (hi : InjOn φ (upperRing α χ (n+1)))
    (hpos : ∀ Y∈upperRing α χ (n+1), 0<(φ Y).1 ∧ 0<(φ Y).2)
    (hj : ∀ Y∈upperRing α χ (n+1), (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap=Y.1)
    (hc₀ : 0<c) (hsep : ∀ Y∈upperRing α χ (n+1), ∀ Y'∈upperRing α χ (n+1), c*‖Y-Y'‖≤‖φ Y-φ Y'‖)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hρ : 0<ρ) (hK : 0≤K) (hδ : 0<δ) (hδ₁ : δ≤1/64)
    (hsource : ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ φ n ρ),
      ‖y‖ < ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    (hobs : ∀ Y∈upperRing α χ (n+1), meridionalRadius (φ Y)≤ρ/2) :
    let μ := ringMeasure α χ (n+1)
    let V := fun x : Plane => meridionalProjection (reflectedCutVelocity q (coarseInteriorImage α χ φ n ρ) (meridionalEmbedding x))
    let G := fun Y Z => meridionalGreen (φ Y) (φ Z)
    |2*π*(∫ Y, ∫ Z, greenSpatialD (φ Y) (φ Z) (V (φ Y))+greenSpatialD (φ Z) (φ Y) (V (φ Z)) ∂μ ∂μ)| ≤
      528*K*(1+log (1/δ))*(2*π*(∫ Y, ∫ Z, G Y Z ∂μ ∂μ))+
      2*π*μ.real univ*(2*K*ρ*δ*μ.real univ+160*π*K*initialR α (n+1)^(α-1)*δ*ρ^4) := by
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let V := fun x : Plane => meridionalProjection (reflectedCutVelocity q (coarseInteriorImage α χ φ n ρ) (meridionalEmbedding x))
  let G := fun Y Z => meridionalGreen (φ Y) (φ Z)
  let F := fun Y Z => greenSpatialD (φ Y) (φ Z) (V (φ Y))+greenSpatialD (φ Z) (φ Y) (V (φ Z))
  let D := fun Y Z => diskKernel (δ*ρ) (meridionalRadius (φ Y-φ Z))
  let a := 528*K*(1+log (1/δ))
  let b := 2*K*ρ*δ
  let p := 80*K*ρ^2
  let A := upperRing α χ (n+1)
  let m := μ.real univ
  let Q := initialR α (n+1)^(α-1)
  let d := 2*π*Q*δ*ρ^2
  have ha : 0≤a := by dsimp [a];positivity [log_nonneg ((one_le_div hδ).mpr (show δ≤1 by linarith))]
  have pp : 0≤p := by dsimp [p];positivity
  have hm : ∀ᵐ Y ∂μ, Y∈A := ringMeasure_ae_mem_upperRing α χ (n+1)
  have hrad (Y) (hY : Y∈A) : (φ Y).1≤ρ := by
    have H := hobs Y hY
    have h := meridionalRadius_sq (φ Y)
    nlinarith only [H,h,sq_nonneg (φ Y).2,show 0≤meridionalRadius (φ Y) from norm_nonneg _,hρ,
      mul_nonneg (sub_nonneg.mpr H) (show 0≤ρ/2+meridionalRadius (φ Y) by positivity [show 0≤meridionalRadius (φ Y) from norm_nonneg _])]
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ (n+1) hp hα
  have hGI : Integrable (fun P : Plane × Plane => G P.1 P.2) (μ.prod μ) :=
    integrable_meridionalGreen_of_label_separation hC hm hφ.measurable hc₀ hpos hrad hsep
  have hGouter : Integrable (fun Y => ∫ Z, G Y Z ∂μ) μ := hGI.integral_prod_left
  have hP : ∀ᵐ Y ∂μ, ∀ᵐ Z ∂μ, |F Y Z| ≤ a*G Y Z+b+p*D Y Z := by
    apply ae_ae_of_ae_prod (p := fun P : Plane × Plane => |F P.1 P.2| ≤ a*G P.1 P.2+b+p*D P.1 P.2)
    filter_upwards [quasiMeasurePreserving_fst.ae hm,quasiMeasurePreserving_snd.ae hm,ae_label_pair_ne hC] with P hY hZ hn
    exact coarseInterior_green_pair χ hp hα n hφ hc hs ho hρ hK hδ hδ₁ hsource (hpos _ hY) (hpos _ hZ)
      (fun h => hn (hi hY hZ h)) (hobs _ hY) (hobs _ hZ)
  have each : ∀ᵐ Y ∂μ, ‖∫ Z, F Y Z ∂μ‖ ≤ a*(∫ Z, G Y Z ∂μ)+(b*m+p*d) := by
    filter_upwards [hP,hGI.prod_right_ae] with Y hY hgi
    have hdisk := ring_interior_disk_bound χ hp hα (n+1) hφ hd hi (fun y h => (hpos y h).1) hj hrad hρ hδ (φ Y)
    have hi₀ : Integrable (fun Z => a*G Y Z+b) μ := (hgi.const_mul a).add (integrable_const b)
    have hi := hi₀.add (hdisk.1.const_mul p)
    have H := norm_integral_le_of_norm_le (f:=F Y) hi (hY.mono fun Z hZ => by simpa only [Real.norm_eq_abs] using hZ)
    simp only [Pi.add_apply] at H
    rw [integral_add hi₀ (hdisk.1.const_mul p),
      integral_add (hgi.const_mul a) (integrable_const b),integral_const_mul,integral_const,smul_eq_mul,integral_const_mul] at H
    exact H.trans (by dsimp only [d,Q,m]; nlinarith only [mul_le_mul_of_nonneg_left hdisk.2 pp])
  have hi' := (hGouter.const_mul a).add (integrable_const (μ:=μ) (b*m+p*d))
  have H := norm_integral_le_of_norm_le hi' each
  simp only [Pi.add_apply] at H
  rw [integral_add (hGouter.const_mul a) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul,Real.norm_eq_abs] at H
  change |2*π*(∫ Y, ∫ Z, F Y Z ∂μ ∂μ)| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*π)]
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0≤2*π)).trans_eq (by dsimp [a,b,p,m,d,Q,G];ring)

/-- Both interior coefficients, including the disk error, have uniform time
integrals at the manuscript cutoff δ=R⁸, even with the first-power singularity. -/
theorem stage_interior_green_coefficients {α t ρ : ℝ} (χ : RingCutoff) (hp : 0<α)
    (hα : α<1/3) (n : ℕ) (ht : 0≤t) (hcap : t≤2*((10:ℝ)^22*lambda α)^8)
    (hρ : 0≤ρ) (hρ₁ : ρ≤1) :
    let R := initialR α (n+1)
    let δ := R^8
    let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*
      (initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
    let m := (ringMeasure α χ (n+1)).real univ
    (0<δ ∧ δ≤1/64) ∧ t*(528*K*(1+log (1/δ))) < exp (-103:ℝ) ∧
      t*2*π*(2*K*ρ*δ*m+160*π*K*R^(α-1)*δ*ρ^4) < 100*exp (-103:ℝ)*R^(3+α) := by
  let R := initialR α (n+1)
  let Z := initialZ α (n+1)
  let m := (ringMeasure α χ (n+1)).real univ
  let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*
      (initialR α n^(α-1)*supportClockFloor α n*Z)
  have hR : 0<R := initialR_pos α hp hα (n+1)
  have hZ : Z≤1 := (initialZ_le_geometric α hp hα (n+1)).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hR₁ : R≤1 := (initialR_le_initialZ α hp hα (n+1)).trans hZ
  have hhalf : R≤1/2 := by
    apply (initialR_le_initialZ α hp hα (n+1)).trans
    apply (initialZ_le_geometric α hp hα (n+1)).trans
    rw [pow_succ];exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)).trans_eq (by norm_num)
  have hm := (ringMeasure_mass_upper α χ (n+1) hp hα).trans (mul_le_of_le_one_right (by positivity) hZ)
  change m ≤ 2*R^(1+α) at hm
  have hK : 0≤K := by dsimp [K,supportClockFloor,Z];positivity [initialR_pos α hp hα n,initialZ_pos α (n+1)]
  have hρ4 : ρ^4≤1 := pow_le_one₀ hρ hρ₁
  have hlog : log (1/R^8)=8*log (1/R) := by rw [one_div,log_inv,log_pow,one_div,log_inv];push_cast;ring
  have hl : 0≤log (1/R) := log_nonneg ((one_le_div hR).mpr hR₁)
  have H : 528*t*K*(1+8*log (1/R)) < exp (-103:ℝ) := by
    simpa only [K,R,Z,supportClockFloor,mul_assoc] using stage_interior_coefficient hp hα n ht hcap
  have hmain : 528*t*K < exp (-103:ℝ) := lt_of_le_of_lt
    (le_mul_of_one_le_right (by positivity) (show 1≤1+8*log (1/R) by linarith)) H
  have power (e : ℝ) (he : 3+α≤e+8) : R^e*R^8 ≤ R^(3+α) := by
    rw [←Real.rpow_ofNat R 8,←rpow_add hR];exact rpow_le_rpow_of_exponent_ge hR hR₁ he
  have htri : ρ*(R^8*m)≤2*R^(3+α) := by
    apply (mul_le_of_le_one_left (by positivity [measureReal_nonneg (μ:=ringMeasure α χ (n+1)) (s:=univ)] : 0≤R^8*m) hρ₁).trans
    have hh := mul_le_mul_of_nonneg_left hm (pow_nonneg hR.le 8)
    nlinarith only [hh,power (1+α) (by linarith)]
  have hq : R^(α-1)*R^8*ρ^4 ≤ R^(3+α) :=
    (mul_le_of_le_one_right (by positivity) hρ4).trans (power (α-1) (by linarith))
  change (0<R^8 ∧ R^8≤1/64) ∧ t*(528*K*(1+log (1/R^8))) < _ ∧ _
  refine ⟨⟨pow_pos hR _,(pow_le_pow_left₀ hR.le hhalf 8).trans (by norm_num)⟩,?_,?_⟩
  · rw [hlog];exact (by linarith only [H])
  have hinner : 2*K*ρ*R^8*m+160*π*K*R^(α-1)*R^8*ρ^4 ≤ (4+160*π)*K*R^(3+α) := by
    nlinarith only [mul_le_mul_of_nonneg_left htri (show 0≤2*K by positivity),
      mul_le_mul_of_nonneg_left hq (show 0≤160*π*K by positivity)]
  have hnum : 2*π*(4+160*π) ≤ 100*528 := by
    have hh := mul_le_mul pi_lt_four.le (show 4+160*π≤4+160*4 by linarith [pi_lt_four]) (by positivity) (by norm_num : (0:ℝ)≤4)
    nlinarith only [hh]
  change t*2*π*(2*K*ρ*R^8*m+160*π*K*R^(α-1)*R^8*ρ^4) < _
  nlinarith only [mul_le_mul_of_nonneg_left hinner (show 0≤t*2*π by positivity),
    mul_le_mul_of_nonneg_right hnum (show 0≤t*K*R^(3+α) by positivity),
    mul_lt_mul_of_pos_right hmain (show 0<100*R^(3+α) by positivity)]

end
end EulerBlowup
