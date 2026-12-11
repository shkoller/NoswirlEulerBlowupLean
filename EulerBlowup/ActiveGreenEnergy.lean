import EulerBlowup.GreenEnergyClosure

/-! The clock-weighted pair integral on the closed trial interval. -/
namespace EulerBlowup
open Set MeasureTheory MeasureTheory.Measure Real Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

private theorem meridional_cross_le (v w : Space) :
    |-v 2*w 0+v 0*w 2| ≤ 2*‖v‖*‖w‖ := by
  have coord (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_neg,abs_mul]
  have h i j := mul_le_mul (coord v i) (coord w j) (abs_nonneg _) (norm_nonneg _)
  linarith only [h 2 0,h 0 2]

private theorem coarse_cut_congr {α : ℝ} (χ : RingCutoff) (φ : Plane → ℝ → Plane) (n : ℕ)
    (D D' : ℝ → Set Plane) (t : ℝ) (h : D t=D' t) :
    coarseHalfStrain α χ φ n D t = coarseHalfStrain α χ φ n D' t := by
  simp only [coarseHalfStrain,h]

private theorem weighted_green_slope {w e S L O I V F k B T : ℝ}
    (hT : 0<T) (hS : S≤0) (hk : 0≤k) (hB : 0≤B) (hF : 0≤F)
    (hL : w*L+(2*S*w)*e≤0) (hO : w*O≤k*(-S/2)*F)
    (hI : T*(w*I) ≤ exp (-103)*F+100*exp (-103)*B)
    (hV : T*(w*V) ≤ exp (-110)*B) :
    (2*S*w)*e+w*(L+O+I+V) ≤ (k*(-S/2)+102*exp (-103)/T)*(F+B) := by
  have heps : exp (-110:ℝ)≤exp (-103) := exp_le_exp.mpr (by norm_num)
  have hsmall := (le_div_iff₀ hT).mpr (show (w*I+w*V)*T ≤
    exp (-103)*F+101*exp (-103)*B by nlinarith only [hI,hV,mul_le_mul_of_nonneg_right heps hB])
  have hposK := mul_nonneg (mul_nonneg hk (by linarith : 0≤ -S/2)) hB
  have heF := mul_nonneg (div_nonneg (exp_pos (-103)).le hT.le) hF
  have heB := mul_nonneg (div_nonneg (exp_pos (-103)).le hT.le) hB
  simp only [div_eq_mul_inv] at hsmall heF heB ⊢
  nlinarith only [hL,hO,hsmall,hposK,heF,heB]

set_option maxHeartbeats 480000 in
/-- All velocity terms are evaluated at the same time. The hypotheses on
the coarser moving cut and on the radial images are the stage trial bounds. -/
theorem euler_active_green_energy {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s∈Icc 0 b, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s∈Icc 0 b, Continuous (azimuthalVorticity (q s)) ∧ HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (ht : ∀ s∈Icc 0 b, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hfine : ∀ s∈Icc 0 b, ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1 ≤ 5*supportClockFloor α k*initialZ α k)
    (hsource : ∀ s∈Icc 0 b, let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      let ρ := stageInteriorRadius α n J
      let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ), ‖y‖<ρ ∧ ‖azimuthalVorticity (q s) y‖*ρ ≤ K*cylindricalRadius y)
    (hrad : ∀ s∈Icc 0 b, ∀ Y∈upperRing α χ (n+1), let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      meridionalRadius (φ Y s)≤5*max (J^2) (supportClockFloor α (n+1))*initialZ α (n+1) ∧ J^2*(φ Y s).1≤5*initialR α (n+1))
    (hcap : b≤2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b)
    (hclock : -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s) ≤ lambda α*((2:ℝ)^(n+2)-1)) :
    let μ := ringMeasure α χ (n+1)
    let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1)
    J s^4*ringGreenEnergy μ φ s < 600*initialR α (n+1)^(3+α)*μ.real univ := by
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W (n+1)
  let R := initialR α (n+1)
  let Z := initialZ α (n+1)
  let m := μ.real univ
  let B := R^(3+α)*m
  let δ := R^8
  let L := lambda α*((2:ℝ)^(n+2)-1)
  let C := 4000*sqrt L
  let k := 178200/C^2
  let T := 2*((10:ℝ)^22*lambda α)^8
  let E := ringGreenEnergy μ φ
  let F := fun t => J t^4*E t
  let K := 5*C*(initialR α n^(α-1)*supportClockFloor α n*Z)
  let ρ := fun t => stageInteriorRadius α n (J t)
  let a := coarseHalfStrain α χ φ (n+1) (fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)})
  have hR : 0<R := initialR_pos α hp hα _
  have hZ : 0<Z := initialZ_pos α _
  have hm : 0<m := lt_of_lt_of_le (by positivity : 0 < R^(1+α)*Z/16) (ringMeasure_mass_lower α χ (n+1) hp hα)
  have hB : 0<B := mul_pos (rpow_pos_of_pos hR _) hm
  have hL : 0<L := mul_pos (lambda_pos α hp hα) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  have hlambda := lambda_pos α hp hα
  have hT : 0<T := by dsimp [T];positivity
  have hK : 0≤K := by dsimp [K,C,supportClockFloor];positivity [initialR_pos α hp hα n]
  have hk : 0≤k := div_nonneg (by norm_num) (sq_nonneg C)
  have plane t (h : t∈Icc 0 b) r : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0;rw [hrep t h]; exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom t (h : t∈Icc 0 b) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => plane t' (Icc_subset_Icc_right h.2 h'))
  have pos t (h : t∈Icc 0 b) l Y (hY : Y∈upperRing α χ l) := (geom t h).2.2.mapsTo ⟨hY.1,hY.2.1⟩
  have hφ := meridionalFlow_joint_continuous he hf hI
  have hw (i : ℕ) : ContinuousOn (W i) (Icc 0 b) := (labelStrain_continuousOn_interval χ hp hα i hφ
    (fun y hr hz t h => ((geom t h).2.2.mapsTo ⟨hr,hz⟩).2)).2
  have negW t (h : t∈Icc 0 b) i : W i t≤0 := by
    exact neg_nonpos.mpr (integral_nonneg_of_ae ((ringMeasure_ae_mem_upperRing α χ i).mono fun y hy => by
      have hz : 0 < (φ y t).2 := (pos t h i y hy).2
      change 0≤axialKernel (φ y t).1 (φ y t).2;unfold axialKernel;positivity))
  have hE t (h : t∈Icc 0 b) : 0≤E t := ringGreenEnergy_nonneg χ hp hα _ (geom t h).2.1 (pos t h _)
  have hF t (h : t∈Icc 0 b) : 0≤F t := mul_nonneg (pow_nonneg (ringClock_pos ..).le _) (hE t h)
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have hdiff (t) (h : t∈Ioo 0 b) : DifferentiableAt ℝ F t ∧ deriv F t ≤
      (k*(-(∑ i∈Finset.range (n+1), W i t)/2)+102*exp (-103)/T)*(F t+B) := by
    as_aux_lemma =>
      have h' := Ioo_subset_Icc_self h
      let Φ := (φ · t)
      let X := fun Y => meridionalEmbedding (Φ Y)
      let S := ∑ i∈Finset.range (n+1), W i t
      let inV := fun Y => meridionalProjection (reflectedCutVelocity (q t) (coarseInteriorImage α χ Φ n (ρ t)) (X Y))
      let outV := fun Y => meridionalProjection (reflectedCutVelocity (q t) (coarseExteriorImage α χ Φ n (ρ t)) (X Y)-
        exteriorLinear (2*a t) (X Y))
      let lin := fun Y => (a t*(Φ Y).1,-2*a t*(Φ Y).2)
      let V := fun Y => ∑' i, transportedRingVelocity α χ Φ (q t) (n+1+1+i) (X Y)
      let uRing := fun Y => transportedRingVelocity α χ Φ (q t) (n+1) (X Y)
      let f := fun Y => (Φ Y).1*(-uRing Y 2*V Y 0+uRing Y 0*V Y 2)
      let v := ringGreenVariation μ Φ
      have HJ := ringClock_pos W (n+1) t
      have HJ₁ : J t≤1 := by
        simpa using ringClock_le_earlier (W:=W) (k:=n+1) (s:=0) le_rfl h'.1 (fun i _ => (hw i).mono (Icc_subset_Icc_right h'.2))
          (fun i _ v hv => negW v (Icc_subset_Icc_right h'.2 hv) i)
      have HJ₄ : J t^4≤1 := pow_le_one₀ HJ.le HJ₁
      have ⟨hC,hρ,hρ₁,heq⟩ := stageInteriorRadius_bounds hp hα n HJ HJ₁
      change 24≤C at hC
      change 0<ρ t at hρ
      change ρ t<1 at hρ₁
      have obs Y (hy : Y∈upperRing α χ (n+1)) : meridionalRadius (Φ Y) ≤ ρ t/C := by
        apply (le_div_iff₀ (show 0<C by linarith)).mpr
        rw [show ρ t=C*(5*max ((J t)^2) (supportClockFloor α (n+1))*Z) from heq,mul_comm C]
        exact mul_le_mul_of_nonneg_right (hrad t h' Y hy).1 (by linarith)
      have big : ρ t/C≤2*ρ t/C := by gcongr;linarith
      have half : ρ t/C≤ρ t/2 := div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith)
      have G := geom t h'
      have hd := (hf.2.1 t (hI h')).differentiable one_ne_zero
      have hj Y := euler_meridional_volume he hn hf hI Y h'
      have eq := (euler_green_stage_variation χ hp hα n he hn hf hI h plane (hrep t h') (hq t h').1 (hq t h').2.1
        (hq t h').2.2 (ht t h') (ρ t) (a t)).2
      change HasDerivAt E (v lin+v outV+v inV+4*π*(∫ Y, f Y ∂μ)) t at eq
      have HL := euler_ring_clock_weighted_exterior_linear χ hp hα (n+1) he hn hf hI h' hrep hq
        (fun Y hy => ht t h' Y ⟨hy.1,hy.2.1⟩) ρ
      have HD := HL.1.hasDerivAt (Icc_mem_nhds h.1 h.2)
      change HasDerivAt (fun t => J t^4) (2*S*J t^4) t at HD
      have hlin := HL.2.2
      change J t^4*v lin+(2*S*J t^4)*E t≤0 at hlin
      have hder := HD.mul eq
      refine ⟨hder.differentiableAt,?_⟩
      have hmul := hder.deriv
      change deriv F t = (2*S*J t^4)*E t+J t^4*(v lin+v outV+v inV+4*π*(∫ Y, f Y ∂μ)) at hmul
      rw [hmul]
      have ho := coarseExterior_green_integral χ hp hα n hd G.2.1 (fun l _ => pos t h' l)
        (fun _ _ Y _ => hj Y) (fun _ _ Y hy => ht t h' Y ⟨hy.1,hy.2.1⟩) hc
        (fun Y _ Z _ => hsep t h' Y Z) (hq t h').1 (hq t h').2.1 (hq t h').2.2 hρ hC
        (fun Y hy => (obs Y hy).trans big)
      dsimp only at ho
      rw [coarse_cut_congr χ φ (n+1) (fun u => {Y | ρ t ≤ meridionalRadius (φ Y u)})
        (fun u => {Y | ρ u ≤ meridionalRadius (φ Y u)}) t rfl] at ho
      change |v outV|≤k*a t*E t at ho
      have ha := (coarseHalfStrain_bounds χ hp hα (n+1) φ (fun u => {Y | ρ u ≤ meridionalRadius (φ Y u)}) t hd.continuous (fun l Y hy => (pos t h' l Y hy).2)).2
      rw [←Finset.sum_div,Finset.sum_neg_distrib] at ha
      change a t≤ -S/2 at ha
      have hExt : J t^4*v outV ≤ k*(-S/2)*F t := by
        as_aux_lemma =>
          calc _ ≤ J t^4*(k*a t*E t) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ho) (pow_nonneg HJ.le _)
               _ ≤ _ := by change _≤k*(-S/2)*(J t^4*E t);nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hk (hF t h'))]
      obtain ⟨hδ,hcoef,hadd⟩ := stage_interior_green_coefficients χ hp hα n hT.le le_rfl hρ.le hρ₁.le
      have hin := coarseInterior_green_integral χ hp hα n hd.continuous (fun y _ => hd y) G.2.1.injOn (pos t h' _)
        (fun y _ => hj y) hc (fun Y _ Z _ => hsep t h' Y Z) (hq t h').1 (hq t h').2.1 (hq t h').2.2 hρ hK hδ.1 hδ.2
        (hsource t h') (fun Y hy => (obs Y hy).trans half)
      let rel := 528*K*(1+log (1/δ))
      let add := 2*π*(2*K*ρ t*δ*m+160*π*K*R^(α-1)*δ*(ρ t)^4)
      change T*rel < exp (-103:ℝ) at hcoef
      have hadd' : T*add < 100*exp (-103:ℝ)*R^(3+α) := by
        simpa only [add,K,C,L,R,Z,δ,m,μ,mul_assoc] using hadd
      have hAdd : 0≤add := by dsimp only [add,δ];positivity [hρ.le,hm.le]
      have hi : v inV ≤ rel*E t+m*add := by
        let x := 2*K*ρ t*δ*m+160*π*K*R^(α-1)*δ*(ρ t)^4
        change |v inV| ≤ rel*E t + (2*π*m)*x at hin
        exact (le_abs_self _).trans (hin.trans_eq (congrArg (rel*E t + ·) ((mul_assoc (2*π) m x).trans (mul_left_comm (2*π) m x))))
      have hInt : T*(J t^4*v inV) ≤ exp (-103)*F t + 100*exp (-103)*B := by
        as_aux_lemma =>
          have hh := mul_le_mul_of_nonneg_left hi (mul_nonneg hT.le (pow_nonneg HJ.le 4))
          have h'₀ := mul_le_mul_of_nonneg_right HJ₄ (show 0≤T*m*add by positivity)
          have h'₁ := mul_le_mul_of_nonneg_right hcoef.le (hF t h')
          have h'₂ := mul_le_mul_of_nonneg_right hadd'.le hm.le
          dsimp only [F,B] at *
          nlinarith only [hh,h'₀,h'₁,h'₂]
      have hFine : T*(J t^4*(4*π*(∫ Y, f Y ∂μ))) ≤ exp (-110)*B := by
        as_aux_lemma =>
          have dom : ∀ᵐ Y ∂μ, ‖(T*J t^4*(4*π))*f Y‖ ≤ exp (-110)*R^(3+α) := by
            filter_upwards [ringMeasure_ae_mem_upperRing α χ (n+1)] with Y hy
            have herr := finer_green_coefficient χ hp hα (n+1) (hq t h').1 (hq t h').2.1 (hq t h').2.2
              hd G.2.1 G.2.2.mapsTo hj (ht t h') HJ (fun y hh => (hrad t h' y hh).2) (hfine t h') Y hy
            have hcross := meridional_cross_le (uRing Y) (V Y)
            have hr' : 0 < (Φ Y).1 := (pos t h' _ Y hy).1
            dsimp only [f];rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤T*J t^4*(4*π)),abs_mul,abs_of_pos hr']
            change T*(8*π*J t^4*(Φ Y).1*‖uRing Y‖*‖V Y‖) < _ at herr
            nlinarith only [mul_le_mul_of_nonneg_left hcross (show 0≤T*J t^4*(4*π)*(Φ Y).1 from mul_nonneg (by positivity) hr'.le),herr.le]
          have hh := norm_integral_le_of_norm_le (integrable_const (μ:=μ) (exp (-110)*R^(3+α))) dom
          rw [integral_const_mul,integral_const,smul_eq_mul,Real.norm_eq_abs] at hh
          have hi := (le_abs_self _).trans hh
          change _ ≤ m*_ at hi
          dsimp only [B];linarith only [hi]
      have hS : S≤0 := Finset.sum_nonpos fun i _ => negW t h' i
      exact weighted_green_slope hT hS hk hB.le (hF t h') hlin hExt hInt hFine
  have hcont := (ringClock_continuousOn_slab (n:=n+1) (fun i _ => hw i)).pow 4
  have hcontE := euler_ringGreenEnergy_continuousOn χ hp hα (n+1) he hn hf hI plane
  have H := green_energy_of_clock_slope (E:=F) (V:=deriv F) hs hB hL hT hcap (fun i _ => hw i)
    (by simpa [F,J,E,ringGreenEnergy,hf.1,B,m,μ,R,mul_assoc] using (initial_ring_pair_le χ hp hα (n+1)))
    hF (hcont.mul hcontE) (fun t h => (hdiff t h).1.hasDerivAt) hclock (fun t h => (hdiff t h).2)
  exact H.trans_eq (mul_assoc 600 (R^(3+α)) m).symm
end
end EulerBlowup
