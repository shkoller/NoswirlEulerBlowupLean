import EulerBlowup.GreenPairFlux
import EulerBlowup.EulerMeridionalVolume
import EulerBlowup.MeridionalImage

/-! A Lipschitz estimate for the angular multiplier on two nearby physical points. -/
namespace EulerBlowup
open Set Metric MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ

private def lower := Real.sqrt (1/17)
private def upper := Real.sqrt (1/5)
private def radialPart (t : ℝ) := Real.sqrt (1-t^2)
private def unitAmplitude (t : ℝ) :=
  3/4*(6/t^3-radialPart t/t^4-8/(radialPart t*t^2))

private lemma lower_sq : lower^2 = 1/17 := Real.sq_sqrt (by norm_num)
private lemma upper_sq : upper^2 = 1/5 := Real.sq_sqrt (by norm_num)
private lemma lower_pos : 0 < lower := Real.sqrt_pos.mpr (by norm_num)
private lemma lower_le_upper : lower ≤ upper := Real.sqrt_le_sqrt (by norm_num)

private lemma unit_cone {t : ℝ} (ht : t ∈ Icc lower upper) :
    0 < t ∧ (radialPart t)^2 = 1-t^2 ∧ 2*t ≤ radialPart t ∧ radialPart t ≤ 4*t := by
  have hpos := lower_pos.trans_le ht.1
  have ht2 := pow_le_pow_left₀ lower_pos.le ht.1 2
  have ht2' := pow_le_pow_left₀ hpos.le ht.2 2
  rw [lower_sq] at ht2
  rw [upper_sq] at ht2'
  have hroot : (radialPart t)^2 = 1-t^2 := Real.sq_sqrt (by linarith)
  refine ⟨hpos,hroot,?_,?_⟩
  · exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by nlinarith)
  · exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by nlinarith)

private lemma amplitude_algebra {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    3/4*(6/z^3-r/z^4-8/(r*z^2)) = 3*(r-2*z)*(4*z-r)/(4*r*z^4) := by
  field_simp
  ring

private lemma amplitude_bound {t : ℝ} (ht : t ∈ Icc lower upper) : |unitAmplitude t| ≤ 27 := by
  obtain ⟨ht0,he,hl,hu⟩ := unit_cone ht
  have hr : 0 < radialPart t := (by positivity : 0 < 2*t).trans_le hl
  have hp : (radialPart t-2*t)*(4*t-radialPart t) ≤ t^2 := by nlinarith [sq_nonneg (radialPart t-3*t)]
  have h0 := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  unfold unitAmplitude
  rw [amplitude_algebra hr ht0,abs_of_nonneg (by exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)) (by positivity) : 0 ≤ 3*(radialPart t-2*t)*(4*t-radialPart t)/(4*radialPart t*t^4))]
  have hlow : 1 ≤ 33/8*t := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    have h := pow_le_pow_left₀ lower_pos.le ht.1 2
    rw [lower_sq] at h
    nlinarith
  calc
    _ ≤ 3/(8*t^3) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 24*t^3),
        mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 12*t^4)]
    _ ≤ 27 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [pow_le_pow_left₀ zero_le_one hlow 3]

private lemma amplitude_derivative {t : ℝ} (ht : t ∈ Icc lower upper) :
    ∃ v : ℝ, HasDerivAt unitAmplitude v t ∧ |v| ≤ 550 := by
  obtain ⟨ht0,he,hl,hu⟩ := unit_cone ht
  let r := radialPart t
  have hr : 0 < r := (by positivity : 0 < 2*t).trans_le hl
  let A := 3*(8*t^2-r^2)/(4*r^2*t^4)
  let B := 3*(4*r^2-18*r*t+16*t^2)/(4*r*t^5)
  have hs : HasDerivAt radialPart (-t/r) t := by
    have h := (((hasDerivAt_id t).pow 2).const_sub 1).sqrt (by dsimp; nlinarith only [he,sq_pos_of_pos hr] : 1-(id t)^2 ≠ 0)
    convert h using 1
    dsimp [r,radialPart]
    ring
  refine ⟨A*(-t/r)+B,?_,?_⟩
  · have hd := (((((hasDerivAt_const t (6:ℝ)).div ((hasDerivAt_id t).pow 3) (pow_ne_zero _ ht0.ne')).sub
        (hs.div ((hasDerivAt_id t).pow 4) (pow_ne_zero _ ht0.ne'))).sub
        ((hasDerivAt_const t (8:ℝ)).div (hs.mul ((hasDerivAt_id t).pow 2)) (mul_ne_zero hr.ne' (pow_ne_zero _ ht0.ne')))).const_mul (3/4))
    convert hd using 1
    dsimp [A,B,r,radialPart] at *
    field_simp
    ring
  · have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) hl 2
    have hA : |A| ≤ (3/4)/t^4 := by
      dsimp [A]; rw [abs_div,abs_of_pos (by positivity : 0 < 4*r^2*t^4),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h : |8*t^2-r^2| ≤ r^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg t],by nlinarith⟩
      nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3*t^4)]
    have hB : |B| ≤ (3/2)/t^4 := by
      have h : |4*r^2-18*r*t+16*t^2| ≤ 2*r*t := by
        apply abs_le.mpr
        constructor
        · nlinarith only [sq_nonneg (r-2*t)]
        · nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r-t by dsimp [r]; linarith)]
      dsimp [B]; rw [abs_div,abs_of_pos (by positivity : 0 < 4*r*t^5),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3*t^4)]
    have harg : |(-t/r)| ≤ 1/2 := by rw [abs_div,abs_neg,abs_of_pos ht0,abs_of_pos hr,div_le_iff₀ hr]; dsimp [r]; linarith
    have ht4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/17) (show 1/17 ≤ t^2 by rw [← lower_sq]; exact pow_le_pow_left₀ lower_pos.le ht.1 2) 2
    calc
      _ ≤ |A| * |(-t/r)| + |B| := by simpa only [abs_mul] using abs_add_le (A*(-t/r)) B
      _ ≤ (3/4)/t^4*(1/2)+(3/2)/t^4 := add_le_add (mul_le_mul hA harg (abs_nonneg _) (by positivity)) hB
      _ ≤ 550 := by
        field_simp
        nlinarith only [ht4]

private def clamp (t : ℝ) := max lower (min upper t)
private lemma clamp_mem (t : ℝ) : clamp t ∈ Icc lower upper :=
  ⟨le_max_left _ _,max_le lower_le_upper (min_le_left ..)⟩

private lemma amplitude_lipschitz (x y : ℝ) :
    |unitAmplitude (clamp x)-unitAmplitude (clamp y)| ≤ 550* |x-y| := by
  choose D hD hbound using fun (t : Icc lower upper) => amplitude_derivative t.2
  let g := fun t => if h : t ∈ Icc lower upper then D ⟨t,h⟩ else 0
  have hg (t : ℝ) (ht : t ∈ Icc lower upper) : HasDerivWithinAt unitAmplitude (g t) (Icc lower upper) t := by
    simpa only [g,dif_pos ht,Real.norm_eq_abs] using (hD ⟨t,ht⟩).hasDerivWithinAt
  have h := (convex_Icc lower upper).norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (C := 550) (fun t ht => by simpa only [g,dif_pos ht,Real.norm_eq_abs] using hbound ⟨t,ht⟩) (clamp_mem y) (clamp_mem x)
  have hclamp : |clamp x-clamp y| ≤ |x-y| := by
    have h₁ := abs_max_sub_max_le_max lower (min upper x) lower (min upper y)
    have h₂ := abs_min_sub_min_le_max upper x upper y
    simpa [clamp] using h₁.trans (by simpa using h₂ : max |lower-lower| |min upper x-min upper y| ≤ |x-y|)
  exact h.trans (mul_le_mul_of_nonneg_left hclamp (by norm_num))

private lemma unit_at_lower : unitAmplitude lower = 0 := by
  have h := unit_cone (left_mem_Icc.mpr lower_le_upper)
  have hr : 0 < radialPart lower := (by positivity [lower_pos] : 0 < 2*lower).trans_le h.2.2.1
  have eqr : radialPart lower = 4*lower := by
    nlinarith only [lower_sq,h.2.1,h.2.2.2,hr,lower_pos,
      sq_nonneg (radialPart lower-4*lower)]
  unfold unitAmplitude
  rw [amplitude_algebra hr lower_pos,eqr]; simp

private lemma unit_at_upper : unitAmplitude upper = 0 := by
  have h := unit_cone (right_mem_Icc.mpr lower_le_upper)
  have hr : 0 < radialPart upper := (by linarith only [h.1] : 0 < 2*upper).trans_le h.2.2.1
  have eqr : radialPart upper = 2*upper := by
    apply le_antisymm _ h.2.2.1
    apply nonneg_le_nonneg_of_sq_le_sq (by linarith only [h.1])
    nlinarith only [h.2.1,upper_sq]
  unfold unitAmplitude
  rw [amplitude_algebra hr h.1,eqr]; simp

private def cutoff (ζ b : ℝ) := min 1 (max 0 ((4*b^2-ζ^2)/(3*ζ^2)))
private lemma cutoff_one {ζ b : ℝ} (hζ : 0 < ζ) (hb : ζ ≤ b) : cutoff ζ b = 1 := by
  apply min_eq_left
  apply le_trans _ (le_max_right ..)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ hζ.le hb 2]

private lemma cutoff_clipped {ζ b : ℝ} (hζ : 0 < ζ) :
    cutoff ζ b = cutoff ζ (min b ζ) := by
  rcases le_total b ζ with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,cutoff_one hζ h,cutoff_one hζ le_rfl]

private lemma cutoff_delta {ζ m b c : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (hb : m ≤ b) (hc : m ≤ c) : |cutoff ζ b-cutoff ζ c| ≤ 8/(3*m)* |b-c| := by
  by_cases h : m ≤ ζ
  · rw [cutoff_clipped (b := b) hζ,cutoff_clipped (b := c) hζ]
    let f := fun a : ℝ => (4*a^2-ζ^2)/(3*ζ^2)
    have hclip (s t : ℝ) : |min 1 (max 0 s)-min 1 (max 0 t)| ≤ |s-t| := by
      apply (abs_min_sub_min_le_max ..).trans
      simpa using (abs_max_sub_max_le_max 0 s 0 t)
    apply (hclip (f (min b ζ)) (f (min c ζ))).trans
    have heq : f (min b ζ)-f (min c ζ) = 4/(3*ζ^2)*(min b ζ+min c ζ)*(min b ζ-min c ζ) := by dsimp [f]; ring
    have hmin : |min b ζ-min c ζ| ≤ |b-c| := by simpa using abs_min_sub_min_le_max b ζ c ζ
    have hsum : min b ζ + min c ζ ≤ 2*ζ := by linarith only [min_le_right b ζ,min_le_right c ζ]
    have hnn := add_nonneg (le_min (hm.le.trans hb) hζ.le) (le_min (hm.le.trans hc) hζ.le)
    rw [heq,abs_mul,abs_mul,abs_of_nonneg hnn,abs_of_pos (by positivity : 0 < 4/(3*ζ^2))]
    apply mul_le_mul _ hmin (abs_nonneg _) (by positivity)
    calc
      _ ≤ 4/(3*ζ^2)*(2*ζ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 8/(3*ζ) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · have h' := le_of_not_ge h
    rw [cutoff_one hζ (h'.trans hb),cutoff_one hζ (h'.trans hc),sub_self,abs_zero]
    positivity

private lemma abs_radius_diff (x y : Plane) : |meridionalRadius x-meridionalRadius y| ≤ meridionalRadius (x-y) := by
  let e := fun p : Plane => (WithLp.toLp 2 ![p.1,p.2] : EuclideanSpace ℝ (Fin 2))
  have he : e (x-y) = e x-e y := by ext i; fin_cases i <;> simp [e,PiLp.sub_apply]
  change |‖e x‖-‖e y‖| ≤ ‖e (x-y)‖
  rw [he]
  exact abs_norm_sub_norm_le _ _

private lemma height_le_radius (x : Plane) : |x.2| ≤ meridionalRadius x := by
  apply nonneg_le_nonneg_of_sq_le_sq (show 0 ≤ meridionalRadius x from norm_nonneg _)
  rw [← sq,← sq]
  rw [sq_abs,meridionalRadius_sq]
  linarith [sq_nonneg x.1]

private lemma unitHeight_change {x y : Plane} {m : ℝ} (hm : 0 < m)
    (hx : m ≤ meridionalRadius x) (hy : m ≤ meridionalRadius y) :
    |x.2/meridionalRadius x-y.2/meridionalRadius y| ≤ 2*meridionalRadius (x-y)/m := by
  let b := meridionalRadius x
  let c := meridionalRadius y
  let d := meridionalRadius (x-y)
  have hb : 0 < b := hm.trans_le hx
  have hc : 0 < c := hm.trans_le hy
  have h : x.2/b-y.2/c = ((x.2-y.2)+(y.2/c)*(c-b))/b := by field_simp; ring
  change |x.2/b-y.2/c| ≤ _
  rw [h,abs_div,abs_of_pos hb]
  have h₁ : |x.2-y.2| ≤ d := height_le_radius (x-y)
  have h₂ : |y.2/c| ≤ 1 := by rw [abs_div,abs_of_pos hc,div_le_one hc]; exact height_le_radius y
  have h₃ : |c-b| ≤ d := by rw [abs_sub_comm]; exact abs_radius_diff x y
  calc
    _ ≤ (|x.2-y.2|+|y.2/c| * |c-b|)/b := div_le_div_of_nonneg_right (by simpa only [abs_mul] using abs_add_le (x.2-y.2) ((y.2/c)*(c-b))) hb.le
    _ ≤ (2*d)/b := by gcongr; linarith only [h₁,mul_le_mul h₂ h₃ (abs_nonneg _) zero_le_one]
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (norm_nonneg _)) hm hx

private lemma truncate_outside {t : ℝ} (ht : t ∉ Icc lower upper) : unitAmplitude (clamp t) = 0 := by
  by_cases h : t < lower
  · rw [clamp,min_eq_right (h.le.trans lower_le_upper),max_eq_left h.le,unit_at_lower]
  · have hu : upper < t := lt_of_not_ge (fun h' => ht ⟨le_of_not_gt h,h'⟩)
    rw [clamp,min_eq_left hu.le,max_eq_right lower_le_upper,unit_at_upper]

private lemma multiplier_factor {ζ : ℝ} (hζ : 0 < ζ) {x : Plane} (hr : 0 < x.1) (hz : 0 < x.2) :
    greenFluxMultiplier ζ x = cutoff ζ (meridionalRadius x) *
      unitAmplitude (clamp (x.2/meridionalRadius x)) / meridionalRadius x^3 := by
  let b := meridionalRadius x
  let t := x.2/b
  have hb : 0 < b := meridionalRadius_pos (fun h => hr.ne' (by simp [h]))
  have ht : 0 < t := div_pos hz hb
  have hb2 : b^2=x.1^2+x.2^2 := meridionalRadius_sq x
  have hsq : 1-t^2 = (x.1/b)^2 := by dsimp [t]; field_simp; nlinarith only [hb2]
  have he : radialPart t = x.1/b := by rw [radialPart,hsq,Real.sqrt_sq (div_nonneg hr.le hb.le)]
  have hsector : t ∈ Icc lower upper ↔ 2*x.2 ≤ x.1 ∧ x.1 ≤ 4*x.2 := by
    constructor
    · intro H
      obtain ⟨_,_,hl,hu⟩ := unit_cone H
      rw [he] at hl hu
      dsimp only [t] at hl hu
      rw [← mul_div_assoc,div_le_div_iff_of_pos_right hb] at hl
      rw [← mul_div_assoc,div_le_div_iff_of_pos_right hb] at hu
      exact ⟨hl,hu⟩
    · rintro ⟨hl,hu⟩
      have A := pow_le_pow_left₀ hr.le hu 2
      have B := pow_le_pow_left₀ (by positivity : 0 ≤ 2*x.2) hl 2
      constructor
      · apply nonneg_le_nonneg_of_sq_le_sq ht.le
        rw [← sq,← sq]
        rw [lower_sq,show t^2=x.2^2/b^2 from div_pow ..,le_div_iff₀ (sq_pos_of_pos hb)]
        nlinarith only [A,hb2]
      · apply nonneg_le_nonneg_of_sq_le_sq (show 0 ≤ upper from Real.sqrt_nonneg _)
        rw [← sq,← sq]
        rw [upper_sq,show t^2=x.2^2/b^2 from div_pow ..,div_le_iff₀ (sq_pos_of_pos hb)]
        nlinarith only [B,hb2]
  by_cases hs : t ∈ Icc lower upper
  · obtain ⟨hl,hu⟩ := hsector.mp hs
    have htcl : clamp t = t := by rw [clamp,min_eq_right hs.2,max_eq_right hs.1]
    change _ = cutoff ζ b * unitAmplitude (clamp t) / b^3
    rw [htcl]
    by_cases hc : ζ/2 ≤ b
    · rw [greenFluxMultiplier,if_pos (show x ∈ greenFluxCone ζ from ⟨hr,hz,hl,hu,hc⟩)]
      unfold unitAmplitude
      rw [amplitude_algebra (he ▸ div_pos hr hb) ht,he]
      dsimp only [t,cutoff]
      change _ = min 1 (max 0 ((4*b^2-ζ^2)/(3*ζ^2))) * _ /b^3
      field_simp
      ring
    · have hcut : cutoff ζ b=0 := by
        apply le_antisymm _ (le_min zero_le_one (le_max_left ..))
        apply (min_le_right ..).trans
        apply max_le le_rfl (div_nonpos_of_nonpos_of_nonneg _ (by positivity))
        nlinarith only [mul_self_le_mul_self (show 0 ≤ 2*b by positivity) (show 2*b ≤ ζ by linarith)]
      rw [greenFluxMultiplier,if_neg (fun h => hc h.2.2.2.2),hcut,zero_mul,zero_div]
  · rw [greenFluxMultiplier,if_neg (fun h => hs (hsector.mpr ⟨h.2.2.1,h.2.2.2.1⟩)),truncate_outside hs,mul_zero,zero_div]

private lemma cube_change {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |(a^3)⁻¹-(b^3)⁻¹| ≤ 3* |a-b|/m^4 := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  have he : (a^3)⁻¹-(b^3)⁻¹ = (b-a)*(1/(a*b^3)+1/(a^2*b^2)+1/(a^3*b)) := by field_simp; ring
  have h₁ : m^4 ≤ a*b^3 := by
    calc
      m^4 = m*m^3 := by ring
      _ ≤ a*b^3 := mul_le_mul ha (pow_le_pow_left₀ hm.le hb 3) (by positivity) ha'.le
  have h₂ : m^4 ≤ a^2*b^2 := by
    calc
      m^4 = m^2*m^2 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hm.le ha 2) (pow_le_pow_left₀ hm.le hb 2) (sq_nonneg _) (sq_nonneg _)
  have h₃ : m^4 ≤ a^3*b := by rw [pow_succ]; gcongr
  have hpow : 0 < m^4 := by positivity
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 1/(a*b^3)+1/(a^2*b^2)+1/(a^3*b)),abs_sub_comm b a]
  calc
    _ ≤ |a-b| *(1/m^4+1/m^4+1/m^4) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (one_div_le_one_div_of_le hpow h₁) (one_div_le_one_div_of_le hpow h₂))
      (one_div_le_one_div_of_le hpow h₃)) (abs_nonneg _)
    _ = _ := by ring

/-- The exact cutoff difference used in the signed label-pair integral. All distances in
this statement are Euclidean distances in the meridional plane. -/
theorem greenFluxMultiplier_near {ζ : ℝ} (hζ : 0 < ζ) (x y : Plane)
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2)
    (hnear : meridionalRadius (x-y) < max (meridionalRadius x) (meridionalRadius y)/50) :
    |greenFluxMultiplier ζ x-greenFluxMultiplier ζ y| ≤ 1300*(50/49:ℝ)^4 *
      meridionalRadius (x-y)/(max (meridionalRadius x) (meridionalRadius y))^4 := by
  let a := meridionalRadius x
  let b := meridionalRadius y
  let d := meridionalRadius (x-y)
  let m := min a b
  let B := max a b
  have ha : 0 < a := meridionalRadius_pos (fun h => hr.ne' (by simp [h]))
  have hb : 0 < b := meridionalRadius_pos (fun h => hr'.ne' (by simp [h]))
  have hm : 0 < m := lt_min ha hb
  have hB : 0 < B := ha.trans_le (le_max_left ..)
  have hd : 0 ≤ d := norm_nonneg _
  have hdist : |a-b| ≤ d := abs_radius_diff x y
  have hclose : (49/50:ℝ)*B ≤ m := by
    change d < B/50 at hnear
    rcases le_total a b with h|h
    · rw [show B = b from max_eq_right h,show m = a from min_eq_left h]
      rw [show B = b from max_eq_right h] at hnear
      linarith only [abs_le.mp hdist |>.1,hnear]
    · rw [show B = a from max_eq_left h,show m = b from min_eq_right h]
      rw [show B = a from max_eq_left h] at hnear
      linarith only [abs_le.mp hdist |>.2,hnear]
  let U := unitAmplitude (clamp (x.2/a))
  let V := unitAmplitude (clamp (y.2/b))
  let P := cutoff ζ a
  let Q := cutoff ζ b
  have hP : |P-Q| ≤ 8/(3*m)*d :=
    (cutoff_delta hζ hm (min_le_left ..) (min_le_right ..)).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hQ : |Q| ≤ 1 := by
    dsimp only [Q,cutoff]
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left ..))]
    exact min_le_left .. 
  have hU : |U| ≤ 27 := amplitude_bound (clamp_mem _)
  have hV : |V| ≤ 27 := amplitude_bound (clamp_mem _)
  have hUV : |U-V| ≤ 550*(2*d/m) := (amplitude_lipschitz _ _).trans
    (mul_le_mul_of_nonneg_left (unitHeight_change hm (min_le_left ..) (min_le_right ..)) (by norm_num))
  have hpow : (a^3)⁻¹ ≤ (m^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le (min_le_left ..) 3)
  have hinv : |(a^3)⁻¹-(b^3)⁻¹| ≤ 3*d/m^4 := (cube_change hm (min_le_left ..) (min_le_right ..)).trans (by gcongr)
  have h1 : |(P-Q)*U*(a^3)⁻¹| ≤ (8/(3*m)*d)*27*(m^3)⁻¹ := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (a^3)⁻¹)]
    exact mul_le_mul (mul_le_mul hP hU (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
  have h2 : |Q*(U-V)*(a^3)⁻¹| ≤ 1*(550*(2*d/m))*(m^3)⁻¹ := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (a^3)⁻¹)]
    exact mul_le_mul (mul_le_mul hQ hUV (abs_nonneg _) zero_le_one) hpow (by positivity) (by positivity)
  have h3 : |Q*V*((a^3)⁻¹-(b^3)⁻¹)| ≤ 1*27*(3*d/m^4) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hQ hV (abs_nonneg _) zero_le_one) hinv (abs_nonneg _) (by norm_num)
  rw [multiplier_factor hζ hr hz,multiplier_factor hζ hr' hz']
  change |P*U/a^3-Q*V/b^3| ≤ 1300*(50/49:ℝ)^4*d/B^4
  rw [show P*U/a^3-Q*V/b^3 = (P-Q)*U*(a^3)⁻¹+Q*(U-V)*(a^3)⁻¹+Q*V*((a^3)⁻¹-(b^3)⁻¹) by ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (abs_add_le _ _) h3
    _ ≤ (8/(3*m)*d)*27*(m^3)⁻¹ + 1*(550*(2*d/m))*(m^3)⁻¹ + 1*27*(3*d/m^4) := add_le_add (add_le_add h1 h2) le_rfl
    _ = 1253*d/m^4 := by field_simp; ring
    _ ≤ 1300*d/m^4 := by gcongr; norm_num
    _ ≤ 1300*d/((49/50:ℝ)*B)^4 := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hclose 4)
    _ = _ := by field_simp

/-- The truncated-cone part of the angular estimate for the transported Cartesian
Biot–Savart velocity. The geometric and cutoff bounds follow from the Euler
flow on the slab and are uniform in the positive cutoff radius. -/
theorem euler_truncated_angular_flux {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    {s : ℝ} (hs : s ∈ Icc 0 b) {q : ℝ → ℝ → ℝ} (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (n : ℕ) (ht : ∀ Y ∈ upperRing α χ n, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    {ζ : ℝ} (hζ : 0 < ζ) :
    let μ := ringMeasure α χ n
    let v := fun Y => transportedRingVelocity α χ (φ · s) q n (meridionalEmbedding (φ Y s))
    |∫ Y, (φ Y s).1 * greenFluxMultiplier ζ (φ Y s) * ((φ Y s).2*v Y 0-(φ Y s).1*v Y 2) ∂μ| ≤
      7100 * ∫ Y in (φ · s) ⁻¹' greenFluxCone ζ, (meridionalRadius (φ Y s)^3)⁻¹ *
        (∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ) ∂μ := by
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  exact abs_transportedRingVelocity_cone_flux_le χ n hp hα hζ (hf.2.1 _ (hI hs)).continuous hc
    (fun y hy => meridionalFlow_positive_quadrant he hn hf hI hplane hs hy.1 hy.2.1)
    (fun y _ y' _ => hsep s hs y y') hq hsp ho
    (fun y _ => (hf.2.1 _ (hI hs)).differentiable one_ne_zero y)
    (fun y _ => euler_meridional_volume he hn hf hI y hs) ht
    (fun x y hr hz hr' hz' _ => greenFluxMultiplier_near hζ x y hr hz hr' hz')

end
end EulerBlowup
