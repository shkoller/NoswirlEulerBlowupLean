import EulerBlowup.InteriorScales
import EulerBlowup.InteriorComponents
import EulerBlowup.EulerRingClocks
import EulerBlowup.GreenTailStrain

/-! Which coarser labels can occur in the moving inner ball in Section 6. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The factor e^{-2(1−3β)λ(2ⁿ−1)} in the support bootstrap. -/
def supportClockFloor (α : ℝ) (n : ℕ) : ℝ := exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))

/-- The radius ρ(s) for observation index n+1 in zero-based indexing. -/
def stageInteriorRadius (α : ℝ) (n : ℕ) (J : ℝ) : ℝ :=
  5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*max (J^2) (supportClockFloor α (n+1))*initialZ α (n+1)

private theorem supportClockFloor_antitone {α : ℝ} (hp : 0<α) (hα : α<1/3) :
    Antitone (supportClockFloor α) := by
  intro l k hlk
  unfold supportClockFloor
  have hβ : beta α ≤ 1/16 := by unfold beta;linarith
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hlk) _)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (lambda_pos α hp hα).le

private theorem interior_axial_separation {α : ℝ} (hp : 0<α) (hα : α<1/3) {l n : ℕ} (hl : l≤n) :
    25*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*initialZ α (n+1) < initialZ α l := by
  let d := beta α*lambda α*(2:ℝ)^n
  have hL := lambda_pos α hp hα
  have hβ := beta_pos α hα
  have hd : 76800 ≤ d := (beta_mul_lambda_ge α hp hα).trans
    (le_mul_of_one_le_right (mul_nonneg hβ.le hL.le) (one_le_pow₀ (by norm_num)))
  have hcoeff : 2*beta α ≤ 15*beta α/α := (le_div_iff₀ hp).mpr (by
    nlinarith [mul_nonneg (show 0≤1/3-α by linarith) hβ.le])
  have he : 2*d ≤ log (initialZ α n/initialZ α (n+1)) := by
    rw [log_initialZ_ratio]
    dsimp only [d]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hL.le) (pow_nonneg (by norm_num : (0:ℝ)≤2) n)]
  have hs : sqrt (lambda α*((2:ℝ)^(n+2)-1)) ≤ d := by
    apply (sqrt_le_iff.mpr ⟨by linarith,(stage_polynomial_scale_lt hp hα n).le⟩)
  have he' : 100000*d < exp (2*d) := by
    nlinarith [quadratic_le_exp_of_nonneg (show 0≤2*d by linarith),mul_nonneg (show 0≤d-76800 by linarith) (show 0≤d by linarith)]
  have ht := he'.trans_le (exp_le_exp.mpr he)
  rw [exp_log (div_pos (initialZ_pos α n) (initialZ_pos α (n+1)))] at ht
  have hv := (lt_div_iff₀ (initialZ_pos α (n+1))).mp ht
  have hmono : Antitone (initialZ α) := (strictAnti_nat_of_succ_lt (fun k => by
    linarith only [two_mul_initialZ_succ_lt α hp hα k,initialZ_pos α (k+1)])).antitone
  apply lt_of_lt_of_le _ (hmono hl)
  linarith only [hv,mul_le_mul_of_nonneg_right hs (initialZ_pos α (n+1)).le]

/-- The moving radius is positive and lies below one even for the first
nonempty coarser family. Its spatial unit is the same at all clock values. -/
theorem stageInteriorRadius_bounds {α J : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ)
    (hJ : 0<J) (hJ₁ : J≤1) :
    let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
    let r := 5*max (J^2) (supportClockFloor α (n+1))*initialZ α (n+1)
    24≤C ∧ 0<stageInteriorRadius α n J ∧ stageInteriorRadius α n J<1 ∧ stageInteriorRadius α n J=C*r := by
  let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
  have hl := lambda_pos α hp hα
  have hβ : beta α≤1 := by unfold beta;linarith
  have hL : 1≤lambda α := by linarith [beta_mul_lambda_ge α hp hα,mul_le_of_le_one_left hl.le hβ]
  have h2 : (1:ℝ)≤(2:ℝ)^(n+2)-1 := by rw [pow_succ];linarith [one_le_pow₀ (n:=n+1) (by norm_num : (1:ℝ)≤2)]
  have hC : 24≤C := by have h := sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hL h2);rw [sqrt_one] at h;dsimp [C];linarith
  have hC' : 0<C := by linarith
  have hfloor : supportClockFloor α (n+1)≤1 := by simpa [supportClockFloor] using supportClockFloor_antitone hp hα (Nat.zero_le (n+1))
  let M := max (J^2) (supportClockFloor α (n+1))
  have hM : M≤1 := max_le (pow_le_one₀ hJ.le hJ₁) hfloor
  have hM' : 0<M := (sq_pos_of_pos hJ).trans_le (le_max_left ..)
  have hZ := initialZ_pos α (n+1)
  have hh : 25*C*initialZ α (n+1)<1 := by simpa only [initialZ_zero] using interior_axial_separation hp hα (Nat.zero_le n)
  change 24≤C ∧ 0<5*C*M*initialZ α (n+1) ∧ 5*C*M*initialZ α (n+1)<1 ∧ _=_
  refine ⟨hC,by positivity,?_,by dsimp [stageInteriorRadius,C];ring⟩
  nlinarith only [mul_le_mul_of_nonneg_left hM (show 0≤5*C*initialZ α (n+1) by positivity),hh,mul_pos hC' hZ]

/-- Every coarser label inside ρ(s) has already reached the radial-clock
scale associated with its own index. At a common stopping time we use the
first subinterval whose right endpoint is at least s. -/
theorem stage_interior_label_radius {α s : ℝ} (hp : 0<α) (hα : α<1/3)
    {W : ℕ → ℝ → ℝ} {J : ℝ → ℝ} {T : WithTop ℝ}
    (H : ThresholdClocks T J (fun i => ringClock W (i+1)))
    {j n l : ℕ} (hl : l≤n) (hj : j≤n+1)
    (hs : 0≤s) (hT : (s:WithTop ℝ)<T)
    (hstop : (s:WithTop ℝ) ≤ thresholdStop α T (fun i => ringClock W (i+1)) j)
    (hc : ∀ i, ContinuousOn (W i) (Icc 0 s))
    (hneg : ∀ i, ∀ t∈Icc 0 s, W i t≤0)
    (χ : RingCutoff) (φ : Plane → ℝ → Plane)
    (hlower : ∀ m≤j, s∈stageInterval T (thresholdStop α T (fun i => ringClock W (i+1))) m →
      m≤l → 0<l → -log (ringClock W l s) ≤ (1-3*beta α)*lambda α*((2:ℝ)^l-1) →
      ∀ Y∈upperRing α χ l, (ringClock W l s)^2*initialZ α l/5 ≤ (φ Y s).2)
    {Y : Plane} (hY : Y∈upperRing α χ l)
    (hin : meridionalRadius (φ Y s) < stageInteriorRadius α n (ringClock W (n+1) s)) :
    stageInteriorRadius α n (ringClock W (n+1) s) ≤
      5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*supportClockFloor α l*initialZ α (n+1) := by
  classical
  let τ := thresholdStop α T (fun i => ringClock W (i+1))
  let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
  let J' := fun i => ringClock W i s
  let b := fun i : ℕ => (1-3*beta α)*lambda α*((2:ℝ)^i-1)
  have hτ : ∃ m, (s:WithTop ℝ)≤τ m := ⟨j,hstop⟩
  let m := Nat.find hτ
  have hm : (s:WithTop ℝ) ≤ τ m := Nat.find_spec hτ
  have hmj : m≤j := Nat.find_min' hτ hstop
  have hm₀ : ∀ i<m, τ i < (s:WithTop ℝ) := fun i hi => lt_of_not_ge (Nat.find_min hτ hi)
  have hleft : stageLeft τ m ≤ (s:WithTop ℝ) := by
    cases hh : m with
    | zero => exact WithTop.coe_le_coe.mpr hs
    | succ i => exact (hm₀ i (by omega)).le
  have hinterval : s∈stageInterval T τ m := ⟨hs,hT,hleft,hm⟩
  have horder : Antitone J' := antitone_nat_of_succ_le (fun i => ringClock_succ_le hs (hneg i))
  have hJ (i : ℕ) : 0<J' i := ringClock_pos .. 
  have hβ : 0 < 1-3*beta α := by unfold beta;linarith
  have hb' (i : ℕ) : 0 ≤ b i := mul_nonneg (mul_nonneg hβ.le (lambda_pos α hp hα).le)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hflo (i : ℕ) : supportClockFloor α i = (exp (-b i))^2 := by
    unfold supportClockFloor
    rw [←exp_nat_mul];push_cast;congr 1;dsimp [b];ring
  have hb : exp (-b l) ≤ J' l ↔ -log (J' l) ≤ b l := by
    rw [← exp_log (hJ l),exp_le_exp,log_exp];constructor <;> intro h <;> linarith
  have hjl : J' (n+1)≤J' l := horder (by omega)
  have hfloor : supportClockFloor α (n+1) ≤ supportClockFloor α l := supportClockFloor_antitone hp hα (by omega)
  have hjk : J' (n+1) ≤ exp (-b l) := by
    by_cases h₀ : l=0
    · subst l
      simpa [J',b,ringClock_empty] using hjl
    by_cases hearly : m≤l
    · by_contra! HH
      have hlb := hlower m hmj hinterval hearly (Nat.pos_of_ne_zero h₀) (hb.mp (HH.le.trans hjl)) Y hY
      have hma : max ((J' (n+1))^2) (supportClockFloor α (n+1)) ≤ (J' l)^2 :=
        max_le (pow_le_pow_left₀ (hJ _).le hjl 2) (hfloor.trans (by rw [hflo];exact pow_le_pow_left₀ (exp_pos _).le (HH.le.trans hjl) 2))
      have hr : (φ Y s).2 ≤ meridionalRadius (φ Y s) := by
        nlinarith only [sq_nonneg (φ Y s).1,meridionalRadius_sq (φ Y s),show 0≤meridionalRadius (φ Y s) from norm_nonneg _]
      change meridionalRadius (φ Y s) < 5*C*max ((J' (n+1))^2) (supportClockFloor α (n+1))*initialZ α (n+1) at hin
      have hsep : 25*C*initialZ α (n+1) < initialZ α l := interior_axial_separation hp hα hl
      have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hma (by dsimp [C];positivity : 0≤5*C)) (initialZ_pos α (n+1)).le
      nlinarith only [hin,hr,hlb,hu,mul_lt_mul_of_pos_right hsep (sq_pos_of_pos (hJ l))]
    · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
      have hprev : τ i < (s:WithTop ℝ) := hm₀ i (by omega)
      have hprev' : τ i < τ (i+1) := hprev.trans_le (by simpa only [hi] using hm)
      obtain ⟨a,ha,heq,hh⟩ := H.previous_clock_at_stop (lambda_pos α hp hα) hprev'
      have has : a≤s := WithTop.coe_le_coe.mp (heq ▸ hprev.le)
      have hclock := ringClock_le_earlier (W:=W) (k:=i+1) ha has (fun p _ => hc p)
        (fun p _ t h => hneg p t ⟨ha.trans h.1,h.2⟩)
      have hth : ringClock W (i+1) a = exp (-lambda α*((2:ℝ)^(i+1)-1)) := by
        apply log_injOn_pos (ringClock_pos ..) (exp_pos _)
        change -log (ringClock W (i+1) a) = _ at hh
        rw [log_exp];linarith only [hh]
      have hgap : b l ≤ lambda α*((2:ℝ)^(i+1)-1) := by
        apply (mul_le_mul_of_nonneg_right (show (1-3*beta α)*lambda α ≤ lambda α by linarith [mul_nonneg (beta_pos α hα).le (lambda_pos α hp hα).le])
          (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))).trans
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (show l ≤ i+1 by omega)) _) (lambda_pos α hp hα).le
      apply (horder (show i+1≤n+1 by omega)).trans (hclock.trans _)
      rw [hth];apply exp_le_exp.mpr;linarith only [hgap]
  apply mul_le_mul_of_nonneg_right _ (initialZ_pos α (n+1)).le
  apply mul_le_mul_of_nonneg_left _ (by dsimp [C];positivity : 0≤5*C)
  exact max_le (by rw [hflo];exact pow_le_pow_left₀ (hJ _).le hjk 2) hfloor

/-- The current meridional images of all coarser labels strictly inside the
moving sphere of radius ρ. Its complement within each source includes the sphere. -/
def coarseInteriorImage (α : ℝ) (χ : RingCutoff) (Φ : Plane → Plane) (n : ℕ) (ρ : ℝ) : Set Plane :=
  {x | meridionalRadius x < ρ} ∩ ⋃ l ∈ Finset.range (n+1), Φ '' upperRing α χ l

theorem coarseInteriorImage_measurable {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {Φ : Plane → Plane} (hc : Continuous Φ) (n : ℕ) (ρ : ℝ) :
    MeasurableSet (coarseInteriorImage α χ Φ n ρ) :=
  (isOpen_lt continuous_meridionalRadius continuous_const).measurableSet.inter
    (MeasurableSet.iUnion (fun l => MeasurableSet.iUnion (fun _ => ((isCompact_upperRing χ l hp hα).image hc).measurableSet)))

/-- The specific vorticity on the moving inner cut is at most the explicit
time-independent coefficient divided by ρ(s). The source index is selected
from the current image, so both reflected halves use the same label bound. -/
theorem coarseInteriorImage_source_bound {α s : ℝ} (hp : 0<α) (hα : α<1/3)
    {W : ℕ → ℝ → ℝ} {J : ℝ → ℝ} {T : WithTop ℝ}
    (H : ThresholdClocks T J (fun i => ringClock W (i+1))) {j n : ℕ} (hj : j≤n+1)
    (hs : 0≤s) (hT : (s:WithTop ℝ)<T)
    (hstop : (s:WithTop ℝ) ≤ thresholdStop α T (fun i => ringClock W (i+1)) j)
    (hc : ∀ i, ContinuousOn (W i) (Icc 0 s)) (hneg : ∀ i, ∀ t∈Icc 0 s, W i t≤0)
    (χ : RingCutoff) (φ : Plane → ℝ → Plane)
    (hlower : ∀ m≤j, s∈stageInterval T (thresholdStop α T (fun i => ringClock W (i+1))) m →
      ∀ l≤n, m≤l → 0<l → -log (ringClock W l s) ≤ (1-3*beta α)*lambda α*((2:ℝ)^l-1) →
      ∀ Y∈upperRing α χ l, (ringClock W l s)^2*initialZ α l/5 ≤ (φ Y s).2)
    {q : ℝ → ℝ → ℝ} (ho : ∀ r z, q r (-z) = -q r z)
    (hpos : ∀ l≤n, ∀ Y∈upperRing α χ l, 0<(φ Y s).1 ∧ 0<(φ Y s).2)
    (ht : ∀ l≤n, ∀ Y∈upperRing α χ l, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2) :
    let ρ := stageInteriorRadius α n (ringClock W (n+1) s)
    let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*
      (initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
    ∀ x∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ),
      ‖x‖ < ρ ∧ ‖azimuthalVorticity q x‖*ρ ≤ K*cylindricalRadius x := by
  let ρ := stageInteriorRadius α n (ringClock W (n+1) s)
  let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
  have hρ : 0≤ρ := by
    unfold ρ stageInteriorRadius
    exact mul_nonneg (mul_nonneg (by positivity) (le_max_of_le_left (sq_nonneg _))) (initialZ_pos _ _).le
  dsimp only
  intro x hx
  let X : Plane := (cylindricalRadius x,|x 2|)
  change X∈coarseInteriorImage α χ (φ · s) n ρ at hx
  have heq : ‖x‖=meridionalRadius X := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖x‖^2=(meridionalRadius X)^2
    rw [meridionalRadius_sq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    simp [X,cylindricalRadius,Real.sq_sqrt (show 0≤x 0^2+x 1^2 by positivity),sq_abs]
  obtain ⟨hxin,hxset⟩ := hx
  refine ⟨heq ▸ hxin,?_⟩
  obtain ⟨l,hl⟩ := mem_iUnion.mp hxset
  obtain ⟨hl',Y,hY,hy⟩ := mem_iUnion.mp hl
  change φ Y s = X at hy
  have hln : l≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hl')
  have hcut : ρ ≤ 5*C*supportClockFloor α l*initialZ α (n+1) :=
    stage_interior_label_radius hp hα H hln hj hs hT hstop hc hneg χ φ
      (fun m hm he => hlower m hm he l hln) hY (by rw [hy];exact hxin)
  have hω := transportedVorticity_norm_on_ring χ hp hα l ho (hpos l hln) (ht l hln)
    (x:=x) (show X∈(φ · s) '' upperRing α χ l from ⟨Y,hY,hy⟩)
  have hmono := interior_coarse_scale_monotone hp hα hln
  change initialR α l^(α-1)*supportClockFloor α l ≤ initialR α n^(α-1)*supportClockFloor α n at hmono
  have hx₀ : 0 ≤ cylindricalRadius x := sqrt_nonneg _
  have hR : 0 ≤ initialR α l^(α-1) := rpow_nonneg (initialR_pos α hp hα l).le _
  have hc₀ : 0≤5*C*initialZ α (n+1)*cylindricalRadius x := by dsimp [C];positivity [initialZ_pos α (n+1)]
  calc _ ≤ (initialR α l^(α-1)*cylindricalRadius x)*(5*C*supportClockFloor α l*initialZ α (n+1)) :=
            mul_le_mul hω hcut hρ (mul_nonneg hR hx₀)
       _ = (initialR α l^(α-1)*supportClockFloor α l)*(5*C*initialZ α (n+1)*cylindricalRadius x) := by ring
       _ ≤ (initialR α n^(α-1)*supportClockFloor α n)*(5*C*initialZ α (n+1)*cylindricalRadius x) :=
            mul_le_mul_of_nonneg_right hmono hc₀
       _ = _ := by change _ = 5*C*(_*_*_)*_;ring

end
end EulerBlowup
