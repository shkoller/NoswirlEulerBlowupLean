import EulerBlowup.CompactRingSeries

/-! Measurability of the Biot–Savart integral over the moving pair of vortex rings. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- On a closed classical time slab, the restricted Biot–Savart velocity
composed with any observing trajectory admits a jointly measurable extension. -/
theorem measurable_transportedVelocity_on_slab {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s ∈ Icc 0 b, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ Icc 0 b, Continuous (azimuthalVorticity (q s)) ∧ HasCompactSupport (azimuthalVorticity (q s))) :
    ∃ F : ℝ × Plane → Space, Measurable F ∧ ∀ s ∈ Icc 0 b, ∀ Y : Plane,
      F (s,Y) = transportedRingVelocity α χ (φ · s) (q s) n (meridionalEmbedding (φ Y s)) := by
  classical
  let K := Icc (0:ℝ) b
  let S : Set (Plane × ℝ) := univ ×ˢ K
  let Φ := S.piecewise (fun z : Plane × ℝ => φ z.1 z.2) (fun _ => (0:Plane))
  have hΦ : Measurable Φ := (meridionalFlow_joint_continuous he hf hI).measurable_piecewise continuousOn_const (MeasurableSet.univ.prod measurableSet_Icc)
  have eqΦ (y : Plane) {s : ℝ} (hs : s ∈ K) : Φ (y,s) = φ y s := by simp [Φ,show (y,s) ∈ S from ⟨mem_univ _,hs⟩]
  let A := upperRing α χ n
  let graph := (fun z : Plane × ℝ => (φ z.1 z.2,z.2)) '' (A ×ˢ K)
  have hgraph : IsCompact graph := ((isCompact_upperRing χ n hp hα).prod isCompact_Icc).image_of_continuousOn
    (((meridionalFlow_joint_continuous he hf hI).mono (prod_mono (subset_univ A) Subset.rfl)).prodMk continuous_snd.continuousOn)
  let src := fun x : Space => (cylindricalRadius x,|x 2|)
  have hsrc : Continuous src := cylindricalRadius_lipschitz.continuous.prodMk (PiLp.continuous_apply 2 _ (2:Fin 3)).abs
  let B : Set (Space × ℝ) := (fun z : Space × ℝ => (src z.1,z.2)) ⁻¹' graph
  have hB : MeasurableSet B := hgraph.measurableSet.preimage ((hsrc.comp continuous_fst).prodMk continuous_snd).measurable
  have memB (x : Space) (s : ℝ) (hs : s ∈ K) : (x,s) ∈ B ↔ x ∈ reflectedCylindricalRing ((φ · s) '' A) := by
    constructor
    · rintro ⟨⟨Y,t⟩,⟨hY,ht⟩,eq⟩
      obtain rfl : t = s := congrArg Prod.snd eq
      exact ⟨Y,hY,congrArg Prod.fst eq⟩
    · rintro ⟨Y,hY,eq⟩
      exact ⟨(Y,s),⟨hY,hs⟩,Prod.ext eq rfl⟩
  let slab : Set (Space × ℝ) := univ ×ˢ K
  let Ω := fun z : Space × ℝ => velocityCurl (u · z.2) z.1
  have hD := he.joint_continuity.2.mono (prod_mono (subset_refl univ) hI)
  have hΩ : ContinuousOn Ω slab := by
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply ContinuousOn.sub
    · exact (PiLp.continuous_apply 2 _ (i+2)).comp_continuousOn (hD.clm_apply continuousOn_const)
    · exact (PiLp.continuous_apply 2 _ (i+1)).comp_continuousOn (hD.clm_apply continuousOn_const)
  let Ω' := slab.piecewise Ω (fun _ => (0:Space))
  have hΩ' : Measurable Ω' := hΩ.measurable_piecewise continuousOn_const (MeasurableSet.univ.prod measurableSet_Icc)
  have eqΩ (x : Space) {s : ℝ} (hs : s ∈ K) : Ω' (x,s) = azimuthalVorticity (q s) x := by
    have hreg := (he.space_regular s (hI hs)).1.1
    have h := hrep s hs
    rw [h] at hreg
    rw [show Ω' (x,s) = Ω (x,s) from by simp [Ω',show (x,s) ∈ slab from ⟨mem_univ _,hs⟩]]
    change velocityCurl (u · s) x = _
    rw [h,velocityCurl_biotSavart_azimuthal (hq s hs).1 (hq s hs).2 hreg]
  let X := fun z : ℝ × Plane => meridionalEmbedding (Φ (z.2,z.1))
  have hX : Measurable X := meridionalEmbedding.continuous.measurable.comp (hΦ.comp (measurable_snd.prodMk measurable_fst))
  let a := fun z : (ℝ × Plane) × Space => (z.2,z.1.1)
  let d := fun z : (ℝ × Plane) × Space => X z.1-z.2
  have ha : Measurable a := measurable_snd.prodMk measurable_fst.fst
  have hd : Measurable d := (hX.comp measurable_fst).sub measurable_snd
  let H := fun z : (ℝ × Plane) × Space => (a ⁻¹' B).indicator
    (fun z => (‖d z‖^3)⁻¹ • cartesianCross (Ω' (a z)) (d z)) z
  have hH : Measurable H := ((hd.norm.pow_const 3).inv.smul (continuous_cartesianCross.measurable.comp
    ((hΩ'.comp ha).prodMk hd))).indicator (hB.preimage ha)
  refine ⟨fun z => (4*Real.pi)⁻¹ • ∫ x, H (z,x),measurable_const.smul hH.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro s hs Y
  let Bₛ := reflectedCylindricalRing ((φ · s) '' A)
  have hm : MeasurableSet Bₛ := (isCompact_reflectedCylindricalRing ((isCompact_upperRing χ n hp hα).image (hf.2.1 s (hI hs)).continuous)).measurableSet
  unfold transportedRingVelocity
  rw [← integral_indicator hm]
  dsimp only
  apply congrArg (fun w : Space => (4*Real.pi)⁻¹ • w)
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ Bₛ
  · have hx' : ((s,Y),x) ∈ a ⁻¹' B := (memB x s hs).2 hx
    simp only [H,indicator_of_mem hx',indicator_of_mem hx,d,X,eqΦ _ hs, a,eqΩ _ hs,biotIntegrand]
  · have hx' : ((s,Y),x) ∉ a ⁻¹' B := fun h => hx ((memB x s hs).1 h)
    simp only [H,indicator_of_notMem hx',indicator_of_notMem hx]
end
end EulerBlowup
