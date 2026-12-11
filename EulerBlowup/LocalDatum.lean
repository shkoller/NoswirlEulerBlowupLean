import EulerBlowup.InitialSupport
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Away from the axis, a neighborhood of any meridional label meets at most
one vortex ring pair. This also applies at the edges of the cutoff support. -/

namespace EulerBlowup
open Set Filter
open scoped Topology ContDiff

private theorem isClosed_upperRing {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (n : ℕ) : IsClosed (upperRing α χ n) := by
  have heq : upperRing α χ n =
      (fun p : ℝ × ℝ => p.1 / initialR α n) ⁻¹' tsupport χ.toFun ∩
      (fun p : ℝ × ℝ => p.2 / initialZ α n) ⁻¹' tsupport χ.toFun := by
    ext p
    constructor
    · exact fun hp => hp.2.2
    · rintro ⟨hr, hz⟩
      have ha := initialR_pos α hα₀ hα n
      have hb := initialZ_pos α n
      have hr' := (lt_div_iff₀ ha).mp (χ.tsupport_subset hr).1
      have hz' := (lt_div_iff₀ hb).mp (χ.tsupport_subset hz).1
      exact ⟨by linarith, by linarith, hr, hz⟩
  rw [heq]
  exact ((isClosed_tsupport _).preimage (continuous_fst.div_const _)).inter
    ((isClosed_tsupport _).preimage (continuous_snd.div_const _))

private theorem isClosed_ringPair {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (n : ℕ) : IsClosed (upperRing α χ n ∪ reflectedRing α χ n) :=
  (isClosed_upperRing χ hα₀ hα n).union ((isClosed_upperRing χ hα₀ hα n).preimage
    (continuous_fst.prodMk continuous_snd.neg))

theorem eventually_off_other_ringPairs {α R Z : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (hR : 0 < R) : ∃ n : ℕ, ∀ᶠ p : ℝ × ℝ in 𝓝 (R,Z),
      ∀ k ≠ n, p ∉ upperRing α χ k ∪ reflectedRing α χ k := by
  classical
  let S := fun k => upperRing α χ k ∪ reflectedRing α χ k
  have hs : ∃ n : ℕ, ∀ k ≠ n, (R,Z) ∉ S k := by
    by_cases hx : ∃ n, (R,Z) ∈ S n
    · obtain ⟨n, hn⟩ := hx
      exact ⟨n, fun k hk => Set.disjoint_left.mp
        (ringPair_pairwiseDisjoint α χ hα₀ hα (Ne.symm hk)) hn⟩
    · exact ⟨0, fun k _ => not_exists.mp hx k⟩
  obtain ⟨n, hn⟩ := hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((initialR_tendsto_zero α hα₀ hα).eventually_lt_const (by linarith : 0 < R / 4))
  have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (R,Z), ∀ k ∈ Finset.range N, k ≠ n → p ∉ S k := by
    apply (eventually_all_finset (Finset.range N)).2
    intro k _
    by_cases hk : k = n
    · exact Eventually.of_forall (fun _ h => (h hk).elim)
    · have hout : ∀ᶠ p in 𝓝 (R,Z), p ∉ S k :=
        (isClosed_ringPair χ hα₀ hα k).isOpen_compl.mem_nhds (hn k hk)
      exact hout.mono (fun _ hp _ => hp)
  have hrad : ∀ᶠ p : ℝ × ℝ in 𝓝 (R,Z), R / 2 < p.1 :=
    continuous_fst.continuousAt.eventually_const_lt (by change R/2 < R; linarith)
  refine ⟨n, ?_⟩
  filter_upwards [hsmall, hrad] with p hp hr k hk
  by_cases hkn : k < N
  · exact hp k (Finset.mem_range.mpr hkn) hk
  · have ht := hN k (le_of_not_gt hkn)
    rintro (hu | hl)
    · have hs := (upperRing_radial_bounds hα₀ hα hu).2
      linarith
    · have hs := (upperRing_radial_bounds hα₀ hα (show (p.1,-p.2) ∈ upperRing α χ k from hl)).2
      linarith

private theorem cutoff_product_off {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (n : ℕ) (R Z : ℝ) (hx : (R,Z) ∉ upperRing α χ n) :
    χ.toFun (R / initialR α n) * χ.toFun (Z / initialZ α n) = 0 := by
  by_contra! h
  have hboth := mul_ne_zero_iff.mp h
  have hr := subset_tsupport _ hboth.1
  have hz := subset_tsupport _ hboth.2
  have ha := initialR_pos α hα₀ hα n
  have hb := initialZ_pos α n
  have hr' := (lt_div_iff₀ ha).mp (χ.tsupport_subset hr).1
  have hz' := (lt_div_iff₀ hb).mp (χ.tsupport_subset hz).1
  exact hx ⟨by linarith, by linarith, hr, hz⟩

theorem initialVorticity_locally_one_profile {α R Z : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (hR : 0 < R) :
    ∃ n : ℕ, (fun p : ℝ × ℝ => initialVorticity α χ p.1 p.2) =ᶠ[𝓝 (R,Z)]
      (fun p => p.1 ^ α * χ.toFun (p.1 / initialR α n) *
        (χ.toFun (-p.2 / initialZ α n) - χ.toFun (p.2 / initialZ α n))) := by
  obtain ⟨n, hn⟩ := eventually_off_other_ringPairs (Z := Z) χ hα₀ hα hR
  refine ⟨n, ?_⟩
  filter_upwards [hn] with p hp
  by_cases hu : p ∈ upperRing α χ n
  · have hl : (p.1,-p.2) ∉ upperRing α χ n := fun h => by
      have h₁ := hu.2.1
      have h₂ := h.2.1
      change 0 < -p.2 at h₂
      linarith
    have hz := cutoff_product_off χ hα₀ hα n p.1 (-p.2) hl
    rw [initialVorticity_on_upperRing hα₀ hα hu]
    linear_combination -(p.1 ^ α) * hz
  by_cases hl : p ∈ reflectedRing α χ n
  · have hz := cutoff_product_off χ hα₀ hα n p.1 p.2 hu
    rw [initialVorticity_on_reflectedRing hα₀ hα hl]
    linear_combination (p.1 ^ α) * hz
  · have hz := cutoff_product_off χ hα₀ hα n p.1 p.2 hu
    have hnz := cutoff_product_off χ hα₀ hα n p.1 (-p.2) hl
    have hnone (k : ℕ) : p ∉ upperRing α χ k ∪ reflectedRing α χ k := by
      by_cases hk : k = n
      · exact hk ▸ (fun h => h.elim hu hl)
      · exact hp k hk
    rw [initialVorticity_zero_off_rings hnone]
    linear_combination (p.1 ^ α) * (hz - hnz)

theorem contDiffAt_initialVorticity {α R Z : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (hR : 0 < R) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => initialVorticity α χ p.1 p.2) (R,Z) := by
  obtain ⟨n, hn⟩ := initialVorticity_locally_one_profile (Z := Z) χ hα₀ hα hR
  apply ContDiffAt.congr_of_eventuallyEq _ hn
  have hr : ContDiffAt ℝ ∞ Prod.fst (R,Z) := contDiff_fst.contDiffAt
  have hz : ContDiffAt ℝ ∞ Prod.snd (R,Z) := contDiff_snd.contDiffAt
  apply ContDiffAt.mul
  · exact (hr.rpow_const_of_ne hR.ne').mul
      (χ.smooth.contDiffAt.comp _ (hr.div_const (initialR α n)))
  · exact (χ.smooth.contDiffAt.comp _ (hz.neg.div_const (initialZ α n))).sub
      (χ.smooth.contDiffAt.comp _ (hz.div_const (initialZ α n)))

theorem contDiffAt_cartesianInitialVorticity {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) {x : Space} (hr : 0 < cylindricalRadius x) :
    ContDiffAt ℝ ∞ (cartesianInitialVorticity α χ) x := by
  have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun y : Space => y i) := contDiff_piLp_apply 2
  have hs : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro h
    simp [cylindricalRadius, h] at hr
  have hrad : ContDiffAt ℝ ∞ cylindricalRadius x :=
    (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).contDiffAt.sqrt hs
  have hang : ContDiff ℝ ∞ (fun y : Space => (WithLp.toLp 2 ![-y 1, y 0, 0] : Space)) := by
    apply contDiff_piLp' 2
    intro i
    fin_cases i
    · exact (hcoord 1).neg
    · exact hcoord 0
    · exact contDiff_const
  have hω := (contDiffAt_initialVorticity (Z := x 2) χ hα₀ hα hr).comp x
    (hrad.prodMk (hcoord 2).contDiffAt)
  exact (hω.div hrad hr.ne').smul hang.contDiffAt

end EulerBlowup
