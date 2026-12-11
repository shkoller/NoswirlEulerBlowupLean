import EulerBlowup.InverseLabelFlow
import EulerBlowup.TransportHolderContinuity
import EulerBlowup.QuadrantPreservation
import EulerBlowup.EulerVorticityTransport
import EulerBlowup.AzimuthalCurl

/-! The inverse-label bounds and Cartesian transport formula for physical Euler trajectories. -/
namespace EulerBlowup
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem component_distortion {t K : ℝ} (ht:0≤t) {f g : ℝ → ℝ}
    (hd : ∀ s∈Icc 0 t, HasDerivWithinAt f (g s) (Icc 0 t) s)
    (hb : ∀ s∈Icc 0 t, ‖g s‖≤K*‖f s‖) :
    |f t| ≤ Real.exp (K*t)*|f 0| ∧ (0<f t ↔ 0<f 0) ∧ (f t<0 ↔ f 0<0) := by
  have endt := right_mem_Icc.mpr ht
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (show ‖f 0‖≤‖f 0‖ from le_rfl) (ε:=0) (K:=K)
    (fun s hs => by simpa using hb s (Ico_subset_Icc_self hs)) t endt
  have bk : MapsTo (fun s => t-s) (Icc 0 t) (Icc 0 t) :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have bd s (hs:s∈Icc 0 t) : HasDerivWithinAt (fun a => f (t-a)) (-g (t-s)) (Icc 0 t) s := by
    simpa using (hd _ (bk hs)).scomp s ((hasDerivAt_id s).const_sub t).hasDerivWithinAt bk
  have bb s (hs:s∈Icc 0 t) : ‖-g (t-s)‖≤K*‖f (t-s)‖ := by simpa only [norm_neg] using hb _ (bk hs)
  refine ⟨by simpa only [gronwallBound_ε0,sub_zero,Real.norm_eq_abs,mul_comm] using bound,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h; simpa using positive_of_deriv_bounded_by_self (f:=fun s => f (t-s)) (by simpa using h) bd bb t endt
  · exact fun h => positive_of_deriv_bounded_by_self h hd hb t endt
  · intro h
    have H := positive_of_deriv_bounded_by_self (f:=fun s => -f (t-s))
      (by simpa using h) (fun s hs => (bd s hs).neg)
      (fun s hs => by simpa only [norm_neg] using hb _ (bk hs)) t endt
    simpa using H
  · intro h
    have H := positive_of_deriv_bounded_by_self (f:=fun s => -f s)
      (by simpa using h) (fun s hs => (hd s hs).neg)
      (fun s hs => by simpa only [norm_neg] using hb s hs) t endt
    simpa using H

/-- On a compact time slab one constant controls both the inverse differential
and the lower radial and signed axial bounds for every inverse label. -/
theorem meridionalFlow_inverseBounds {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hp : 0<α)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s∈Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0) :
    ∃ c : ℝ, 1≤c ∧ ∀ t∈Icc 0 b, MeridionalInverseBounds c (inverseLabelFlow φ · t) := by
  obtain ⟨a,ha,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  obtain ⟨K,hK⟩ := projected_component_bounds he hn hI hplane
  let c := max 1 (max a⁻¹ (Real.exp (max K 0 * max b 0)))
  have hc : 1≤c := le_max_left .. 
  have hca : a⁻¹≤c := (le_max_left ..).trans (le_max_right ..)
  have hce : Real.exp (max K 0*max b 0) ≤ c := (le_max_right ..).trans (le_max_right ..)
  refine ⟨c,hc,?_⟩
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  obtain ⟨left,right,reg⟩ := meridionalFlow_inverse he hp hf ht.1 (sub.trans hI)
  let A := (inverseLabelFlow φ · t)
  have Alip : LipschitzWith ⟨a⁻¹,inv_nonneg.mpr ha.le⟩ A := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := hsep t ht (A x) (A y)
    have rx : φ (A x) t=x := right x
    have ry : φ (A y) t=y := right y
    rw [rx,ry] at H
    change ‖A x-A y‖ ≤ a⁻¹*‖x-y‖
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ ha).mpr ((mul_comm ..).trans_le H)
  have ed : Real.exp (K*t) ≤ c := (Real.exp_le_exp.mpr
    (mul_le_mul (le_max_left ..) (ht.2.trans (le_max_left ..)) ht.1 (le_max_right ..))).trans hce
  have coord (x : Plane) :
      (|x.1|≤c*|(A x).1| ∧ (0<x.1 ↔ 0<(A x).1) ∧ (x.1<0 ↔ (A x).1<0)) ∧
      (|x.2|≤c*|(A x).2| ∧ (0<x.2 ↔ 0<(A x).2) ∧ (x.2<0 ↔ (A x).2<0)) := by
    let Y := A x
    let F := φ Y
    let U := fun s => u (meridionalEmbedding (F s)) s
    have df s (hs:s∈Icc 0 t) : HasDerivWithinAt F ((U s) 0,(U s) 2) (Icc 0 t) s := by
      simpa only [F,U,meridionalEmbedding_coords] using (hf.2.2 s (hI (sub hs)) Y).mono (sub.trans hI)
    have r := component_distortion ht.1 (fun s hs => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (df s hs))
      (fun s hs => (hK s (sub hs) (F s)).1)
    have z := component_distortion ht.1 (fun s hs => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (df s hs))
      (fun s hs => (hK s (sub hs) (F s)).2)
    have Fr : F t=x := right x
    have Fz : F 0=A x := hf.1 _
    change (|(F t).1|≤Real.exp (K*t)*|(F 0).1| ∧ (0<(F t).1 ↔ 0<(F 0).1) ∧ ((F t).1<0 ↔ (F 0).1<0)) at r
    change (|(F t).2|≤Real.exp (K*t)*|(F 0).2| ∧ (0<(F t).2 ↔ 0<(F 0).2) ∧ ((F t).2<0 ↔ (F 0).2<0)) at z
    rw [Fr,Fz] at r z
    exact ⟨⟨r.1.trans (mul_le_mul_of_nonneg_right ed (abs_nonneg _)),r.2⟩,
      z.1.trans (mul_le_mul_of_nonneg_right ed (abs_nonneg _)),z.2⟩
  have cc := zero_lt_one.trans_le hc
  refine ⟨reg.differentiable one_ne_zero,fun x => (norm_fderiv_le_of_lipschitz ℝ (x₀:=x) Alip).trans hca,?_,?_,?_,?_⟩
  · intro z
    have h := (coord (0,z)).1.2
    exact le_antisymm (not_lt.mp (fun H => lt_irrefl (0:ℝ) (h.1.mpr H)))
      (not_lt.mp (fun H => lt_irrefl (0:ℝ) (h.2.mpr H)))
  · intro r z hr
    have ⟨bound,_,sign⟩ := (coord (r,z)).1
    have s : 0≤(A (r,z)).1 := le_of_not_gt (fun H => hr.not_gt (sign.mpr H))
    rw [abs_of_nonneg hr,abs_of_nonneg s] at bound
    exact (div_le_iff₀ cc).mpr (by simpa only [mul_comm c] using bound)
  · intro r z hz
    have ⟨bound,_,sign⟩ := (coord (r,z)).2
    have s : 0≤(A (r,z)).2 := le_of_not_gt (fun H => hz.not_gt (sign.mpr H))
    rw [abs_of_nonneg hz,abs_of_nonneg s] at bound
    exact (div_le_iff₀ cc).mpr (by simpa only [mul_comm c] using bound)
  · intro r z hz
    have ⟨bound,sign,_⟩ := (coord (r,z)).2
    have s : (A (r,z)).2≤0 := le_of_not_gt (fun H => hz.not_gt (sign.mpr H))
    rw [abs_of_nonpos hz,abs_of_nonpos s] at bound
    apply (le_div_iff₀ cc).mpr
    linarith only [bound,show (A (r,z)).2*c = -(c * -(A (r,z)).2) by ring]

end
end EulerBlowup
