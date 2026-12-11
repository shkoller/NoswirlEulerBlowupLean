import EulerBlowup.FlowSeparation
import EulerBlowup.Continuation
import EulerBlowup.VerticalPair
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! The finite family of coarse trajectories in Proposition 6.3, Step 2. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- If each speed on a compact set of labels is bounded by C times one plus
its largest current radius, integration along an actual trajectory gives
the exponential bound with the same C, uniformly in the last time. -/
theorem coarse_flow_gronwall {T C R : ℝ} {K : Set Plane} {φ V : Plane → ℝ → Plane}
    (hK : IsCompact K) (h₀ : ∀ y ∈ K, ‖φ y 0‖ ≤ R) (hC : 0 ≤ C)
    (hc : ∀ b ∈ Ico 0 T, ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (K ×ˢ Icc 0 b))
    (hd : ∀ b ∈ Ico 0 T, ∀ y ∈ K, ∀ s ∈ Icc 0 b, HasDerivWithinAt (φ y) (V y s) (Icc 0 b) s)
    (hv : ∀ s ∈ Ico 0 T, ∀ y ∈ K, ∃ z ∈ K, ‖V y s‖ ≤ C*(1+‖φ z s‖))
    {y : Plane} (hy : y ∈ K) {b : ℝ} (hb : b ∈ Ico 0 T) :
    1+‖φ y b‖ ≤ (1+R)*Real.exp (C*b) := by
  let F := fun q : Plane × ℝ => (1+‖φ q.1 q.2‖)/Real.exp (C*q.2)
  have hf : ContinuousOn F (K ×ˢ Icc 0 b) :=
    (continuousOn_const.add (hc b hb).norm).div ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn)
      (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨⟨x,v⟩,⟨hx,hv'⟩,hmax⟩ := (hK.prod isCompact_Icc).exists_isMaxOn
    (show (K ×ˢ Icc 0 b).Nonempty from ⟨(y,b),hy,right_mem_Icc.mpr hb.1⟩) hf
  let M := F (x,v)
  have H (z : Plane) (hz : z ∈ K) (s : ℝ) (hs : s ∈ Icc 0 b) :
      1+‖φ z s‖ ≤ M*Real.exp (C*s) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hmax (show (z,s) ∈ K ×ˢ Icc 0 b from ⟨hz,hs⟩))
  have hMv : M*Real.exp (C*v) = 1+‖φ x v‖ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hd' (s : ℝ) (hs : s ∈ Ioo 0 v) :=
    (hd b hb x hx s ⟨hs.1.le,hs.2.le.trans hv'.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hv'.2))
  let B := fun s => C*M*Real.exp (C*s)
  have hcB : Continuous B := by dsimp [B]; fun_prop
  have hpath := norm_sub_le_integral_of_norm_deriv_le_of_le (B := B) hv'.1
    (fun s hs => (hd b hb x hx s ⟨hs.1,hs.2.trans hv'.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right hv'.2))
    (fun s hs => (hd' s hs).differentiableAt.differentiableWithinAt) (Filter.Eventually.of_forall (fun s hs => by
      obtain ⟨z,hz,hzv⟩ := hv s ⟨hs.1.le,hs.2.trans_le hv'.2 |>.trans hb.2⟩ x hx
      rw [(hd' s hs).deriv]
      exact hzv.trans ((mul_le_mul_of_nonneg_left (H z hz s ⟨hs.1.le,hs.2.le.trans hv'.2⟩) hC).trans_eq
        (by dsimp [B]; ring)))) (hcB.intervalIntegrable _ _)
  have hint : (∫ s in (0:ℝ)..v, B s) = M*Real.exp (C*v)-M := by
    have hh (s : ℝ) (_ : s ∈ uIcc 0 v) : HasDerivAt (fun τ => M*Real.exp (C*τ)) (B s) s := by
      convert (((hasDerivAt_id s).const_mul C).exp.const_mul M) using 1
      dsimp [B]; ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hh (hcB.intervalIntegrable _ _)
  rw [hint] at hpath
  have hM : M ≤ 1+R := by linarith [norm_le_norm_sub_add (φ x v) (φ x 0),h₀ x hx]
  exact (H y hy b (right_mem_Icc.mpr hb.1)).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)


/-- The velocity bounds for the individual coarse vortex rings and a uniform
bound for the remaining velocity imply a single bound for all coarse labels
up to the open endpoint T. -/
theorem terminal_coarse_euler_bound {α T B : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (k : ℕ) {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α (Ico 0 T) u₀ u p)
    (hf : IsMeridionalFlowOn (Ico 0 T) u φ) {a : ℕ → ℝ} (ha : ∀ n < k, 0 ≤ a n)
    (w : ℕ → Space → ℝ → Space) (hB : 0 ≤ B)
    (htail : ∀ t ∈ Ico 0 T, ∀ x, ‖u x t-∑ n ∈ Finset.range k, w n x t‖ ≤ B)
    (hw : ∀ n < k, ∀ t ∈ Ico 0 T, ∀ ρ : ℝ, (∀ Y ∈ upperRing α χ n, (φ Y t).1 ≤ ρ) →
      ∀ x, ‖w n x t‖ ≤ a n*ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n < k, ∀ t ∈ Ico 0 T, ∀ y ∈ upperRing α χ n, ‖φ y t‖ ≤ M := by
  let K := ⋃ n ∈ Finset.range k, upperRing α χ n
  have hK : IsCompact K := (Finset.range k).isCompact_biUnion fun n _ => isCompact_upperRing χ n hp hα
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  let C := B+∑ n ∈ Finset.range k, a n
  have hsum : 0 ≤ ∑ n ∈ Finset.range k, a n := Finset.sum_nonneg fun n h => ha n (Finset.mem_range.mp h)
  have hC : 0 ≤ C := add_nonneg hB hsum
  let V := fun y t => meridionalProjection (u (meridionalEmbedding (φ y t)) t)
  have hs (b : ℝ) (hb : b ∈ Ico 0 T) : Icc 0 b ⊆ Ico 0 T := fun _ ht => ⟨ht.1,ht.2.trans_lt hb.2⟩
  have hc (b : ℝ) (hb : b ∈ Ico 0 T) := (meridionalFlow_joint_continuous he hf (hs b hb)).mono
    (prod_mono (subset_univ K) Subset.rfl)
  have hd (b : ℝ) (hb : b ∈ Ico 0 T) (y : Plane) (_ : y ∈ K) (s : ℝ) (h : s ∈ Icc 0 b) :
      HasDerivWithinAt (φ y) (V y s) (Icc 0 b) s := by
    simpa [V,meridionalProjection,meridionalEmbedding_coords] using (hf.2.2 s (hs b hb h) y).mono (hs b hb)
  have hmem (n : ℕ) (hn : n < k) {y : Plane} (hy : y ∈ upperRing α χ n) : y ∈ K :=
    mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr hn,hy⟩⟩
  have hV (s : ℝ) (h : s ∈ Ico 0 T) (y : Plane) (hy : y ∈ K) :
      ∃ z ∈ K, ‖V y s‖ ≤ C*(1+‖φ z s‖) := by
    obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨y,hy⟩ (hf.2.1 s h).continuous.norm.continuousOn
    refine ⟨z,hz,?_⟩
    let x := meridionalEmbedding (φ y s)
    have hproj : ‖V y s‖ ≤ ‖u x s‖ := by
      change max ‖u x s 0‖ ‖u x s 2‖ ≤ _
      exact max_le (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
    have hwl (n : ℕ) (hn : n ∈ Finset.range k) : ‖w n x s‖ ≤ a n*‖φ z s‖ :=
      hw n (Finset.mem_range.mp hn) s h _ (fun Y hY => (le_abs_self _).trans ((norm_fst_le _).trans
        (hmax (hmem n (Finset.mem_range.mp hn) hY)))) x
    calc
      ‖V y s‖ ≤ ‖u x s‖ := hproj
      _ ≤ ‖u x s-∑ n ∈ Finset.range k, w n x s‖ + ‖∑ n ∈ Finset.range k, w n x s‖ := norm_le_norm_sub_add ..
      _ ≤ B + ∑ n ∈ Finset.range k, a n*‖φ z s‖ :=
        add_le_add (htail s h x) ((norm_sum_le _ _).trans (Finset.sum_le_sum hwl))
      _ ≤ C*(1+‖φ z s‖) := by
        rw [← Finset.sum_mul]; dsimp only [C]; nlinarith [mul_nonneg hB (norm_nonneg (φ z s))]
  refine ⟨(1+max R 0)*Real.exp (C*T),by positivity,?_⟩
  intro n hn t ht y hy
  have hstart (z : Plane) (hz : z ∈ K) : ‖φ z 0‖ ≤ max R 0 := by
    rw [hf.1]; exact (hR z hz).trans (le_max_left ..)
  have hg := coarse_flow_gronwall hK hstart hC hc hd hV (hmem n hn hy) ht
  exact (by linarith : ‖φ y t‖ ≤ 1+‖φ y t‖).trans (hg.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hC)) (by positivity)))

end
end EulerBlowup
