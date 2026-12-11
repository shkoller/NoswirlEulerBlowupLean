import EulerBlowup.EulerClock
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform separation of meridional Euler trajectories on each compact classical time interval. -/
namespace EulerBlowup
open Set Filter
open scoped Topology NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- A classical velocity has a single spatial Lipschitz constant on each
compact subset of its time domain, including time zero. -/
theorem ClassicalEulerOn.uniform_velocity_bounds {α : ℝ} {I K : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hc : IsCompact K) (hKI : K ⊆ I) : ∃ M : ℝ≥0, ∀ t ∈ K, (∀ x, ‖u x t‖ ≤ M) ∧ LipschitzWith M (u · t) := by
  classical
  choose B hB using fun t : K => (he.space_regular t (hKI t.2)).1.2
  let U := fun (t : ℝ) (_ : t ∈ K) => {s : ℝ | ∀ x, ‖u x s-u x t‖ ≤ 1 ∧ ‖fderiv ℝ (u · s) x-fderiv ℝ (u · t) x‖ ≤ 1}
  have hU (t : ℝ) (ht : t ∈ K) : U t ht ∈ 𝓝[K] t :=
    (nhdsWithin_mono t hKI) ((he.path_continuous t (hKI ht) 1 one_pos).mono
      fun s hs x => hs.2.1 x)
  obtain ⟨S,hS⟩ := hc.elim_nhdsWithin_subcover' U hU
  let M := ∑ t ∈ S, (B t+1)
  have hn : 0 ≤ M := Finset.sum_nonneg fun t _ => by linarith [(hB t).1]
  refine ⟨⟨M,hn⟩,?_⟩
  intro t ht
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hS ht)
  obtain ⟨haS,hnear⟩ := mem_iUnion.mp ha
  have haM : B a+1 ≤ M := Finset.single_le_sum (f := fun t => B t+1) (fun t _ => by linarith [(hB t).1]) haS
  constructor
  · intro x
    apply le_trans (norm_le_norm_sub_add (u x t) (u x a))
    exact le_trans (by linarith [(hnear x).1,((hB a).2.1 x).1]) haM
  · apply lipschitzWith_of_nnnorm_fderiv_le ((he.space_regular t (hKI ht)).1.1.differentiable one_ne_zero)
    intro x
    change ‖fderiv ℝ (u · t) x‖ ≤ M
    apply le_trans (norm_le_norm_sub_add (fderiv ℝ (u · t) x) (fderiv ℝ (u · (a:ℝ)) x))
    exact le_trans (by linarith [(hnear x).2,((hB a).2.1 x).2]) haM

private theorem meridional_velocity_on_slab {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) :
    ∃ (M : ℝ≥0) (v : ℝ → Plane → Plane), (∀ t ∈ Icc 0 b, LipschitzWith M (v t)) ∧
      ∀ t ∈ Icc 0 b, ∀ x, HasDerivWithinAt (φ x) (v t (φ x t)) (Icc 0 b) t := by
  let P := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3))
  let v := fun t x => P (u (meridionalEmbedding x) t)
  obtain ⟨N,hN⟩ := he.uniform_velocity_bounds isCompact_Icc hI
  let M := ‖P‖₊ * N * ‖meridionalEmbedding‖₊
  have hl (t : ℝ) (ht : t ∈ Icc 0 b) : LipschitzWith M (v t) :=
    (P.lipschitz.comp (hN t ht).2).comp meridionalEmbedding.lipschitz
  have hf' (t : ℝ) (ht : t ∈ Icc 0 b) (x : Plane) :
      HasDerivWithinAt (φ x) (v t (φ x t)) (Icc 0 b) t := by
    simpa [v,P,meridionalEmbedding_coords] using (hf.2.2 t (hI ht) x).mono hI
  exact ⟨M,v,hl,hf'⟩

private theorem flow_lipschitz_on_slab {I : Set ℝ} {b : ℝ} {u : Space → ℝ → Space} {φ : Plane → ℝ → Plane}
    (hf : IsMeridionalFlowOn I u φ) {M : ℝ≥0} {v : ℝ → Plane → Plane}
    (hl : ∀ s ∈ Icc 0 b, LipschitzWith M (v s))
    (hd : ∀ s ∈ Icc 0 b, ∀ x, HasDerivWithinAt (φ x) (v s (φ x s)) (Icc 0 b) s)
    {t : ℝ} (ht : t ∈ Icc 0 b) : LipschitzWith ⟨Real.exp (M*b),(Real.exp_pos _).le⟩ (φ · t) := by
  have hc (x : Plane) : ContinuousOn (φ x) (Icc 0 b) := fun t ht => (hd t ht x).continuousWithinAt
  have hdr (x : Plane) (s : ℝ) (hs : s ∈ Ico 0 b) := (hd s (Ico_subset_Icc_self hs) x).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hs)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := dist_le_of_trajectories_ODE_of_mem (s := fun _ => (univ : Set Plane))
    (fun t ht => (hl t (Ico_subset_Icc_self ht)).lipschitzOnWith) (hc x) (hdr x) (fun _ _ => mem_univ _)
    (hc y) (hdr y) (fun _ _ => mem_univ _) le_rfl t ht
  simp only [sub_zero,hf.1] at h
  exact (h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 M.coe_nonneg)) dist_nonneg)).trans_eq (mul_comm ..)

/-- Continuous dependence in time and in the initial label follows from the
particle equation and the uniform velocity Lipschitz constant. -/
theorem meridionalFlow_joint_continuous {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) :
    ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b) := by
  obtain ⟨M,v,hl,hd⟩ := meridional_velocity_on_slab he hf hI
  let K : ℝ≥0 := ⟨Real.exp (M*b),(Real.exp_pos _).le⟩
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ K
  · exact fun x _ s hs => (hd s hs x).continuousWithinAt
  · exact fun _ ht => (flow_lipschitz_on_slab hf hl hd ht).lipschitzOnWith

/-- Reversing the particle equation on [0,t] proves a uniform lower Lipschitz
bound for the flow on the entire meridional plane. -/
theorem meridionalFlow_uniform_separation {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 b, ∀ x y : Plane, c*‖x-y‖ ≤ ‖φ x t-φ y t‖ := by
  obtain ⟨M,v,hl,hf'⟩ := meridional_velocity_on_slab he hf hI
  refine ⟨Real.exp (-(M:ℝ)*b),Real.exp_pos _,?_⟩
  intro t ht x y
  let V := fun s p => - v (t-s) p
  let f := fun (q : Plane) (s : ℝ) => φ q (t-s)
  have back : MapsTo (fun s => t-s) (Icc 0 t) (Icc 0 b) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans ht.2⟩
  have hrev (q : Plane) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (f q) (V s (f q s)) (Icc 0 t) s := by
    have hd := (hf' (t-s) (back hs) q).scomp s
      ((hasDerivAt_id s).const_sub t).hasDerivWithinAt back
    simpa [f,V] using hd
  have hcont (q : Plane) : ContinuousOn (f q) (Icc 0 t) := fun s hs => (hrev q s hs).continuousWithinAt
  have hright (q : Plane) (s : ℝ) (hs : s ∈ Ico 0 t) :
      HasDerivWithinAt (f q) (V s (f q s)) (Ici s) s :=
    (hrev q s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hV (s : ℝ) (hs : s ∈ Ico 0 t) : LipschitzOnWith M (V s) (univ : Set Plane) := by
    intro a _ d _
    simpa [V] using hl (t-s) (back (Ico_subset_Icc_self hs)) a d
  have h := dist_le_of_trajectories_ODE_of_mem hV (hcont x) (hright x) (fun _ _ => mem_univ _)
    (hcont y) (hright y) (fun _ _ => mem_univ _) le_rfl t (right_mem_Icc.mpr ht.1)
  simp only [f,sub_self,hf.1,sub_zero,dist_eq_norm] at h
  have htb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 M.coe_nonneg)
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (h.trans (mul_le_mul_of_nonneg_left htb (norm_nonneg _)))


/-- Spatial differences of the velocity of two particles control the time
increments of Dφ in operator norm. Joint continuity at the initial time and
both ends of a closed classical slab follows from the same inequality. -/
theorem meridionalFlow_derivative_joint_continuous {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) :
    ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (φ · q.2) q.1) (univ ×ˢ Icc 0 b) := by
  obtain ⟨M,v,hl,hd⟩ := meridional_velocity_on_slab he hf hI
  let A : ℝ≥0 := ⟨Real.exp (M*b),(Real.exp_pos _).le⟩
  let L := M*A
  have hp (s : ℝ) (hs : s ∈ Icc 0 b) : LipschitzWith A (φ · s) := flow_lipschitz_on_slab hf hl hd hs
  have delta (s t : ℝ) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) :
      LipschitzWith (L*nndist t s) (fun x => φ x t - φ x s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let f := fun a => φ x a - φ y a
    let g := fun a => v a (φ x a)-v a (φ y a)
    have hg (a : ℝ) (ha : a ∈ Icc 0 b) : HasDerivWithinAt f (g a) (Icc 0 b) a := (hd a ha x).sub (hd a ha y)
    have hnorm (a : ℝ) (ha : a ∈ Icc 0 b) : ‖g a‖ ≤ L*‖x-y‖ := by
      exact ((hl a ha).comp (hp a ha)).norm_sub_le x y
    have hh := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le hg hnorm hs ht
    simp only [f] at hh
    rw [dist_eq_norm,dist_eq_norm,show φ x t-φ x s-(φ y t-φ y s) = (φ x t-φ y t)-(φ x s-φ y s) from by abel]
    simpa only [NNReal.coe_mul,coe_nndist,dist_eq_norm,mul_right_comm] using hh
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
  · intro x _
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (delta s t hs ht)
    rw [fderiv_fun_sub ((hf.2.1 t (hI ht)).differentiable one_ne_zero x)
      ((hf.2.1 s (hI hs)).differentiable one_ne_zero x)] at h
    simpa only [dist_eq_norm,NNReal.coe_mul,coe_nndist] using h
  · exact fun _ hs => ((hf.2.1 _ (hI hs)).continuous_fderiv one_ne_zero).continuousOn

end
end EulerBlowup
