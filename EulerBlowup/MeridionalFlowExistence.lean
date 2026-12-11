import EulerBlowup.FlowLabelDerivative
import EulerBlowup.ClassicalTrajectories

/-! Construction of the meridional Euler flow on its full time domain. -/
namespace EulerBlowup
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem uniform_gradient_holder {α : ℝ} {I K : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hc : IsCompact K) (hKI : K ⊆ I) : ∃ H : ℝ, 0≤H ∧ ∀ t∈K, ∀ x y,
      ‖fderiv ℝ (u · t) x-fderiv ℝ (u · t) y‖≤H*‖x-y‖^α := by
  classical
  choose B hB using fun t : K => (he.space_regular t (hKI t.2)).1.2
  let U := fun (t:ℝ) (_:t∈K) => {s:ℝ | ∀ x y,
    ‖(fderiv ℝ (u · s) x-fderiv ℝ (u · t) x)-(fderiv ℝ (u · s) y-fderiv ℝ (u · t) y)‖ ≤ 1*‖x-y‖^α}
  have n t (ht:t∈K) : U t ht ∈ 𝓝[K] t :=
    (nhdsWithin_mono t hKI) ((he.path_continuous t (hKI ht) 1 one_pos).mono fun s h => h.2.2)
  obtain ⟨S,hS⟩ := hc.elim_nhdsWithin_subcover' U n
  let H := ∑ t ∈ S, (B t+1)
  refine ⟨H,Finset.sum_nonneg (fun t _ => by linarith [(hB t).1]),?_⟩
  intro t ht x y
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hS ht)
  obtain ⟨haS,near⟩ := mem_iUnion.mp ha
  have haH : B a+1≤H := Finset.single_le_sum (f:=fun t => B t+1) (fun t _ => by linarith [(hB t).1]) haS
  have err := near x y
  rw [show (fderiv ℝ (u · t) x-fderiv ℝ (u · a) x)-(fderiv ℝ (u · t) y-fderiv ℝ (u · a) y) =
    (fderiv ℝ (u · t) x-fderiv ℝ (u · t) y)-(fderiv ℝ (u · a) x-fderiv ℝ (u · a) y) by abel] at err
  have h := norm_le_norm_sub_add (fderiv ℝ (u · t) x-fderiv ℝ (u · t) y) (fderiv ℝ (u · a) x-fderiv ℝ (u · a) y)
  exact (h.trans (add_le_add err ((hB a).2.2 x y))).trans (by
    rw [←add_mul,add_comm (1:ℝ)];gcongr)

def planeVelocity (u : Space → ℝ → Space) (x : Plane) (s : ℝ) : Plane :=
  meridionalProjection (u (meridionalEmbedding x) s)

theorem planeVelocity_regular {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hα : 0≤α) (hI : Icc 0 b ⊆ I) :
    ∃ M K : ℝ≥0, 0<K ∧ (∀ s∈Icc 0 b, ∀ x, ‖planeVelocity u x s‖≤M) ∧
      (∀ s∈Icc 0 b, Differentiable ℝ (planeVelocity u · s)) ∧
      (∀ s∈Icc 0 b, ∀ x, ‖fderiv ℝ (planeVelocity u · s) x‖≤K) ∧
      ContinuousOn (fun q : Plane × ℝ => planeVelocity u q.1 q.2) (univ ×ˢ Icc 0 b) ∧
      ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (planeVelocity u · q.2) q.1) (univ ×ˢ Icc 0 b) ∧
      ∃ H : ℝ, 0≤H ∧ ∀ s∈Icc 0 b, ∀ x y, ‖fderiv ℝ (planeVelocity u · s) x-fderiv ℝ (planeVelocity u · s) y‖≤H*‖x-y‖^α := by
  obtain ⟨N,hN⟩ := he.uniform_velocity_bounds isCompact_Icc hI
  obtain ⟨H,hH,hHH⟩ := uniform_gradient_holder he isCompact_Icc hI
  let K := ‖meridionalProjection‖₊*N*‖meridionalEmbedding‖₊+1
  let D := fun (A : Space →L[ℝ] Space) => meridionalProjection.comp (A.comp meridionalEmbedding)
  have hd s (hs:s∈Icc 0 b) x : HasFDerivAt (planeVelocity u · s) (D (fderiv ℝ (u · s) (meridionalEmbedding x))) x :=
    meridionalProjection.hasFDerivAt.comp x (((he.space_regular s (hI hs)).1.1.differentiable one_ne_zero _).hasFDerivAt.comp x meridionalEmbedding.hasFDerivAt)
  have hn (A : Space →L[ℝ] Space) : ‖D A‖≤‖meridionalProjection‖*‖A‖*‖meridionalEmbedding‖ :=
    (meridionalProjection.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left
      (A.opNorm_comp_le _) (norm_nonneg _)).trans_eq (mul_assoc ..).symm)
  have c' : Continuous (fun z : Plane × ℝ => (meridionalEmbedding z.1,z.2)) := (meridionalEmbedding.continuous.comp continuous_fst).prodMk continuous_snd
  have m' : MapsTo (fun z : Plane × ℝ => (meridionalEmbedding z.1,z.2)) (univ ×ˢ Icc 0 b) (univ ×ˢ I) :=
    fun _ h => ⟨mem_univ _,hI h.2⟩
  obtain ⟨cu,cd⟩ := he.joint_continuity
  refine ⟨‖meridionalProjection‖₊*N,K,by dsimp [K];positivity,fun s hs x =>
    (meridionalProjection.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hN s hs).1 _) (norm_nonneg _)),
    fun s hs x => (hd s hs x).differentiableAt,?_,meridionalProjection.continuous.comp_continuousOn (cu.comp c'.continuousOn m'),?_,?_⟩
  · intro s hs x
    rw [(hd s hs x).fderiv]
    refine (hn _).trans ?_
    change _ ≤ ‖meridionalProjection‖*N*‖meridionalEmbedding‖+1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_fderiv_le_of_lipschitz ℝ ((hN s hs).2)) (norm_nonneg _)) (norm_nonneg _)).trans (by linarith)
  · apply (continuousOn_const.clm_comp ((cd.comp c'.continuousOn m').clm_comp continuousOn_const)).congr
    exact fun z hz => (hd _ hz.2 _).fderiv
  · refine ⟨‖meridionalProjection‖*H*‖meridionalEmbedding‖^α*‖meridionalEmbedding‖,by positivity,?_⟩
    intro s hs x y
    rw [(hd s hs x).fderiv,(hd s hs y).fderiv]
    have sub (A B : Space →L[ℝ] Space) : D A-D B = D (A-B) := by apply ContinuousLinearMap.ext;intro z;simp [D]
    rw [sub]
    refine (hn _).trans ?_
    have hx : ‖meridionalEmbedding x-meridionalEmbedding y‖^α ≤
        ‖meridionalEmbedding‖^α*‖x-y‖^α := by
      rw [←map_sub,←Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (meridionalEmbedding.le_opNorm _) hα
    have h := (hHH s hs (meridionalEmbedding x) (meridionalEmbedding y)).trans (mul_le_mul_of_nonneg_left hx hH)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

theorem trajectory_distance_on_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ → E} {b : ℝ} {K : ℝ≥0} (hL : ∀ s∈Icc 0 b, LipschitzWith K (v · s))
    {f g : ℝ → E} (hf : ∀ s∈Icc 0 b, HasDerivWithinAt f (v (f s) s) (Icc 0 b) s)
    (hg : ∀ s∈Icc 0 b, HasDerivWithinAt g (v (g s) s) (Icc 0 b) s)
    {t : ℝ} (ht:t∈Icc 0 b) : dist (f t) (g t) ≤ dist (f 0) (g 0)*Real.exp (K*t) := by
  have h := dist_le_of_trajectories_ODE_of_mem (v:=fun s x => v x s) (s:=fun _ => (univ : Set E))
    (fun s hs => (hL s (Ico_subset_Icc_self hs)).lipschitzOnWith) (fun s hs => (hf s hs).continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun _ _ => mem_univ _) (fun s hs => (hg s hs).continuousWithinAt)
    (fun s hs => (hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun _ _ => mem_univ _) le_rfl t ht
  simpa using h

/-- Global boundedness and a uniform spatial Lipschitz bound give trajectories
through every point on the slab. The derivative estimate gives C¹ dependence
on the initial label. -/
theorem exists_flow_on_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {α b : ℝ} (hp : 0<α) (hb : 0≤b)
    {v : E → ℝ → E} {M K : ℝ≥0} (hK : 0<K)
    (hbound : ∀ s∈Icc 0 b, ∀ x, ‖v x s‖≤M)
    (vd : ∀ s∈Icc 0 b, Differentiable ℝ (v · s))
    (vD : ∀ s∈Icc 0 b, ∀ x, ‖fderiv ℝ (v · s) x‖≤K)
    (vc : ContinuousOn (fun q : E × ℝ => v q.1 q.2) (univ ×ˢ Icc 0 b))
    (vcD : ContinuousOn (fun q : E × ℝ => fderiv ℝ (v · q.2) q.1) (univ ×ˢ Icc 0 b))
    {H : ℝ} (hH : 0≤H)
    (hHH : ∀ s∈Icc 0 b, ∀ x y, ‖fderiv ℝ (v · s) x-fderiv ℝ (v · s) y‖≤H*‖x-y‖^α) :
    ∃ F : E → ℝ → E, (∀ y, F y 0=y) ∧ (∀ t∈Icc 0 b, ContDiff ℝ 1 (F · t)) ∧
      ∀ y t, t∈Icc 0 b → HasDerivWithinAt (F y) (v (F y t) t) (Icc 0 b) t := by
  have hL t (ht:t∈Icc 0 b) : LipschitzWith K (v · t) :=
    lipschitzWith_of_nnnorm_fderiv_le (vd t ht) (fun x => vD t ht x)
  let t₀ : Icc 0 b := ⟨0,left_mem_Icc.mpr hb⟩
  have pic (x : E) : IsPicardLindelof (fun s y => v y s) t₀ x (M*⟨b,hb⟩) 0 M K := by
    constructor
    · exact fun t ht => (hL t ht).lipschitzOnWith
    · exact fun y _ => vc.comp (f:= fun s:ℝ => (y,s)) (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨mem_univ _,hs⟩)
    · exact fun s hs y _ => hbound s hs y
    · simp [t₀,max_eq_left hb]
  choose F hF₀ dh using fun x => (pic x).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change ∀ y, F y 0=y at hF₀
  let P : ℝ≥0 := ⟨Real.exp (K*b),(Real.exp_pos _).le⟩
  have hLip t (ht:t∈Icc 0 b) : LipschitzWith P (F · t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := trajectory_distance_on_slab hL (dh x) (dh y) ht
    rw [hF₀,hF₀] at h
    change _ ≤ Real.exp (K*b)*dist x y
    exact h.trans (by rw [mul_comm];gcongr;exact ht.2)
  have cf y : ContinuousOn (F y) (Icc 0 b) := fun s hs => (dh y s hs).continuousWithinAt
  have c y : ContinuousOn (fun s => fderiv ℝ (v · s) (F y s)) (Icc 0 b) :=
    vcD.comp (f:=fun s:ℝ => (F y s,s)) ((cf y).prodMk continuousOn_id)
      (fun _ hs => ⟨mem_univ _,hs⟩)
  exact ⟨F,hF₀,flow_contDiff_in_label hp hb hF₀ dh vd hK vD c hH hHH hLip,dh⟩

private theorem plane_trajectories {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hp : 0<α) (hb : 0≤b) (hI : Icc 0 b ⊆ I) :
    ∃ F : Plane → ℝ → Plane, (∀ y, F y 0=y) ∧ (∀ t∈Icc 0 b, ContDiff ℝ 1 (F · t)) ∧
      ∀ y t, t∈Icc 0 b → HasDerivWithinAt (F y) (planeVelocity u (F y t) t) (Icc 0 b) t := by
  obtain ⟨M,K,hK,hbound,vd,vD,vc,vcD,H,hH,hHH⟩ := planeVelocity_regular he hp.le hI
  exact exists_flow_on_slab hp hb hK hbound vd vD vc vcD hH hHH

/-- Existence of a differentiable label flow on a possibly infinite lifespan.
Each compact-interval solution is consistent on overlaps by ODE uniqueness. -/
theorem ClassicalEulerOn.exists_meridionalFlow {α : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hp : 0<α) (hi : 0∈I) (hn : ∀ t∈I, 0≤t)
    (hopen : ∀ t∈I, ∃ b : ℝ, t<b ∧ Icc 0 b ⊆ I) :
    ∃ φ, IsMeridionalFlowOn I u φ := by
  classical
  let B := {b : ℝ // 0≤b ∧ Icc 0 b ⊆ I}
  choose F init reg ode using fun b : B => plane_trajectories he hp b.2.1 b.2.2
  have equal (b c : B) (y : Plane) (s : ℝ) (hs : 0≤s) (hb : s≤b) (hc : s≤c) :
      F b y s=F c y s := by
    have sub : Icc 0 s ⊆ I := (Icc_subset_Icc_right hb).trans b.2.2
    obtain ⟨_,K,_,_,dif,bnd,_⟩ := planeVelocity_regular he hp.le sub
    have hl t (ht:t∈Icc 0 s) : LipschitzWith K (planeVelocity u · t) :=
      lipschitzWith_of_nnnorm_fderiv_le (dif t ht) (fun x => bnd t ht x)
    have H := trajectory_distance_on_slab hl
      (fun t ht => (ode b y t (Icc_subset_Icc_right hb ht)).mono (Icc_subset_Icc_right hb))
      (fun t ht => (ode c y t (Icc_subset_Icc_right hc ht)).mono (Icc_subset_Icc_right hc)) (right_mem_Icc.mpr hs)
    simpa [init] using H
  choose stop pos sub using hopen
  let upper (t : ℝ) (ht:t∈I) : B := ⟨stop t ht,(hn t ht).trans (pos t ht).le,sub t ht⟩
  let φ := fun y t => if ht:t∈I then F (upper t ht) y t else y
  have same (b : B) (t : ℝ) (ht:t∈Icc 0 (b:ℝ)) (y : Plane) : φ y t = F b y t := by
    have hin := b.2.2 ht
    simp only [φ,dif_pos hin]
    exact equal (upper t hin) b y t ht.1 (pos t hin).le ht.2
  refine ⟨φ,fun y => by simp [φ,hi,init],?_,?_⟩
  · intro t ht
    let b := upper t ht
    rw [show (φ · t) = (F b · t) from funext fun y => same b t ⟨hn t ht,(pos t ht).le⟩ y]
    exact reg b t ⟨hn t ht,(pos t ht).le⟩
  · intro t ht y
    let b := upper t ht
    have ht' : t∈Icc 0 (b:ℝ) := ⟨hn t ht,(pos t ht).le⟩
    have H := ode b y t ht'
    have eq := same b t ht' y
    have D : HasDerivWithinAt (φ y) (planeVelocity u (φ y t) t) (Icc 0 (b:ℝ)) t := by
      rw [eq];exact H.congr (fun t ht => same b t ht y) eq
    have near : Icc 0 (b:ℝ) ∈ 𝓝[I] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (pos t ht))] with s hs hs'
      exact ⟨hn s hs,hs'.le⟩
    simpa only [planeVelocity,meridionalProjection,meridionalEmbedding_coords] using D.mono_of_mem_nhdsWithin near

end
end EulerBlowup
