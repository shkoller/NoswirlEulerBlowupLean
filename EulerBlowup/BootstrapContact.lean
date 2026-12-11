import EulerBlowup.EarlyFlowGeometry

/-! Simultaneous first contact on the compact vortex-ring label sets.
The axial lower bound is imposed only up to its clock threshold. -/
namespace EulerBlowup
open Set Filter
noncomputable section

/-- A test `f k i Y s < 0` is required while `g k i s ≤ 0`. The gate
is closed and cannot reopen as time increases. One cutoff index works for
the whole slab. Thus a first contact, including at the clock threshold,
must occur among finitely many compact sets of labels. -/
theorem close_indexed_flow_bounds {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {a b : ℝ} {A : ℕ → Set X} {f : ℕ → ι → X → ℝ → ℝ} {g : ℕ → ι → ℝ → ℝ}
    (hA : ∀ k, IsCompact (A k))
    (hf : ∀ k i, ContinuousOn (fun p : X × ℝ => f k i p.1 p.2) (A k ×ˢ Icc a b))
    (hg : ∀ k i, ContinuousOn (g k i) (Icc a b))
    (hmono : ∀ k i, MonotoneOn (g k i) (Icc a b))
    (hstart : ∀ k i Y, Y ∈ A k → g k i a ≤ 0 → f k i Y a < 0)
    (htail : ∀ᶠ k in atTop, ∀ i t, t ∈ Icc a b → g k i t ≤ 0 → ∀ Y ∈ A k, f k i Y t < 0)
    (himprove : ∀ t ∈ Icc a b,
      (∀ s ∈ Icc a t, ∀ k i, g k i s ≤ 0 → ∀ Y ∈ A k, f k i Y s ≤ 0) →
      ∀ k i, g k i t ≤ 0 → ∀ Y ∈ A k, f k i Y t < 0) :
    ∀ t ∈ Icc a b, ∀ k i, g k i t ≤ 0 → ∀ Y ∈ A k, f k i Y t < 0 := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 htail
  let B (k : ℕ) (i : ι) := (A k ×ˢ Icc a b) ∩
    (fun p : X × ℝ => g k i p.2) ⁻¹' Iic 0 ∩ (fun p : X × ℝ => f k i p.1 p.2) ⁻¹' Ici 0
  have hB k i : IsCompact (B k i) := by
    have hS := (hA k).prod (isCompact_Icc (a:=a) (b:=b))
    have G := (hg k i).comp continuous_snd.continuousOn (fun p (hp : p ∈ A k ×ˢ Icc a b) => hp.2)
    have h₁ := G.preimage_isClosed_of_isClosed hS.isClosed (isClosed_Iic (a:=(0:ℝ)))
    have h₂ := (hf k i).preimage_isClosed_of_isClosed hS.isClosed (isClosed_Ici (a:=(0:ℝ)))
    have heq : B k i = ((A k ×ˢ Icc a b) ∩ (fun p : X × ℝ => g k i p.2) ⁻¹' Iic 0) ∩
          ((A k ×ˢ Icc a b) ∩ (fun p : X × ℝ => f k i p.1 p.2) ⁻¹' Ici 0) := by
      ext p; simp only [B,mem_inter_iff]; tauto
    exact hS.of_isClosed_subset (heq ▸ h₁.inter h₂) (fun _ h => h.1.1)
  let bad := ⋃ k : Fin N, ⋃ i, Prod.snd '' B k.val i
  have hbad : IsCompact bad := isCompact_iUnion fun k : Fin N =>
    isCompact_iUnion fun i : ι => (hB k.val i).image continuous_snd
  have memBad k i {s} (hs : s ∈ Icc a b) (hg' : g k i s ≤ 0) {Y} (hy : Y ∈ A k)
      (hval : 0 ≤ f k i Y s) : s ∈ bad := by
    have hlt : k < N := lt_of_not_ge fun h => hval.not_gt (hN k h i s hs hg' Y hy)
    exact mem_iUnion.mpr ⟨⟨k,hlt⟩,mem_iUnion.mpr ⟨i,⟨(Y,s),⟨⟨⟨hy,hs⟩,hg'⟩,hval⟩,rfl⟩⟩⟩
  intro t ht k i hg' Y hy
  by_contra! fail
  obtain ⟨s,hs,hmin⟩ := hbad.exists_isMinOn ⟨t,memBad k i ht hg' hy fail⟩ continuous_id.continuousOn
  obtain ⟨l,hl⟩ := mem_iUnion.mp hs
  obtain ⟨i',p,hp,rfl⟩ := mem_iUnion.mp hl
  have hs' : p.2 ∈ Icc a b := hp.1.1.2
  refine (show 0 ≤ f l.val i' p.1 p.2 from hp.2).not_gt
    (himprove p.2 hs' ?_ l.val i' hp.1.2 p.1 hp.1.1.1)
  intro v hv n u huv z hz
  have hv' : v ∈ Icc a b := ⟨hv.1,hv.2.trans hs'.2⟩
  have hsub : Icc a v ⊆ Icc a b := Icc_subset_Icc_right hv'.2
  have hgate (w) (hw : w ∈ Icc a v) : g n u w ≤ 0 :=
    (hmono n u (hsub hw) hv' hw.2).trans huv
  by_contra! hpos
  have H := (hf n u).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun w (hw : w ∈ Icc a v) => ⟨hz,hsub hw⟩)
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1 H (show (0:ℝ) ∈ Icc (f n u z a) (f n u z v) from
    ⟨(hstart n u z hz (hgate a (left_mem_Icc.mpr hv.1))).le,hpos.le⟩)
  have hlt : w < v := lt_of_le_of_ne hw.2 (fun e => hpos.ne' (e ▸ hw'))
  exact (not_lt_of_ge (hmin (memBad n u (hsub hw) (hgate w hw) hz hw'.ge))) (hlt.trans_le hv.2)

end
end EulerBlowup
