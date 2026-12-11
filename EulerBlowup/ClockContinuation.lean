import EulerBlowup.EulerCompression

/-! A vanishing meridional determinant precludes continuation of the classical velocity. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- An extension of the velocity would extend the axial strain continuously through
the endpoint. Its time integral would then give a positive limit for the same determinant. -/
theorem isMaximalAt_of_clock_zero {T α : ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (hT : 0 < T)
    (h : ClassicalEulerOn α (Ico 0 T) u₀ u p) (hn : NoSwirlOn (Ico 0 T) u)
    (hf : IsMeridionalFlowOn (Ico 0 T) u φ)
    (hc : ∀ b ∈ Ico 0 T, ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hd : ∀ b ∈ Ico 0 T, ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (φ · q.2) q.1) (univ ×ˢ Icc 0 b))
    (ho : ∀ s ∈ Ico 0 T, φ (0,0) s = (0,0))
    (hz : Tendsto (meridionalClock φ) (𝓝[<] T) (𝓝 0)) : IsMaximalAt α T u₀ u := by
  intro S hS
  rintro ⟨v,P,hv,heq⟩
  let W := fun s => fderiv ℝ (v · s) 0 axialUnitVector 2
  let F := fun t => Real.exp ((∫ s in (0:ℝ)..t, W s)/2)
  have hW : ContinuousOn W (Icc 0 T) :=
    hv.continuousOn_axial_strain.mono (fun _ hs => ⟨hs.1,hs.2.trans_lt hS⟩)
  have hcont : ContinuousWithinAt F (Icc 0 T) T :=
    (((derivative_of_primitive_on_slab (right_mem_Icc.mpr hT.le) hW).div_const 2).exp).continuousWithinAt
  have htend : Tendsto F (𝓝[<] T) (𝓝 (F T)) :=
    hcont.tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self)))
  have hsame : meridionalClock φ =ᶠ[𝓝[<] T] F := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    have hI : Icc 0 t ⊆ Ico 0 T := fun _ hs => ⟨hs.1,hs.2.trans_lt ht.2⟩
    rw [eulerClock_eq_exp_axial_strain h hn hf ht.1 hI (hc t ht) (hd t ht) (fun s hs => ho s (hI hs))]
    dsimp [F]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrArg (fun w : Space → Space => fderiv ℝ w 0 axialUnitVector 2)
      (funext (fun x => (heq x (hI hs)).symm))
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique (htend.congr' hsame.symm) hz)

end
end EulerBlowup
