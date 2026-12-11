import EulerBlowup.CurlRegularity
import EulerBlowup.VorticityContinuation

/-! The classical pointwise supremum equals the physical BKM integrand. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

def vorticitySup (u : Space → ℝ → Space) (t : ℝ) : ℝ := ⨆ x, ‖velocityCurl (u · t) x‖

theorem IsHolderVelocity.curl_range_bounded {α : ℝ} {v : Space → Space} (h : IsHolderVelocity α v) :
    BddAbove (range fun x => ‖velocityCurl v x‖) := by
  obtain ⟨_,K,_,bnd,_⟩ := h
  refine ⟨‖curlOfGradient‖*K,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (curlOfGradient.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bnd x).2 (norm_nonneg _))

theorem vorticitySup_bound {α t : ℝ} {u : Space → ℝ → Space} (h : IsHolderVelocity α (u · t)) (x : Space) :
    ‖velocityCurl (u · t) x‖ ≤ vorticitySup u t := le_ciSup h.curl_range_bounded x

theorem eLpNorm_curl_eq_ofReal_sup {α t : ℝ} {u : Space → ℝ → Space} (h : IsHolderVelocity α (u · t)) :
    eLpNorm (velocityCurl (u · t)) ⊤ volume = ENNReal.ofReal (vorticitySup u t) := by
  let ω := velocityCurl (u · t)
  have hc : Continuous ω := h.curl_regular.1
  rw [eLpNorm_exponent_top]
  have up : eLpNormEssSup ω volume ≤ ENNReal.ofReal (vorticitySup u t) := by
    exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun x => by
      simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (vorticitySup_bound h x))
  apply le_antisymm up
  have fin := up.trans_lt ENNReal.ofReal_lt_top
  have hclosed : IsClosed {x : Space | ENNReal.ofReal ‖ω x‖ ≤ eLpNormEssSup ω volume} :=
    isClosed_le (ENNReal.continuous_ofReal.comp hc.norm) continuous_const
  have hae : ∀ᵐ x ∂(volume : Measure Space), ENNReal.ofReal ‖ω x‖≤eLpNormEssSup ω volume := by
    simpa using enorm_ae_le_eLpNormEssSup ω volume
  have hall := hclosed.closure_subset
  rw [((volume : Measure Space).dense_of_ae hae).closure_eq] at hall
  rw [← ENNReal.ofReal_toReal fin.ne]
  apply ENNReal.ofReal_le_ofReal
  apply ciSup_le
  intro x
  exact (ENNReal.ofReal_le_iff_le_toReal fin.ne).mp (hall (mem_univ x))

theorem ClassicalEulerOn.vorticitySup_continuousOn {α : ℝ} {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) : ContinuousOn (vorticitySup u) I := by
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(‖curlOfGradient‖+1))
  have den : 0 < 2*(‖curlOfGradient‖+1) := by positivity
  have hδ : 0<δ := div_pos hε den
  have small : ‖curlOfGradient‖*δ < ε := by
    have eq : δ*(2*(‖curlOfGradient‖+1))=ε := div_mul_cancel₀ _ den.ne'
    nlinarith [mul_nonneg (norm_nonneg curlOfGradient) hδ.le]
  filter_upwards [he.path_continuous t ht δ hδ,self_mem_nhdsWithin] with s hs hIs
  have bound x : ‖velocityCurl (u · s) x-velocityCurl (u · t) x‖≤‖curlOfGradient‖*δ := by
    change ‖curlOfGradient _-curlOfGradient _‖ ≤ _
    rw [←map_sub]
    exact (curlOfGradient.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs.2.1 x).2 (norm_nonneg _))
  have st : vorticitySup u s ≤ vorticitySup u t+‖curlOfGradient‖*δ := by
    apply ciSup_le;intro x
    have d := norm_sub_le_norm_sub_add_norm_sub (velocityCurl (u · s) x) (velocityCurl (u · t) x) 0
    simp only [sub_zero] at d
    exact d.trans ((add_le_add (bound x) (vorticitySup_bound (he.space_regular t ht).1 x)).trans_eq (add_comm ..))
  have ts : vorticitySup u t ≤ vorticitySup u s+‖curlOfGradient‖*δ := by
    apply ciSup_le;intro x
    have d := (norm_sub_le_norm_sub_add_norm_sub (velocityCurl (u · t) x) (velocityCurl (u · s) x) 0)
    simp only [sub_zero,norm_sub_rev (velocityCurl (u · t) x)] at d
    exact d.trans ((add_le_add (bound x) (vorticitySup_bound (he.space_regular s hIs).1 x)).trans_eq (add_comm ..))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end EulerBlowup
