import EulerBlowup.MaximalEulerFlow

/-! Restart a classical solution at an interior time using overlap uniqueness.
The local pressure may have a different additive function of time. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem time_shift_path {α a : ℝ} {S I : Set ℝ} {u : Space → ℝ → Space}
    (h : ContinuousVelocityOn α I u) (map : MapsTo (fun s:ℝ => s+a) S I) :
    ContinuousVelocityOn α S (fun x t => u x (t+a)) := by
  intro t ht ε hε
  exact ((continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin map)
    (h (t+a) (map ht) ε hε)

theorem ClassicalEulerOn.time_shift {α a : ℝ} {S I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (map : MapsTo (fun s:ℝ => s+a) S I) :
    ClassicalEulerOn α S (u · a) (fun x t => u x (t+a)) (fun x t => p x (t+a)) := by
  refine ⟨by simp,fun t ht => he.space_regular (t+a) (map ht),time_shift_path he.path_continuous map,
    fun t ht => he.pressure_differentiable _ (map ht),fun t ht => he.divergence_free _ (map ht),?_⟩
  intro t ht x
  simpa using (he.euler (t+a) (map ht) x).scomp t ((hasDerivAt_id t).add_const a).hasDerivWithinAt map

/-- The restart solution and the given velocity coincide from the restart
time up to the earlier endpoint. Their pressure gradients coincide there. -/
theorem EulerSolutionInterval.restart_agrees {γ T a : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn γ (Ico 0 T) u₀ u p)
    (weak : WeakEulerMomentumOn (Ico 0 T) u)
    (ha : a∈Ico 0 T) (e : EulerSolutionInterval γ (u · a)) {t:ℝ}
    (ht : a≤t) (hT:t<T) (hδ:t<a+e.stop) :
    (u · t)=(e.velocity · (t-a)) ∧ ∀ x, gradient (p · t) x=gradient (e.pressure · (t-a)) x := by
  have map : MapsTo (fun s : ℝ => s+a) (Ico 0 (T-a)) (Ico 0 T) :=
    fun s hs => ⟨by linarith [hs.1,ha.1],by linarith [hs.2]⟩
  have shift := he.time_shift map
  have eq := e.unique (T-a) _ _ (sub_pos.mpr ha.2) shift ((weak.translate a).mono map)
  have h : t-a∈Ico 0 (min (T-a) e.stop) := ⟨sub_nonneg.mpr ht,lt_min (by linarith) (by linarith)⟩
  exact ⟨funext fun x => by simpa using eq x h,fun x => by
    simpa using shift.pressureGradient_eq e.euler eq h x⟩

/-- Concatenate two overlapping intervals. The resulting solution starts
from the original datum and is unique against classical competitors satisfying
the integrated solenoidal momentum identity. -/
theorem EulerSolutionInterval.extend {γ T a : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn γ (Ico 0 T) u₀ u p)
    (ha : a∈Ico 0 T) (hu : UniqueTestedVelocityOnOverlap γ T u₀ u)
    (hP : ∀ b∈Ico 0 T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (e : EulerSolutionInterval γ (u · a)) (hEnd : T<a+e.stop) :
    ∃ f : EulerSolutionInterval γ u₀, f.stop=a+e.stop := by
  classical
  let S := Ico 0 (a+e.stop)
  let L := Ico 0 T
  let R := Ioo a (a+e.stop)
  let v := fun x t => if t<T then u x t else e.velocity x (t-a)
  let q := fun x t => if t<T then p x t else e.pressure x (t-a)
  have ltT := ha.1.trans_lt ha.2
  have weak := he.weakEulerMomentumOn_Ico hP
  have eL t (ht:t∈L) : (v · t)=(u · t) := funext fun _ => if_pos ht.2
  have pL t (ht:t∈L) : (q · t)=(p · t) := funext fun _ => if_pos ht.2
  have eR t (ht:t∈R) : (v · t)=(e.velocity · (t-a)) := by
    by_cases h:t<T
    · exact (eL t ⟨ha.1.trans ht.1.le,h⟩).trans (e.restart_agrees he weak ha ht.1.le h ht.2).1
    · exact funext fun _ => if_neg h
  have pR t (ht:t∈R) x : gradient (q · t) x=gradient (e.pressure · (t-a)) x := by
    by_cases h:t<T
    · rw [pL t ⟨ha.1.trans ht.1.le,h⟩];exact (e.restart_agrees he weak ha ht.1.le h ht.2).2 x
    · rw [show (q · t)=(e.pressure · (t-a)) from funext fun _ => if_neg h]
  have rmap : MapsTo (fun s:ℝ => s+(-a)) R (Ico 0 e.stop) :=
    fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have re := e.euler.time_shift rmap
  have lr (t:ℝ) (ht:t∈S) : (t∈L ∧ L∈𝓝[S] t) ∨ (t∈R ∧ R∈𝓝[S] t) := by
    by_cases h:t<T
    · refine Or.inl ⟨⟨ht.1,h⟩,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs hs'
      exact ⟨hs.1,hs'⟩
    · have H : t∈R := ⟨ha.2.trans_le (le_of_not_gt h),ht.2⟩
      exact Or.inr ⟨H,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds H.1 H.2)⟩
  have cv : ClassicalEulerOn γ S u₀ v q := by
    refine ⟨fun x => (congrFun (eL 0 ⟨le_rfl,ltT⟩) x).trans (he.initial x),?_,?_,?_,?_,?_⟩
    · intro t ht;rcases lr t ht with h|h
      · rw [eL t h.1];exact he.space_regular t h.1
      · rw [eR t h.1];exact e.euler.space_regular _ (rmap h.1)
    · intro t ht ε hε;rcases lr t ht with h|h
      · filter_upwards [h.2,(nhdsWithin_le_of_mem h.2) (he.path_continuous t h.1 ε hε)] with s hs H
        simpa only [congrFun (eL s hs),congrFun (eL t h.1)] using H
      · filter_upwards [h.2,(nhdsWithin_le_of_mem h.2) (re.path_continuous t h.1 ε hε)] with s hs H
        simpa only [congrFun (eR s hs),congrFun (eR t h.1),sub_eq_add_neg] using H
    · intro t ht;by_cases h:t<T
      · rw [pL t ⟨ht.1,h⟩];exact he.pressure_differentiable t ⟨ht.1,h⟩
      · rw [show (q · t)=(e.pressure · (t-a)) from funext fun _ => if_neg h]
        exact e.euler.pressure_differentiable _ (rmap ⟨ha.2.trans_le (le_of_not_gt h),ht.2⟩)
    · intro t ht;rcases lr t ht with h|h
      · rw [eL t h.1];exact he.divergence_free t h.1
      · rw [eR t h.1];exact e.euler.divergence_free _ (rmap h.1)
    · intro t ht x;rcases lr t ht with h|h
      · rw [pL t h.1,eL t h.1,congrFun (eL t h.1)]
        exact ((he.euler t h.1 x).congr (fun s hs => congrFun (eL s hs) x)
          (congrFun (eL t h.1) x)).mono_of_mem_nhdsWithin h.2
      · rw [pR t h.1,eR t h.1,congrFun (eR t h.1)]
        exact ((re.euler t h.1 x).congr (fun s hs => congrFun (eR s hs) x)
          (congrFun (eR t h.1) x)).mono_of_mem_nhdsWithin h.2
  have uv : UniqueTestedVelocityOnOverlap γ (a+e.stop) u₀ v := by
    intro b w p' hb hw hweak x t ht
    by_cases h:t<T
    · exact (hu b w p' hb hw hweak x ⟨ht.1,lt_min (ht.2.trans_le (min_le_left ..)) h⟩).trans (congrFun (eL t ⟨ht.1,h⟩) x).symm
    · have atb : a<b := ha.2.trans ((le_of_not_gt h).trans_lt (ht.2.trans_le (min_le_left ..)))
      have init : (w · a)=(u · a) := funext fun y => hu b w p' hb hw hweak y ⟨ha.1,lt_min atb ha.2⟩
      have map : MapsTo (fun s : ℝ => s+a) (Ico 0 (b-a)) (Ico 0 b) :=
        fun s hs => ⟨by linarith [hs.1,ha.1],by linarith [hs.2]⟩
      have sw := hw.time_shift map
      rw [init] at sw
      have hR : t∈R := ⟨ha.2.trans_le (le_of_not_gt h),ht.2.trans_le (min_le_right ..)⟩
      have eq := e.unique (b-a) _ _ (sub_pos.mpr atb) sw ((hweak.translate a).mono map) x
        (show t-a∈Ico 0 (min (b-a) e.stop) from ⟨by linarith [hR.1],lt_min (by linarith [ht.2.trans_le (min_le_left b (a+e.stop))]) (by linarith [hR.2])⟩)
      exact (by simpa using eq : w x t=e.velocity x (t-a)).trans (congrFun (eR t hR) x).symm
  refine ⟨⟨a+e.stop,ltT.trans hEnd,v,q,cv,uv,?_⟩,rfl⟩
  intro b hb z hz
  by_cases h:z.2<T
  · let k := (z.2+T)/2
    have hk : k∈L := ⟨by dsimp [k];linarith [hz.2.1,ltT],by dsimp [k];linarith⟩
    have near : univ ×ˢ Icc 0 k ∈ 𝓝[univ ×ˢ Icc 0 b] z := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((continuous_snd (X:=Space)).continuousAt.eventually_lt_const (show z.2<k by dsimp [k];linarith))] with w hw h'
      exact ⟨mem_univ _,hw.2.1,h'.le⟩
    apply ((hP k hk z ⟨mem_univ _,hz.2.1,by dsimp [k];linarith⟩).mono_of_mem_nhdsWithin near).congr_of_eventuallyEq_of_mem _ hz
    filter_upwards [near] with w hw
    rw [pL w.2 ⟨hw.2.1,hw.2.2.trans_lt hk.2⟩]
  · have ht : a<z.2 := ha.2.trans_le (le_of_not_gt h)
    have ab : a≤b := ht.le.trans hz.2.2
    have he' := e.pressure_regular (b-a) ⟨sub_nonneg.mpr ab,by linarith [hb.2]⟩
    let U := (univ : Set Space) ×ˢ Icc a b
    have map : MapsTo (fun w:Space × ℝ => (w.1,w.2-a)) U (univ ×ˢ Icc 0 (b-a)) :=
      fun w hw => ⟨mem_univ _,sub_nonneg.mpr hw.2.1,sub_le_sub_right hw.2.2 _⟩
    have c := he'.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn map
    have near : U ∈ 𝓝[univ ×ˢ Icc 0 b] z := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((continuous_snd (X:=Space)).continuousAt.eventually_const_lt ht)] with w hw h'
      exact ⟨mem_univ _,h'.le,hw.2.2⟩
    apply ((c z ⟨mem_univ _,ht.le,hz.2.2⟩).mono_of_mem_nhdsWithin near).congr_of_eventuallyEq_of_mem _ hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((continuous_snd (X:=Space)).continuousAt.eventually_const_lt ht)] with w hw hw'
    exact pR w.2 ⟨hw',hw.2.2.trans_lt hb.2⟩ w.1

end
end EulerBlowup
