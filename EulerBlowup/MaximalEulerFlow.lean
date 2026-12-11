import EulerBlowup.MaximalEulerBreakdown
import EulerBlowup.WeakEulerOverlap

/-! Construction of the maximal interval by gluing local Euler solutions.
The time-dependent pressure gauge is unrestricted. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

/-- Agreeing classical velocities on a positive half-open interval determine
the same pressure gradient there, including at its left endpoint. -/
theorem ClassicalEulerOn.pressureGradient_eq {γ a b : ℝ} {v₀ : Space → Space}
    {u v : Space → ℝ → Space} {p q : Space → ℝ → ℝ}
    (h : ClassicalEulerOn γ (Ico 0 a) v₀ u p) (h' : ClassicalEulerOn γ (Ico 0 b) v₀ v q)
    (eq : ∀ x, EqOn (u x) (v x) (Ico 0 (min a b))) {t : ℝ} (ht:t∈Ico 0 (min a b)) (x : Space) :
    gradient (p · t) x=gradient (q · t) x := by
  let S := Ico 0 (min a b)
  have sub : S ⊆ Ico 0 a := Ico_subset_Ico_right (min_le_left ..)
  have sub' : S ⊆ Ico 0 b := Ico_subset_Ico_right (min_le_right ..)
  have ht' : UniqueDiffWithinAt ℝ S t := uniqueDiffOn_Ico 0 (min a b) t ht
  have D := (h.euler t (sub ht) x).mono sub
  have E := ((h'.euler t (sub' ht) x).mono sub').congr (eq x) (eq x ht)
  have e := D.derivWithin ht' |>.symm.trans (E.derivWithin ht')
  have e₀ : (u · t)=(v · t) := funext fun y => eq y ht
  rw [e₀,eq x ht] at e
  exact neg_injective (sub_left_inj.mp e)

/-- A local solution together with the pressure regularity needed for Kelvin
circulation. Velocity uniqueness is imposed against classical competitors satisfying
the integrated solenoidal momentum identity. -/
structure EulerSolutionInterval (γ : ℝ) (u₀ : Space → Space) where
  stop : ℝ
  positive : 0<stop
  velocity : Space → ℝ → Space
  pressure : Space → ℝ → ℝ
  euler : ClassicalEulerOn γ (Ico 0 stop) u₀ velocity pressure
  unique : UniqueTestedVelocityOnOverlap γ stop u₀ velocity
  pressure_regular : ∀ b∈Ico 0 stop,
    ContinuousOn (fun q : Space × ℝ => gradient (pressure · q.2) q.1) (univ ×ˢ Icc 0 b)

/-- Each local solution satisfies the integrated solenoidal momentum identity. -/
theorem EulerSolutionInterval.weakMomentum {γ : ℝ} {u₀ : Space → Space} (e : EulerSolutionInterval γ u₀) :
    WeakEulerMomentumOn (Ico 0 e.stop) e.velocity :=
  e.euler.weakEulerMomentumOn_Ico e.pressure_regular

private theorem supremum_of_lifespans {S : Set ℝ} (hp : ∃ s∈S, 0<s) :
    ∃ T : WithTop ℝ, 0<T ∧ (∀ b∈S, (b:WithTop ℝ)≤T) ∧
      ∀ t:ℝ, (t:WithTop ℝ)<T → ∃ b∈S,t<b := by
  obtain ⟨a,ha,pos⟩ := hp
  by_cases h : BddAbove S
  · refine ⟨↑(sSup S),WithTop.coe_lt_coe.mpr (pos.trans_le (le_csSup h ha)),
      fun b hb => WithTop.coe_le_coe.mpr (le_csSup h hb),?_⟩
    exact fun t ht => exists_lt_of_lt_csSup ⟨a,ha⟩ (WithTop.coe_lt_coe.mp ht)
  · refine ⟨⊤,WithTop.coe_lt_top _,fun _ _ => le_top,?_⟩
    intro t _
    by_contra! hb
    exact h ⟨t,hb⟩

/-- All positive local solutions with overlap uniqueness glue to a single
classical solution. Its time is the supremum of the admissible intervals. -/
theorem maximal_flow_of_local_intervals {γ : ℝ} {u₀ : Space → Space}
    (hlocal : Nonempty (EulerSolutionInterval γ u₀)) :
    ∃ (T : WithTop ℝ) (u : Space → ℝ → Space) (p : Space → ℝ → ℝ),
      0<T ∧ ClassicalEulerOn γ (classicalTimes T) u₀ u p ∧
      (∀ b:ℝ, 0<b → (b:WithTop ℝ)≤T → UniqueTestedVelocityOnOverlap γ b u₀ u) ∧
      (∀ b∈classicalTimes T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b)) ∧
      (∀ e : EulerSolutionInterval γ u₀, (e.stop:WithTop ℝ)≤T) := by
  classical
  obtain ⟨e₀⟩ := hlocal
  let P := EulerSolutionInterval γ u₀
  let ends := range (fun e:P => e.stop)
  obtain ⟨T,hT,upper,cofinal⟩ := supremum_of_lifespans (S:=ends) ⟨e₀.stop,⟨e₀,rfl⟩,e₀.positive⟩
  let I := classicalTimes T
  have cover (t : ℝ) (ht:t∈I) : ∃ e:P,t<e.stop := by
    obtain ⟨_,⟨e,rfl⟩,h⟩ := cofinal t ht.2
    exact ⟨e,h⟩
  let patch := fun t => if h:t∈I then Classical.choose (cover t h) else e₀
  have hit t (ht:t∈I) : t<(patch t).stop := by
    dsimp only [patch];rw [dif_pos ht];exact Classical.choose_spec (cover t ht)
  let u := fun x t => (patch t).velocity x t
  let p := fun x t => (patch t).pressure x t
  have agree (e f:P) (x:Space) : EqOn (e.velocity x) (f.velocity x) (Ico 0 (min e.stop f.stop)) := by
    simpa only [min_comm f.stop e.stop] using f.unique e.stop e.velocity e.pressure e.positive e.euler e.weakMomentum x
  have veq (e:P) (s:ℝ) (hs:s∈I) (hse : s<e.stop) : (u · s)=(e.velocity · s) :=
    funext fun x => agree (patch s) e x ⟨hs.1,lt_min (hit s hs) hse⟩
  have peq (e:P) (s:ℝ) (hs:s∈I) (hse:s<e.stop) (x:Space) :
      gradient (p · s) x=gradient (e.pressure · s) x :=
    (patch s).euler.pressureGradient_eq e.euler (agree (patch s) e) ⟨hs.1,lt_min (hit s hs) hse⟩ x
  have mem (e:P) {s:ℝ} (hs:s∈Ico 0 e.stop) : s∈I :=
    ⟨hs.1,(WithTop.coe_lt_coe.mpr hs.2).trans_le (upper _ ⟨e,rfl⟩)⟩
  have near (t:ℝ) (ht:t∈I) : Ico 0 (patch t).stop ∈ 𝓝[I] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hit t ht))] with s hs hs'
    exact ⟨hs.1,hs'⟩
  have hreg : ClassicalEulerOn γ I u₀ u p := by
    refine ⟨(patch 0).euler.initial,?_,?_,?_,?_,?_⟩
    · exact fun t ht => (patch t).euler.space_regular t ⟨ht.1,hit t ht⟩
    · intro t ht ε hε
      let e := patch t
      have hh := (nhdsWithin_le_of_mem (near t ht)) (e.euler.path_continuous t ⟨ht.1,hit t ht⟩ ε hε)
      filter_upwards [near t ht,hh] with s hse h
      have v := veq e s (mem e hse) hse.2
      simpa only [congrFun v] using h
    · exact fun t ht => (patch t).euler.pressure_differentiable t ⟨ht.1,hit t ht⟩
    · exact fun t ht => (patch t).euler.divergence_free t ⟨ht.1,hit t ht⟩
    · intro t ht x
      let e := patch t
      have d := e.euler.euler t ⟨ht.1,hit t ht⟩ x
      have hE : EqOn (u x) (e.velocity x) (Ico 0 e.stop) :=
        fun s hs => congrFun (veq e s (mem e hs) hs.2) x
      exact (d.congr hE (hE ⟨ht.1,hit t ht⟩)).mono_of_mem_nhdsWithin (near t ht)
  refine ⟨T,u,p,hT,hreg,?_,?_,fun e => upper _ ⟨e,rfl⟩⟩
  · intro b hb hbT S v q hS hv hw x t ht
    have hI : t∈I := ⟨ht.1,(WithTop.coe_lt_coe.mpr (ht.2.trans_le (min_le_right ..))).trans_le hbT⟩
    exact (patch t).unique S v q hS hv hw x ⟨ht.1,lt_min (ht.2.trans_le (min_le_left ..)) (hit t hI)⟩
  · intro b hb
    let e := patch b
    apply (e.pressure_regular b ⟨hb.1,hit b hb⟩).congr
    intro z hz
    have hs : z.2∈I := ⟨hz.2.1,(WithTop.coe_le_coe.mpr hz.2.2).trans_lt hb.2⟩
    exact peq e z.2 hs (hz.2.2.trans_lt (hit b hb)) z.1

end
end EulerBlowup
