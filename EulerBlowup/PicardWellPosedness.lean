import EulerBlowup.PicardClassical
import EulerBlowup.WeakEulerUniqueness
import EulerBlowup.LocalTheoryReduction

/-! Uniform local existence and overlap uniqueness for the restart argument. -/
namespace EulerBlowup
open Set Metric MeasureTheory
noncomputable section

/-- The lifespan is chosen before the datum, from its norm bounds and a common
ball supporting its curl. Uniqueness uses the integrated momentum identity. -/
theorem picard_local_well_posedness_on_ball {α : ℝ} (hp : 0<α) (hu : α<1) :
    EulerLocalWellPosednessOnBall α (α/2) := by
  intro K S hK _
  obtain ⟨T,hT,exist⟩ := picard_classical_local_existence hp hu S K hK.le
  refine ⟨T,hT,fun v reg l₂ supp div _ bound holder => ?_⟩
  obtain ⟨u,p,euler,cp⟩ := exist v reg l₂ supp div (fun x => (bound x).2) holder
  have weak := euler.weakEulerMomentumOn_of_pressure_gradient_continuousOn cp
  refine ⟨⟨T,hT,u,p,euler.restrict Ico_subset_Icc_self,?_,?_⟩,le_rfl⟩
  · intro S w q _ rival test x t ht
    have st : Icc 0 t ⊆ Ico 0 S := fun s hs => ⟨hs.1,hs.2.trans_lt (ht.2.trans_le (min_le_left ..))⟩
    have tt : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right (ht.2.trans_le (min_le_right ..)).le
    have a := rival.restrict st
    have b := euler.restrict tt
    have eq := weak_euler_velocity_unique ht.1 a.space_regular b.space_regular a.path_continuous b.path_continuous
      a.divergence_free b.divergence_free (test.mono st) (weak.mono tt)
      (fun z => (a.initial z).trans (b.initial z).symm) t (right_mem_Icc.mpr ht.1)
    exact congrFun eq x
  · intro t ht
    exact cp.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_right ht.2.le))

end
end EulerBlowup
