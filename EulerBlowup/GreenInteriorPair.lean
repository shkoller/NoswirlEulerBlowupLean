import EulerBlowup.GreenLipschitz
import EulerBlowup.InteriorForcing

/-! Interior velocity in the first variation of the Green integral. Clipping
each velocity component only within δ³ρ of its symmetry axis bounds the
relative change of the endpoints. A separate integrable 1/d bound applies
to pairs of particles at meridional distance less than δρ. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem meridionalRadius_eq_norm_embedding (x : Plane) : meridionalRadius x=‖meridionalEmbedding x‖ := by
  apply (sq_eq_sq₀ (show 0≤meridionalRadius _ from norm_nonneg _) (norm_nonneg _)).mp
  simp [meridionalRadius_sq,meridionalEmbedding_coords,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

theorem meridionalRadius_sub_comm (x y : Plane) : meridionalRadius (x-y)=meridionalRadius (y-x) := by
  simp only [meridionalRadius_eq_norm_embedding,map_sub,norm_sub_rev (meridionalEmbedding x)]

private theorem two_component_bounds {v : Plane} {ε : ℝ} (hr : |v.1|≤ε) (hz : |v.2|≤ε) :
    ‖v‖≤ε ∧ meridionalRadius v≤2*ε := by
  have he := (abs_nonneg _).trans hr
  constructor
  · simpa [Prod.norm_def,Real.norm_eq_abs] using max_le hr hz
  · apply (sq_le_sq₀ (show 0≤meridionalRadius v from norm_nonneg _) (by positivity)).mp
    rw [meridionalRadius_sq]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at h₁ h₂
    nlinarith only [h₁,h₂,sq_nonneg ε]

private theorem green_operator_ball {x y : Plane} {ρ : ℝ}
    (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hne : x≠y)
    (hr : x.1≤ρ) (hr' : y.1≤ρ) :
    ‖greenSpatialD x y‖ ≤ 4*ρ/meridionalRadius (x-y) := by
  let d := meridionalRadius (x-y)
  have hd : 0<d := meridionalRadius_pos (sub_ne_zero.mpr hne)
  have h := norm_greenSpatialD_le (lt_min hx.1 hy.1) hd (min_le_left ..) (min_le_right ..) hx.2 hy.2 hne
    (show d^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2 by simp [d,meridionalRadius_sq])
  apply h.trans
  change _ ≤ 4*ρ/d
  rcases le_total x.1 y.1 with h | h
  · rw [min_eq_left h,show π*x.1*y.1/(x.1*d) = π*y.1/d by field_simp [hx.1.ne',hy.1.ne']]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right pi_lt_four.le hy.1.le).trans
      (mul_le_mul_of_nonneg_left hr' (by norm_num))) hd.le
  · rw [min_eq_right h,show π*x.1*y.1/(y.1*d) = π*x.1/d by field_simp [hx.1.ne',hy.1.ne']]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right pi_lt_four.le hx.1.le).trans
      (mul_le_mul_of_nonneg_left hr (by norm_num))) hd.le

private def clipComponent (a b : ℝ) : ℝ := max (-a) (min a b)

private theorem clipComponent_bounds {a b ε : ℝ} (ha : 0≤a) (he : 0≤ε) (hb : |b|≤a+ε) :
    |clipComponent a b|≤a ∧ |b-clipComponent a b|≤ε := by
  rcases le_total b (-a) with h | h
  · rw [clipComponent,min_eq_right (by linarith),max_eq_left h,abs_neg,abs_of_nonneg ha]
    exact ⟨le_rfl,abs_le.mpr ⟨by linarith [(abs_le.mp hb).1],by linarith⟩⟩
  rcases le_total b a with h' | h'
  · simp [clipComponent,min_eq_right h',max_eq_right h,abs_le.mpr ⟨h,h'⟩,he]
  · rw [clipComponent,min_eq_left h',max_eq_right (by linarith),abs_of_nonneg ha]
    exact ⟨le_rfl,abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hb).2]⟩⟩

private theorem interior_clip {ρ δ K : ℝ} (hρ : 0<ρ) (hδ : 0<δ) (hδ₁ : δ≤1) (hK : 0≤K)
    (x v : Plane) (hx : 0<x.1 ∧ 0<x.2)
    (hv : |v.1|≤16*K*x.1*(1+log (ρ/x.1)) ∧ |v.2|≤16*K*x.2*(1+log (ρ/x.2))) :
    let L := 48*K*(1+log (1/δ))
    let ε := 16*K*δ^3*ρ
    ∃ w : Plane, (|w.1|≤L*x.1 ∧ |w.2|≤L*x.2) ∧ ‖v-w‖≤ε ∧ meridionalRadius (v-w)≤2*ε := by
  let L := 48*K*(1+log (1/δ))
  let ε := 16*K*δ^3*ρ
  have hl := log_nonneg ((one_le_div hδ).mpr hδ₁)
  have hL : 0≤L := by dsimp [L];positivity
  have hε : 0≤ε := by dsimp [ε];positivity
  have hpow : exp (-(3*log (1/δ)))=δ^3 := by
    rw [one_div,log_inv,show -(3 * -log δ) = (3:ℕ)*log δ by push_cast;ring,exp_nat_mul,exp_log hδ]
  have hC (a b : ℝ) (ha : 0<a) (hb : |b|≤16*K*a*(1+log (ρ/a))) :
      |clipComponent (L*a) b|≤L*a ∧ |b-clipComponent (L*a) b|≤ε := by
    apply clipComponent_bounds (mul_nonneg hL ha.le) hε
    have H := axial_log_split hρ ha.le (show 0≤3*log (1/δ) by positivity)
    have hh := le_max_right 0 (log (ρ/a))
    rw [hpow] at H
    have HV := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 1+log (ρ/a)≤1+max 0 (log (ρ/a)) by linarith only [hh]) ha.le).trans H)
      (show 0≤16*K by positivity)
    dsimp [L,ε]
    nlinarith only [hb,HV,mul_nonneg hK ha.le]
  have a := hC x.1 v.1 hx.1 hv.1
  have b := hC x.2 v.2 hx.2 hv.2
  exact ⟨(clipComponent (L*x.1) v.1,clipComponent (L*x.2) v.2),⟨a.1,b.1⟩,two_component_bounds a.2 b.2⟩

/-- A first-power singularity on the disk suffices after integration against
transported meridional vorticity. Outside that disk the coefficient of G is
exactly 528K(1+log(1/δ)). -/
theorem green_interior_pair_split {ρ δ K : ℝ} (hρ : 0<ρ) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hK : 0≤K)
    {x y v w : Plane} (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hne : x≠y)
    (hr : x.1≤ρ) (hr' : y.1≤ρ)
    (hv : |v.1|≤16*K*x.1*(1+log (ρ/x.1)) ∧ |v.2|≤16*K*x.2*(1+log (ρ/x.2)))
    (hw : |w.1|≤16*K*y.1*(1+log (ρ/y.1)) ∧ |w.2|≤16*K*y.2*(1+log (ρ/y.2)))
    (hnv : ‖v‖≤10*K*ρ) (hnw : ‖w‖≤10*K*ρ)
    (hdiff : meridionalRadius (v-w) ≤ 16*K*meridionalRadius (x-y)*(1+log (ρ/meridionalRadius (x-y)))) :
    let d := meridionalRadius (x-y)
    |greenSpatialD x y v+greenSpatialD y x w| ≤
      528*K*(1+log (1/δ))*meridionalGreen x y+2*K*ρ*δ+
      (if d<δ*ρ then 80*K*ρ^2/d else 0) := by
  let d := meridionalRadius (x-y)
  let L := 48*K*(1+log (1/δ))
  let ε := 16*K*δ^3*ρ
  have hd : 0<d := meridionalRadius_pos (sub_ne_zero.mpr hne)
  have hl : 0≤log (1/δ) := log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hL : 0≤L := by dsimp [L];positivity
  have hG := (meridionalGreen_pos hx.1 hx.2 hy.1 hy.2 hne).le
  have hA := green_operator_ball hx hy hne hr hr'
  have hB := green_operator_ball hy hx hne.symm hr' hr
  rw [meridionalRadius_sub_comm y x] at hB
  have bound (a b : Plane) {c : ℝ} (hc : 0≤c) (ha : ‖a‖≤c) (hb : ‖b‖≤c) :
      |greenSpatialD x y a+greenSpatialD y x b| ≤ 8*ρ*c/d := by
    have H₁ := ((greenSpatialD x y).le_opNorm a).trans (mul_le_mul hA ha (norm_nonneg _) (by positivity [hd] : 0≤4*ρ/d))
    have H₂ := ((greenSpatialD y x).le_opNorm b).trans (mul_le_mul hB hb (norm_nonneg _) (by positivity [hd] : 0≤4*ρ/d))
    rw [←Real.norm_eq_abs]
    exact (norm_add_le ..).trans ((add_le_add H₁ H₂).trans_eq (by dsimp [d];ring))
  change _ ≤ _+_+(if d<δ*ρ then _ else _)
  split_ifs with hnear
  · calc
      _ ≤ 8*ρ*(10*K*ρ)/d := bound v w (by positivity) hnv hnw
      _ = 80*K*ρ^2/d := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hdist : δ*ρ≤d := le_of_not_gt hnear
  obtain ⟨V,hV,hRV,hEV⟩ := interior_clip hρ hδ (by linarith) hK x v hx hv
  obtain ⟨W,hW,hRW,hEW⟩ := interior_clip hρ hδ (by linarith) hK y w hy hw
  have hde : ρ/d≤1/δ := (div_le_div_iff₀ hd hδ).mpr (by nlinarith only [hdist])
  have hdlim : meridionalRadius (v-w) ≤ 16*K*d*(1+log (1/δ)) :=
    hdiff.trans (mul_le_mul_of_nonneg_left (by linarith only [log_le_log (div_pos hρ hd) hde]) (by positivity))
  have hδ₂ : δ^2 ≤ 1/2 := by nlinarith [mul_nonneg hδ.le (show 0≤1/64-δ by linarith)]
  have er : 4*ε ≤ 32*K*d := by
    have H₁ := mul_le_mul_of_nonneg_left hdist (show 0≤32*K by positivity)
    have H₂ := mul_le_mul_of_nonneg_right hδ₂ (show 0≤64*K*δ*ρ by positivity)
    dsimp [ε];nlinarith only [H₁,H₂]
  have Hdiff : meridionalRadius (V-W) ≤ L*d := by
    have H : ‖meridionalEmbedding (V-v)+meridionalEmbedding (v-w)+meridionalEmbedding (w-W)‖ ≤
        ‖meridionalEmbedding (V-v)‖+‖meridionalEmbedding (v-w)‖+‖meridionalEmbedding (w-W)‖ := norm_add₃_le
    have Hv : V-v+(v-w)+(w-W)=V-W := by abel
    simp only [← map_add,←meridionalRadius_eq_norm_embedding,Hv,meridionalRadius_sub_comm V v] at H
    dsimp [L]
    nlinarith only [H,hEV,hEW,hdlim,er,mul_nonneg (mul_nonneg hK hd.le) hl]
  have Hg := green_pair_lipschitz_meridional hL hx hy hne ⟨hV.1,hV.2,hW.1,hW.2⟩ Hdiff
  have Hrest := bound (v-V) (w-W) (by positivity : 0≤ε) hRV hRW
  have herr : 8*ρ*ε/d≤2*K*ρ*δ := by
    apply (div_le_iff₀ hd).mpr
    have H₁ := mul_le_mul_of_nonneg_left hdist (show 0≤2*K*ρ*δ by positivity)
    have H₂ := mul_le_mul_of_nonneg_right hδ₁ (show 0≤128*K*ρ^2*δ^2 by positivity)
    dsimp [ε];nlinarith only [H₁,H₂]
  have heq : greenSpatialD x y v+greenSpatialD y x w =
      (greenSpatialD x y V+greenSpatialD y x W)+(greenSpatialD x y (v-V)+greenSpatialD y x (w-W)) := by
    simp only [map_sub];ring
  rw [heq,add_zero]
  exact (abs_add_le ..).trans ((add_le_add Hg (Hrest.trans herr)).trans_eq (by dsimp [L];ring))

end
end EulerBlowup
