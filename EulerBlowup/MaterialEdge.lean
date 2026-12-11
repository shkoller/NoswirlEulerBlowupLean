import EulerBlowup.FlowVariation

/-! Meridional circulation around the image of a label rectangle. -/
namespace EulerBlowup
open MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ

def planeDot (x y : Plane) : ℝ := x.1*y.1+x.2*y.2

def materialEdge (v Φ : Plane → Plane) (a d : Plane) : ℝ :=
  ∫ t in (0:ℝ)..1, planeDot (v (Φ (a+t • d))) ((fderiv ℝ Φ (a+t • d)) d)

def materialRectangle (v Φ : Plane → Plane) (a : Plane) (h : ℝ) : ℝ :=
  materialEdge v Φ a (h,0)+materialEdge v Φ (a+(h,0)) (0,h)-
    materialEdge v Φ (a+(0,h)) (h,0)-materialEdge v Φ a (0,h)

end
end EulerBlowup
