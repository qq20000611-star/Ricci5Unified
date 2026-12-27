import Ricci5.KummerProductAtlasBilinear

/-! # Recovering the covariant value of the operator from its fifteen entries -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

def read (g : Form Space5) : Fibre := fun p => g (unit p.1.1) (unit p.1.2)
def diffused (g : Jet Space5) (b : Sharp Space5) (l : Jet Space5) : Fibre :=
  read (lapForm g b l)

theorem build_read {M : Form Space5} (s : ∀ x y, M x y = M y x) : build (read M) = M := by
  apply Spatial.ext
  intro i
  apply Spatial.ext
  intro j
  rw [build_unit]
  change M (unit (min i j)) (unit (max i j)) = _
  rcases le_total i j with hij|hji
  · rw [min_eq_left hij,max_eq_right hij]
  · rw [min_eq_right hji,max_eq_left hji,s]

theorem layer_sym (s : ∀ c, Smooth T (U c) z) : (layer U z).Sym := by
  apply spatial_sym
  · apply field_smooth
    rw [eu.apply_symm_apply]
    exact fun c => (s c).space
  · exact Eventually.of_forall fun _ => build_sym _

theorem value_lap (s : l.Sym) (x y : E) : value (diffused g b l) x y =
    lich (standard 5) g b l (eu.symm x) (eu.symm y) := by
  change build (read (lapForm _ _ _)) _ _ = _
  rw [build_read (lap_sym s)]
  rfl

def timeRate (T : ℝ) (U : J → Field) (z : Y) : Fibre := fun c => rate T (U c) z
def heat (T : ℝ) (U : J → Field) (G : Geometry) (B : Raises) (z : Y) : Fibre :=
  timeRate T U z - diffused (G z) (B z) (layer U z)

theorem heat_op (G : Geometry) (B : Raises) (s : ∀ c, Smooth T (U c) z) :
    (fun c => (coefficients G B).act T U c z) = heat T U G B z :=
  funext (heat_coeff G B s)

end Ricci5.ProductAtlas
