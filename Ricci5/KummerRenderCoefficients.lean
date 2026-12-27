import Ricci5.KummerRenderDual
import Ricci5.KummerRenderSymbol
import Ricci5.KummerRenderMatrix

/-! # Chart functions for the sheared parabolic problem -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

variable {B D : Inverse X} {L : Y → Lin (Space X) (Space X)}

def vector (a : Frame (Space X) Ix) (R : I → Y → Data (Space X) X) (i : I) (j : Ix) : Field :=
  fun z => side a j (R i z).x

def entries (a : Frame (Space X) Ix) (B : Inverse X) (i j : Ix) : Field :=
  fun z => co a (B z) i j

def law (a : Frame (Space X) Ix) (B : Inverse X) (R : I → Y → Data (Space X) X)
    (ξ : I → Field) : Coeff Unit :=
  ⟨HeatJet.original (entries a B) (vector a R) ξ,fun _ _ _ => 0,fun _ _ => 0⟩

def velocity (a : Frame (Space X) Ix) (P : Y → Pulse X I) (u : Y → Space X)
    (F : Y → Data (Space X) (Form (Space X))) (D B : Inverse X) (j : Ix) : Field :=
  fun z => a.l j (u z - (P z).clean a (spatial (F z)) (D z) (actual P B z))

omit [Fintype I] [FiniteDimensional ℝ X] in
theorem vector_zero (k : Axial a) (R : I → Y → Data (Space X) X) (i : I) :
    vector a R i 0 = 0 := by
  funext z; simp [vector,side,k.axis]

theorem symbol_law (e : Axes ξ) (k : Axial a) (T : ℝ)
    (B : Inverse X) (R : I → Y → Data (Space X) X) (z : Y) :
    symbol (law a B R ξ) z = co a (actual (pulse T R ξ) B z) :=
  symbol_eq e k (Z:=vector a R) (m:=entries a B) (fun _ _ => rfl) T
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem physical (e : (spatial (G z)).Metric (B z))
    (s : ∀ i x y, ((P z).vector i).dd x y = ((P z).vector i).dd y x) : Physical P G B z :=
  (P z).spatial.coord_metric ((P z).sym s) e

end Ricci5.Render
