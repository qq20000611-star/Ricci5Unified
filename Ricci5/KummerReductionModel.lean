import Ricci5.KummerGainVariation
import Ricci5.KummerDivisionNeighborhood
import Ricci5.KummerCanvasPlate
import Ricci5.KummerTrackingArithmetic
import Ricci5.KummerImpulseStationary

/-! # Smooth residual models with a vanishing scale and a reference factor -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reduction

set_option synthInstance.maxSize 6000
open Kummer Kummer.CanonicalForm Kummer.Residual Kummer.AxisHeat
open Pencil
open Canvas (Room)
open Parametrix AtlasHeat Upgrade Cylinder Tracking
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : D} {T α : ℝ} {z : Y} {p : Ultrafilter ℕ} {δ ε g r : ℕ → ℝ}
  {F : ℕ → Y → D} {V : ℕ → Y → Jet Room} {h : Jet Room}

structure Model (D : Type) where
  input : D × ℝ → Pencil.Input C2
  price : D × ℝ → ℝ

structure Ready (M : Model D) (e : D) : Prop where
  smooth : ContDiffAt ℝ ∞ M.input (e,0)
  pos : Pencil.Positive (M.input (e,0)).base.val
  silent : ∀ d H y w, (M.input (d,0)).linear Canvas.frame H y w = 0
  gain : ∀ y w, Division.Factors (fun t => (M.input t).free Canvas.frame y w)
    M.price (e,0)

def axial (K : D → Sheet C2) (U : D → Stroke) (A : D → C2) (g : D × ℝ → ℝ) : Model D :=
  ⟨Gain.bundleAt K U A,g⟩

theorem axial_ready {K : D → Sheet C2} {U : D → Stroke} {A : D → C2} {g : D × ℝ → ℝ}
    (m : Gain.Germ K U A e)
    (l : ∀ y w, Division.Factors (Gain.free K U A Canvas.frame y w) g (e,0)) :
    Ready (axial K U A g) e := by
  refine ⟨m.smooth _,Sheet.Sound.positive_base (u:=(U e).dilate 0) m.sound,?_,l⟩
  intro d H y w
  simp [axial,Gain.bundleAt,Gain.phase,Still.linear]

theorem axial_quiet [FiniteDimensional ℝ D] {K : D → Sheet C2} {U : D → Stroke} {A : D → C2}
    (m : Gain.Germ K U A e) (l : Gain.Quiet K U A Canvas.frame e) :
    Ready (axial K U A (fun t => t.2^2)) e :=
  axial_ready m fun y w => ⟨Division.twice _,
    Division.smooth_twice (m.free_smooth Canvas.frame y w 0),Gain.reference m l y w⟩

end Ricci5.Reduction
