import Ricci5.KummerFluxPuncture
import Ricci5.KummerFluxBolt
import Ricci5.KummerFluxMute

/-! # Physical and rescaled locations for measuring curvature -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order)
open Parcel (Run amp)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
variable {J₀ : ℝ} {P : FiveManifold} {C : ℕ → ℝ}

def locate (q : RingAt a) : E → FiveManifold :=
  Sum.elim (fun _ => project) (fun y => lifted y.mass y.b y.d) q

def spot (q : RingAt a) := locate q (Parcel.origin q)

theorem probe_spot (q : Probe a) : spot (.inl q) = project q.x := rfl

theorem core_spot (q : Core a) :
    spot (.inr q) = CapRead.realPoint q.b q.d (CapScale.dilate q.mass q.p) q.u :=
  lifted_center q.positive q.b q.d q.p q.u

theorem place (a : Stage L) (m : t ∈ Icc 0 a.T) (P : FiveManifold) :
    ∃ q : RingAt a, moment q = t ∧ spot q = P := by
  rcases Pond.place a m P with ⟨q,g,h⟩|⟨q,g,h⟩
  · exact ⟨.inl q,g,h⟩
  exact ⟨.inr q,g,(core_spot q).trans h⟩

def Measured (q : RingAt a) (U : Tensor) (J₀ : ℝ) :=
  Captured a U (moment q) (spot q) J₀

def AtPoint (q : RingAt a) (z : Y) (U : Tensor) (J₀ : ℝ) :=
  Captured a U ((Parcel.path q).act z).1 (locate q ((Parcel.path q).act z).2) J₀

theorem Measured.here {q : RingAt a} (m : Measured q U J₀) : AtPoint q (center q) U J₀ := by
  rw [AtPoint,reconstruct]
  exact m

variable {D : Type} {G : Reduction.Model D} {e : D}
def Corresponds (q : RingAt a) (z : Y) (G : Reduction.Model D) (e : D)
    (r : ℝ) (U : Tensor) (J₀ : ℝ) :=
  energy (G.input (e,r))
    ((Canvas.sample (Parcel.raw q U) ((Parcel.path q).act z)).dilate (Parcel.length q)) =
      Parcel.length q ^ 4 * J₀

theorem Corresponds.value {q : RingAt a} (m : Corresponds q (center q) G e r U J₀) :
    ModelEnergy G e r q U = Parcel.length q * J₀ := by
  rw [Corresponds,reconstruct] at m
  rw [ModelEnergy,fluctuation,m]
  have h := length_pos q
  field_simp

end Ricci5.Flux

