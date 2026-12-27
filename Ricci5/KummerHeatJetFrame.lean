import Ricci5.KummerHeatJetFields

/-! # Realization of the inverse metric in the original chart and in heat coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatJet

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Compensate
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {I : Type*} [Fintype I] {ξ : I → Field} {b : Ix → Field} {Z : I → Ix → Field}

variable {m : Ix → Ix → Field}

def moving (Z : I → Ix → Field) (ξ : I → Field) (i j : Ix) : Field :=
  fun y => (if i=j then 1 else 0) + ∑ d, Z d j y * ds i (ξ d) y

def original (m : Ix → Ix → Field) (Z : I → Ix → Field) (ξ : I → Field)
    (k l : Ix) : Field :=
  evaluate m (fun i => moving Z ξ i k) (fun j => moving Z ξ j l)

def inverse (T : ℝ) (q : Coeff J) (z : Y) (m : Ix → Ix → Field)
    (Z : I → Ix → Field) (ξ : I → Field) :=
  push (matrix T q z m) (frame T q z Z ξ)

def transported (m : Ix → Ix → Field) (Z : I → Ix → Field) (ξ : I → Field) (F G : Field) :=
  evaluate m (fun i => horizontal i Z ξ F) (fun j => horizontal j Z ξ G)

theorem match_frame (l : z ∈ slab T) (a : PhaseFrame T α q b Z ξ z) (i j : Ix) :
    Match z (moving Z ξ i j) (frame T q z Z ξ i j) := by
  have c : Match z (fun _ => if i=j then 1 else 0)
      (if i=j then 1 else 0 : Jet (symbol q z)) := by
    split
    · refine ⟨differentiableAt_const _,rfl,fun k => ?_⟩
      simp [ds,show slice (fun _ => 1) z.1 = (fun _ => 1) from rfl]
    exact Match.zero
  exact c.add (Match.total fun d =>
    (spatial_code q T ((a.vector d j).value.near.self_of_nhdsWithin l)).mul
      (prolong_match q ((a.phase d).smooth.self_of_nhdsWithin l) i 0))

theorem match_original (l : z ∈ slab T) (a : PhaseFrame T α q b Z ξ z)
    (h : ∀ i j, Second T α (m i j) z) (k n : Ix) :
    Match z (original m Z ξ k n) (inverse T q z m Z ξ k n) :=
  match_eval (fun i j => spatial_code q T ((h i j).value.near.self_of_nhdsWithin l))
    (fun i => match_frame l a i k) (fun j => match_frame l a j n)

theorem transport_reg (f : Germ T α q b Z ξ F z) (g : Germ T α q b Z ξ G z)
    (h : ∀ i j, Second T α (m i j) z) :
    Second T α (transported m Z ξ F G) z :=
  second_eval f.time h (fun i => (f.gain i).1) (fun j => (g.gain j).1)

theorem transport_code (f : Germ T α q b Z ξ F z) (g : Germ T α q b Z ξ G z)
    (h : ∀ i j, Second T α (m i j) z) :
    code T q z (transported m Z ξ F G) =
      form (inverse T q z m Z ξ) (partialHeat T q z b Z ξ F) (partialHeat T q z b Z ξ G) := by
  refine (code_eval q f.time f.point (fun i j => (h i j).smooth.self_of_nhdsWithin f.point)
    (fun i => (f.gain i).1.smooth.self_of_nhdsWithin f.point)
    (fun j => (g.gain j).1.smooth.self_of_nhdsWithin f.point)).trans ?_
  simp only [frame_formula f,frame_formula g]
  exact contract_frame _ _ _ _

end Ricci5.HeatJet
