import Ricci5.KummerCylinderCompact

/-! # Measuring a rescaled field in initial and interior time windows -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

def start (b : Bool) : ℝ := if b then 0 else 1/2

def region (b : Bool) : Set Y := Icc (start b) 1 ×ˢ closedBall 0 1

theorem compact (b : Bool) : IsCompact (region b) := isCompact_Icc.prod (isCompact_closedBall _ _)

theorem sub (b : Bool) : region b ⊆ slab 1 := by
  have j : 0 ≤ start b := by unfold start; split <;> norm_num
  exact fun _ h => ⟨j.trans h.1.1,h.1.2⟩

structure Sample (J : Type) where
  initial : Bool
  field : J → Field
  law : Coeff J

namespace Sample
variable {a : Sample J}

def Bound (a : Sample J) (α M : ℝ) := ∀ j, Whole (region a.initial) (tower 1 (a.field j)) 2 α M

def SmoothOn (a : Sample J) := ∀ j, ∀ z ∈ region a.initial, Smooth 1 (a.field j) z

theorem Bound.mono (q : a.Bound α M) (b : M ≤ N) : a.Bound α N :=
  fun i => whole_mono (q i) b

def read (v : I → Sample J) (j : J) (i : I) := (v i).field j

variable {v : I → Sample J} {Q : Coeff J}

structure Limits [Fintype J] (p : Ultrafilter I) (α : ℝ) (v : I → Sample J) (b : Bool)
    (Q : Coeff J) : Prop where
  bounds : ∀ x ∈ region b, ∀ j, Envelope p 1 α (read v j) x
  initial : ∀ x ∈ region b, ∀ j, Admissible p 1 (read v j) x
  control : ∀ x ∈ region b, OperatorBound p 1 α (fun n => (v n).law) x
  limit : ∀ x ∈ region b, OperatorLimit p 1 (fun n => (v n).law) Q x
  positive : ∀ x ∈ region b, pos Q x
  source : ∀ x ∈ region b, ∀ j, Decays p 1 α (fun n => (v n).law.act 1 (v n).field j) x

def Null (p : Ultrafilter I) (v : I → Sample J) (b : Bool) :=
  ∀ x ∈ region b, ∀ j, fieldLimit p (read v) j =ᶠ[𝓝[slab 1] x] 0

theorem Limits.small [Fintype J] (k : Fraction α) (a : Limits p α v b Q)
    (z : Null p v b) (h : ∀ᶠ n in p, (v n).initial = b) (d : 0 < ε) :
    ∀ᶠ n in p, (v n).Bound α ε := by
  have e := compact_schauder k one_pos le_rfl d (compact b) (sub b) a.bounds z
    a.control a.limit a.positive a.initial a.source
  filter_upwards [h,e] with n u m
  unfold Bound; rw [u]; exact m

end Sample

end Ricci5.Weighted
