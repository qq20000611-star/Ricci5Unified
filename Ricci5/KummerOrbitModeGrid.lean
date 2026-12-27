import Ricci5.KummerOrbitModeJoint

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instModeGridTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-- One direction and a signed step, with the size of the direction normalized. -/
structure ModeIncrement where
  v : Labels
  small : ‖v‖ ≤ 1
  t : ℝ

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def ModeIncrement.move (w : ModeIncrement) (u : Labels) := u + w.t • w.v

def ModeIncrement.domain (w : ModeIncrement) (S : Set Labels) := S ∩ w.move ⁻¹' S

def ModeIncrement.diff (w : ModeIncrement) (f : Labels → E) (u : Labels) :=
  w.t⁻¹ • (f (w.move u) - f u)

/-- All vertices of the parameter parallelepiped lie in the domain. -/
def ModeGrid : Set Labels → List ModeIncrement → Labels → Prop
  | S, [], u => u ∈ S
  | S, w::l, u => ModeGrid (w.domain S) l u

def modeDelta : List ModeIncrement → (Labels → E) → Labels → E
  | [], f => f
  | w::l, f => modeDelta l (w.diff f)

variable {S T : Set Labels} {l : List ModeIncrement} {u : Labels}

theorem ModeGrid.base (h : ModeGrid S l u) : u ∈ S := by
  induction l generalizing S with
  | nil => exact h
  | cons w l ih => exact (ih (S:=w.domain S) h).1

theorem ModeGrid.mono (h : ModeGrid S l u) (i : S ⊆ T) : ModeGrid T l u := by
  induction l generalizing S T with
  | nil => exact i h
  | cons w l ih =>
    exact ih (S:=w.domain S) (T:=w.domain T) h (inter_subset_inter i (preimage_mono i))

theorem ModeGrid.move (w : ModeIncrement) (h : ModeGrid (w.domain S) l u) :
    ModeGrid S l (w.move u) := by
  exact preimage_move w (h.mono inter_subset_right)
where
  preimage_move (w : ModeIncrement) (k : ModeGrid (w.move ⁻¹' S) l u) :
      ModeGrid S l (w.move u) := by
    clear h
    induction l generalizing S with
    | nil => exact k
    | cons a l ih =>
      have e : a.domain (w.move ⁻¹' S) = w.move ⁻¹' a.domain S := by
        ext x
        simp only [ModeIncrement.domain,mem_inter_iff,mem_preimage,ModeIncrement.move]
        rw [add_right_comm x]
      rw [ModeGrid,e] at k
      exact ih k

theorem ModeIncrement.open_domain (w : ModeIncrement) (h : IsOpen S) :
    IsOpen (w.domain S) :=
  h.inter (h.preimage (continuous_id.add continuous_const))

theorem ModeIncrement.convex_domain (w : ModeIncrement) (h : Convex ℝ S) :
    Convex ℝ (w.domain S) := by
  apply h.inter
  intro x hx y hy a b ha hb hab
  have e : w.move (a • x + b • y) = a • w.move x + b • w.move y := by
    simp only [ModeIncrement.move,smul_add]
    rw [add_add_add_comm (a • x),←add_smul,hab,one_smul]
  exact (show w.move _ ∈ S by rw [e]; exact h hx hy ha hb hab)

theorem modeDelta_move (w : ModeIncrement) (l : List ModeIncrement) (f : Labels → E) :
    modeDelta l (f ∘ w.move) = modeDelta l f ∘ w.move := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have e : a.diff (f ∘ w.move) = (a.diff f) ∘ w.move := by
      funext x
      simp only [ModeIncrement.diff,Function.comp_apply,ModeIncrement.move]
      rw [add_right_comm x]
    rw [modeDelta,e,ih,modeDelta]

theorem modeDelta_add (l : List ModeIncrement) (f g : Labels → E) :
    modeDelta l (f+g) = modeDelta l f + modeDelta l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons w l ih =>
    have e : w.diff (f+g) = w.diff f + w.diff g := by
      funext x
      simp only [ModeIncrement.diff,Pi.add_apply,←smul_add]
      congr 1
      abel
    rw [modeDelta,e,ih,modeDelta,modeDelta]


theorem modeDelta_linear {F : Type} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (l : List ModeIncrement) (f : Labels → E) :
    modeDelta l (L ∘ f) = L ∘ modeDelta l f := by
  induction l generalizing f with
  | nil => rfl
  | cons w l ih =>
    have e : w.diff (L ∘ f) = L ∘ w.diff f := by
      funext x
      simp only [ModeIncrement.diff,Function.comp_apply,map_smul,map_sub]
    rw [modeDelta,e,ih,modeDelta]

theorem modeDelta_mem (V : Submodule ℝ E) (l : List ModeIncrement) (f : Labels → E)
    (hf : ∀ x, f x ∈ V) : modeDelta l f u ∈ V := by
  induction l generalizing f with
  | nil => exact hf _
  | cons w l ih => exact ih (w.diff f) fun x => V.smul_mem _ (V.sub_mem (hf _) (hf _))

theorem modeDelta_const (l : List ModeIncrement) (h : l ≠ []) (c : E) :
    modeDelta l (fun _ => c) u = 0 := by
  obtain _ | ⟨w,l⟩ := l
  · contradiction
  exact (Submodule.mem_bot ℝ).mp (modeDelta_mem ⊥ l (w.diff (fun _ => c))
    (fun _ => by simp [ModeIncrement.diff]))

end Ricci5.Kummer.Forms.IndependentMarking
