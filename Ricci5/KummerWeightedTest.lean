import Ricci5.KummerWeightedScale

/-! # A weighted measurement of a tensor field and its finite terminal controls -/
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

structure Test (J S : Type) where
  cost : ℝ
  chart : S → Sample J

namespace Test
variable {a c : Test J S}

def Pass (a : Test J S) (α M : ℝ) := a.cost ≤ M ∧ ∀ s, (a.chart s).Bound α M

def Multiple (r : ℝ) (a c : Test J S) :=
  c.cost = r*a.cost ∧ ∀ s, Sample.Multiple r (a.chart s) (c.chart s)

def Smooth (a : Test J S) := ∀ s, (a.chart s).SmoothOn

theorem Pass.mono (h : a.Pass α M) (m : M ≤ N) : a.Pass α N :=
  ⟨h.1.trans m,fun s => (h.2 s).mono m⟩

theorem Multiple.pass (h : Multiple r a c) (d : 0 ≤ r) (t : a.Smooth)
    (p : a.Pass α M) : c.Pass α (r*M) :=
  ⟨h.1.trans_le (mul_le_mul_of_nonneg_left p.1 d),fun s => (h.2 s).bound d (t s) (p.2 s)⟩

theorem Multiple.inv (h : Multiple r a c) (d : 0 < r) : Multiple r⁻¹ c a := by
  refine ⟨by rw [h.1,inv_mul_cancel_left₀ d.ne'],fun s => ⟨(h.2 s).1.symm,fun j => ?_⟩⟩
  rw [(h.2 s).2,inv_smul_smul₀ d.ne']

def track (v : I → Test J S) (x : I → S) (n : I) := (v n).chart (x n)

def Vanishes [Fintype J] (p : Ultrafilter I) (α : ℝ) (v : I → Test J S) :=
  Tendsto (fun n => (v n).cost) p (𝓝 0) ∧
  ∀ x : I → S, ∀ b, (∀ᶠ n in p, (track v x n).initial = b) →
    (∃ Q, Sample.Limits p α (track v x) b Q) ∧ Sample.Null p (track v x) b

theorem Vanishes.small [Fintype J] {v : I → Test J S} (h : Vanishes p α v)
    (k : Fraction α) (e : 0 < ε) : ∀ᶠ i in p, (v i).Pass α ε := by
  refine (h.1.eventually (ge_mem_nhds e)).and ?_
  by_cases m : Nonempty S
  · apply ultra_all (A:=fun _ => S)
    intro x
    obtain ⟨b,y⟩ : ∃ b, ∀ᶠ n in p, (track v x n).initial = b := by
      by_cases g : ∀ᶠ n in p, (track v x n).initial = true
      · exact ⟨true,g⟩
      exact ⟨false,(Ultrafilter.eventually_not.mpr g).mono fun _ i => by simpa using i⟩
    obtain ⟨⟨Q,w⟩,z⟩ := h.2 x b y
    exact w.small k z y e
  exact Eventually.of_forall fun _ s => (m ⟨s⟩).elim

end Test

end Ricci5.Weighted
