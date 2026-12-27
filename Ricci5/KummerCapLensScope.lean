import Ricci5.KummerCapLensBounded
import Ricci5.KummerCapLensEquation

/-! # A complete system of observations with a common index type -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

open Weighted
abbrev RingAt (i : Stage L) := Probe i ⊕ Core i

instance (i : Stage L) : Nonempty (Core i) :=
  ⟨⟨0,0,0,false,0,⟨le_rfl,i.cut.pos.le⟩,⟨neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩,
    by norm_num⟩⟩

abbrev Index (L : Main.Setup) := Σ i : Stage L, RingAt i

def choose (i : Stage L) : Index L → RingAt i :=
  Function.invFun (Sigma.mk i)

theorem choose_at (i : Stage L) (q : RingAt i) : choose i ⟨i,q⟩ = q :=
  Function.leftInverse_invFun (show Function.Injective (Sigma.mk i : RingAt i → Index L) from
    fun _ _ e => by cases e; rfl) q

def scope (e : 0 ≤ c+1) (i : Stage L) : Stage.Scope i (Index L) :=
  Reading.pull (enlarge (Core.scope i e) e) (choose i)

theorem covers (e : 0 ≤ c+1) (i : Stage L) : Includes (scope e i) c :=
  enough _ e _ fun q => ⟨⟨i,q⟩,choose_at i q⟩

theorem core (e : 0 ≤ c+1) (q : Core i) :
    (scope e i).read ⟨i,.inr q⟩ = q.reader c ∧ (scope e i).length ⟨i,.inr q⟩ = q.radius := by
  simp only [scope,Reading.pull,Function.comp_apply,choose_at]
  exact ⟨rfl,rfl⟩

theorem outer (e : 0 ≤ c+1) (q : Probe i) :
    (scope e i).read ⟨i,.inl q⟩ = q.reader c ∧ (scope e i).length ⟨i,.inl q⟩ = q.radius := by
  simp only [scope,Reading.pull,Function.comp_apply,choose_at]
  exact ⟨rfl,rfl⟩

end Ricci5.CapLens
