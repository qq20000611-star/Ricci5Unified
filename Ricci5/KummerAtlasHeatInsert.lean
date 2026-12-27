import Ricci5.KummerAtlasHeatTransition

/-! # Extension of one summand from its own frame to the full bundle -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

open Metric
variable {S : Atlas X J T α}

namespace Patch
variable (v : Patch S B) {p : ℝ × X}

open scoped Classical

def basis (c d : J) (z : Y) := if d = c then v.β z else 0

theorem basis_smooth (c d : J) : ContDiff ℝ ∞ (v.basis c d) := by
  unfold basis
  by_cases e : d = c
  · simpa [e] using v.smooth
  simp [e,contDiff_const]

theorem basis_zero (c d : J) (h : z ∉ v.piece) : v.basis c d =ᶠ[𝓝 z] 0 := by
  filter_upwards [v.compact.isClosed.isOpen_compl.mem_nhds h] with y b
  simp [basis,v.off b]

def push (f : J → Field) (p : ℝ × X) : J → ℝ :=
  if p ∈ v.a.map.source then (v.a.pick p.2).symm (fun d => f d (v.a.map p)) else 0

theorem push_at {f : J → Field} (x : p ∈ v.a.map.source) :
    v.push f p = (v.a.pick p.2).symm (fun d => f d (v.a.map p)) := ite_eq_left x

theorem push_zero {f : J → Field} (h : ∀ y ∉ v.piece, ∀ d, f d y = 0)
    (e : p ∉ v.carrier) : v.push f p = 0 := by
  by_cases q : p ∈ v.a.map.source
  · rw [v.push_at q,show (fun d => f d (v.a.map p)) = 0 from
      funext (h _ (fun w => e (v.mem_carrier q w))),map_zero]
  exact ite_eq_right q

theorem recover (h : p ∈ v.a.map.source) (f : J → Field) (d : J) :
    v.a.view (v.push f) d =ᶠ[𝓝 (v.a.map p)] f d := by
  filter_upwards [v.a.map.open_target.mem_nhds (v.a.map.map_source h)] with z b
  have j := v.a.map.map_target b
  change v.a.pick (v.a.map.symm z).2 (v.push f (v.a.map.symm z)) d = _
  rw [v.push_at j,v.a.map.right_inv b,LinearEquiv.apply_symm_apply]

theorem other [T2Space X] {a : Frame X J} (h : p ∈ a.map.source)
    (m : p ∉ v.carrier) {f : J → Field} (b : ∀ y ∉ v.piece, ∀ d, f d y = 0) (d : J) :
    a.view (v.push f) d =ᶠ[𝓝 (a.map p)] 0 := by
  have j : a.map.symm (a.map p) ∉ v.carrier := by rwa [a.map.left_inv h]
  filter_upwards [(a.map.continuousAt_symm (a.map.map_source h))
    (v.compact_carrier.isClosed.isOpen_compl.mem_nhds j)] with z x
  simp [Frame.view,v.push_zero b x]

def atom (c : J) (F : Field) := v.push (fun d => v.basis c d * F)

theorem atom_zero (c : J) (e : p ∉ v.carrier) : v.atom c F p = 0 :=
  v.push_zero (fun _ b d => mul_eq_zero_of_left ((v.basis_zero c d b).eq_of_nhds) _) e

theorem atom_at (c : J) (h : p ∈ v.a.map.source) (F : Field) :
    v.atom c F p = (v.a.pick p.2).symm (Pi.single c (v.weight p * F (v.a.map p))) := by
  rw [atom,v.push_at h]
  congr 1
  funext d
  simp [basis,v.weight_eq h,Pi.single_apply,ite_mul]

end Patch

end Ricci5.AtlasHeat
