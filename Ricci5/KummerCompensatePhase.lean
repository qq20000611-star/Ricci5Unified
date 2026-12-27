import Ricci5.KummerCompensateTransverse

/-! # Recovering every derivative tangent to a constant-phase slice -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Compensate

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {I : Type*} [Fintype I] {A ξ : I → Field}

structure ShiftedEquation (T α : ℝ) (q : Coeff J) (A ξ : I → Field) (F G : Field) (z : Y) :
    Prop where
  elliptic : System T α q z
  value : Second T α F z
  phase : ∀ d, Second T α (ξ d) z
  multiplier : ∀ d, First T α (A d) z
  source : First T α G z
  equation : liftP T q A ξ F z = G z

namespace ShiftedEquation

theorem transverse (k : Fraction α) (p : 0 < T) (m : z ∈ slab T) (v : 0 < z.1)
    (a : ∀ᶠ y in 𝓝[slab T] z, ShiftedEquation T α q A ξ F G y)
    (c : ∀ d, Still i (ξ d)) :
    Second T α (ds i F) z ∧
      q.principal T (ds i F) z = transSource T q i A ξ G z + variation q i F z := by
  refine derivative (G:=adjusted T q A ξ G) k p m (a.mono fun _ h => h.elliptic)
    (a.mono fun _ h => h.value) ?_ ?_ ?_ (Start.inside v)
  · filter_upwards [a] with y u using eq_sub_iff_add_eq.mpr u.equation
  · filter_upwards [a,self_mem_nhdsWithin] with y u j
    exact trans_direction c (fun l d => (u.elliptic.first l d).near.self_of_nhdsWithin j)
      (fun d => (u.multiplier d).near.self_of_nhdsWithin j) (u.source.near.self_of_nhdsWithin j)
  filter_upwards [a] with y u
  exact (u.source.one i).sub (Local.total fun d =>
    (((u.multiplier d).one i).mul (principal_local u.elliptic.elliptic (u.phase d))).add
      ((u.multiplier d).zero.mul
        (variation_local (fun l j => (u.elliptic.first l j).one i) (u.phase d)).neg))

theorem full (k : Fraction α) (p : 0 < T) (m : z ∈ slab T) (v : 0 < z.1)
    (a : ∀ᶠ y in 𝓝[slab T] z, ShiftedEquation T α q A ξ F G y)
    (b : ∀ d, ∀ᶠ y in 𝓝[slab T] z, Second T α (A d) y) (i : Ix) :
    Second T α (liftD i A ξ F) z ∧
    q.principal T (liftD i A ξ F) z = ds i G z + fluctuation T q i A ξ F z :=
  compensated k p m v (a.mono fun _ h => h.elliptic) (a.mono fun _ h => h.value) b
    (fun d => a.mono fun _ h => h.phase d) (a.mono fun _ h => h.equation)
    (a.mono fun _ h => h.source) i

end ShiftedEquation

end Ricci5.Compensate
