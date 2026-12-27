import Ricci5.KummerA3FixedStrip

/-! # Compactness from the actual moving-moment coefficients -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Metric
variable {U E D : Type} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure U} [IsFiniteMeasure μ]
    [PseudoMetricSpace D] {S : Set D} {c e α : ℝ}
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : Problem X Y Z} {ι : Type*}
variable {a : Model p ι μ E}

namespace Model.Strip
variable (s : a.Strip D α)
include s

theorem bound (w v : X) (e : ℝ) (h : 0 < e)
    (j : BoxBound univ α (fun x => a.firstJet s.d w x-a.firstJet s.d v x) e) :
    ‖p.N w - p.N v‖ ≤ (4*s.C^2*μ.real univ)*e := by
  let t := s.d.t
  let z := s.d.z
  let du (x) := a.u w (t x) (z x) - a.u v (t x) (z x)
  let dz (x) := a.dz w (t x) (z x) - a.dz v (t x) (z x)
  let B := 2*s.C*e*μ.real univ
  have m := s.pos
  have e1 : ‖p.N w - p.N v‖ ≤ s.C * (B+B) := by
    refine s.norming _ _ (by unfold B; positivity) fun i => ?_
    let Q (x) := a.zeroth i (t x) (z x)
    let R (x) := a.mixed i (t x) (z x)
    have lo := integral_bound (μ:=μ) Q du m.le h.le (s.low i)
      (fun y => (split_values (S:=s.d.S) j y).1)
    have hi := integral_bound (μ:=μ) R dz m.le h.le (s.high i)
      (fun y => (split_values (S:=s.d.S) j y).2)
    have k (x : D) (hx : x ∈ s.d.S) :
        a.row i (s.d.t x) (s.d.z x) (p.N w-p.N v) =
        (∫ y, ⟪Q x y,du x y⟫ ∂μ) + ∫ y, ⟪R x y,dz x y⟫ ∂μ := by
      rw [map_sub,a.entry _ w (s.d.interior x hx),a.entry _ v (s.d.interior x hx),
        add_sub_add_comm,integral_difference,integral_difference]
    constructor
    · intro x hx
      rw [k x hx]
      exact (lo.add hi).size x hx
    intro x hx y hy
    rw [k x hx,k y hy]
    exact (lo.add hi).diff x hx y hy
  exact e1.trans_eq (by unfold B; ring)

theorem lower [FiniteDimensional ℝ E] [CompactSpace D] : Lower p α :=
  of_vector (J:=a.firstJet s.d) s.pos (by positivity : 0 ≤ 4*s.C^2*μ.real univ)
    s.size s.lip s.bound
end Model.Strip

end Fibre

end Ricci5.Kummer.MovingCap
