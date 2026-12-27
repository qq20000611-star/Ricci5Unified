import Ricci5.KummerA1SecondFailure

/-! # A1. Quantitative axis charts, time gauge and both sharp limitations -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


/-- Only the two highest seminorms are requested in the input norm. -/
structure Hypotheses (D : Set Y) (a : ℝ) (G : MF Ix) : Prop where
  smooth : SM D G
  symmetric : Sym D G
  elliptic : Elliptic D G
  isometry : Isometric D G
  uniform : ∃ C, 0 < C ∧ ∀ i j, Whole D (jet (G i j)) 3 a C

theorem Invariant.hypotheses (h : Invariant D a 3 G) : Hypotheses D a G :=
  ⟨h.reg.smooth,h.sym,h.lower,h.iso,by
    obtain ⟨C,c,u⟩ := finite_constant (p:=fun t : Ix × Ix => fun C =>
        Whole D (jet (G t.1 t.2)) 3 a C)
      (fun _ _ _ v w => whole_mono v w) (fun _ => (h.reg _ _).norm.imp fun _ b => b.2)
    exact ⟨C,c,fun i j => u (i,j)⟩⟩

theorem Hypotheses.invariant (h : Hypotheses (cyl S T R) a G) (p : Fraction a) :
    Invariant (cyl S T R) a 3 G := by
  obtain ⟨_,_,b⟩ := h.uniform
  exact ⟨⟨fun i j => reg_of_norm p (h.smooth i j) (b i j),h.symmetric,h.elliptic⟩,h.isometry⟩

/-- The estimates apply simultaneously on all good backward boxes. The two
obstructions are separate examples. No higher-jet hypothesis is imposed on
a competing chart in the first obstruction. -/
theorem a1 (p : Fraction a) :
    (∀ S T R : ℝ, 0 < R → ∀ G, Hypotheses (cyl S T R) a G → AxisCharts S T R a G) ∧
    (∃ G, Hypotheses Sharp.unitCyl a G ∧ AxisCharts (-1) 0 1 a G ∧ Sharp.GaugeFailure a G) ∧
    (∃ G, Hypotheses Sharp.unitCyl a G ∧ Sharp.SecondFailure a G) := by
  obtain ⟨H,b,c,u⟩ := Sharp.gauge_counterexample p
  obtain ⟨K,m,t⟩ := Sharp.second_counterexample p
  exact ⟨fun _ _ _ v _ h => (h.invariant p).coordinates p v,⟨H,b.hypotheses,c,u⟩,
    ⟨K,m.hypotheses,t⟩⟩

end Ricci5.Kummer.AxisChart
