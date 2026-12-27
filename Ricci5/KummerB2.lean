import Ricci5.KummerB2Assemble
import Ricci5.KummerB2Restriction
import Ricci5.KummerB2Solver

/-!
# B2. Axial Bianchi gauge

The same correction works at all weights in (0,2). Its estimates apply to
all relative derivatives and every chosen transverse Hölder order. The
threshold is obtained on the raw metrics by the three-limit inverse
theorem, before choosing a marked parameter chart or normalizing volume.
-/

noncomputable section
open Set Metric Filter Topology Matrix MeasureTheory
namespace Ricci5.Kummer
open AxialGauge AxialGauge.Marking

variable [FlatShape]
  {m : ℕ} {Ω ι Λ V : Type*} [AddCommGroup V] [Module ℝ V]
  {A : Atlas Λ ι V} {H : PhysicalAtlas A} {M : Marking A Ω m}
  {U : Region Ω m} {a : Ω → ℝ} {ρ : Radii a M.s}
  {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y]
    [ConnectedSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
  {P : M.Volumes U ρ Y} {V₀ d R : ℝ}

/-- The uniform threshold is independent of the weight and of the path. -/
theorem b2_inverse (limits : H.Models) (realize : Realization A)
    (hd : 0 < d) (scale : ∀ w i, A.s w i ∈ Icc (d*H.a w) R) :
    ∃ ε : ℝ, 0 < ε ∧ A.Solvable {w | H.a w < ε} :=
  limits.solver realize hd scale

/-- The assertions of B2 on all sufficiently small marked fibres. The
gauge, the TT and linearized equations, all path identities, estimates
and descent laws concern the very same vector fields. -/
theorem b2 (limits : H.Models) (realize : Realization A)
    (parameter : ∀ w p, p ∈ U.dom w → H.a (M.idx w p) = a w)
    (Q : Geometry P) (glue : M.Glue) (data : M.Inputs U a) (rf : M.RicciFlat U)
    (volume : 0 < V₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : M.Correction (U.below a ε),
      Conclusion (Q.restrict (U.below_subset a ε)) B (P.factor V₀) V₀ := by
  let S := {l | ∃ w p, p ∈ U.dom w ∧ M.idx w p = l}
  have scale (l) (hl : l ∈ S) (i) : A.s l i ∈ Icc (ρ.c * H.a l) ρ.upper := by
    obtain ⟨w,p,hp,rfl⟩ := hl
    rw [M.scale,parameter w p hp]
    exact ρ.range w i
  obtain ⟨ε,hε,inv⟩ := limits.solver_on realize ρ.cpos scale
  have t := U.below_subset a ε
  have small : M.Inside (U.below a ε) {l | l ∈ S ∧ H.a l < ε} := by
    intro w p hp
    exact ⟨⟨w,p,t w hp,rfl⟩,(parameter w p (t w hp)).trans_lt (Region.mem_below.mp hp).1⟩
  exact ⟨ε,hε,inside (Q.restrict t) (separated H M) glue (data.restrict t)
    (fun w p hp => rf w p (t w hp)) volume small inv⟩

end Ricci5.Kummer
