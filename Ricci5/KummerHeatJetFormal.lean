import Ricci5.KummerHeatJetFirst

/-! # Formal first derivatives in a phase-dependent frame -/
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

/-- Give the spatial derivative its prescribed formal principal value. -/
def prolong (q : Coeff J) (z : Y) (F : Field) (i : Ix) (r : ℝ) : Jet (symbol q z) :=
  ⟨ds i F z,fun j => ds j (ds i F) z,r⟩

/-- Third spatial and mixed space-time phase derivatives are set to zero
only in this formal jet.  The actual horizontal derivative below is obtained
from the compensated equation and is independent of this choice. -/
def ph (q : Coeff J) (z : Y) (F : Field) (i : Ix) : Jet (symbol q z) :=
  prolong q z F i 0

def partialHeat (T : ℝ) (q : Coeff J) (z : Y) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (F : Field) (i : Ix) : Jet (symbol q z) :=
  prolong q z F i (transSource T q i (along Z F) ξ (advect b F) z + variation q i F z)

theorem prolong_match (q : Coeff J) (u : Smooth T F z) (i : Ix) (r : ℝ) :
    Match z (ds i F) (prolong q z F i r) :=
  ⟨dx_diff u.space i,rfl,fun _ => rfl⟩

theorem spatial_code (q : Coeff J) (T : ℝ) (u : SpatialAt F z) :
    Match z F (code T q z F) := ⟨u,rfl,fun _ => rfl⟩

theorem code_partial (g : Germ T α q b Z ξ F z) (e : ∀ d, Still j (ξ d)) :
    code T q z (ds j F) = partialHeat T q z b Z ξ F j := by
  have h := (g.near.self_of_nhdsWithin g.point).2.1.smooth.self_of_nhdsWithin g.point
  exact of_match (prolong_match q h j _) (g.fibre e).2

theorem code_along (g : Germ T α q b Z ξ F z) (d : I) :
    code T q z (along Z F d) =
      ∑ j, code T q z (Z d j) * partialHeat T q z b Z ξ F j := by
  let r := (g.near.self_of_nhdsWithin g.point).1
  have w (j) :
      Smooth T (Z d j * ds j F) z ∧
      code T q z (Z d j * ds j F) = code T q z (Z d j) * partialHeat T q z b Z ξ F j := by
    rcases g.vertical d j with a|a
    · rw [a,zero_mul,show (0 : Field) = fun _ => 0 from rfl,code_zero,zero_mul]
      exact ⟨Smooth.const 0,rfl⟩
    have f := (r.vector d j).smooth.self_of_nhdsWithin g.point
    have h := (g.fibre a).1.smooth.self_of_nhdsWithin g.point
    exact ⟨f.mul h,by rw [code_mul q g.time g.point f h,code_partial g a]⟩
  exact (code_total q g.time g.point (fun j => (w j).1)).trans
    (Finset.sum_congr rfl (fun j _ => (w j).2))

end Ricci5.HeatJet
