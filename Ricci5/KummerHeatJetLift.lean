import Ricci5.KummerHeatJetFormal

/-! # Equality of the formal horizontal jet with the actual parabolic jet -/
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

theorem phase_product (q : Coeff J) (T : ℝ) (z : Y) (i : Ix) (F G : Field) :
    (code T q z F * ph q z G i).op = q.principal T F z * ds i G z -
      ∑ l, q.cross F l z * ds l (ds i G) z := by
  rw [Jet.mul_op]
  change F z * 0 + _ - _ = _
  rw [mul_zero,zero_add]
  rfl

theorem code_horizontal (g : Germ T α q b Z ξ F z) (i : Ix) :
    code T q z (horizontal i Z ξ F) = partialHeat T q z b Z ξ F i +
      ∑ d, code T q z (along Z F d) * ph q z (ξ d) i := by
  have f := g.near.self_of_nhdsWithin g.point
  have h := f.2.1.smooth.self_of_nhdsWithin g.point
  apply of_match
  · have u d := spatial_code q T ((g.vector d).value.near.self_of_nhdsWithin g.point)
    have w d := prolong_match q ((f.1.phase d).smooth.self_of_nhdsWithin g.point) i 0
    exact (prolong_match q h i _).add (Match.total fun d => (u d).mul (w d))
  rw [(g.gain i).2,Jet.add_op,Jet.sum_op]
  simp only [phase_product,partialHeat,prolong,transSource,fluctuation,correction,
    Pi.sub_apply,Pi.mul_apply,forcing,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    mul_neg,Finset.sum_neg_distrib]
  ring

def frame (T : ℝ) (q : Coeff J) (z : Y) (Z : I → Ix → Field) (ξ : I → Field)
    (i j : Ix) : Jet (symbol q z) :=
  (if i=j then 1 else 0) + ∑ d, code T q z (Z d j) * ph q z (ξ d) i

theorem frame_formula (g : Germ T α q b Z ξ F z) (i : Ix) :
    code T q z (horizontal i Z ξ F) =
      ∑ j, frame T q z Z ξ i j * partialHeat T q z b Z ξ F j := by
  rw [code_horizontal g]
  simp only [frame,code_along g,add_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.HeatJet
