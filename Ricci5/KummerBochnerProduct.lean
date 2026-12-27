import Ricci5.KummerBochnerKoszul

/-! # Separating the two differentiated covectors in a metric contraction -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

open Jet

structure MetricJet (g : Ix → Ix → Jet a) : Prop where
  symm : ∀ i j, g i j = g j i
  values : ∀ i j, (g i j).v = a i j

theorem MetricJet.sym (h : MetricJet g) : Symm a :=
  fun i j => by rw [←h.values,←h.values j,h.symm]

def leg (g : Ix → Ix → Jet a) (w : Row) (u : Ix → Jet a) (p : Row) :=
  ∑ i, ∑ j, (a i j * act w (u i) * p j - pairing a (g i j).d (u i).d * p j)

theorem act_three (w : Row) (x y v : Jet a) :
    act w (x*y*v) = act w x*y.v*v.v +
      (x.v*act w y*v.v - pairing a x.d y.d*v.v) +
      (x.v*act w v*y.v - pairing a x.d v.d*y.v) -
      x.v * pairing a y.d v.d := by
  simp only [act_mul,mul_v,mul_d,pairing_left]
  ring

theorem act_form (r : MetricJet g) (w : Row) (u v : Ix → Jet a) :
    act w (form g u v) =
      form (fun i j => act w (g i j)) (vals u) (vals v) +
      leg g w u (vals v) + leg g w v (vals u) -
      2 * inner a (derivs u) (derivs v) := by
  have e : (∑ i, ∑ j, (a i j * act w (v j) * (u i).v -
      pairing a (g i j).d (v j).d * (u i).v)) = leg g w v (vals u) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [r.sym i j,r.symm i j]; rfl
  rw [←inner_pair r.sym,←e]
  unfold form
  simp only [leg,act_sum,act_three,r.values,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rfl

end Ricci5.Bochner
