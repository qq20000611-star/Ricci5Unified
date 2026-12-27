import Ricci5.KummerBochnerImage

/-! # Derivative of the reduced drift with the formal phase convention -/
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
variable {u v : Ix → Jet a} {B₀ : Square} {C₀ : Row → Square}

variable {I : Type*} [Fintype I] {ξ : I → Field} {b : Ix → Field} {Z : I → Ix → Field}
  {m : Ix → Ix → Field} {φ : Ix → Field}

def speed (T : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (z : Y) : Row := fun j => rawDrift T q b Z ξ j z

def speedD (T : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (z : Y) (i j : Ix) :=
  ds i (b j) z - ∑ d, (ds i (Z d j) z * q.principal T (ξ d) z -
    Z d j z * variation q i (ξ d) z)

theorem advectD (l : z ∈ slab T) (u : ∀ j, First T α (b j) z) (f : Second T α F z)
    (i : Ix) : ds i (advect b F) z =
    ∑ j, (ds i (b j) z * ds j F z + b j z * ds j (ds i F) z) := by
  let q₀ : Coeff Unit := ⟨fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0⟩
  have r := (Match.total fun j =>
    (spatial_code q₀ T ((u j).near.self_of_nhdsWithin l)).mul
      (spatial_code q₀ T ((f.space j).near.self_of_nhdsWithin l))).space i
  refine r.trans ?_
  simp only [sum_d,mul_d_apply,code_v,code_d]
  exact Finset.sum_congr rfl fun j _ => by rw [commute (f.smooth.self_of_nhdsWithin l).space i j]

theorem speed_eq (l : z ∈ slab T) (r : PhaseFrame T α q b Z ξ z)
    (f : Second T α F z) (i : Ix) :
    transSource T q i (along Z F) ξ (advect b F) z =
      driftD (speedD T q b Z ξ z) (fun j => ds j F z) i +
      ∑ j, speed T q b Z ξ z j * ds j (ds i F) z := by
  have h d := advectD l (fun j => (r.vector d j).value) f i
  rw [transSource,advectD l r.drift f]
  simp only [along,h,advect,speed,speedD,driftD,rawDrift,sub_mul,Finset.sum_mul]
  conv =>
    lhs
    rhs
    arg 2; ext d
    rw [←Finset.sum_add_distrib]
  conv => lhs; rhs; rw [Finset.sum_comm]
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e d :
      (ds i (Z d j) z * ds j F z + Z d j z * ds j (ds i F) z) * q.principal T (ξ d) z +
        Z d j z * ds j F z * -variation q i (ξ d) z =
      (ds i (Z d j) z * q.principal T (ξ d) z - Z d j z * variation q i (ξ d) z) * ds j F z +
        Z d j z * q.principal T (ξ d) z * ds j (ds i F) z := by ring
  simp only [e,Finset.sum_add_distrib,sub_mul]
  ring

end Ricci5.Bochner
