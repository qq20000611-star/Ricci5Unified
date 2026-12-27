import Ricci5.KummerShelterCone

/-! # Even cone coefficients and positivity for both signs of the parameter -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

theorem cone_even (b : ℝ) (q : C2) : cone (-b) q = cone b q := by
  apply ContinuousLinearMap.ext; intro i
  apply ContinuousLinearMap.ext; intro j
  rw [(Twisted.cone_symm _ _).polar,(Twisted.cone_symm b q).polar]
  simp only [cone_diag,ALE.uncutEnergy,ALE.rad,neg_sq]

theorem base_even (b : ℝ) : base (-b) = base b := by
  have m : (fun p : Spin × C2 => cone (-b*magnitude p.1) p.2) =
      fun p => cone (b*magnitude p.1) p.2 := by
    funext p
    rw [neg_mul,cone_even]
  have l : (fun p : Spin × C2 => lift (-b) p.1 p.2) = fun p => lift b p.1 p.2 := by
    funext p
    apply ContinuousLinearMap.ext; intro j
    simp only [lift,bundle_apply,neg_mul,ALE.coverShift,ALE.turn,ALE.rad,neg_sq]
  simp only [base,m,l]

theorem absolute (b : ℝ) : base |b| = base b := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,base_even]

theorem sound (h : Band v) (k : 0 < flatNorm q) (b : ℝ) :
    (base b).Sound v q := by
  refine ⟨Gain.regular (moving h k b),?_,Eventually.of_forall fun _ => Twisted.cone_symm _ _⟩
  rw [←absolute b]
  exact Twisted.active _ (mul_nonneg (abs_nonneg _) h.pos.le) k

end Ricci5.Shelter
