import Ricci5.KummerHeatJetComponents

/-! # Evaluating parabolic germs in the pointwise jet algebra -/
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

def symbol (q : Coeff J) (z : Y) : Square := fun i j => q.A i j z

def code (T : ℝ) (q : Coeff J) (z : Y) (F : Field) : Jet (symbol q z) :=
  ⟨F z,fun i => ds i F z,q.principal T F z⟩

@[simp] theorem code_v : (code T q z F).v = F z := rfl
@[simp] theorem code_d (i : Ix) : (code T q z F).d i = ds i F z := rfl
@[simp] theorem code_op : (code T q z F).op = q.principal T F z := rfl

theorem code_zero : code T q z (fun _ => 0) = 0 := by
  have e (j : Ix) : ds j (fun _ => 0) = (fun _ => 0) := by
    funext y; simp [ds,show slice (fun _ => 0) y.1 = (fun _ => 0) from rfl]
  ext <;> simp [Coeff.principal,e,rate]

theorem code_add (q : Coeff J) (p : 0 < T) (m : z ∈ slab T)
    (h : Smooth T F z) (u : Smooth T G z) :
    code T q z (F+G) = code T q z F + code T q z G :=
  Jet.ext rfl (funext (h.ds_add u)) (q.principal_add h u p m)

theorem code_mul (q : Coeff J) (p : 0 < T) (m : z ∈ slab T)
    (h : Smooth T F z) (u : Smooth T G z) :
    code T q z (F*G) = code T q z F * code T q z G := by
  refine Jet.ext rfl (funext fun i => ?_) (q.principal_mul h u p m)
  rw [Jet.mul_d_apply]
  exact h.ds_mul u i

theorem code_total (q : Coeff J) (p : 0 < T) (m : z ∈ slab T)
    {I : Type*} [Fintype I] {f : I → Field} (h : ∀ i, Smooth T (f i) z) :
    code T q z (fun y => ∑ i, f i y) = ∑ i, code T q z (f i) := by
  classical
  have r (l : Finset I) :
      Smooth T (fun y => ∑ i ∈ l, f i y) z ∧
      code T q z (fun y => ∑ i ∈ l, f i y) = ∑ i ∈ l, code T q z (f i) := by
    induction l using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨Smooth.const 0,code_zero⟩
    | insert i l a ih =>
      simp only [Finset.sum_insert a]
      exact ⟨(h i).add ih.1,(code_add q p m (h i) ih.1).trans (by rw [ih.2])⟩
  exact (r _).2

end Ricci5.HeatJet
