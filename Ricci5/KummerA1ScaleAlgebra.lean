import Ricci5.KummerA1ShortScale

/-! # First-order weighted product rule and finite sums -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Loc1.zero : Loc1 D a q (fun _ => 0) := by
  have nn {p : ℝ} {z : Y} : 0 ≤ (1:ℝ) * rad z^p :=
    mul_nonneg zero_le_one (Real.rpow_nonneg (rad_nn z) p)
  have b (r : ℝ) : AtScale D r (fun _ => 0) :=
    ⟨1,zero_lt_one,fun _ _ _ _ => by rw [abs_zero]; exact nn⟩
  refine ⟨Smooth.const D 0,b q,?_,1,zero_lt_one,?_⟩
  · intro i
    rw [show X i (fun _ => 0) = fun _ => 0 from pd_constant _ _]
    refine ⟨b _,1,zero_lt_one,fun _ _ _ _ _ _ _ d _ => ?_⟩
    rw [sub_zero,abs_zero]; exact mul_nonneg nn (by positivity)
  intro z g x u y v h d j t
  rw [sub_zero,abs_zero]; exact mul_nonneg nn (by positivity)

theorem Loc1.mul (b : Fraction a) (f : Loc1 D a p F) (g : Loc1 D a q G) :
    Loc1 D a (p+q) (F*G) := by
  refine ⟨f.smooth.mul g.smooth,f.b.mul g.b,?_,f.tick.mul g.tick f.b g.b⟩
  intro i
  have l := (f.dx i).mul (⟨g.b,g.osc b⟩ : Loc0 D a q G)
  have r := (⟨f.b,f.osc b⟩ : Loc0 D a p F).mul (g.dx i)
  rw [show p-1+q=p+q-1 by ring] at l
  rw [show p+(q-1)=p+q-1 by ring] at r
  exact (l.add r).congr (f.smooth.pmul g.smooth _).symm

theorem loc_sum {ι : Type} [Fintype ι] {A : ι → Scalar}
    (f : ∀ i, Loc1 D a q (A i)) : Loc1 D a q (fun z => ∑ i, A i z) := by
  suffices ∀ s : Finset ι, Loc1 D a q (fun z => ∑ i ∈ s, A i z) from this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Loc1.zero (D:=D) (a:=a) (q:=q))
  | @insert i s v ih =>
    simp only [Finset.sum_insert v]
    exact (f i).add ih

end Ricci5.Kummer.AxisChart
