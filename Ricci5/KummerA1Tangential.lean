import Ricci5.KummerA1SecondNorm

/-! # Preservation of axial vanishing and the odd second jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Vanish.tangent {d : Dir} (v : Vanish (cyl S T R) F)
    (f : Smooth (cyl S T R) F) (u : d=some 0 ∨ d=none) :
    Vanish (cyl S T R) (pd d F) := by
  intro z e
  have b : EqOn (F ∘ axis) (fun _ => 0) (cyl S T R) := fun _ m => v _ m
  rw [tangent_pd u f b e,pd_constant]

theorem Flat.tangent {d : Dir} (v : Flat (cyl S T R) F)
    (f : Smooth (cyl S T R) F) (u : d=some 0 ∨ d=none) :
    Flat (cyl S T R) (pd d F) := by
  refine ⟨v.val.tangent f u,fun i z e => ?_⟩
  exact (f.swap _ _ (axis_in e)).trans ((v.grad i).tangent (f.partial _) u z e)

theorem Flat.odd_jet (v : Flat (cyl S T R) F) (f : Smooth (cyl S T R) F)
    (h : HasParity (cyl S T R) (-1) F) (e : degree w = 2) :
    Vanish (cyl S T R) (jet F w) := by
  rcases pair_of_degree e with rfl|⟨i,j,rfl⟩
  · exact v.val.tangent f (Or.inr rfl)
  by_cases b : j=0
  · subst j
    exact (v.tangent f (Or.inl rfl)).grad i
  by_cases c : i=0
  · subst i
    exact (v.grad j).tangent (f.partial _) (Or.inl rfl)
  have l := (h.dx f j).dx (f.partial _) i
  rw [sign_ne_zero b,sign_ne_zero c,neg_mul_neg,one_mul,mul_one] at l
  exact fun _ m => l.zero m

theorem Flat.odd (v : Flat (cyl S T R) F) (p : Fraction a)
    (f : Reg (cyl S T R) a 2 F) (h : HasParity (cyl S T R) (-1) F) :
    Scales (cyl S T R) a 2 (2+a) F :=
  v.improved p f (fun _ e => v.odd_jet f.smooth h e)

end Ricci5.Kummer.AxisChart
