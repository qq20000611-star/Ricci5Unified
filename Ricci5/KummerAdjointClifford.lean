import Ricci5.KummerSymplecticRatio

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

theorem wedgeBracket_add (A B : Two) :
    wedgeBracket (A+B) = wedgeBracket A + wedgeBracket B := by
  ext x y
  simp only [LinearMap.add_apply,wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
  ring

theorem ratio_sum (A B C : Two) (h : formPf A ≠ 0) (x : ChartDual) :
    symRatio A (B+C) h x = symRatio A B h x + symRatio A C h x := by
  simp [symRatio,wedgeBracket_add]

theorem ratio_mixed (A B C : Two) (h : formPf A ≠ 0) (x : ChartDual) :
    let T := symRatio A B h
    let U := symRatio A C h
    T (U x) + U (T x) = (formPfCross A B / formPf A) • U x +
      (formPfCross A C / formPf A) • T x - (formPfCross B C / formPf A) • x := by
  intro T U
  have lin : formPfCross A (B+C) = formPfCross A B + formPfCross A C := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
    ring
  have add : formPf (B+C) = formPfCross B C + formPf B + formPf C := by
    unfold formPfCross; ring
  have p := symRatio_square A (B+C) h x
  simp only [ratio_sum,map_add,symRatio_square,lin,add,add_div,add_smul,smul_add] at p
  unfold T U
  linear_combination (norm := abel) p

structure RatioRelations (T U : Module.End ℝ ChartDual) (a b c d e : ℝ) : Prop where
  tt : ∀ x, T (T x) = a • T x - d • x
  uu : ∀ x, U (U x) = b • U x - e • x
  mix : ∀ x, T (U x) + U (T x) = a • U x + b • T x - c • x

def ratioDisc (a b c d e : ℝ) := 4*d*e - a^2*e - b^2*d - c^2 + a*b*c
def ratioNorm (a b c d e : ℝ) :=
  let z := 1-d-e
  z^2 + z*(a^2+b^2) + a^2*d + b^2*e + a*b*c

variable {T U : Module.End ℝ ChartDual} {a b c d e : ℝ}

def ratioCom (T U : Module.End ℝ ChartDual) (x : ChartDual) := T (U x) - U (T x)
def ratioAux (T U : Module.End ℝ ChartDual) (a b d e : ℝ) (x : ChartDual) :=
  (1-d-e) • x + a • T x + b • U x

theorem com_T (r : RatioRelations T U a b c d e) (x : ChartDual) :
    ratioCom T U (T x) = a • ratioCom T U x - T (ratioCom T U x) := by
  simp only [ratioCom,map_sub,r.tt,map_smul]
  module

theorem com_U (r : RatioRelations T U a b c d e) (x : ChartDual) :
    ratioCom T U (U x) = b • ratioCom T U x - U (ratioCom T U x) := by
  simp only [ratioCom,map_sub,r.uu,map_smul]
  module

theorem com_square (r : RatioRelations T U a b c d e) (x : ChartDual) :
    ratioCom T U (ratioCom T U x) = -(ratioDisc a b c d e) • x := by
  have m (y) : U (T y) = a • U y + b • T y - c • y - T (U y) := by
    rw [←r.mix]; abel
  simp only [ratioCom,map_sub,m,map_smul,map_add,r.tt,r.uu,ratioDisc]
  module

theorem aux_square (r : RatioRelations T U a b c d e) (x : ChartDual) :
    ratioAux T U a b d e (ratioAux T U a b d e x) =
      (2*(1-d-e)+a^2+b^2) • ratioAux T U a b d e x - ratioNorm a b c d e • x := by
  have m (y) : U (T y) = a • U y + b • T y - c • y - T (U y) := by
    rw [←r.mix]; abel
  simp only [ratioAux,map_sub,m,map_smul,map_add,r.tt,r.uu,ratioNorm]
  module

theorem com_aux (r : RatioRelations T U a b c d e) (x : ChartDual) :
    ratioCom T U (ratioAux T U a b d e x) =
      (2*(1-d-e)+a^2+b^2) • ratioCom T U x - ratioAux T U a b d e (ratioCom T U x) := by
  have add (x y) : ratioCom T U (x+y) = ratioCom T U x + ratioCom T U y := by
    simp only [ratioCom,map_add]; abel
  have sc (t : ℝ) (x) : ratioCom T U (t • x) = t • ratioCom T U x := by
    simp only [ratioCom,map_smul,smul_sub]
  simp only [ratioAux,add,sc,com_T r,com_U r]
  module
end Ricci5.Kummer.Forms.IndependentMarking
