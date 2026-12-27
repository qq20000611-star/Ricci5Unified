import Ricci5.KummerA1Pull

/-! # Regularity through degree three for moving substitutions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {φ : Position} {D D' : Set Y} {a : ℝ} {F : Scalar} {S T R U V L : ℝ} {k : ℕ}


structure Subst (D D' : Set Y) (a : ℝ) (k : ℕ) (φ : Position) : Prop where
  maps : MapsTo (lift φ) D D'
  reg : ∀ i, Reg D a k (part φ i)

theorem Subst.smooth (s : Subst D D' a k φ) : smoothMap D φ :=
  smoothMap_of_parts fun i => (s.reg i).smooth
theorem Subst.lower (s : Subst D D' a k φ) {n : ℕ} (p : n ≤ k) : Subst D D' a n φ :=
  ⟨s.maps,fun i => (s.reg i).lower p⟩
theorem Subst.speed (s : Subst (cyl S T R) D' a 2 φ) : Speed (cyl S T R) φ :=
  AxisChart.speed (cyl_convex _ _ _) s.reg

theorem Reg.compZero (f : Reg D' a 0 F) (p : Fraction a) (s : Subst (cyl S T R) D' a 2 φ) :
    Reg (cyl S T R) a 0 (F ∘ lift φ) :=
  reg0 (f.smooth.compose s.smooth s.maps) (f.c.compose s.maps s.speed p)

theorem Reg.compOne (f : Reg (cyl U V L) a 1 F) (p : Fraction a)
    (s : Subst (cyl S T R) (cyl U V L) a 2 φ) :
    Reg (cyl S T R) a 1 (F ∘ lift φ) := by
  refine reg1 (f.smooth.compose s.smooth s.maps) (f.c.compose s.maps s.speed p)
    (pull_tick f s.maps s.speed p) (fun j => ?_)
  exact (reg_sum (fun i => (((s.reg i).dx j).lower (Nat.zero_le _)).mul
    ((f.dx i).compZero p s))).c.congr (lift_spatial f.smooth s.smooth s.maps j).symm

theorem Reg.compTwo (f : Reg (cyl U V L) a 2 F) (p : Fraction a)
    (s : Subst (cyl S T R) (cyl U V L) a 2 φ) :
    Reg (cyl S T R) a 2 (F ∘ lift φ) := by
  apply of_next p (f.smooth.compose s.smooth s.maps) (f.b.compose s.maps)
  · intro j
    exact (reg_sum (fun i => ((s.reg i).dx j).mul
      ((f.dx i).compOne p s))).congr (lift_spatial f.smooth s.smooth s.maps j).symm
  exact ((f.dt.compZero p s).add (reg_sum (fun i => (s.reg i).dt.mul
    (((f.dx i).lower (Nat.zero_le _)).compZero p s)))).congr
      (lift_time f.smooth s.smooth s.maps).symm

theorem Reg.compThree (f : Reg (cyl U V L) a 3 F) (p : Fraction a)
    (s : Subst (cyl S T R) (cyl U V L) a 3 φ) :
    Reg (cyl S T R) a 3 (F ∘ lift φ) := by
  have r := s.lower (show 2 ≤ 3 by decide)
  apply of_next p (f.smooth.compose s.smooth s.maps) (f.b.compose s.maps)
  · intro j
    exact (reg_sum (fun i => ((s.reg i).dx j).mul
      ((f.dx i).compTwo p r))).congr (lift_spatial f.smooth s.smooth s.maps j).symm
  exact ((f.dt.compOne p r).add (reg_sum (fun i => (s.reg i).dt.mul
    (((f.dx i).lower (by decide : 1 ≤ 2)).compOne p r)))).congr
      (lift_time f.smooth s.smooth s.maps).symm

end Ricci5.Kummer.AxisChart
