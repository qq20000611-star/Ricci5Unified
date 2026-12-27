import Ricci5.KummerRelabelLinear

/-! # Inverse metric and symmetric two-jet under linear transport -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g r : Jet V} {h s : Jet X} {A : X ≃L[ℝ] V} {b : Sharp V} {d : Sharp X}
  {ι : Type*} [Fintype ι]

def dual (A : X ≃L[ℝ] V) (l : Dual X) : Dual V := l.comp A.symm.toContinuousLinearMap

def sharp (A : X ≃L[ℝ] V) (b : Sharp V) : Sharp X :=
  bundle (fun l => A.symm (b (dual A l)))
    (by intro l k; simp [dual,ContinuousLinearMap.add_comp])
    (by intro r l; simp [dual,ContinuousLinearMap.smul_comp])

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ X] in
theorem symmetry (p : Carries A g h) (m : g.Sym) : h.Sym where
  base x y := by rw [p.base,m.base,←p.base]
  first i x y := by rw [p.first,m.first,←p.first]
  second i j x y := by rw [p.second,m.second,←p.second]
  commute i j := by ext x y; rw [p.second,m.commute,p.second]

omit [FiniteDimensional ℝ V] in
theorem sharp_apply (A : X ≃L[ℝ] V) (b : Sharp V) (l : Dual X) :
    sharp A b l = A.symm (b (dual A l)) := rfl

omit [FiniteDimensional ℝ V] in
theorem metric (p : Carries A g h) (m : g.Metric b) : h.Metric (sharp A b) where
  toSym := symmetry p m.toSym
  positive x k := by rw [p.base]; exact m.positive _ (by simpa using k)
  right l := by
    ext x
    rw [p.base,sharp_apply,A.apply_symm_apply,m.right]
    change l (A.symm (A x)) = _
    rw [A.symm_apply_apply]
  left x := by
    have e : dual A (h.val x) = g.val (A x) := by
      ext y
      change h.val x (A.symm y) = _
      rw [p.base,A.apply_symm_apply]
    rw [sharp_apply,e,m.left,A.symm_apply_apply]

end Ricci5.Relabel
