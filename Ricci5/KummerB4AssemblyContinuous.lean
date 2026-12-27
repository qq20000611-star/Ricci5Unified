import Ricci5.KummerB4SmoothCoordinate

/-! # Continuous dependence on the locally averaged path -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


namespace Coefficient
abbrev Args (X P : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P]
    [NormedSpace ℝ P] := Coefficient X P × Low P × High P × Raw (Space X)

variable {Y : Type*} [TopologicalSpace Y]
  {b : Y → Coefficient X P} {l : Y → Low P} {q : Y → High P} {g : Y → Raw (Space X)}
  (a : Frame (Space X) ι)

universe u₁ u₂ u₃ u₄
private theorem compose₄ {E : Type u₁} {F : Type u₂} {G : Type u₃} {H : Type u₄} {R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup R] [NormedSpace ℝ R] (T : E → F → G → H → R)
    (h : ∀ {U : Type (max u₁ u₂ u₃ u₄)} [NormedAddCommGroup U] [NormedSpace ℝ U] {e : U → E} {f : U → F}
      {g : U → G} {k : U → H}, ContDiff ℝ 1 e → ContDiff ℝ 1 f → ContDiff ℝ 1 g →
       ContDiff ℝ 1 k → ContDiff ℝ 1 (fun x => T (e x) (f x) (g x) (k x)))
    {i : Y → E} {j : Y → F} {k : Y → G} {l : Y → H}
    (a : Continuous i) (b : Continuous j) (c : Continuous k) (d : Continuous l) :
    Continuous (fun z => T (i z) (j z) (k z) (l z)) := by
  have w : ContDiff ℝ 1 (fun p : E × F × G × H => T p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    h contDiff_fst (by fun_prop) (by fun_prop) (by fun_prop)
  exact w.continuous.comp (a.prodMk (b.prodMk (c.prodMk d)))

theorem all_cont (e : Continuous b) (t : Continuous l) (v : Continuous q) (m : Continuous g) :
    Continuous (fun z => (b z).raw (l z) (q z) (g z)) :=
  compose₄ raw (fun h₁ h₂ h₃ h₄ => smooth_Coefficient_raw h₁ h₂ h₃ h₄) e t v m

theorem values_cont (e : Continuous b) (t : Continuous l) (m : Continuous g) :
    Continuous (fun z => (b z).values (l z) (g z) a) :=
  (Raw.smooth a).continuous.comp (all_cont e t (q:=fun _ => 0) continuous_const m)

theorem coord_cont (e : Continuous b) (t : Continuous l) (m : Continuous g)
    (x y : Space X) : Continuous (fun z => (b z).coord (l z) (g z) a x y) :=
  compose₄ (fun w z (_ : ℝ) T => coord w z T a x y)
    (fun h₁ h₂ _ h₃ => smooth_Coefficient_coord a h₁ h₂ h₃ contDiff_const contDiff_const)
    e t (i:=b) (k:=fun _ => 0) continuous_const m
end Coefficient
end Weak

end Ricci5.Kummer.Residual
