import Ricci5.KummerCylinderReplace
import Ricci5.KummerLensEnvelope

/-! # Transport the solution and its forcing in the same coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

variable {S : ℝ} {w : Y} {u : I → ℝ} {s : ℝ}

def Good (l : Filter I) (T α : ℝ) (z : Y) (b : Bool) (f : I → Field) :=
  if b then Decays l T α f z else JetBound l T α f z

namespace Good

theorem congr (a : Good l T α z b f) (d : ∀ᶠ y in joint l T z, f y.1 y.2 = g y.1 y.2) :
    Good l T α z b g := by
  cases b
  · exact JetBound.congr a d
  exact Decays.congr a d

theorem mul (a : Good l T α z b f) (d : JetBound l T α g z) (k : Fraction α) (e : 0 < T) :
    Good l T α z b (fun i y => g i y * f i y) := by
  cases b
  · exact d.mul a e k
  exact Decays.mul a (d.lower.value.drop k.pos k.lt.le)

theorem factor (a : Good l T α z b f) (d : Tendsto u l (𝓝 s)) (k : Fraction α) (e : 0 < T) :
    Good l T α z b (fun i y => u i * f i y) :=
  a.mul (Lens.factors k d T z) k e

theorem total {J : Type*} [Fintype J] {v : J → I → Field}
    (e : 0 < T) (h : ∀ j, Good l T α z b (v j)) :
    Good l T α z b (fun n y => ∑ j, v j n y) := by
  cases b
  · exact JetBound.total (u:=v) e h
  exact Decays.total (u:=v) h

theorem pull {m : I → Lens.Map} (a : Good l S α w b f)
    (h : Lens.Strong l T S α m z w) (k : Fraction α) (e : 0 < T) :
    Good l T α z b (Lens.via m f) := by
  cases b
  · exact h.jet a k e
  exact h.decay a

end Good

def factor (b : Bool) (r : ℝ) := if b then r^2 else 1

theorem factor_div (b : Bool) (r s : ℝ) :
    factor b (r/s) = factor b r / factor b s := by cases b <;> simp [factor,div_pow]

theorem factor_mul (b : Bool) (r s : ℝ) :
    factor b (r*s) = factor b r * factor b s := by cases b <;> simp [factor,mul_pow]

theorem factor_pos (b : Bool) (h : 0 < r) : 0 < factor b r := by
  cases b
  · exact one_pos
  exact sq_pos_of_pos h

@[fun_prop] theorem factor_cont (b : Bool) : Continuous (factor b) := by
  cases b
  · exact continuous_const
  exact continuous_id.pow 2

end Ricci5.Optics
