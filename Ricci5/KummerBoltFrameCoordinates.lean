import Ricci5.KummerALEAffineMatch
import Ricci5.KummerSpatialGradient
import Ricci5.EguchiHansonNormalMatrix

/-! # Two smooth lifts of the orthonormal frame in normal polar coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

def den (d : Bool) (x : Space4) : ℝ :=
  if d then Real.sin (x 1/2) else Real.cos (x 1/2)

def angle (d : Bool) (x : Space4) : ℝ := if d then -x 2 else x 2

def point (d : Bool) (x : Space4) : C2 :=
  (↑(den (!d) x/den d x) * phase (-angle d x),
   ↑(x 0 * den d x ^ 2) * phase (x 3 + angle d x))

def horizontal (d : Bool) (r : ℝ) (x v : Space4) : ℂ :=
  (if d then (-1:ℂ) else 1) * (CapMetric.weight (point d x).1:ℂ) *
    phase (-(x 3+angle d x)) * ((v 1:ℂ)-Complex.I*(v 2:ℂ)) / r

def fibre (d : Bool) (r : ℝ) (x v : Space4) : ℂ :=
  2*r * phase (x 3+angle d x) * ((v 0:ℂ)+Complex.I*(v 3:ℂ))

def vector (d : Bool) (r : ℝ) (x v : Space4) : C2 :=
  let p := point d x
  let h := horizontal d r x v
  (h, (fibre d r x v-coefficient p*h)/(CapMetric.weight p.1:ℂ))

theorem fibre_vector [FlatShape] (d : Bool) (r : ℝ) (x v : Space4) :
    vertical (point d x) (vector d r x v) = fibre d r x v := by
  have k : (CapMetric.weight (point d x).1:ℂ) ≠ 0 := by
    exact_mod_cast (weight_pos _).ne'
  dsimp only [vertical,vector]
  field_simp
  ring

theorem point_north (a : ℝ) (x : Space4) :
    point false (ALE.fromEuler a x) = eulerPoint a x := by
  simp [point,eulerPoint,ALE.fromEuler,Real.tan_eq_sin_div_cos,den,angle]

end Ricci5.BoltFrame
