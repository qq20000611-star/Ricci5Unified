import Ricci5.EguchiHansonBoltWeight

/-! For r=a+s², D=√(r⁴−a⁴)=s d(s) on s≥0. The radial vector
density is unchanged under this substitution. Multiplication of the
three angular rows by 2s removes the only remaining denominator s. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

def smoothDisc (a s : ℝ) :=
  Real.sqrt ((normalR a s+a)*((normalR a s)^2+a^2))

theorem smoothDisc_argument (ha : 0<a) (s : ℝ) :
    0<(normalR a s+a)*((normalR a s)^2+a^2) := by unfold normalR; positivity

theorem smoothDisc_pos (ha : 0<a) (s : ℝ) : 0<smoothDisc a s :=
  Real.sqrt_pos.mpr (smoothDisc_argument ha s)

theorem smoothDisc_diff (ha : 0<a) : ContDiff ℝ 1 (smoothDisc a) := by
  unfold smoothDisc
  exact ContDiff.sqrt (by unfold normalR; fun_prop) (fun s => (smoothDisc_argument ha s).ne')

theorem discRoot_factored (a : ℝ) {s : ℝ} (hs : 0≤s) :
    discRoot a (normalR a s)=s*smoothDisc a s := by
  have e : (normalR a s)^4-a^4=s^2*((normalR a s+a)*((normalR a s)^2+a^2)) := by
    unfold normalR
    ring
  rw [discRoot,e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]
  rfl

def rowScale (i : Fin 4) (s : ℝ) := if i=0 then 1 else 2*s
def smoothDensity (a : ℝ) (z : Space4) : Mat4 :=
  let r := normalR a (z 0)
  let d := smoothDisc a (z 0)
  let t := Real.sin (z 1)
  let c := Real.cos (z 1)
  let u := Real.cos (z 3)
  let v := Real.sin (z 3)
  let f := 2*z 0
  !![r*(z 0*d)*t/8,0,0,0;
     0,f*(r^2*t*u/4),f*(-(r^2*t*v/4)),0;
     0,f*(r^2*v/4),f*(r^2*u/4),0;
     0,f*(-(r^2*c*v/4)),f*(-(r^2*c*u/4)),r^4*t/(2*d)]

set_option maxHeartbeats 800000 in
theorem smoothDensity_diff (ha : 0<a) (i j : Fin 4) :
    ContDiff ℝ 1 (fun z => smoothDensity a z i j) := by
  have d : ContDiff ℝ 1 (fun z : Space4 => smoothDisc a (z 0)) :=
    (smoothDisc_diff ha).comp (contDiff_apply ℝ ℝ 0)
  have r : ContDiff ℝ 1 (fun z : Space4 => normalR a (z 0)) := by unfold normalR; fun_prop
  fin_cases i <;> fin_cases j <;> simp [smoothDensity]
    <;> fun_prop (disch:=intro z; exact (mul_pos (by norm_num) (smoothDisc_pos ha (z 0))).ne')

end Ricci5.EguchiHanson.AngularForms.FrameJet
