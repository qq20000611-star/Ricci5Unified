import Ricci5.EguchiHansonBoltLayer
import Ricci5.EguchiHansonBoltDensity

/-! A C¹ lift of the flux in the coordinate s=√(r−a) supplies the
derivatives on the closed normal cylinder. Only agreement in the open
chart is required. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

variable {V W : VField}

def smoothFlux (a : ℝ) (W : VField) (z : Space4) := smoothDensity a z *ᵥ W z

theorem smoothFlux_diff (ha : 0<a) (h : ∀ k, ContDiff ℝ 1 (fun z => W z k)) (p : Fin 4) :
    ContDiff ℝ 1 (fun z => smoothFlux a W z p) := by
  simp only [smoothFlux,Matrix.mulVec,dotProduct]
  exact ContDiff.sum (fun k _ => (smoothDensity_diff ha p k).mul (h k))

set_option maxHeartbeats 850000 in
theorem density_scaled (ha : 0<a) {z : Space4} (hz : 0<z 0) (p i : Fin 4) :
    smoothDensity a z p i=rowScale p (z 0)*densityFrame a (expandPoint a z) p i := by
  have hs := hz.ne'
  have hd := (smoothDisc_pos ha (z 0)).ne'
  fin_cases p <;> fin_cases i <;>
    simp (config:={decide:=true}) [smoothDensity,rowScale,densityFrame,expandPoint,
      discRoot_factored a hz.le,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,
      Matrix.tail_cons] <;> field_simp [hs,hd] <;> ring

def AgreesOnBox (a : ℝ) (V W : VField) :=
  ∀ y∈regularBox a, V (coords y)=W (normalPoint a y)

def positiveTube := Ioi (0:ℝ) ×ˢ OpenAngles

theorem tube_open : IsOpen positiveTube :=
  isOpen_Ioi.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))

theorem flux_scaled (ha : 0<a) (h : AgreesOnBox a V W) {z : Space4}
    (m : (z 0,z 1,z 2,z 3)∈positiveTube) (p : Fin 4) :
    smoothFlux a W z p=rowScale p (z 0)*densitized a V (expandPoint a z) p := by
  have hz : 0<z 0 := m.1
  have ms : (normalR a (z 0),z 1,z 2,z 3)∈regularBox a :=
    ⟨lt_add_of_pos_right _ (sq_pos_of_pos hz),m.2⟩
  have ee : normalPoint a (normalR a (z 0),z 1,z 2,z 3)=z := by
    funext j
    fin_cases j
    · exact normalS_R hz.le
    all_goals rfl
  have e : V (expandPoint a z)=W z := (h _ ms).trans (congrArg W ee)
  simp only [smoothFlux,densitized,Matrix.mulVec,dotProduct,e,density_scaled ha hz,Finset.mul_sum,mul_assoc]

theorem tube_germ (ha : 0<a) (h : AgreesOnBox a V W) {y : EulerShell} (m : y∈regularBox a) (p : Fin 4) :
    (fun z => smoothFlux a W z p)=ᶠ[𝓝 (normalPoint a y)]
      fun z => rowScale p (z 0)*densitized a V (expandPoint a z) p := by
  let f (z : Space4) := (z 0,z 1,z 2,z 3)
  have c : Continuous f := by unfold f; fun_prop
  have e : f (normalPoint a y)∈positiveTube := ⟨normalS_pos m.1,m.2⟩
  filter_upwards [c.continuousAt.eventually (tube_open.mem_nhds e)] with z mz
  exact flux_scaled ha h mz p

end Ricci5.EguchiHanson.AngularForms.FrameJet
