import Ricci5.EguchiHansonBoltWeight

/-! A continuous extension of the scaled derivative to the compact
normal cylinder suffices for integrability in the original coordinates. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

def tube (S : ℝ) := Icc (0:ℝ) S ×ˢ Link.box
def normalPoint (a : ℝ) (y : EulerShell) : Space4 := coords (normalS a y.1,y.2)
def expandPoint (a : ℝ) (z : Space4) : Space4 := ![normalR a (z 0),z 1,z 2,z 3]

theorem normal_cont (a : ℝ) : Continuous (normalPoint a) := by
  exact coords_cont.comp (((continuous_fst.sub continuous_const).sqrt).prodMk continuous_snd)

theorem layer_mem {y : EulerShell} (m : y∈boltLayer a S) (s : 0<S) :
    (normalS a y.1,y.2)∈tube S := by
  have h := normalR_S m.1.1.le
  have e : y.1<normalR a S := m.1.2
  have l := normalS_pos m.1.1
  unfold normalR at h e
  exact ⟨⟨l.le,by nlinarith⟩,Ioo_subset_Icc_self m.2.1,Ioo_subset_Icc_self m.2.2.1,
    Ioo_subset_Icc_self m.2.2.2⟩

theorem normal_inverse {y : EulerShell} (m : a<y.1) : expandPoint a (normalPoint a y)=coords y := by
  funext k
  fin_cases k
  · exact normalR_S m.le
  all_goals rfl

theorem layer_bound {D : EulerShell → ℝ} {L : Space4 → ℝ} (s : 0<S)
    (c : ContinuousOn (fun y => L (coords y)) (tube S))
    (e : ∀ y∈boltLayer a S, L (normalPoint a y)=2*normalS a y.1*D y) :
    IntegrableOn D (boltLayer a S) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod Link.compact_box).exists_bound_of_continuousOn c
  have ms : MeasurableSet (boltLayer a S) := (isOpen_Ioo.prod
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))).measurableSet
  have same (y) (m : y∈boltLayer a S) : D y=normalWeight a y.1*L (normalPoint a y) := by
    rw [e _ m,normalWeight,inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) (normalS_pos m.1.1).ne')]
  have con : ContinuousOn (fun y : EulerShell => L (normalPoint a y)) (boltLayer a S) :=
    c.comp (((continuous_fst.sub continuous_const).sqrt).prodMk continuous_snd).continuousOn
      (fun _ m => layer_mem m s)
  have w : ContinuousOn (fun y : EulerShell => normalWeight a y.1) (boltLayer a S) := by
    intro y m
    have z := normalS_pos m.1.1
    exact ((continuous_const.mul (continuous_fst.sub (continuous_const (y:=a))).sqrt).continuousAt.inv₀
      (mul_ne_zero (by norm_num : (2:ℝ)≠0) z.ne')).continuousWithinAt
  have d : ContinuousOn D (boltLayer a S) := (w.mul con).congr same
  apply ((layer_integrable a s).integrable.mul_const K).mono' (d.aestronglyMeasurable ms)
  filter_upwards [ae_restrict_mem ms] with y m
  rw [same _ m,norm_mul,Real.norm_eq_abs,abs_of_pos
    (show 0<normalWeight a y.1 from inv_pos.mpr (mul_pos (by norm_num) (normalS_pos m.1.1)))]
  exact mul_le_mul_of_nonneg_left (hK _ (layer_mem m s)) (by unfold normalWeight normalS; positivity)

end Ricci5.EguchiHanson.AngularForms.FrameJet
