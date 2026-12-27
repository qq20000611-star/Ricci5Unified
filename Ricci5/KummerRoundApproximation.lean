import Ricci5.KummerRoundProjectedBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Only unweighted L¹ accuracy of the primitive is needed once the derivative moments match. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1500000


def discrepancy (u v : Form) (z : Angle) :=
  |u 0 z - v 0 z| + |u 1 z - v 1 z| + |u 2 z - v 2 z|

def projectionApproximation (u : Form) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (s : Finset ι) (w : ι → Wave),
    SeriesOK s w ∧ derivativeProjection s w u ∧ integral (discrepancy u (form s w)) ≤ ε

theorem wedge_error {u : Form} (reg : Regular u) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Form, (∀ j, ContinuousOn (v j) box) →
      |integral (wedge u) - integral (dot v (exterior u))| ≤ C * integral (discrepancy u v) := by
  obtain ⟨c₀,h₀⟩ := compact_box.exists_bound_of_continuousOn (reg.cext 0)
  obtain ⟨c₁,h₁⟩ := compact_box.exists_bound_of_continuousOn (reg.cext 1)
  obtain ⟨c₂,h₂⟩ := compact_box.exists_bound_of_continuousOn (reg.cext 2)
  let C := |c₀| + |c₁| + |c₂| + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro v hv
  have hi := (cont_dot reg.cont reg.cext).integrableOn_compact (μ:=volume) compact_box
  have hj := (cont_dot hv reg.cext).integrableOn_compact (μ:=volume) compact_box
  have ck (i) := ((reg.cont i).sub (hv i)).abs
  have hk : ContinuousOn (discrepancy u v) box := ((ck 0).add (ck 1)).add (ck 2)
  unfold integral wedge
  rw [←integral_sub hi hj,←integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply setIntegral_mono_on (hi.sub hj).abs ((hk.integrableOn_compact compact_box).const_mul _)
    measurable_box
  intro z hz
  have bd (i : Fin 3) : |exterior u i z| ≤ C := by
    have a := h₀ z hz
    have b := h₁ z hz
    have c := h₂ z hz
    rw [Real.norm_eq_abs] at a b c
    unfold C
    fin_cases i <;> simp <;> linarith [le_abs_self c₀,le_abs_self c₁,le_abs_self c₂,
      abs_nonneg c₀,abs_nonneg c₁,abs_nonneg c₂]
  let d := fun i => (u i z-v i z)*exterior u i z
  have term (i) : |d i| ≤ C * |u i z-v i z| := by
    unfold d
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (bd i) (abs_nonneg _)
  have eq : dot u (exterior u) z - dot v (exterior u) z = d 0 + d 1 + d 2 := by
    unfold dot d; ring
  rw [Pi.sub_apply,eq,discrepancy,mul_add,mul_add]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (term 0) (term 1))) (term 2))

theorem projected_helicity {u : Form} (reg : Regular u) (hi : IntegrableOn (density u) box)
    (approx : projectionApproximation u) :
    |integral (wedge u)| ≤ integral (density u) := by
  obtain ⟨C,hc,err⟩ := wedge_error reg
  by_contra! gt
  let δ := |integral (wedge u)| - integral (density u)
  have hp : 0 < δ := sub_pos.mpr gt
  obtain ⟨ι,s,w,ok,proj,small⟩ := approx (δ/2/C) (by positivity)
  have bound := (err _ (form_cont s w)).trans (mul_le_mul_of_nonneg_left small hc.le)
  rw [mul_div_cancel₀ _ hc.ne'] at bound
  have e := mixed_bound s w ok reg hi proj
  have ab := abs_sub_abs_le_abs_sub (integral (wedge u)) (integral (dot (form s w) (exterior u)))
  unfold δ at bound
  linarith only [gt,bound,e,ab]


end Ricci5.EguchiHanson.Link.Mode
