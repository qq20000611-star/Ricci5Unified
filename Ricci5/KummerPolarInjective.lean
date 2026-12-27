import Ricci5.KummerPolarPhaseBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Injectivity of the regular Euler rectangle. The radial variable comes from the fibre norm and the polar variable from the affine slope. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


open Real MeasureTheory

def radiiCell (a S : ℝ) := {r : ℝ | a < r ∧ r^4-a^4 < S^2}
def polarCell (a S : ℝ) : Set Space4 := {x | x 0 ∈ radiiCell a S ∧
  x 1 ∈ Ioo 0 π ∧ x 2 ∈ turns ∧ x 3 ∈ turns}

theorem polarCell_meas (a S : ℝ) : MeasurableSet (polarCell a S) := by
  have h : MeasurableSet (radiiCell a S) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt (show Measurable (fun r : ℝ => r^4-a^4) by fun_prop) measurable_const)
  exact (h.preimage (measurable_pi_apply 0)).inter
    ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter
      ((measurableSet_Ioc.preimage (measurable_pi_apply 2)).inter
        (measurableSet_Ioc.preimage (measurable_pi_apply 3))))

theorem polar_chart {a S : ℝ} {x : Space4} (h : x ∈ polarCell a S) :
    x ∈ EguchiHanson.chart a := ⟨h.1.1,h.2.1⟩

theorem slope_positive {a : ℝ} {x : Space4} (h : x ∈ EguchiHanson.chart a) :
    0 < tan (x 1/2) := by
  rw [tan_eq_sin_div_cos]
  exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith [h.2.1]) (by linarith [h.2.1,h.2.2]))
    (half_cos_pos h)

theorem fibre_positive {a : ℝ} {x : Space4} (ha : 0 < a) (h : x ∈ EguchiHanson.chart a) :
    0 < discRoot a (x 0)*cos (x 1/2)^2 :=
  mul_pos (disc_pos ha h.1) (pow_pos (half_cos_pos h) _)

theorem phase_separate {u v p q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : (u:ℂ)*phase p = (v:ℂ)*phase q) : u = v ∧ phase p = phase q := by
  have e := congrArg norm h
  simp only [norm_mul,phase_norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hu,abs_of_pos hv] at e
  subst v
  exact ⟨rfl,mul_left_cancel₀ (by exact_mod_cast hu.ne' : (u:ℂ) ≠ 0) h⟩

theorem fibre_radius {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a) :
    fibreSquare (eulerPoint a x) = (x 0)^4-a^4 := by
  rw [euler_fibreSquare hx,discRoot,Real.sq_sqrt
    (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hx.1.le 4))]

theorem polar_inj {a : ℝ} (ha : 0 < a) (S : ℝ) : InjOn (eulerPoint a) (polarCell a S) := by
  intro x hx y hy h
  have cx := polar_chart hx
  have cy := polar_chart hy
  have eq := congrArg fibreSquare h
  rw [fibre_radius ha cx,fibre_radius ha cy,sub_left_inj] at eq
  have r : x 0 = y 0 := by
    rcases lt_trichotomy (x 0) (y 0) with h'|h'|h'
    · exact ((pow_lt_pow_left₀ h' (ha.trans cx.1).le (by decide : (4:ℕ) ≠ 0)).ne eq).elim
    · exact h'
    · exact ((pow_lt_pow_left₀ h' (ha.trans cy.1).le (by decide : (4:ℕ) ≠ 0)).ne eq.symm).elim
  obtain ⟨et,ep⟩ := phase_separate (slope_positive cx) (slope_positive cy) (congrArg Prod.fst h)
  have t : x 1/2 = y 1/2 := strictMonoOn_tan.injOn
    ⟨by linarith [cx.2.1,pi_pos],by linarith [cx.2.2]⟩
    ⟨by linarith [cy.2.1,pi_pos],by linarith [cy.2.2]⟩ et
  obtain ⟨n,hn⟩ := (phase_congr_iff _ _).mp ep
  have p := turn_unique hx.2.2.1 hy.2.2.1 (n := -n) (by push_cast; linarith)
  obtain ⟨_,eq'⟩ := phase_separate (fibre_positive ha cx) (fibre_positive ha cy) (congrArg Prod.snd h)
  obtain ⟨m,hm⟩ := (phase_congr_iff _ _).mp eq'
  have q := turn_unique hx.2.2.2 hy.2.2.2 (n := m) (by linarith)
  funext i
  fin_cases i
  · exact r
  · exact (by linarith : x 1 = y 1)
  · exact p
  · exact q


end Ricci5.Kummer.EHBolt
