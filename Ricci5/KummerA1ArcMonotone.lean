import Ricci5.KummerA1AxisIntegral
import Ricci5.KummerA1Root

/-! # Strict monotonicity and a uniform inner interval for axis arclength -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


theorem arc_increases (f : Smooth (cyl S T R) q) (p : Positive (cyl S T R) q)
    (h : t ∈ Ioo S T) :
    StrictMonoOn (fun s => prim q (pin t s)) (Ioo (-R) R) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (f.prim.pinCont h)
  intro r j
  have e := pin_in h (abs_lt.mpr (show r ∈ Ioo (-R) R from interior_subset j))
  rw [(f.prim.pinDeriv e).deriv,f.prim_x e,Function.comp_apply,pin_axis]
  exact p.pos e

theorem mean_lower (f : Smooth (cyl S T R) q) (b₀ : ∀ y ∈ cyl S T R, b ≤ q y)
    (j : z ∈ cyl S T R) : b ≤ meanAxis q z := by
  have k : IntegrableOn (fun _ => b) unitSeg volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc continuousOn_const
  have r := setIntegral_mono_on k (f.run.integrable isCompact_Icc j) measurableSet_Icc
    (fun _ e => b₀ _ (run_in j e))
  rw [setIntegral_const,unitSeg,Measure.real,Real.volume_Icc] at r
  simpa [meanAxis,unitSeg] using r

theorem arc_unique (f : Smooth (cyl S T R) q) (p : Positive (cyl S T R) q)
    (h : t ∈ Ioo S T) (u : |b| < R) (v : |c| < R)
    (j : prim q (pin t b) = prim q (pin t c)) : b = c :=
  (arc_increases f p h).injOn (abs_lt.mp u) (abs_lt.mp v) j

theorem arc_solve (f : Smooth (cyl S T R) q) (v : 0 < R)
    (b₀ : ∀ y ∈ cyl S T R, b ≤ q y) (j : z ∈ cyl S T (R/2*b)) :
    ∃ c, |c| < R ∧ prim q (pin z.1 c) = sp 0 z := by
  let r := R/2
  have w : 0 < r := half_pos v
  have h : r < R := half_lt_self v
  have e : |r| < R := by rwa [abs_of_pos w]
  have n : |(-r)| < R := by rwa [abs_neg]
  have u : Icc (-r) r ⊆ Ioo (-R) R := fun _ g => ⟨by linarith [g.1],g.2.trans_lt h⟩
  have a₁ := mean_lower f b₀ (pin_in j.1 n)
  have a₂ := mean_lower f b₀ (pin_in j.1 e)
  have d : |sp 0 z| < r*b := sp_lt j 0
  have a₃ : sp 0 z ∈ Icc (prim q (pin z.1 (-r))) (prim q (pin z.1 r)) := by
    simp only [mem_Icc,prim,Pi.mul_apply,pin_sp]
    constructor
    · nlinarith [(abs_lt.mp d).1]
    · nlinarith [(abs_lt.mp d).2]
  obtain ⟨c,hc,g⟩ := intermediate_value_Icc (neg_le_self w.le)
    ((f.prim.pinCont j.1).mono u) a₃
  exact ⟨c,abs_lt.mpr (u hc),g⟩

end Ricci5.Kummer.AxisChart
