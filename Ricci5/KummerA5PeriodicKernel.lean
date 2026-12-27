import Ricci5.KummerA5Images
import Ricci5.KummerA5SourceTime

/-! # The exact periodic heat-kernel integral for every absolutely summable jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def periodSource (p : Params) (f : Fn) (u : Point) (j : ℕ) : Fn :=
  fun v => iteratedDeriv j (periodicKernel p (u.1-v.1)) (u.2-v.2) * f v
def periodJet (p : Params) (f : Fn) (u : Point) (j : ℕ) :=
  ∫ v in turn (prior p u), periodSource p f u j v

theorem kernel_periodic (p : Params) (h : ℝ) (j : ℕ) : Function.Periodic (kernelJet p h j) period := by
  intro x
  let y := fun k : ℤ => imageTerm p h j k (x+period)
  have l (k : ℤ) : y (k+1) = imageTerm p h j k x := by
    simp only [y,imageTerm,add_smul,one_smul,add_sub_add_right_eq_sub]
  exact ((Equiv.addRight 1).tsum_eq y).symm.trans (tsum_congr l)

theorem periodicKernel_apply (p : Params) (h x : ℝ) :
    periodicKernel p h x = ∑' k : ℤ, gaussian p.a h (x-k • period) := by
  simp only [periodicKernel,kernelJet,imageTerm,iteratedDeriv_zero]

theorem periodicKernel_pos (p : Params) {h : ℝ} (d : 0 < h) (x : ℝ) :
    0 < periodicKernel p h x := by
  have l (k : ℤ) : 0 < imageTerm p h 0 k x := by
    rw [imageTerm,iteratedDeriv_zero]
    exact gaussian_pos p d _
  exact (image_sum p d 0 x).tsum_pos (fun k => (l k).le) 0 (l _)

variable {p : Params} {u : Point} {j : ℕ} {f : Fn}

theorem period_source_eq (a : periodic p f) (e : u ∈ p.strip) (j : ℕ) :
    EqOn (fold (lineSource p f u j)) (periodSource p f u j) (turn (prior p u)) := by
  intro v h
  have l : v.1 ∈ p.I := ⟨h.1.1,h.1.2.le.trans e.2⟩
  have d := sub_pos.mpr h.1.2
  rw [fold,periodSource,kernel_derivatives _ d,kernelJet,←tsum_mul_right]
  apply tsum_congr
  intro k
  have w : f (v+offset k) = f v := by
    change f (v.1+0,v.2+k • period) = f v
    rw [add_zero]
    exact (a _ l).zsmul k _
  rw [lineSource,w]
  simp only [offset,Prod.fst_add,add_zero,Prod.snd_add,←sub_sub,imageTerm]

theorem AbsoluteJet.period_integral (a : AbsoluteJet p f u j) (e : periodic p f) :
    IntegrableOn (periodSource p f u j) (turn (prior p u)) ∧ flow p f j u = periodJet p f u j := by
  have m : MeasurableSet (prior p u) := measurableSet_Ico
  obtain ⟨i,v⟩ := folded_integral m a.source.1
  have h := period_source_eq e a.mem j
  exact ⟨i.congr_fun h (turn_meas m),a.source.2.trans
    (v.trans (setIntegral_congr_fun (turn_meas m) h))⟩

theorem AbsoluteJet.iterated (a : AbsoluteJet p f u j) (e : periodic p f) :
    flow p f j u = ∫ s in Ico p.t₀ u.1, ∫ x in Ico (-Real.pi) Real.pi,
      iteratedDeriv j (periodicKernel p (u.1-s)) (u.2-x) * f (s,x) := by
  obtain ⟨i,w⟩ := a.period_integral e
  rw [IntegrableOn,turn,Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict] at i
  rw [w,periodJet,turn,Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict,integral_prod _ i]
  rfl

end Ricci5.Kummer.Terminal
