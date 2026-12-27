import Ricci5.KummerLinkTorus

/-! A real basis with one representative of each opposite pair and orthogonal phases at repeated nonzero frequencies. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


def phaseOf (w : Wave) (r : Bool) :=
  if w.m = 0 ∧ w.n = 0 then 0 else if r then w.phase-π/2 else w.phase
def trig (w : Wave) (r : Bool) := waveCos w.m w.n (phaseOf w r)
def Separate (w v : Wave) : Prop :=
  (w.m + v.m ≠ 0 ∨ w.n + v.n ≠ 0) ∧
  (w.m = v.m → w.n = v.n → cos (w.phase - v.phase) = 0)

theorem trig_cont (w : Wave) (r : Bool) : Continuous (trig w r) := by
  unfold trig waveCos ang
  fun_prop

theorem trig_diag (w : Wave) (r : Bool) :
    (∫ y in square, trig w r y * trig w r y) = weight w := by
  have h := cos_pair w.m w.n w.m w.n (phaseOf w r) (phaseOf w r)
  unfold trig weight
  by_cases z : w.m = 0 ∧ w.n = 0
  · simp [phaseOf, z] at h ⊢
    linarith
  · have e : ¬(w.m+w.m = 0 ∧ w.n+w.n = 0) := by omega
    simp only [sub_self, and_self, ite_true, cos_zero, mul_one, ite_eq_right e, add_zero] at h
    rw [ite_eq_right z]
    linarith

theorem trig_off (w v : Wave) (r : Bool) (hs : Separate w v) :
    (∫ y in square, trig w r y * trig v r y) = 0 := by
  have h := cos_pair w.m w.n v.m v.n (phaseOf w r) (phaseOf v r)
  have he : ¬(w.m+v.m = 0 ∧ w.n+v.n = 0) := by have := hs.1; omega
  rw [ite_eq_right he, add_zero] at h
  unfold trig
  split at h
  · rename_i hmn
    have hm := sub_eq_zero.mp hmn.1
    have hn := sub_eq_zero.mp hmn.2
    have z : ¬ (w.m = 0 ∧ w.n = 0) := by omega
    have z' : ¬ (v.m = 0 ∧ v.n = 0) := by omega
    have e : phaseOf w r - phaseOf v r = w.phase-v.phase := by
      unfold phaseOf
      rw [ite_eq_right z, ite_eq_right z']
      cases r <;> simp
    rw [e, hs.2 hm hn] at h
    linarith
  · linarith

variable {ι : Type*} (s : Finset ι) (w : ι → Wave)
def SeriesOK := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Separate (w i) (w j)
def synth (r : Bool) (a : ι → ℝ) (y : Tor) := ∑ i ∈ s, a i * trig (w i) r y

theorem synth_cont (r : Bool) (a : ι → ℝ) : Continuous (synth s w r a) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (trig_cont (w i) r))

theorem diagonal (hs : SeriesOK s w) (r : Bool) (a b : ι → ℝ) :
    (∫ y in square, synth s w r a y * synth s w r b y) =
      ∑ i ∈ s, weight (w i) * (a i * b i) := by
  classical
  have hi (i j : ι) : IntegrableOn
      (fun y => a i * trig (w i) r y * (b j * trig (w j) r y)) square :=
    ((continuous_const.mul (trig_cont _ _)).mul
      (continuous_const.mul (trig_cont _ _))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  unfold synth
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl ?_
  intro i hI
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  have term (j : ι) :
      (∫ y in square, a i * trig (w i) r y * (b j * trig (w j) r y)) =
      a i * b j * (∫ y in square, trig (w i) r y * trig (w j) r y) := by
    rw [← integral_const_mul]
    congr 1
    ext y
    ring
  rw [Finset.sum_eq_single_of_mem i hI, term, trig_diag, mul_comm]
  intro j hj hji
  rw [term, trig_off _ _ _ (hs i hI j hj (Ne.symm hji)), mul_zero]


end Ricci5.EguchiHanson.Link.Mode
