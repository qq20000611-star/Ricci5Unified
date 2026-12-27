import Ricci5.PeriodicMomentUniqueness

/-! # Periodic moments on a finite time slab -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open Ricci5.PeriodMoments
abbrev Field (E : Type*) := ℝ → ℝ → E

structure Slab where
  lo : ℝ
  hi : ℝ
  period : ℝ
  c : ℝ → ℝ
  length : 0 < period
  duration : lo < hi
  positive : ∀ t ∈ Ioo lo hi, 0 < c t

variable {s : Slab}
def Vanishes (s : Slab) (u : Field ℝ) := ∀ t ∈ Icc s.lo s.hi, ∀ z, u t z = 0

structure Trace (s : Slab) (u dt dz dzz : Field ℝ) : Prop where
  initial : ∀ z, u s.lo z = 0
  cont : Continuous u.uncurry
  time_cont : Continuous dt.uncurry
  periodic : ∀ t ∈ Ioo s.lo s.hi, Function.Periodic (u t) s.period
  regular : ∀ t ∈ Ioo s.lo s.hi, Continuous (dzz t)
  first : ∀ t ∈ Ioo s.lo s.hi, ∀ z, HasDerivAt (u t) (dz t z) z
  second : ∀ t ∈ Ioo s.lo s.hi, ∀ z, HasDerivAt (dz t) (dzz t z) z
  time : ∀ t ∈ Ioo s.lo s.hi, ∀ z, HasDerivAt (fun y => u y z) (dt t z) t

theorem Trace.iff_zero {u dt dz dzz : Field ℝ} (h : Trace s u dt dz dzz) :
    Vanishes s u ↔ ∀ t ∈ Ioo s.lo s.hi, ∀ z, dt t z - s.c t * dzz t z = 0 := by
  constructor
  · intro e t ht z
    have v : dz t = fun _ => 0 := by
      ext y
      have d := h.first t ht y
      rw [show u t = fun _ => 0 from funext (e _ (Ioo_subset_Icc_self ht))] at d
      exact d.unique (hasDerivAt_const _ _)
    have d := h.second t ht z
    rw [v] at d
    have a : (fun y => u y z) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact e y (Ioo_subset_Icc_self hy) z
    rw [d.unique (hasDerivAt_const _ _),
      (h.time t ht z).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq a),mul_zero,sub_zero]
  intro e
  exact periodic_heat_zero s.length h.cont h.time_cont h.first h.second h.regular h.time
    h.periodic (fun t ht => (s.positive t ht).le) (fun t ht y => sub_eq_zero.mp (e t ht y)) h.initial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open scoped RealInnerProductSpace

structure Motion (s : Slab) (q qt qz qzz : Field H) : Prop where
  cont : Continuous q.uncurry
  time_cont : Continuous qt.uncurry
  periodic : ∀ t ∈ Ioo s.lo s.hi, Function.Periodic (q t) s.period
  regular : ∀ t ∈ Ioo s.lo s.hi, Continuous (qzz t)
  first : ∀ t ∈ Ioo s.lo s.hi, ∀ z, HasDerivAt (q t) (qz t z) z
  second : ∀ t ∈ Ioo s.lo s.hi, ∀ z, HasDerivAt (qz t) (qzz t z) z
  time : ∀ t ∈ Ioo s.lo s.hi, ∀ z, HasDerivAt (fun y => q y z) (qt t z) t

/-- The first slot can be a compactly supported density extended by
zero into a common material Hilbert space. The other slot can use an
auxiliary cutoff equal to one on its support. -/
def pair (q u : Field H) (t z : ℝ) := ⟪q t z,u t z⟫

variable {q qt qz qzz u ut uz uzz : Field H}

theorem Motion.pairing (h : Motion s q qt qz qzz) (k : Motion s u ut uz uzz)
    (start : ∀ z, u s.lo z = 0) :
    Trace s (pair q u) (pair q ut + pair qt u) (pair q uz + pair qz u)
      (pair q uzz + pair qz uz + (pair qz uz + pair qzz u)) where
  initial z := by simp [pair,start]
  cont := h.cont.inner k.cont
  time_cont := (h.cont.inner k.time_cont).add (h.time_cont.inner k.cont)
  periodic t ht z := by rw [pair,h.periodic t ht z,k.periodic t ht z,pair]
  regular t ht := by
    have a := continuous_iff_continuousAt.mpr fun z => (h.first t ht z).continuousAt
    have b := continuous_iff_continuousAt.mpr fun z => (h.second t ht z).continuousAt
    have d := continuous_iff_continuousAt.mpr fun z => (k.first t ht z).continuousAt
    have e := continuous_iff_continuousAt.mpr fun z => (k.second t ht z).continuousAt
    exact ((a.inner (k.regular t ht)).add (b.inner e)).add ((b.inner e).add ((h.regular t ht).inner d))
  first t ht z := (h.first t ht z).inner ℝ (k.first t ht z)
  second t ht z := ((h.first t ht z).inner ℝ (k.second t ht z)).add
    ((h.second t ht z).inner ℝ (k.first t ht z))
  time t ht z := (h.time t ht z).inner ℝ (k.time t ht z)
end Ricci5.Kummer.MovingCap
