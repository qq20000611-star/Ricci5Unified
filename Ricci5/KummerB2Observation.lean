import Ricci5.KummerB2Estimate
import Ricci5.KummerB2Radii
import Ricci5.ShiftedSliceQuadratic

/-! # Simultaneous estimates for every path obeying the speed and acceleration bounds -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m : ℕ} {Ω ι : Type*} {R C ν : ℝ}
    {U : Region Ω m} {a : Ω → ℝ} {s : Ω → ι → ℝ}

/-- The entire allowed class of observations for one choice of the path bound C.
All velocity bounds are componentwise and do not involve a mixed partial. -/
structure Observation (U : Region Ω m) (a : Ω → ℝ) (C : ℝ) (ι : Type*) where
  w : Ω
  i : ι
  P : Param 2 → Param m
  u : Param 2
  L : ℝ
  pos : 0 < L
  large : a w ≤ L
  smooth : ContDiffAt ℝ 3 P u
  mem : P u ∈ U.dom w
  axial : ∀ l, |ShiftedSlice.speed P u 0 l| ≤ C/L
  time : ∀ l, |ShiftedSlice.speed P u 1 l| ≤ C/L^2
  accel : ∀ l, |D (fun y => ShiftedSlice.speed P y 0 l) 0 u| ≤ C/L^2

namespace Observation
variable (t : Observation U a C ι)
def p := t.P t.u
def index : U.Pt × ι := (⟨t.w,t.p,t.mem⟩,t.i)
def freq := t.L⁻¹
def weight (s : Ω → ι → ℝ) (ν : ℝ) := target a s ν t.w t.i
def rate (s : Ω → ι → ℝ) (ν : ℝ) := power a s ν t.w t.i / t.L ^ 2

theorem positive : 0 < t.freq := inv_pos.mpr t.pos
theorem weaker (r : Radii a s) : 0 < t.rate s ν := div_pos (r.pow_pos ..) (sq_pos_of_pos t.pos)

theorem restrict {f : Field Ω m ι} {k : Ω → ι → ℝ} (d : Rated U R k f) :
    Estimate R (fun t : Observation U a C ι => k t.w t.i)
      (fun t x => f t.w t.p t.i x) :=
  Uniform.comp (Mixed.values d) index

theorem plain {f : Field Ω m ι} (d : Mixed U R f) :
    Uniform R (fun (t : Observation U a C ι) x => f t.w t.p t.i x) :=
  d.values.comp index

variable (h : 0 ≤ C)
include h

theorem speedZ (l) : Estimate R (fun t : Observation U a C ι => t.freq)
    (fun t _ => ShiftedSlice.speed t.P t.u 0 l) :=
  Estimate.const h (fun t => by simpa only [div_eq_mul_inv] using! t.axial l) positive

theorem speedT (l) : Estimate R (fun t : Observation U a C ι => t.freq ^ 2)
    (fun t _ => ShiftedSlice.speed t.P t.u 1 l) :=
  Estimate.const h (fun t => by simpa only [div_eq_mul_inv,inv_pow,freq] using! t.time l)
    (fun t => sq_pos_of_pos t.positive)

theorem heat_bound (l) : Estimate R (fun t : Observation U a C ι => t.freq ^ 2)
    (fun t _ => heat t.P t.u l) :=
  (speedT h l).sub (Estimate.const h (fun t => by
    simpa only [div_eq_mul_inv,inv_pow,freq] using! t.accel l)
    (fun t => sq_pos_of_pos t.positive))

end Observation
end Ricci5.Kummer.AxialGauge
