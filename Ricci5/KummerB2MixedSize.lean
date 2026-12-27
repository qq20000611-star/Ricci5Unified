import Ricci5.KummerB2Coefficients

/-! # Transverse estimates for both shifts and the mixed defect -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

variable {B : M.Correction U} {w : Ω} {P : Param 2 → Param m} {u : Param 2}

variable {C : ℝ}
local notation "O" => Observation U a C ι
namespace Solved
variable (s : Solved (a:=a) (ν:=ν) B c)
  (h : M.Inputs U a) (v : ν < 2) (b : 0 ≤ C)

include s b

theorem axial_shift (j) : Estimate A.R (fun t : O => t.weight M.s ν * t.freq)
    (fun t x => pathLift (B.vector t.w t.i) t.P t.u 0 x j) :=
  Estimate.sum fun l => (Observation.restrict (s.field_bound l j)).mul
    (Observation.speedZ b l)

theorem time_shift (j) : Estimate A.R (fun t : O => t.weight M.s ν * t.freq^2)
    (fun t x => pathLift (B.vector t.w t.i) t.P t.u 1 x j) :=
  Estimate.sum fun l => (Observation.restrict (s.field_bound l j)).mul
    (Observation.speedT b l)

theorem physical_shift (j) : Uniform A.R (fun (t : O) x =>
    M.s t.w t.i * pathLift (B.vector t.w t.i) t.P t.u 0 x j) :=
  Observation.shift s.radii s.exponent_pos (s.axial_shift b j)

theorem commutator (j) : Estimate A.R (fun t : O => t.weight M.s ν * t.freq^3)
    (fun t x => mixedFirst (B.vector t.w t.i) t.P t.u x j) := by
  have d (l r) : Estimate A.R (fun t : O => t.freq ^ 3)
      (fun t _ => ShiftedSlice.speed t.P t.u 1 r * ShiftedSlice.speed t.P t.u 0 l -
        ShiftedSlice.speed t.P t.u 0 r * ShiftedSlice.speed t.P t.u 1 l) :=
    (((Observation.speedT b r).mul (Observation.speedZ b l)).cast
      (s:=fun t : O => t.freq^3) (fun t => by ring)).sub
        (((Observation.speedZ b r).mul (Observation.speedT b l)).cast (fun t => by ring))
  exact Estimate.sum fun l => Estimate.sum fun r =>
    ((Observation.restrict ((s.field_bound l j).derivative r)).mul (d l r)).add
      ((((Observation.restrict (s.bracket_bound l r j)).mul (Observation.speedZ b l)).mul
        (Observation.speedT b r)).cast (fun t => by ring))

theorem mixed_coeff (j) :
    Estimate A.R (fun t : O => t.rate M.s ν) (fun t x =>
      M.s t.w t.i * ∑ k, M.H c t.w t.p t.i x k j *
        mixedFirst (B.vector t.w t.i) t.P t.u x k) :=
  Observation.mixed s.radii (Estimate.sum fun k =>
    (s.commutator b k).left (Observation.plain (s.scalar.entries s.metric k j)))

variable [FlatShape]

omit b in
theorem identities (t : O) {x} (hx : x ∈ ball (0:X) A.R) :
    Axis.Exact (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x :=
  s.exact_path t.smooth t.mem hx

theorem mixed_defect (j) : Estimate A.R (fun t : O => t.rate M.s ν) (fun t x =>
    Axis.NH (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x j / M.s t.w t.i) := by
  refine (s.mixed_coeff b j).congr ?_
  intro t x hx
  have e := s.identities t hx
  dsimp only
  rw [e.mixed,e.first]
  simp only [fibre,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  have r := M.radius t.w t.i
  field_simp
  rfl

end Solved
end Marking
end Ricci5.Kummer.AxialGauge
