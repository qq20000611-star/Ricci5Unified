import Ricci5.KummerB2Normalize

/-! # The normalized metric retains the full two-term hypothesis -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

theorem inv_rescale {t : ℝ} {G : Mx} (a : 0 < t) (b : G.PosDef) :
    (t • G)⁻¹ = t⁻¹ • G⁻¹ := by
  let _ := invertibleOfNonzero a.ne'
  rw [Matrix.inv_smul G t b.det_pos.ne'.isUnit,invOf_eq_inv]

namespace Marking
variable {M : Marking A Ω m} {a : Ω → ℝ} {c : Ω → Param m → ℝ}

def H (M : Marking A Ω m) (c : Ω → Param m → ℝ) (w : Ω) (p : Param m) (i : ι) (x : X) :=
  c w p • M.G w p i x
def fibre (M : Marking A Ω m) (c : Ω → Param m → ℝ) (w : Ω) (i : ι) : MetricFamily 4 m :=
  fun p x => M.s w i ^ 2 • M.H c w p i x
def changeH (M : Marking A Ω m) (c : Ω → Param m → ℝ) (l : Fin m) (w p i) :=
  ShiftedSlice.variation (fun q => M.H c w q i) l p

namespace Scalar
variable (b : Scalar U a c)
include b
theorem pos (w p) (hp : p ∈ U.dom w) : 0 < c w p := b.lower.pos w p hp ()
theorem smooth (w p) (hp : p ∈ U.dom w) : ContDiffAt ℝ ∞ (c w) p := b.full.smooth w p hp ()
theorem field : Mixed U R (fun w p (_ : ι) _ => c w p) :=
  (b.full.reindex (fun _ (_ : ι) => ())).lift R
theorem inverse : Mixed U R (fun w p (_ : ι) _ => (c w p)⁻¹) := by
  have d := ((b.full.rpow b.lower (-1)).reindex (fun _ (_ : ι) => ())).lift R
  simp only [Real.rpow_neg_one] at d
  exact d

theorem rate (r : Radii a M.s) (l) :
    Rated U R (profile a M.s) (fun w p _ _ => D (c w) l p) := by
  have e : Rated U R (fun w (_ : ι) => energy a w) (fun w p _ _ => D (c w) l p) :=
    ((b.decay l).reindex (fun _ (_ : ι) => ())).lift R
  exact e.change (fun w _ => r.epos w) r.energy_profile

theorem hpos (w p) (hp : p ∈ U.dom w) (i x) (hx : x ∈ ball (0:X) A.R) :
    (M.H c w p i x).PosDef := (M.positive w p i x hx).smul (b.pos w p hp)

theorem entries (h : M.SmoothMetric U) (j k) :
    Mixed U A.R (fun w p i x => M.H c w p i x j k) :=
  b.field.mul (h.1 j k)

theorem inverses (h : M.SmoothMetric U) (j k) :
    Mixed U A.R (fun w p i x => (M.H c w p i x)⁻¹ j k) := by
  refine (b.inverse.mul (h.2 j k)).congr ?_
  rintro ⟨t,i⟩ x hx
  simp only [sample,H,inv_rescale (b.pos _ _ t.mem) (M.positive _ _ i x hx),
    Matrix.smul_apply,smul_eq_mul]

theorem dH (h : M.SmoothMetric U) (l w p) (hp : p ∈ U.dom w) (i x)
    (hx : x ∈ ball (0:X) A.R) (j k) :
    M.changeH c l w p i x j k =
      D (c w) l p * M.G w p i x j k + c w p * M.delta l w p i x j k :=
  partial_mul_at ((b.smooth _ _ hp).differentiableAt (by simp))
    (((h.1 j k).joint.smooth_p hp hx i).differentiableAt (by simp)) l

theorem retains (h : M.Inputs U a) (r : Radii a M.s) (l j k) :
    Rated U A.R (profile a M.s) (fun w p i x => M.changeH c l w p i x j k) := by
  refine (((b.rate r l).mul_right (h.metric.1 j k)).add
    ((h.rate l j k).mul_left b.field)).congr ?_
  rintro ⟨t,i⟩ x hx
  exact (b.dH h.metric l _ _ t.mem i _ hx _ _).symm

end Scalar
end Marking
end Ricci5.Kummer.AxialGauge
