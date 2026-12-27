import Ricci5.KummerB2Bianchi

/-! # The corrected tensors and their mixed estimates -/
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
variable {M : Marking A Ω m} {u v : Ω → Param m → V}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

open OrthogonalSlice (lieMetric fibreRicci)

theorem lie_scale (t : ℝ) (g : X → Mx) (v : X → X) (x i j) :
    lieMetric (fun z => t • g z) v x i j = t * lieMetric g v x i j := by
  simp only [lieMetric,Matrix.smul_apply,smul_eq_mul,LocalMetric.partial_scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

def RicciFlat (M : Marking A Ω m) (U : Region Ω m) :=
  ∀ w p, p ∈ U.dom w → ∀ i x, x ∈ ball (0:X) A.R →
    ∀ j k, fibreRicci (M.G w p i) x j k = 0

theorem RicciFlat.physical (z : M.RicciFlat U) (b : Scalar U a c) (w p)
    (hp : p ∈ U.dom w) (i x) (hx : x ∈ ball (0:X) A.R) (j k) :
    fibreRicci (M.fibre c w i p) x j k = 0 := by
  change fibreRicci (fun y => M.s w i ^ 2 • c w p • M.G w p i y) x j k = 0
  simp only [fibreRicci,riemann_scale _ (sq_pos_of_pos (M.radius w i)).ne',
    riemann_scale _ (b.pos w p hp).ne']
  exact z w p hp i x hx j k

namespace Correction
variable (B : M.Correction U)

/-- Components on the physical metric and after length rescaling by s⁻¹. -/
def K (c : Ω → Param m → ℝ) (w : Ω) (i : ι) : TensorFamily 4 m :=
  modes (M.fibre c w i) (B.vector w i)
def T (c : Ω → Param m → ℝ) (w : Ω) (i : ι) : TensorFamily 4 m :=
  modes (fun p => M.H c w p i) (B.vector w i)

theorem scale_K (c w i l p x) :
    B.K c w i l p x = M.s w i ^ 2 • B.T c w i l p x := by
  ext j k
  simp only [K,T,modes,fibre,Matrix.smul_apply,smul_eq_mul,LocalMetric.partial_scale,
    mul_sub]
  rw [← lie_scale]
  rfl

variable {B}

theorem Bounds.lie (d : B.Bounds a ν) (h : M.SmoothMetric U) (b : Scalar U a c)
    (r : Radii a M.s) (l j k) :
    Rated U A.R (target a M.s ν) (fun w p i x =>
      lieMetric (M.H c w p i) (B.vector w i l p) x j k) :=
  Rated.sum fun t => (((d.vector h r l t).mul_right ((b.entries h j k).part t)).add
    (((d.vector h r l t).part j).mul_right (b.entries h t k))).add
      (((d.vector h r l t).part k).mul_right (b.entries h j t))

theorem Bounds.mode (d : B.Bounds a ν) (h : M.Inputs U a) (b : Scalar U a c)
    (r : Radii a M.s) (v : ν < 2) (l j k) :
    Rated U A.R (target a M.s ν) (fun w p i x => B.T c w i l p x j k) :=
  ((b.retains h r l j k).change r.profile_pos (r.desired v)).sub (d.lie h.metric b r l j k)

theorem Bounds.mode_mixed (d : B.Bounds a ν) (h : M.Inputs U a) (b : Scalar U a c)
    (r : Radii a M.s) (v : ν ∈ Ioo (0:ℝ) 2) (l j k) :
    Mixed U A.R (fun w p i x => B.T c w i l p x j k) :=
  (d.mode h b r v.2 l j k).mixed (r.pow_pos _) (r.bounded (by linarith [v.1]))

theorem Bounds.physical_mode (d : B.Bounds a ν) (h : M.Inputs U a) (b : Scalar U a c)
    (r : Radii a M.s) (v : ν < 2) (l j k) :
    Rated U A.R (target a M.s ν)
      (fun w p i x => B.K c w i l p x j k / (M.s w i)^2) := by
  refine (d.mode h b r v l j k).congr ?_
  rintro ⟨u,i⟩ x _
  simp only [sample,B.scale_K,Matrix.smul_apply,smul_eq_mul]
  exact (mul_div_cancel_left₀ _ (sq_pos_of_pos (M.radius ..)).ne').symm

end Correction
end Marking
end Ricci5.Kummer.AxialGauge
