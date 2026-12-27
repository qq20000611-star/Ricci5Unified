import Ricci5.KummerB2ChartFamily

/-! # The infinitesimal moving chart and its Jacobian -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

def move (V : X → X) (t : ℝ) (y : X) := y - t • V y

variable {V : X → X} {f : Family}

theorem move_zero (V : X → X) : move V 0 = id := by
  funext y
  simp [move]

theorem jac_id (x : X) : jac id x = 1 := by
  ext i j
  exact (proj_d i j x).trans Matrix.one_apply.symm

theorem move_chart (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ V y) : Charts (move V) x := by
  refine ⟨?_,by rw [move_zero,jac_id,Matrix.det_one]; exact isUnit_one⟩
  filter_upwards [continuousAt_snd.eventually s] with z d
  change ContDiffAt ℝ ∞ (fun w : TX => (w.1,w.2 - w.1 • V w.2)) z
  exact contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul
    (d.comp z contDiffAt_snd)))

theorem move_jac (s : Charts (move V) x) (i j) :
    HasDerivAt (fun t => jac (move V t) x i j) (-jac V x i j) 0 := by
  have d : Smooth (fun t y => move V t y i) (0,x) :=
    s.smooth.mono fun _ k => contDiffAt_pi.mp k.snd i
  have a (y : X) : HasDerivAt (fun t => move V t y i) ((-1) * V y i) 0 := by
    simpa only [one_mul,neg_mul] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (V y i)).const_sub (y i))
  have r := d.has_space (v:=fun y => (-1) * V y i) (Eventually.of_forall a) j
  rw [LocalMetric.partial_scale,neg_one_mul] at r
  exact r

theorem along (a : Vary g T f x) (V : X → X) (i j) :
    HasDerivAt (fun t => f t (move V t x) i j)
      (T x i j - ∑ k, V x k * D (fun y => g y i j) k x) 0 := by
  have b : HasDerivAt (fun t => (t,move V t x)) ((1:ℝ),-V x) 0 := by
    simpa only [one_smul] using!
      (hasDerivAt_id' (0:ℝ)).prodMk (((hasDerivAt_id' (0:ℝ)).smul_const (V x)).const_sub x)
  have h := a.smooth i j
  have u := (h.at_point.differentiableAt (by simp)).hasFDerivAt
  have d := u.comp_hasDerivAt_of_eq 0 b (by simp [move_zero])
  let L := fderiv ℝ (fun z : TX => f z.1 z.2 i j) (0,x)
  have e : L (1,0) = T x i j :=
    h.along_t.symm.trans (a.velocity.self_of_nhds i j).deriv
  have r k : L (0,Pi.single k 1) = D (fun y => g y i j) k x := by
    rw [← a.base]
    exact (h.along_x k).symm
  apply d.congr_deriv
  change L (1,-V x) = _
  rw [show ((1:ℝ),-V x) = ((1:ℝ),(0:X)) - (0,V x) by simp,map_sub,e]
  let B : X →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ X)
  change _ - B (V x) = _
  rw [expansion B]
  simp only [smul_eq_mul,show ∀ k, B (Pi.single k 1) = _ from r]

end Local
end Ricci5.Kummer.AxialGauge
