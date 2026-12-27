import Ricci5.KummerB2Kernel
import Ricci5.KummerB2Moving
import Ricci5.KummerB2Modes
import Ricci5.FibreBianchiLie

/-! # Applying the local linearization to marked parameters -/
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

open Local

theorem Scalar.fibre_jets (b : Scalar U a c) (h : M.SmoothMetric U) (w i)
    (y : Param m × X) (d : y ∈ U.dom w ×ˢ ball (0:X) A.R) :
    MatC ∞ (fun z : Param m × X => M.fibre c w i z.1 z.2) y :=
  fun j k => ((b.entries h j k).joint w i y d).const_smul (M.s w i ^ 2)

theorem Scalar.fibre_pos (b : Scalar U a c) (w p) (hp : p ∈ U.dom w) (i x)
    (hx : x ∈ ball (0:X) A.R) : (M.fibre c w i p x).PosDef :=
  (b.hpos w p hp i x hx).smul (sq_pos_of_pos (M.radius w i))

theorem RicciFlat.deform (z : M.RicciFlat U) (h : M.SmoothMetric U) (b : Scalar U a c)
    (w p) (hp : p ∈ U.dom w) (i x) (hx : x ∈ ball (0:X) A.R) (l) :
    Deform (M.fibre c w i p) (ShiftedSlice.variation (M.fibre c w i) l p) x := by
  let path := fun t : ℝ => p + t • Pi.single l (1:ℝ)
  have e : path 0 = p := by simp [path]
  let Φ := fun y : TX => (path y.1,y.2)
  have smooth : ContDiff ℝ ∞ Φ := by unfold Φ path; fun_prop
  have t : ∀ᶠ y in 𝓝 ((0:ℝ),x), Φ y ∈ U.dom w ×ˢ ball (0:X) A.R :=
    smooth.continuous.continuousAt.eventually
      (((U.opens w).prod isOpen_ball).eventually_mem (x:=Φ (0,x)) ⟨by change path 0 ∈ _; rwa [e],hx⟩)
  refine ⟨(fun t => M.fibre c w i (path t)),by rw [e],?_,?_,?_,?_⟩
  · exact fun j k => t.mono fun y d =>
      (b.fibre_jets h w i _ d j k).comp y smooth.contDiffAt
  · exact t.mono fun y d => b.fibre_pos w _ d.1 i _ d.2
  · exact t.mono fun y d => z.physical b w _ d.1 i _ d.2
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  intro j k
  have q : DifferentiableAt ℝ (fun p => M.fibre c w i p y j k) p :=
    (((b.entries h j k).joint.smooth_p hp hy i).differentiableAt (by simp)).const_smul (M.s w i ^ 2)
  exact partial_line q l

namespace Correction
variable {B : M.Correction U}

theorem Bounds.smooth (d : B.Bounds a ν) (h : M.SmoothMetric U) (r : Radii a M.s)
    (v : 0 < ν) (w p) (hp : p ∈ U.dom w) (i x) (hx : x ∈ ball (0:X) A.R) (l) :
    ContDiffAt ℝ ∞ (B.vector w i l p) x :=
  contDiffAt_pi.mpr fun j => (d.mixed h r v l j).joint.smooth_x hp hx i

variable [FlatShape]

theorem Bounds.gauged (d : B.Bounds a ν) (h : M.SmoothMetric U) (r : Radii a M.s)
    (v : 0 < ν) (z : M.RicciFlat U) (b : Scalar U a c) (w p) (hp : p ∈ U.dom w)
    (i x) (hx : x ∈ ball (0:X) A.R) (l) :
    Gauged (M.fibre c w i p) (B.K c w i l p) x := by
  have s := d.smooth h r v w p hp i
  refine ⟨(z.deform h b w p hp i x hx l).moving (V:=B.vector w i l p)
    ((eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hy).mono fun _ k => s _ k l),?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  obtain ⟨_,q⟩ := z.deform h b w p hp i y hy l
  funext j
  exact gauge_corrected q.reg (W:=B.vector w i l p)
    (fun k => (contDiffAt_pi.mp (s _ hy l) k).of_le (by simp))
    (fun k u => (q.tensor k u).differentiableAt (by simp))
    q.ricci (B.gauge b h w p hp i y hy l) j

end Correction
end Marking
end Ricci5.Kummer.AxialGauge
