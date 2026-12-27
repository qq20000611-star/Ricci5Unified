import Ricci5.KummerB2Direction
import Ricci5.KummerPatchRough

/-! # Fixed changes of marking over translations of the base -/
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

open Schauder.SecondOrder.Change
variable {w' : Ω} {P' : Param 2 → Param m} {u' : Param 2}
  {T : V → V} {F : X → X} {i k : ι} {x : X}

/-- A local expression for a fixed diffeomorphism of the marked fibre.
The translation sends the base point u to u'. The metric hypothesis
holds on a germ and imposes no equality of parameter values. -/
structure Link (M : Marking A Ω m) (c : Ω → Param m → ℝ) (T : V → V)
    (w w' : Ω) (P P' : Param 2 → Param m) (u u' : Param 2)
    (i k : ι) (F : X → X) (x : X) : Prop where
  left : x ∈ ball (0:X) A.R
  right : F x ∈ ball (0:X) A.R
  smooth : ContDiffAt ℝ 3 F x
  field : ∀ v, M.cov w i (T v) =ᶠ[𝓝 x] pullForm F (M.cov w' k v)
  metric : ∀ᶠ y in 𝓝 x, ∀ᶠ r in 𝓝 u,
    M.fibre c w i (P r) y = Local.pb F (M.fibre c w' k (P' (u'+(r-u)))) y

def Matches (M : Marking A Ω m) (c : Ω → Param m → ℝ) (T : V → V)
    (w w' : Ω) (P P' : Param 2 → Param m) (u u' : Param 2) :=
  ∀ i x, x ∈ ball (0:X) A.R → ∃ k F, M.Link c T w w' P P' u u' i k F x

structure Admissible (U : Region Ω m) (w : Ω) (P : Param 2 → Param m) (u : Param 2) :
    Prop where
  smooth : ContDiffAt ℝ 3 P u
  mem : P u ∈ U.dom w

theorem cov_c2 (M : Marking A Ω m) (w i v x) (hx : x ∈ ball (0:X) A.R) (j) :
    ContDiffAt ℝ 2 (fun y => M.cov w i v y j) x := by
  have e := A.smooth (M.idx w 0) i v j x hx
  rw [M.fixed] at e
  exact (e.of_le (by simp)).const_smul (M.s w i)

theorem changeRate_diff {G : MetricFamily 4 m} {H : GaugeFamily 4 m}
    (r : FamilyRegular G H P u x) (j) : EntryDiff (Local.changeRate G P u j) x := by
  intro a b
  have e : (fun y => Local.changeRate G P u j y a b) =ᶠ[𝓝 x]
      fun y => ∑ l, ShiftedSlice.speed P u j l * ShiftedSlice.variation G l (P u) y a b := by
    filter_upwards [Local.changeRate_eq r j] with y hy
    simp only [hy,Matrix.sum_apply,Finset.sum_apply,Matrix.smul_apply,Pi.smul_apply,
      smul_eq_mul]
  exact (DifferentiableAt.fun_sum fun l _ =>
    (r.variation l a b).const_mul _).congr_of_eventuallyEq e

namespace Link
variable [FlatShape] (e : M.Link c T w w' P P' u u' i k F x)
    (s : Solved (a:=a) (ν:=ν) B c)
    (j : Admissible U w P u) (j' : Admissible U w' P' u')
include e s j j'

omit [FlatShape] in
theorem change : MetricChangeAt (M.fibre c w i (P u)) (M.fibre c w' k (P' u')) F x := by
  refine ⟨(s.regular j.mem e.left j.smooth).fibre,(s.regular j'.mem e.right j'.smooth).fibre,
    e.smooth,?_⟩
  filter_upwards [e.metric] with y b
  simpa only [sub_self,add_zero] using! b.self_of_nhds

theorem derivative (z : Fin 2) :
    Local.changeRate (M.fibre c w i) P u z =ᶠ[𝓝 x]
      Local.pb F (Local.changeRate (M.fibre c w' k) P' u' z) := by
  filter_upwards [e.metric,isOpen_ball.mem_nhds e.left,
    e.smooth.continuousAt.eventually (isOpen_ball.mem_nhds e.right)] with y r h h'
  have d := (s.regular (i:=i) j.mem h j.smooth).marked.point
  have d' := (s.regular (i:=k) j'.mem h' j'.smooth).marked.point
  let L := fun t : ℝ => t • (Pi.single z (1:ℝ) : Param 2)
  have p : Tendsto (fun t => u+L t) (𝓝 0) (𝓝 u) := by
    simpa [L] using (show Continuous (fun t => u+L t) by unfold L; fun_prop).tendsto 0
  have b : ∀ᶠ t in 𝓝 0, (1:ℝ) • M.fibre c w i (P (u+L t)) y =
      (Schauder.SecondOrder.Change.jac F y)ᵀ *
      ((1:ℝ) • M.fibre c w' k (P' (u'+L t)) (F y)) * Schauder.SecondOrder.Change.jac F y := by
    filter_upwards [p.eventually r] with t ht
    simpa only [one_smul,add_sub_cancel_left] using! ht
  simpa only [one_smul] using! RealGeometry.pull_derivative
    (G:=fun t => M.fibre c w i (P (u+L t)) y)
    (H:=fun t => M.fibre c w' k (P' (u'+L t)) (F y))
    («D»:=Local.changeRate (M.fibre c w i) P u z y)
    (L:=Local.changeRate (M.fibre c w' k) P' u' z (F y))
    (fun a b => partial_line ((d.param a b).comp u d.phase) z)
    (fun a b => partial_line ((d'.param a b).comp u' d'.phase) z) b
end Link
end Marking
end Ricci5.Kummer.AxialGauge
