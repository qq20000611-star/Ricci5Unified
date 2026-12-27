import Ricci5.KummerB2Forcing
import Ricci5.KummerB2Sheaf
import Ricci5.KummerBianchiChange
import Ricci5.KummerBianchiHomothety
import Ricci5.KummerPullDerivative

/-! # Compatibility of the Bianchi source under changes of transverse chart -/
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

open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change

/-- The ordinary overlap law of a fixed atlas. At distinct points the two
readings are independent. At a common point any compatible pair of fibre
values can be extended to a smooth section. -/
def Pair (M : Marking A Ω m) (w : Ω) (i : ι) (x : X) (k : ι) (y : X) (b d : X) :=
  ∃ v, M.W 1 w i v x = b ∧ M.W 1 w k v y = d

def Overlap (M : Marking A Ω m) (U : Region Ω m) (w : Ω) (i : ι) (x : X) (k : ι)
    (y : X) (F : X → X) :=
  F x = y ∧ ContDiffAt ℝ 3 F x ∧
  (∀ᶠ z in 𝓝 x, ∀ p ∈ U.dom w,
    M.s w i ^ 2 • M.G w p i z =
    (Change.jac F z)ᵀ * (M.s w k ^ 2 • M.G w p k (F z)) * Change.jac F z) ∧
  ∀ d, M.Pair w i x k y (Frame.one (Change.jac F x) d) d

def Changes (M : Marking A Ω m) (U : Region Ω m) :=
  ∀ w i x, x ∈ ball (0:X) A.R → ∀ k y, y ∈ ball (0:X) A.R →
    (∀ b d, M.Pair w i x k y b d) ∨ ∃ F, M.Overlap U w i x k y F

theorem regular (M : Marking A Ω m) (w p i x) (hx : x ∈ ball (0:X) A.R) :
    RegularAt (M.G w p i) x := A.metric.regular (M.idx w p,i) hx

theorem SmoothMetric.line (h : M.SmoothMetric U) (l w p) (hp : p ∈ U.dom w)
    (i x) (hx : x ∈ ball (0:X) A.R) (j k) :
    HasDerivAt (fun t : ℝ => M.G w (p+t • Pi.single l 1) i x j k)
      (M.delta l w p i x j k) 0 :=
  partial_line (((h.1 j k).joint.smooth_p hp hx i).differentiableAt (by simp)) l

variable [shape : FlatShape]
set_option maxHeartbeats 700000 in
theorem Overlap.pair {w i x k y F} (e : M.Overlap U w i x k y F) (h : M.SmoothMetric U)
    (p) (hp : p ∈ U.dom w) (l) (hx : x ∈ ball (0:X) A.R) (hy : y ∈ ball (0:X) A.R) :
    M.Pair w i x k y (M.source l w p i x) (M.source l w p k y) := by
  obtain ⟨rfl,d,m,b⟩ := e
  have a := sq_pos_of_pos (M.radius w i)
  have c := sq_pos_of_pos (M.radius w k)
  have t : MetricChangeAt (fun z => M.s w i ^ 2 • M.G w p i z)
      (fun z => M.s w k ^ 2 • M.G w p k z) F x :=
    ⟨regular_smul (M.regular w p i _ hx) a,regular_smul (M.regular w p k _ hy) c,
      d,m.mono (fun z hz => hz p hp)⟩
  have dt : EntryDiff (fun z => M.s w k ^ 2 • M.delta l w p k z) (F x) :=
    fun j u => (h.d_delta w p hp k _ hy l j u).const_mul _
  have dm : (fun z => M.s w i ^ 2 • M.delta l w p i z) =ᶠ[𝓝 x] fun z =>
      (Change.jac F z)ᵀ * (M.s w k ^ 2 • M.delta l w p k (F z)) * Change.jac F z := by
    filter_upwards [m,isOpen_ball.mem_nhds hx,
      d.continuousAt.eventually (isOpen_ball.mem_nhds hy)] with z hz ha hb
    apply RealGeometry.pull_derivative (G:=fun u => M.G w (p+u • Pi.single l 1) i z)
      (H:=fun u => M.G w (p+u • Pi.single l 1) k (F z))
      (h.line l w p hp i z ha) (h.line l w p hp k _ hb)
    have v : Tendsto (fun t : ℝ => p+t • Pi.single l 1) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun t : ℝ => p+t • Pi.single l 1) by fun_prop).tendsto 0
    exact (v.eventually ((U.opens w).mem_nhds hp)).mono fun _ he => hz _ he
  have r := bianchi_change t dt dm
  rw [bianchi_homothety _ _ _ a,pullForm,bianchi_homothety _ _ _ c] at r
  unfold source
  rw [r]
  exact b _

theorem Changes.section_exists (e : M.Changes U) (g : M.Glue)
    (h : M.Inputs U a) (r : Radii a M.s) (l) : ∃ u, M.Represents U l u := by
  have t (w p) : ∃ v, p ∈ U.dom w → ∀ i x, x ∈ ball (0:X) A.R →
      M.W 1 w i v x = M.source l w p i x := by
    by_cases hp : p ∈ U.dom w
    · obtain ⟨v,hv⟩ := g.weighted w 1 (M.source l w p)
        (fun i j _ hx => (h.source_mixed r l j).values.smooth w hp i hx)
        (fun i x hx k y hy => (e w i x hx k y hy).elim
          (fun b => b _ _) (fun ⟨_,z⟩ => z.pair h.metric p hp l hx hy))
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hp' => (hp hp').elim⟩
  choose u hu using t
  refine ⟨u,fun w p hp i x hx => ?_⟩
  simpa only [W,Real.rpow_one,LinearMap.smul_apply,Pi.smul_apply] using hu w p hp i x hx

end Marking
end Ricci5.Kummer.AxialGauge
