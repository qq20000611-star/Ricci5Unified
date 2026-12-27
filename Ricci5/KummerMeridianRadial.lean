import Ricci5.KummerMeridianMetric

/-! # The squared-radius Eguchi–Hanson family with horizontal lift -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meridian

open Kummer Kummer.Residual Kummer.PeriodFrame
open ALE (Spin)
open EguchiHanson
open Pencil
variable {u : Stroke} {b m t : ℝ} {x y z : Space4} {ξ : Spin}
    {ι : Type*} [Fintype ι] {i j : Fin 4} {A T : ℝ → Spin}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

def connection (p : Spin × Space4) : Spin →L[ℝ] Space4 :=
  bundle (fun w => -ALE.beta (magnitude p.1) (Mark.spin p.1 w) p.2)
    (by
      intro u v
      rw [Mark.spin_add]
      funext i
      fin_cases i <;> simp [ALE.beta,ALE.rates] <;> ring)
    (by
      intro r u
      rw [Mark.spin_smul]
      funext i
      fin_cases i <;> simp [ALE.beta,ALE.rates] <;> ring)

def radial : Sheet Space4 := ⟨fun p => Spatial.raw (magnitude p.1) p.2,connection⟩

theorem lift (v w : Spin) (x : Space4) :
    radial.lift (v,x) w = -ALE.beta (magnitude v) (Mark.spin v w) x := rfl

theorem sound (h : Mark.Band ξ) (m : x ∈ chart 0) :
    radial.Sound ξ x := by
  have d : ContDiffAt ℝ ∞ (fun p : Spin × Space4 => (magnitude p.1,p.2)) (ξ,x) :=
    ((ALE.regular.area (v:=ξ) h.1).comp (ξ,x) contDiffAt_fst).prodMk contDiffAt_snd
  refine ⟨⟨(metric h.pos x).comp (ξ,x) (f:=fun p : Spin × Space4 => (magnitude p.1,p.2)) d,?_⟩,(Spatial.regular_raw h.pos m).pos,?_⟩
  · apply Mark.linear_smooth
    intro w
    exact ((velocity h.pos m (Mark.spin ξ w)).comp (ξ,x)
      (f:=fun p : Spin × Space4 => ((magnitude p.1,p.2),Mark.spin p.1 w)) (d.prodMk
      (Mark.spin_smooth (f:=Prod.fst) h contDiffAt_fst (contDiffAt_const (c:=w))))).neg
  filter_upwards [continuousAt_fst.tendsto.eventually h.nearby,
    continuousAt_snd.tendsto.eventually ((isOpen_chart _).eventually_mem m)] with y e k
  exact (Spatial.regular_raw e.pos k).sym.self_of_nhds

def area (u : Stroke) := ALE.area u.curve
def spin (u : Stroke) (s : ℝ) := Mark.spin (u.curve s) (u.tangent s)
def size (u : Stroke) := magnitude u.value
def yaw (u : Stroke) := Mark.spin u.value u.speed
def change (u : Stroke) := fderiv ℝ magnitude u.value u.speed

end Ricci5.Meridian
