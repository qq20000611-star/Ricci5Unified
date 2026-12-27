import Ricci5.KummerMainStep

/-! # Continuity from interior information only, including the terminal drift trace -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

variable {Λ : Type*} [TopologicalSpace Λ] {B F : Λ → Fn} {E : Λ → Jet}

def OnOpen (p : Params) (B : Λ → Fn) :=
  ∀ u ∈ p.strip, u.1 < p.T → Continuous (fun a => B a u)

theorem terminal (h : ∀ x, Speed p (B x) M) (w : OnOpen p B) (z : ℝ) :
    Continuous (fun x => B x (p.T,z)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have y := (((continuous_const (y:=p.T)).sub continuous_id).abs.sqrt.tendsto p.T).const_mul M
  have d : Tendsto (fun v => M * Real.sqrt |p.T-v|) (𝓝[<] p.T) (𝓝 0) := by
    simpa using y.mono_left (nhdsWithin_le_nhds (s:=Iio p.T))
  have l : 0 < ε/3 := by positivity
  obtain ⟨t,hv,v⟩ := ((show ∀ᶠ t in 𝓝[<] p.T, t ∈ Ico p.t₀ p.T from Ico_mem_nhdsLT p.span).and
    (d.eventually (gt_mem_nhds l))).exists
  have m : (t,z) ∈ p.strip := ⟨hv.1,hv.2.le⟩
  have a (j) : dist (B j (p.T,z)) (B j (t,z)) < ε/3 := by
    rw [Real.dist_eq]
    have k := (h j).lip _ m (p.T,z) p.last
    simp only [distP,sub_self,abs_zero,zero_add] at k
    exact k.trans_lt v
  filter_upwards [Metric.tendsto_nhds.mp ((w _ m hv.2).tendsto x) _ l] with j k
  exact (dist_triangle4 _ (B j (t,z)) (B x (t,z)) _).trans_lt (by
    rw [dist_comm (B x (t,z)) (B x (p.T,z))]
    linarith only [a j,a x,k])

variable {l d f A : ℝ}

theorem rhs_continuous (h : ∀ x, Speed p (B x) d)
    (w : OnOpen p B) (y : OnOpen p F) (v : Continuous E)
    (p₀ : ℝ) (U V : Jet) :
    OnOpen p (fun x => rhs p z p₀ U V (E x) (B x) (F x)) := by
  intro u i r
  have b := w _ i r
  have j := y _ i r
  have t := terminal h w z
  have k := (continuous_apply u).comp ((continuous_apply Slot.z).comp v)
  simp only [Function.comp_def] at k
  simp only [rhs,remainder,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

theorem step_continuous (a : ∀ x, Speed p (B x) d)
    (w : OnOpen p B) (y : OnOpen p F) (v : Continuous E)
    (m : ∀ x, ForcingBound p (.pair z hz) (rhs p z l U V (E x) (B x) (F x)) M) :
    Continuous (fun x => step (m x).datum) := by
  have g := rhs_continuous (z:=z) a w y v l U V
  have h : Continuous (fun x => (J p (.pair z hz) (m x).datum.pack).raw) := by
    apply Limits.inverse_continuous _ (fun x => (m x).norm)
    intro u i r
    exact (g u i r).congr fun x => (m x).datum.read i
  refine Continuous.add ?_ h
  refine continuous_pi fun j => continuous_pi fun u => ?_
  by_cases e : u ∈ p.strip
  · simp only [clip,indicator_of_mem e,Pi.smul_apply,smul_eq_mul]
    exact (continuous_const.mul (terminal a w z)).mul continuous_const
  simp only [clip,indicator_of_notMem e]
  exact continuous_const

end Drift

end Ricci5.Kummer.Main
