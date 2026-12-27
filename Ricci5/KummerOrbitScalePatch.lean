import Ricci5.KummerOrbitScaleSeed

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instScalePatchTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst
variable {d D B ε : ℝ}

def ScaleChart.site (b : ScaleChart d D) : ModeSite :=
  ⟨b.i,b.inst,b.o,b.r,b.t,b.rp,b.tp,fun x hx => b.i.chart_target ▸
    (b.dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)
      (ball_subset_closedBall hx))).1⟩

theorem ScaleChart.active (b : ScaleChart d D) : b.site.active b.M :=
  ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans b.dom)

structure ScalePatch (d D B ε : ℝ) where
  b : ScaleChart d D
  seq : OrbitSeq
  sol : ∃ K q E H, b.M.PointwiseSolution b.A b.a K q E H seq
  small : b.small
  size : B * b.weight ≤ ε
  reg : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (b.site.correction seq) x
  low : ∀ x ∈ modeBall, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (b.site.correction seq) x‖ ≤ B * b.weight

def ScalePatch.X (z : ScalePatch d D B ε) := z.b.site.correction z.seq

theorem ScalePatch.closed (z : ScalePatch d D B ε) : RowsClosed z.X := by
  obtain ⟨_,_,_,_,sol⟩ := z.sol
  intro j x hx
  exact ⟨contDiffAt_pi.mp (z.reg x hx) j,(sol.site_closed z.b.site hx j).1.2,fderiv_const_apply _⟩

theorem ScalePatch.balance (z : ScalePatch d D B ε) (v : C2) {x : C2} (hx : x ∈ modeBall)
    (j : Fin 3) :
    balanceVariation j (z.b.model x) (z.X x) (along v z.b.model x) (along v z.X x) = 0 := by
  obtain ⟨_,_,_,_,sol⟩ := z.sol
  have eq : (fun y => balanceRow j (z.b.model y) (z.X y)) =ᶠ[𝓝 x]
      (fun _ k => (1:Mat) j k * Complex.normSq z.b.i.areaCoefficient) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact sol.balance_row z.b.site z.b.active hy j
  have e := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v
  rw [balanceRow_fderiv (g:=z.X) ((z.b.model_smooth x).differentiableAt (by simp))
    ((z.reg x hx).differentiableAt (by simp)),fderiv_const_apply] at e
  exact e

theorem ScalePatch.gram (z : ScalePatch d D B ε) {x : C2} (hx : x ∈ modeBall) (j k : Fin 3) :
    formPfCross ((z.b.model x + z.X x) j) ((z.b.model x + z.X x) k) /
      (2 * Complex.normSq z.b.i.areaCoefficient) = (1:Mat) j k := by
  obtain ⟨_,_,_,_,sol⟩ := z.sol
  exact sol.local_gram z.b.i z.b.o z.b.rp z.b.tp (z.b.active hx) j k

theorem scale_patch_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n,
      WeightedInterior (fun z : ScalePatch d D B ε => z.b.weight) ScalePatch.X r n := by
  obtain ⟨G,_,bg⟩ := ScaleChart.model_bounds (D:=D) hd 0
  obtain ⟨ε,ep,est⟩ := uniform_scale_estimate (G+1)
  let τ := min ε 1
  let u := fun z : ScalePatch d D B τ => z.b
  refine ⟨τ,lt_min ep one_pos,est (ScaleChart.model ∘ u) ScalePatch.X
    (ScaleChart.weight ∘ u) B (fun z => z.b.weight_pos)
    (fun z => z.size.trans (min_le_left _ _)) ?_ ScalePatch.closed
    (fun z => z.low) (fun z x _ => z.b.model_smooth x)
    (fun n => (ScaleChart.model_uniform hd n).reindex u)
    (ScaleChart.forcing_mass u (fun z => z.small) hD) (fun i x hx => i.1.balance i.2.val hx)⟩
  intro z x hx
  apply gram_region z.b.i (z.gram hx)
  have e : ‖z.X x‖ ≤ B*z.b.weight := by simpa [ScalePatch.X] using z.low x hx 0 (by decide)
  exact (norm_add_le _ _).trans (add_le_add (bg z.b x hx [] (by simp [Short]) le_rfl)
    (e.trans (z.size.trans (min_le_right _ _))))

end Ricci5.Kummer.Forms.IndependentMarking
