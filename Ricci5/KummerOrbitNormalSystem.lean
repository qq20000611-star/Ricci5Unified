import Ricci5.KummerOrbitNormalSmooth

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
local instance instNormalSystemTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D B ε : ℝ}


def ScalePatch.exactFrame (z : ScalePatch d D B ε) := fun x => z.b.model x + z.X x

def ScalePatch.normalSymbol (z : ScalePatch d D B ε) (x : C2) :=
  coupledSymbol (z.exactFrame x) 0

theorem ScalePatch.frame_regular (z : ScalePatch d D B ε) :
    ContDiffOn ℝ ∞ z.exactFrame modeBall :=
  fun x hx => ((z.b.model_smooth x).add (z.reg x hx)).contDiffWithinAt

theorem normal_system (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ n, UniformJetSup (ScalePatch.normalSymbol (d:=d) (D:=D) (B:=B) (ε:=ε)) n) ∧
      ∀ {ι : Type} (z : ι → ScalePatch d D B ε) (Y : ι → C2 → ChartTriple),
        (∀ i, RowsClosed (Y i)) → InteriorSystem (fun i => (z i).normalSymbol) Y := by
  obtain ⟨G,_,bg⟩ := ScaleChart.model_bounds (D:=D) hd 0
  obtain ⟨ε,ep,L,cp,neg,mem⟩ := scale_kernel_compact (G+1)
  obtain ⟨η,hp,est⟩ := scale_patch_orders hd hD B
  let τ := min η (min ε 1)
  let I := ScalePatch d D B τ
  let u : I → ScalePatch d D B η := fun z =>
    ⟨z.b,z.seq,z.sol,z.small,z.size.trans (min_le_left _ _),z.reg,z.low⟩
  let W : I → C2 → ChartTriple := fun z => z.b.model
  let X : I → C2 → ChartTriple := ScalePatch.X
  have wx (n) : UniformJetSup W n := (ScaleChart.model_uniform hd n).reindex (fun z : I => z.b)
  have xx (n) : UniformJetSup X n := by
    intro r hr
    obtain ⟨R,lt,hh⟩ := exists_between hr.2
    obtain ⟨K,kp,hK⟩ := est R ⟨hr.1.trans lt,hh⟩ n
    refine ⟨K^2,sq_nonneg _,?_⟩
    intro z l hs hl x hx
    obtain ⟨m,hm,_,v,hv,e⟩ := all_list_directions
      (f:=X z) (fun y hy => (z.reg y hy).contDiffWithinAt) l hs hl
    rw [e x (closedBall_subset_ball hr.2 hx)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    let L := iteratedFDeriv ℝ m (X z) x
    exact (L.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j))).trans
      ((hK (u z) m hm x (closedBall_subset_ball lt hx)).1.trans
        (mul_le_of_le_one_right kp (z.b.weight_le_one z.small))))
  have sm (z : I) (x) (hx : x ∈ modeBall) : ‖X z x‖ ≤ min ε 1 := by
    have e : ‖X z x‖ ≤ B*z.b.weight := by simpa [X,ScalePatch.X] using z.low x hx 0 (by decide)
    exact e.trans (z.size.trans (min_le_right _ _))
  have sw (z : I) (x) (_ : x ∈ modeBall) := z.b.model_smooth x
  have sx (z : I) (x) (hx : x ∈ modeBall) := z.reg x hx

  let P := ScalePatch.normalSymbol (d:=d) (D:=D) (B:=B) (ε:=τ)
  have pm : ContDiff ℝ ∞ (fun z : ChartTriple × ChartTriple => (z.1+z.2,(0:ChartTriple))) := by
    have ad : ContDiff ℝ ∞ (fun z : ChartTriple × ChartTriple => z.1+z.2) := contDiff_fst.add contDiff_snd
    exact ad.prodMk contDiff_const
  have reg (z : I) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (P z) x := by
    have g := ((sw z x hx).add (sx z x hx)).prodMk (contDiffAt_const (c:=(0:ChartTriple)))
    have v := (coupledSymbol_smooth.contDiffAt (x:=(W z x + X z x,(0:ChartTriple)))).comp x g
    exact v
  have ps (n) : UniformJetSup P n := by
    have cw := (wx n).compact (fun i x hx => (sw i x hx).contDiffWithinAt)
    have cx := (xx n).compact (fun i x hx => (sx i x hx).contDiffWithinAt)
    have c : CompactJets P n := ((cw.prod cx).post pm).post coupledSymbol_smooth
    exact c.sup (fun i x hx => (reg i x hx).contDiffWithinAt)
  refine ⟨τ,lt_min hp (lt_min ep one_pos),ps,?_⟩
  intro ι z Y cl
  refine InteriorSystem.of_rows cp neg ?_ ((ps 1).reindex z) (fun i => reg (z i)) cl
  intro i x hx
  refine mem ((z i).exactFrame x) 0 ?_ (by simpa using ep.le)
  rw [add_zero]
  refine gram_region (z i).b.i ((z i).gram hx) ?_
  exact (norm_add_le _ _).trans (add_le_add (bg (z i).b x hx [] (by simp [Short]) le_rfl)
    ((sm (z i) x hx).trans (min_le_right _ _)))

end Ricci5.Kummer.Forms.IndependentMarking
