import Ricci5.KummerBoltPassCenter
import Ricci5.KummerBoltPassLocal

/-! # Joint convergence with moving centre and moving observation in the open chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltPass

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas (J Fibre Tensor live assign)
open EguchiHanson EguchiHanson.Link PeriodMoments.QuaternionFrame
open Microscope (Focus atTime angle)
open BoltSample (draw coeff weight)
open AxialFamily (patch fits)
open CapLimit (place)
open Heart (field solution ancient scale gain Run)
open scoped RealInnerProductSpace
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f : ∀ i, Focus (w.index i)}
    {T t M : ℝ} {V : ALE.Spin} {b : Bool} {i₀ : Tip} {d : Bool} {q : C2}
    {I : Type*} {l : Filter I} {ι : I → ℕ} {Y₀ : I → Y} {z : Y}

variable (k : Run w σ f V b T t)
include k

theorem observation {W : I → OpenChart} {v : OpenChart}
    (a : Tendsto ι l p) (h : Tendsto W l (𝓝 v)) (i₀ : Tip) :
    Tendsto (fun i => draw c (f (ι i)) i₀ (w.U (ι i)) (W i)) l
      (𝓝 (BoltProfile.field (BoltTensor.sectionAt live (ancient w σ f b i₀) t 0) v)) := by
  have u := joint k a (BoltProfile.pos_cont.continuousAt.tendsto.comp h) i₀ false
  have d := card.continuousAt.tendsto.comp (h.prodMk_nhds u)
  have q : ∀ᶠ i in l, weight (f (ι i)) (W i) = 1 :=
    BoltSample.interior ((Heart.small w f).comp a)
      (Eventually.of_forall fun i => (f (ι i)).positive) h
  apply d.congr'
  filter_upwards [q] with i g
  rw [BoltSample.draw_eq,g,one_smul]
  rfl

theorem fields (i₀ : Tip) :
    Weighted.Joint p (fun i => draw c (f i) i₀ (w.U i))
      (BoltProfile.field (BoltTensor.sectionAt live (ancient w σ f b i₀) t 0)) :=
  fun _ => observation k tendsto_fst tendsto_snd i₀

end Ricci5.BoltPass
