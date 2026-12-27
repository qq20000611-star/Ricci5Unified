import Ricci5.KummerBoltPassJoint
import Ricci5.KummerBoltSampleDecay

/-! # The constrained finite solutions supply all three moments of the genuine limit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltPass

set_option synthInstance.maxHeartbeats 100000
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

open MeasureTheory

theorem valid (w : Optics.Batch (L:=L) e p n) (f : ∀ i, Focus (w.index i))
    (i₀ : Tip) (m : Fin 3) (i : ℕ) :
    Continuous (draw c (f i) i₀ (w.U i)) ∧
    (∫ v, ⟪modeField 1 m v,draw c (f i) i₀ (w.U i) v⟫ ∂chartVol one_pos) = 0 := by
  have l := (w.reply i).record.classical (f i).time i₀ (f i).u
  have h := (w.reply i).orthogonal _ (f i).time i₀ (Circle.exp (f i).u)
  rw [TestZone.at_exp fits] at h
  exact ⟨BoltMoment.probe_cont (f i).positive l _,
    BoltMoment.null (f i).positive (f i).band (f i).square l h _ m⟩

variable (k : Run w σ f V b T t)
include k

theorem moment (i₀ : Tip) : Nonempty (Kato.Moment p
    (BoltProfile.field (BoltTensor.sectionAt live (ancient w σ f b i₀) t 0))) := by
  obtain ⟨C,c₀,a⟩ := SpanGauge.uniform w
  refine ⟨⟨fun _ => modeField 1,fun i => draw c (f i) i₀ (w.U i),1,2,25600*C,
    one_pos,by norm_num,by positivity,?_,fields k i₀,?_⟩⟩
  · exact fun m _ => (mode_cont one_pos m).continuousAt.tendsto.comp tendsto_snd
  intro m
  filter_upwards [a] with i g
  obtain ⟨b,h⟩ := valid w f i₀ m i
  refine ⟨((mode_cont one_pos m).inner b).aestronglyMeasurable,?_,?_,h⟩
  · exact ae_of_all _ fun v => by rw [mode_size,one_pow,mul_one]
  exact ae_of_all _ fun v => BoltSample.decay c₀.le g (f i) i₀ v

end Ricci5.BoltPass
