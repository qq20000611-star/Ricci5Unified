import Ricci5.KummerSafetyFrames
import Ricci5.KummerSafetyCompact

/-! # Positive fibres in the two model families imply global positivity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}

open CapRead (site realPoint)
open CapScale (dilate)
theorem from_cap (q : Core a) (e : Definite (capBase q + cap q U)) :
    allAt a U q.t (realPoint q.b q.d (dilate q.mass q.p) q.u) := by
  obtain ⟨b,w⟩ := arc_at q.u
  have p := CapLens.inner q.positive q.small.le (q.bound.trans (by norm_num))
  apply lift (CapRead.entry q.b q.d p w)
  apply pull_back (D:=CapLens.basis q.positive)
  rw [sum,Pi.add_apply,map_add,map_add]
  rw [capBase,cap_read q _ w,cap_read q _ w] at e
  exact e

theorem pointwise (p : ∀ t ∈ Icc 0 a.T, ∀ P, allAt a U t P) : Rhythm.Positive a U := by
  intro A z m n
  have q := p _ n _ A m.2.1
  have v : Mark.Band (BaseMetric.period a.path z) := a.valid.ready.band _ _
  have b := BaseMetric.read_reference fits v m
  have e : BaseMetric.Definite
      (live (A.take (BaseMetric.reference fits a.path)) z + live (A.take U) z) := by
    rw [sum,Pi.add_apply,map_add] at q
    exact q
  rw [b] at e
  rw [←positive_iff,build_add] at e
  have d : Pencil.Positive (Canvas.decode (BaseMetric.localBase patch
      (BaseMetric.period a.path z) A (BaseMetric.lateral z.2)) + Canvas.decode (live (A.take U) z)) :=
    fun y hy => e _ ((map_ne_zero_iff _ BaseMetric.tangent.injective).mpr hy)
  rw [BaseMetric.localBase,Canvas.stack] at d
  rw [Canvas.definite,Residual.Jet.add_val,Canvas.sample_val,Pencil.Sheet.back_val,
    Rhythm.actual n]
  exact d

theorem cover (g : ∀ q : Probe a, Definite (farBase q + far q U))
    (h : ∀ q : Core a, Definite (capBase q + cap q U)) : Rhythm.Positive a U := by
  apply pointwise
  intro t m P
  rcases Pond.place a m P with ⟨q,rfl,rfl⟩ | ⟨q,rfl,rfl⟩
  · exact from_far q (g q)
  exact from_cap q (h q)

end Ricci5.Safety
