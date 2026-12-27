import Ricci5.KummerPortalLaw
import Ricci5.KummerRhythmCascade

/-! # Local source law in each chart for a fixed open-time slab -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Portal

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Pencil (Sheet Stroke)
open Canvas (Room sample decode)
open BaseMetric (height lateral)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

variable [FlatShape] {U N : Tensor} {A : Site}

open Kummer.Main (Setup)
open AxialFamily (fits patch)
open Panel (Stage)
variable {L : Setup} {i : Stage L}

structure Active (i : Stage L) (U N : Tensor) : Prop where
  band : ∀ z ∈ slab i.T, Mark.Band (Rhythm.line L i.l i.H z.1 (height z.2)).value
  regular : RegularField i.T L.p.α U
  reads : ∀ (A : Site) (z : Y), z.2 ∈ BaseMetric.domain patch A → z ∈ slab i.T →
    Law i.T (Canvas.plate patch A.index) (Rhythm.line L i.l i.H z.1 (height z.2))
      (A.take U) (A.take N) z

theorem active (q : Pond.Prepared L i.l) (s : Rhythm.Safe L c i.l M)
    (w : U ∈ Pond.states L c i.l M) :
    Active i U (Rhythm.source L i.l i.H U) := by
  have j := Pond.expanded w (a:=i) rfl
  refine ⟨fun z m => ?_,Ward.regular j,?_⟩
  · rw [Rhythm.actual m]; exact i.valid.ready.band _ _
  intro A z d m
  have k := Rhythm.on_chart j (s i rfl U w) d m
  rw [Rhythm.current_at m] at k
  exact ⟨k,Rhythm.formula q s i.phase w (Canvas.smaller i.bound m) d⟩

end Ricci5.Portal
