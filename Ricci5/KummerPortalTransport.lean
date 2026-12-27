import Ricci5.KummerPortalEncode

/-! # Transport of the exterior observer into either affine cap -/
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

open Outside (component Reads Stem Above ρ)
open CapRead (site)
variable {y u₀ : E} {B : Site} {o : Arc}

theorem affine_bridge {τ : Transition (flat (q,t))}
    (j : lead d q ≠ 0)
    (m : τ.φ =ᶠ[𝓝 (flat (q,t))] fun z => flat (encodeFlat d (lateral z),height z)) :
    Canvas.Bridge τ 1 (encodeFlat d) := by
  have a := m.self_of_nhds
  refine ⟨one_pow _,?_,?_⟩
  · rw [lateral,flat.symm_apply_apply]
    exact Reframe.encode_smooth j
  filter_upwards [(Canvas.near _).eventually m] with z e
  rw [e,a,Canvas.point_apply,Canvas.point_apply]
  simp only [Mount.map,lateral,height,flat.symm_apply_apply,one_mul]

def See (i : Stage L) (U N : Tensor) (H : Sheet C2) (t : ℝ) (x : E) (q : C2) :=
  Law i.T H (Rhythm.line L i.l i.H t (x 0))
    (move x (flat (q,x 0)) (component U)) (move x (flat (q,x 0)) (component N)) (t,flat (q,x 0))

theorem Active.punctured (h : Active i U N) (e : Stem x b q d)
    (m : t ∈ Icc 0 i.T) : See i U N (Shelter.actual patch) t x q := by
  obtain ⟨A,u,g⟩ := Outside.reader e.pos
  have j : Reads A (A.chart (Outside.project x)) x := by rwa [g.chart]
  obtain ⟨o,k⟩ := arc_at (x 0)
  let τ := rebase (Site.step j.mem (e.mem k)) (flat (q,x 0))
  have f : τ.φ =ᶠ[𝓝 (flat (q,x 0))] fun z => flat (encodeFlat d (lateral z),height z) :=
    relative (e.change j k)
  have a : τ.φ (flat (q,x 0)) = (site b d o).chart (Outside.project x) := by
    rw [f.self_of_nhds,e.chart k]
    simp [height,lateral]
  have l : BaseMetric.Good patch (site b d o) (Outside.project x) := ⟨e.mem k,mem_univ _⟩
  have z := h.reads _ (t,(site b d o).chart (Outside.project x)) (BaseMetric.domain_mem l) m
  simp only [e.chart k,height,flat.symm_apply_apply] at z
  have r : Mark.Band (Rhythm.line L i.l i.H t (x 0)).value := h.band (t,x) m
  have n := affine_bridge e.lead_ne f
  unfold See
  refine Law.pull (τ:=τ) (R:=(site b d o).take U) (F:=(site b d o).take N)
    (K:=Canvas.plate patch (.cap b d)) ?_ ?_ n ?_
    (rebased j _ (Site.transports j.mem (e.mem k) U))
    (rebased j _ (Site.transports j.mem (e.mem k) N))
    (moves (Outside.smooth h.regular e.pos m) _)
  · rw [a,e.chart k]
    exact z
  · rw [lateral,flat.symm_apply_apply]
    exact Shelter.actual_sound r e.nonzero _
  rw [lateral,flat.symm_apply_apply]
  exact across r e.lead_ne _

end Ricci5.Portal
