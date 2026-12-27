import Ricci5.KummerCoveringMeasurement
import Ricci5.KummerCoveringCut

/-! # Transferring the punctured observation to an affine good chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

open CapRead (site)
open Outside (Stem Reads)

theorem punctured_view (h : Active a U V) (e : Stem x b q d) (m : t ∈ Icc 0 a.T) :
    View a U t (project x) (shellRadius 1 ((Rhythm.line L a.l a.H t (x 0)).value,q))
      (price (Shelter.actual patch) punctured (Rhythm.line L a.l a.H t (x 0)) q
        (decode (live (component U) (t,x)))) := by
  obtain ⟨A,u,g⟩ := Outside.reader e.pos
  have j : Reads A (A.chart (Outside.project x)) x := by rwa [g.chart]
  obtain ⟨o,k⟩ := arc_at (x 0)
  let τ := Portal.rebase (Site.step j.mem (e.mem k)) (flat (q,x 0))
  have f : τ.φ =ᶠ[𝓝 (flat (q,x 0))] fun z => flat (encodeFlat d (lateral z),height z) :=
    Portal.relative (e.change j k)
  have a₁ : τ.φ (flat (q,x 0)) = (site b d o).chart (Outside.project x) := by
    rw [f.self_of_nhds,e.chart k]
    simp [height,lateral]
  have l₀ : Good patch (site b d o) (Outside.project x) := ⟨e.mem k,mem_univ _⟩
  have z := h.reads _ (t,(site b d o).chart (Outside.project x)) (BaseMetric.domain_mem l₀) m
  let u₀ := Rhythm.line L a.l a.H t (x 0)
  have r : Mark.Band u₀.value := h.band (t,x) m
  have n := Portal.affine_bridge e.lead_ne f
  have p₀ : Mount.Fits (Shelter.actual patch) (Canvas.plate patch (.cap b d)) (encodeFlat d)
      u₀.value (lateral (flat (q,x 0))) := by
    rw [lateral,flat.symm_apply_apply]
    exact Portal.across r e.lead_ne _
  have v : height ((site b d o).chart (Outside.project x)) = x 0 := by
    rw [e.chart k,height,flat.symm_apply_apply]
  have u₁ := z.toReady
  simp only [v] at u₁
  have m₀ : lateral (flat (q,x 0)) = q := by rw [lateral,flat.symm_apply_apply]
  have p₁ : ContDiffAt ℝ ∞ punctured (u₀.value,lateral (flat (q,x 0))) := by
    rw [m₀]
    exact capped_regular e.nonzero _ _ _
  have v₀ : ∀ᶠ y in 𝓝 (u₀.value,lateral (flat (q,x 0))),
      punctured y = localValue (.cap b d) (y.1,encodeFlat d y.2) := by
    rw [m₀]
    have c₀ : Continuous (lead d) := by cases d; exact continuous_fst; exact continuous_snd
    filter_upwards [(c₀.continuousAt.comp continuousAt_snd).eventually_ne e.lead_ne] with y i
    exact punctured_agrees i b y.1
  have h₀ := change_price n (Portal.rebased j _ (Site.transports j.mem (e.mem k) U))
    p₀ (h.punctured e m).toReady (by rw [a₁]; exact u₁) p₁
    (local_smooth (.cap b d) r _) v₀
  rw [a₁,m₀,Portal.motion] at h₀
  refine ⟨site b d o,l₀,?_,?_⟩
  · rw [radiusAt,phaseAt,v,e.chart k,lateral,flat.symm_apply_apply]
    exact encode_radius e.lead_ne _
  rw [billAt,phaseAt,v]
  exact h₀.symm

end Ricci5.Covering
