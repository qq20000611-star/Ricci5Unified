import Ricci5.KummerFluxObserved

/-! # Lifting a flat exterior observation through either type of chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space Sharp Change)
open ALE (Spin)
open Pencil (Sheet Stroke Input)
open Canvas (Room sample frame)
open BaseMetric (height lateral Good)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

variable [FlatShape] {U N : Tensor} {A : Site}
open Kummer.Main (Setup)
open AxialFamily (fits patch)
open Panel (Stage)
variable {L : Setup} {i : Stage L} {P : FiveManifold}

open Outside (component Reads Stem Above ρ)
open CapRead (site)
open Portal (Active See move)
variable {y u₀ : E} {B : Site} {o : Arc} {J₀ : ℝ}

theorem punctured (c : Captured i U t (Outside.project x) J₀) (h : Active i U N)
    (e : Stem x b q d) (m : t ∈ Icc 0 i.T) :
    J₀ = seen i U (Shelter.actual patch) t x q := by
  obtain ⟨A,u,g⟩ := Outside.reader e.pos
  have j : Reads A (A.chart (Outside.project x)) x := by rwa [g.chart]
  obtain ⟨o,k⟩ := arc_at (x 0)
  let τ := Portal.rebase (Site.step j.mem (e.mem k)) (flat (q,x 0))
  have f : τ.φ =ᶠ[𝓝 (flat (q,x 0))] fun z => flat (encodeFlat d (lateral z),height z) :=
    Portal.relative (e.change j k)
  have a : τ.φ (flat (q,x 0)) = (site b d o).chart (Outside.project x) := by
    rw [f.self_of_nhds,e.chart k]
    simp [height,lateral]
  have l : Good patch (site b d o) (Outside.project x) := ⟨e.mem k,mem_univ _⟩
  have z := h.reads _ (t,(site b d o).chart (Outside.project x)) (BaseMetric.domain_mem l) m
  have r : Mark.Band (Rhythm.line L i.l i.H t (x 0)).value := h.band (t,x) m
  have n := Portal.affine_bridge e.lead_ne f
  have p : Mount.Fits (Shelter.actual patch) (Canvas.plate patch (.cap b d)) (encodeFlat d)
      (Rhythm.line L i.l i.H t (x 0)).value (lateral (flat (q,x 0))) := by
    rw [lateral,flat.symm_apply_apply]
    exact Portal.across r e.lead_ne _
  have v : height ((site b d o).chart (Outside.project x)) = x 0 := by
    rw [e.chart k,height,flat.symm_apply_apply]
  have u₁ := z.toReady
  simp only [v] at u₁
  have h₀ := pull n (Portal.rebased j _ (Site.transports j.mem (e.mem k) U))
    p (h.punctured e m).toReady (by rw [a]; exact u₁)
  rw [a] at h₀
  rw [c _ l,v]
  exact h₀.symm

theorem scaled_puncture (c : Captured i U t (Outside.project x) J₀) (h : Active i U N)
    (e : Stem x b (r • q) d) (m : t ∈ Icc 0 i.T)
    (f : Magnify.Matches r s H (Shelter.actual patch) w.value q)
    (a : Magnify.Related r s (Rhythm.line L i.l i.H t (x 0)) w) :
    energy (H.input w q) ((sample (component U) (t,x)).dilate r) = r^4 * J₀ := by
  rw [punctured c h e m]
  exact scaled_seen (h.punctured e m) h e.pos m f a rfl

theorem euclidean (c : Captured i U t (Outside.project x) J₀) (h : Active i U N)
    (e : 0 < ρ x) (g : (Outside.project x).1 ∈ Kummer.exterior patch)
    (j : t ∈ Icc 0 i.T) (k : 0 < r) (v : Stroke) (q : C2) (a : ℝ) :
    energy ((Bearing.sheet a 0).input v q) ((sample (component U) (t,x)).dilate r) =
      r^4 * J₀ := by
  have m : ∀ b, Magnify.Matches r 1 Shelter.plain Shelter.plain b 0 := by
    intro b
    refine ⟨k,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ _ => ?_⟩
    simp [Shelter.plain]
  have u := scaled_seen (h.window e g j) h e j (m _)
    (Magnify.adjust _ _ one_ne_zero) (smul_zero r).symm
  rw [Bearing.at_zero,in_window c e g]
  rw [Portal.plain_input _ v _ q] at u
  exact u

end Ricci5.Flux

