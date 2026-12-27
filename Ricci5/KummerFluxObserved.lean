import Ricci5.KummerFluxTransfer
import Ricci5.KummerPortalTest

/-! # Chart-independent measurement at a point of the spatial manifold -/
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

def Captured (i : Stage L) (U : Tensor) (t : ℝ) (P : FiveManifold) (J₀ : ℝ) : Prop :=
  ∀ A : Site, Good patch A P → J₀ = sampled (Canvas.plate patch A.index)
    (Rhythm.line L i.l i.H t (height (A.chart P))) (A.take U) (t,A.chart P)

def seen (i : Stage L) (U : Tensor) (K : Sheet C2) (t : ℝ) (x : E) (q : C2) :=
  sampled K (Rhythm.line L i.l i.H t (x 0))
    (move x (flat (q,x 0)) (component U)) (t,flat (q,x 0))

theorem in_window (c : Captured i U t (Outside.project x) J₀) (e : 0 < ρ x)
    (f : (Outside.project x).1 ∈ Kummer.exterior patch) :
    J₀ = seen i U Shelter.plain t x 0 := by
  obtain ⟨o,r⟩ := arc_at (x 0)
  have k := Outside.center e r
  have j : axisPt (x 0) = flat (0,x 0) := by
    ext a; fin_cases a <;> simp [axisPt,AxisHeat.e]; all_goals rfl
  rw [j] at k
  let A := Outside.window ((Outside.positive _).mp e) o
  have l : Good patch A (Outside.project x) := ⟨k.mem,f⟩
  rw [c A l,show A.chart (Outside.project x) = flat (0,x 0) from k.chart]
  simp only [seen,sampled,height,flat.symm_apply_apply,Portal.window_sample k]
  rfl

theorem scaled_seen (h : See i U N K t x p) (u : Active i U N)
    (e : 0 < ρ x) (j : t ∈ Icc 0 i.T)
    (f : Magnify.Matches r s H K w.value q)
    (a : Magnify.Related r s (Rhythm.line L i.l i.H t (x 0)) w) (l : p = r • q) :
    energy (H.input w q) ((sample (component U) (t,x)).dilate r) =
      r^4 * seen i U K t x p := by
  have g := magnify h.toReady f a (by simp only [lateral,flat.symm_apply_apply,l])
  rw [Portal.moved (Outside.smooth u.regular e j)] at g
  exact g

end Ricci5.Flux

