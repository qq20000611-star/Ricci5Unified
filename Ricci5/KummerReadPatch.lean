import Ricci5.KummerPatchSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! One actual chart test suffices on a sufficiently small ball around a
given point. Its radius, change of variables, and reconstruction maps are
independent of the index of the degenerating family. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

theorem read_patch (ha : 0≤α) (prob : ∀ n, Problem (D n) ν α (u n) (f n) 1)
    {h : ℝ} (hh : 0<h) (h1 : h≤1)
    {c : ℕ → LocalPatch} (ok : ∀ᶠ n in atTop, Admissible (D n).scale h (c n))
    (fixed : ∀ n, rowWeight (-(ν+1)) h (c n)=rowWeight (-(ν+1)) h (c 0))
    {T : E → E} (dt : ContDiff ℝ (⊤ : ℕ∞) T) (tz : T p = 0)
    {F : ℝ → E → E} (df : ∀ δ, ContDiff ℝ (⊤ : ℕ∞) (F δ))
    (v : ℕ → ℝ → OneForm → E → E)
    (read : ∀ n, Admissible (D n).scale h (c n) → ∀ x, T x∈closedBall 0 h →
      ∀ δ w, v n δ w x=F δ (patchForm (D n).scale (c n) (-δ) w (T x))) :
    FieldsAt p α (fun n => v n ν (u n)) (fun n => v n (ν+2) (f n)) := by
  have near : ∀ᶠ x in 𝓝 p, T x∈closedBall 0 h :=
    (dt.continuous.tendsto p).eventually (by rw [tz]; exact closedBall_mem_nhds _ hh)
  obtain ⟨s,hs,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  have fit : MapsTo T (closedBall p s) (closedBall 0 h) := fun _ hx => sub hx
  let W := rowWeight (-(ν+1)) h (c 0)
  have pos : 0<W := rowWeight_pos _ hh _
  obtain ⟨J,est⟩ := read_estimate (F:=F (ν+2)) (H:=1/(W*h^α)) (M:=1/W)
    ha hs (by positivity) (by positivity) fit dt (df _)
  refine ⟨s,J,hs,?_⟩
  filter_upwards [ok] with n hn
  have sm := patch_smooth (prob n).smooth hn (-ν)
  refine ⟨((df ν).comp_contDiffOn (sm.comp dt.contDiffOn fit)).congr
    (fun x hx => read n hn x (fit hx) ν (u n)),?_⟩
  have bound := est (patchForm (D n).scale (c n) (-(ν+2)) (f n)) (by
    intro j
    have rhs := (prob n).charts _ h hh h1 hn j
    rw [fixed n] at rhs
    exact rhs)
  intro j
  refine box_congr (bound j) ?_
  intro x hx
  simp only [entries,Function.comp_apply,read n hn x (fit hx)]

end Physical
end Ricci5.Kummer.Concentration
