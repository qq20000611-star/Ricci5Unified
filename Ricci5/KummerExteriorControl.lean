import Ricci5.KummerExteriorRoughZero
import Ricci5.KummerPhysicalExteriorEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The exterior equation is needed only where the corresponding point
is exterior at the given scale. Every fixed regular lift eventually is. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
variable {P : ℕ → BackgroundScale} {H : ℕ → Energy} {u f : ℕ → OneForm}
  {m : ℕ → R → Mat} {ν M ε c : ℝ} {e : ℕ → ℝ} {y : ℕ → Resolved}


structure ExteriorControl (P : ℕ → BackgroundScale) (H : ℕ → Energy) (u f : ℕ → OneForm)
    (m : ℕ → R → Mat) (c : ℝ) : Prop where
  positive : 0<c
  equation : ∀ n, ExteriorEquation (P n) (H n) (u n) (f n) (m n)
  flat : FlatCone.FlatControl Exterior.domain c m
  reg : OpenC2Bounds Exterior.domain (fun n => onCover (u n))

theorem ExteriorControl.subseq (h : ExteriorControl P H u f m c) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    ExteriorControl (P ∘ φ) (H ∘ φ) (u ∘ φ) (f ∘ φ) (m ∘ φ) c :=
  ⟨h.positive,fun n => h.equation (φ n),h.flat.subseq hm,h.reg.subseq hm⟩

theorem ExteriorControl.bound (h : ExteriorControl P H u f m c) (N : Normalized P ν H u f M e) :
    Exterior.Bounds (fun n => (P n).a) ν M e m (fun n => onTorus (u n)) := by
  intro x hx
  have reg : quotientPoint (wrap x) ∈ regular := regular_of_not_half hx
  let z := windowParam (wrap x) (center (wrap x) reg)
  have eq : blowdown z = quotientPoint (wrap x) := center_eq _ _
  have r : blowdown z ∈ regular := eq.symm ▸ reg
  filter_upwards [eventually_exterior N.cutoff r,N.bound,N.force] with n ext hb hf
  have site : FlatSite (P n) z (wrap x) := ⟨eq.symm,reg,ext⟩
  have left := hb z
  have right := hf z
  rw [(h.equation n).size_eq _ site] at left right
  refine ⟨left,?_⟩
  change Exterior.factor (P n).a (ν+2) (wrap x) *
    Dilation.dualLength (m n x) (roughOne (m n) (onCover (u n)) x) ≤ e n
  rwa [(h.equation n).equation x reg ext]

theorem ExteriorControl.exclude (h : ExteriorControl P H u f m c) (N : Normalized P ν H u f M e)
    (he : 0<ε) (peak : ∀ᶠ n in atTop, ε ≤ size (P n) ν (H n) (u n) (y n))
    (marks : FlatMarks P y) : False := by
  obtain ⟨t,p,ht,hp,site⟩ := marks
  obtain ⟨x,hx,rel⟩ := Exterior.lift_moving ht
  have small := Exterior.no_peak h.positive N.lo N.hi N.collapse N.small (h.bound N)
    h.flat h.reg (fun n => onTorus_odd (u n)) (Exterior.rep_mem hp) hx he
  obtain ⟨n,hn,eq,low⟩ := (small.and (rel.and peak)).exists
  have valid : FlatSite (P n) (y n) (wrap (x n)) := eq.symm ▸ site n
  rw [(h.equation n).size_eq _ valid] at low
  exact low.not_gt hn

end Physical
end Ricci5.Kummer.Concentration
