import Ricci5.KummerPhysicalLengths

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single metric, one-form and source on the resolved surface.
The equation is expressed in the original cap coordinates. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical

def SizeBound (P : BackgroundScale) (ν : ℝ) (H : Energy) (u : OneForm) (M : ℝ) : Prop :=
  ∀ y, size P ν H u y ≤ M

structure CapEquation (H : Energy) (u f : OneForm) (g : Tip → Bool → R → Mat) : Prop where
  metric : ∀ b i (q : affineDomain), Represents H (capTangent b i q) (g b i (coord q.val))
  equation : ∀ b i (q : affineDomain),
    roughOne (g b i) (CapBlowup.original u b i) (coord q.val) =
    CapBlowup.original f b i (coord q.val)

variable {P : BackgroundScale} {H : Energy} {u f : OneForm} {g : Tip → Bool → R → Mat}
  {ν M ε c : ℝ}

theorem CapEquation.bound (h : CapEquation H u f g)
    (hb : SizeBound P ν H u M) (b : Tip) :
    CapBlowup.PointBound P ν u b (g b) M := by
  intro i q
  exact (cap_size (h.metric b i q)).ge.trans (hb _)

theorem CapEquation.force (h : CapEquation H u f g)
    (hb : SizeBound P (ν+2) H f ε) (b : Tip) :
    CapBlowup.ForcingBound P ν u b (g b) ε := by
  intro i q
  rw [h.equation b i q]
  exact (cap_size (P:=P) (ν:=ν+2) (u:=f) (h.metric b i q)).ge.trans (hb _)

theorem CapEquation.peak (h : CapEquation H u f g) {y : Resolved}
    (hp : c ≤ size P ν H u y) : CapBlowup.Peak P ν u g y c := by
  rintro b i q rfl
  exact hp.trans_eq (cap_size (h.metric b i q))

end Physical
end Ricci5.Kummer.Concentration
