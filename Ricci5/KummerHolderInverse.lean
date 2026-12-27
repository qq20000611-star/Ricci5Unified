import Ricci5.KummerHolderCubes
import Ricci5.KummerHolderWeight
import Ricci5.KummerBanachInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Existence for arbitrary locally Hölder covectors, without assuming a
bounded approximating sequence. The bound for the smoothing procedure can
depend on the background. The inverse constants in the approximation norm
are independent of that bound. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

open Localize
variable {P : BackgroundScale} {ν α δ C D : ℝ} {f : OneForm}
  {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

theorem Localize.Smoothing.approximation (q : Smoothing f α) (P : BackgroundScale)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n, sourceSize P lo ha hb (read_smooth (q.covector P n)) ≤ B) ∧
      BoundedApproximation P lo ha hb B f := by
  obtain ⟨F,hF,s⟩ := q.weight_bound P ν ha hb
  obtain ⟨G,_,t⟩ := holder_charts_bounded P ν q lo ha hb
  have nonneg := hF.trans (le_max_left F G)
  have h (n : ℕ) : sourceSize P lo ha hb (read_smooth (q.covector P n)) ≤ max F G := by
    rw [sourceSize_tests,q.read_covector]
    exact ⟨nonneg,fun y => (s n y).trans (le_max_left _ _),
      ForcingBound.mono (t n) (le_max_right _ _)⟩
  exact ⟨_,nonneg,h,q.covector P,h,q.tendsto_covector P⟩

theorem Localize.LocallyHolder.bounded (h : LocallyHolder f α) (P : BackgroundScale)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃ F, BoundedApproximation P lo ha hb F f := by
  obtain ⟨q⟩ := h.smoothing ha
  obtain ⟨F,_,_,b⟩ := q.approximation P lo ha hb
  exact ⟨F,b⟩

/-- Every locally Hölder section lifts to a unique member of the Banach
source space, independently of the partition and the mollifier. -/
theorem Localize.LocallyHolder.lift (h : LocallyHolder f α) (P : BackgroundScale)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃! a : ApproxSource P lo ha hb, ApproxSource.toForm a = f := by
  obtain ⟨B,bd⟩ := h.bounded P lo ha hb
  exact ⟨ApproxSource.ofBound bd, rfl, fun _ e => ApproxSource.toForm_injective P lo ha hb e⟩

/-- No approximability hypothesis in the existence or uniqueness
statement. Every a priori estimate uses the intrinsic approximation
norm of the actual source. -/
theorem cut_holder_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
    ∀ P : BackgroundScale, SmallScale P ε →
    ∃ L : ExtendedInverse P lo ha hb δ C D,
    ∀ f : OneForm, LocallyHolder f α →
      (∃! u : OneForm, ChartSolution P L.patch ν δ u f) ∧
      ∃ a : ApproxSource P lo ha hb, ApproxSource.toForm a = f ∧
        ∀ u, ChartSolution P L.patch ν δ u f →
          BallSolution P L.patch ν α δ (C * ‖a‖) (D * ‖a‖) u f := by
  obtain ⟨ε,d,c,k,he,hd,h1,hc,hk,H⟩ := cut_extended_inverse lo hi ha hb
  refine ⟨ε,d,c,k,he,hd,h1,hc,hk,?_⟩
  intro Q small
  obtain ⟨L⟩ := H Q small
  refine ⟨L,?_⟩
  intro v hv
  obtain ⟨a,rfl,_⟩ := hv.lift Q lo ha hb
  have h := L.solves a
  refine ⟨⟨L.extend a,h.classical,fun _ hu => hu.unique h.classical hd⟩,a,rfl,?_⟩
  intro u hu
  rw [(L.iff_solution a u).mp hu]
  exact h

end Ricci5.Kummer.RealGeometry
