import Ricci5.KummerCoreHolder
import Ricci5.KummerWindowHolder
import Ricci5.KummerShellHolder
import Ricci5.KummerLiftHolder
import Ricci5.KummerUniformDerivativeCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Every point of a sufficiently small background is strictly inside a
physical test cube. The normalized source tests therefore detect local
Hölder regularity, including across the exceptional locus. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

open Localize

def TestCover (P : BackgroundScale) : Prop :=
  ∀ y : Resolved, ∃ (c : LocalPatch) (h : ℝ) (x : E),
    0 < h ∧ h ≤ 1 ∧ Admissible P h c ∧ x ∈ ball (0:E) h ∧ AtCoordinate P y x c

theorem small_test_cover :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : BackgroundScale, SmallScale P ε → TestCover P := by
  obtain ⟨ε,d,C,he,hd,_,H⟩ := uniform_normalized_gradient_cover 0 0
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨ε,he,?_⟩
  intro P small y
  obtain ⟨c,h,dh,h1,ad,⟨x,hx,site⟩,_⟩ := H P small y
  exact ⟨c,h,x,hd.trans_le dh,h1,ad,closedBall_subset_ball (by linarith : h/4 < h) hx,site⟩

variable {P : BackgroundScale} {ν α F : ℝ} {u : OneForm}

theorem TestCover.holder_near (cov : TestCover P) (ha : 0 < α) (hb : α < 1)
    (src : SourceCharts P ν α u F) (y : Resolved) :
    ∃ G : SurfaceFrame y,
      UniformHolderNear α (fun _ => representative u G.index) G.parameter.val := by
  obtain ⟨c,h,x,hh,h1,ad,hx,site⟩ := cov y
  cases c with
  | core b i p =>
    obtain ⟨q,hit,e⟩ := site
    have H := core_rep_holder ha hb src hh h1 ad hx
    rw [e] at H
    exact ⟨⟨.cap b i,q,hit⟩,H⟩
  | shell b i r z =>
    obtain ⟨q,hit,e⟩ := site
    have hl : lead i (r • location z x) ≠ 0 := by
      rw [show lead i (r • location z x) = r • lead i (location z x) by cases i <;> rfl]
      exact smul_ne_zero (P.ha.trans_le ad.1).ne'
        (norm_pos_iff.mp (P.ha.trans_le (ad.2.2.2 x (ball_subset_closedBall hx)).1))
    have dom : encodeFlat i (r • location z x) ∈ affineDomain := e.symm ▸ q.property
    have H := lift_holder_recover ha hb hl dom (shell_lift_holder ha hb src hh h1 ad hx)
    rw [e] at H
    exact ⟨⟨.cap b i,q,hit⟩,H⟩
  | window t =>
    obtain ⟨q,hit,e⟩ := site
    have H := window_rep_holder ha hb src hh h1 ad hx
    rw [e] at H
    exact ⟨⟨.window t,q,hit⟩,H⟩

theorem TestCover.locallyHolder (cov : TestCover P) (ha : 0 < α) (hb : α < 1)
    (src : SourceCharts P ν α u F) : LocallyHolder u α := by
  intro y
  obtain ⟨G,U,hU,B,C,hC,bd,osc⟩ := cov.holder_near ha hb src y
  obtain ⟨r,hr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (G.index.domain_open.mem_nhds G.parameter.property))
  refine ⟨G,r,C,B,hr,hC,fun z hz => (inc hz).2,fun z hz => bd 0 z (inc hz).1,?_⟩
  intro z hz w hw
  rw [← dist_eq_norm]
  exact osc 0 z (inc hz).1 w (inc hw).1

end Ricci5.Kummer.RealGeometry
