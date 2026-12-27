import Ricci5.KummerPeriodGammaBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform Hölder estimates for all derivatives of the Christoffel
symbols with respect to relative length. The compact parameter cylinder
covers the entire closed half-radius interval around one. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

theorem raw_gamma_box {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ)
    (le : δ ≤ 1/4) :
    ∃ (r : ℝ) (D : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < D n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}, SmallScale P r →
      (∀ y, (p y).valid P y δ) → ∀ u ∈ ball (1:ℝ) (1/2), ∀ y i j k,
      (∀ x ∈ closedBall (p y).center (δ/2), ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => christoffel (areaPath P p t y) x i j k) u) ∧
      ∀ n, Box (closedBall (p y).center (δ/2)) (δ/2) α
        (fun x => iteratedDeriv n
          (fun t => christoffel (areaPath P p t y) x i j k) u) (D n) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  let F (j : I × I × I) (z : (ℝ × AreaLabel) × E) :=
    christoffel (areaProfile z.1) z.2 j.1 j.2.1 j.2.2
  have sm (j : I × I × I) (z) (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ) :
      ContDiffAt ℝ (⊤ : ℕ∞) (F j) z :=
    gamma_profile_smooth (g:=areaProfile) (h.smooth z hz) (h.nonsingular z hz)
      j.1 j.2.1 j.2.2
  choose D pos bound using cylinder_scalar_boxes ha hb hd (le.trans (by norm_num))
    h.compact h.centers sm
  refine ⟨min ε capScaleThreshold,D,lt_min he capScaleThreshold_pos,pos,?_⟩
  intro P p small valid u hit y i j k
  have ps : SmallScale P ε := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have cs : SmallScale P capScaleThreshold := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  let q := areaLabel P (p y)
  have hq : q ∈ areaLabels ε δ := areaLabel_mem ps (valid y)
  have hc : areaCenter q = (p y).center := areaLabel_center _ _
  have hu := ball_subset_closedBall hit
  have eq (x : E) (hx : x ∈ closedBall (p y).center (δ/2)) :
      (fun t => christoffel (areaPath P p t y) x i j k) =ᶠ[𝓝 u]
        (fun t => F (i,j,k) ((t,q),x)) := by
    filter_upwards [isOpen_ball.mem_nhds hit] with t ht
    have germ : areaProfile (t,q) =ᶠ[𝓝 x] areaPath P p t y :=
      (areaPath_eq cs valid le (ball_subset_closedBall ht) y).eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx))
    exact gamma_germ germ.symm i j k
  constructor
  · intro x hx
    have hx' : x ∈ closedBall (areaCenter q) δ := by
      rw [hc]
      exact closedBall_subset_closedBall (half_lt_self hd).le hx
    have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => ((t,q),x)) u :=
      (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => F (i,j,k) ((t,q),x)) u :=
      (sm (i,j,k) ((u,q),x) ⟨hu,hq,hx'⟩).comp u (f:=fun t => ((t,q),x)) d
    exact hsm.congr_of_eventuallyEq (eq x hx)
  · intro n
    have b := bound n q hq u hu (i,j,k)
    rw [hc] at b
    exact b.of_eqOn fun x hx => ((eq x hx).iteratedDeriv n).self_of_nhds.symm

end Ricci5.Kummer.RealGeometry
