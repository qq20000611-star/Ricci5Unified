import Ricci5.KummerBianchiProfile
import Ricci5.KummerAreaParameter
import Ricci5.KummerAreaCoeffJets
import Ricci5.KummerForwardLocal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform spatial Hölder bounds on every period derivative of the
Christoffel symbols of the varying unnormalized Kummer metric.
The parameter interval is independent of the chart and the order. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder
local notation "∞" => (⊤ : ℕ∞)

theorem gamma_profile_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : (ℝ × X) → SecondOrder.MetricField} {z : (ℝ × X) × E}
    (sm : ∀ i j, ContDiffAt ℝ ∞ (fun w : (ℝ × X) × E => g w.1 w.2 i j) z)
    (det : (g z.1 z.2).det ≠ 0) (i j k : I) :
    ContDiffAt ℝ ∞ (fun w : (ℝ × X) × E => christoffel (g w.1) w.2 i j k) z := by
  have inv := profile_inverse_smooth (A:=fun w : (ℝ × X) × E => g w.1 w.2) sm det
  have part (a b l : I) : ContDiffAt ℝ ∞
      (fun w : (ℝ × X) × E => partialDeriv (fun x => g w.1 x b l) a w.2) z :=
    (spatial_smooth (sm b l)).clm_apply contDiffAt_const
  exact contDiffAt_const.mul (ContDiffAt.sum (s:=Finset.univ) fun a _ =>
    (inv i a).mul (((part j k a).add (part k j a)).sub (part a j k)))

theorem cylinder_scalar_boxes {X J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Finite J] {S : Set X} {o : X → E} {α δ t ρ : ℝ} {F : J → (ℝ × X) × E → ℝ}
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1)
    (hs : IsCompact S) (ho : Continuous o)
    (sm : ∀ j z, z ∈ chartCylinder S o t ρ δ → ContDiffAt ℝ ∞ (F j) z) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ u ∈ closedBall t ρ, ∀ j,
      Box (closedBall (o q) (δ/2)) (δ/2) α
        (fun x => iteratedDeriv n (fun c => F j ((c,q),x)) u) M := by
  let G (j : J) (w : (ℝ × X) × E) :=
    iteratedDeriv n (fun c => F j ((c,w.1.2),w.2)) w.1.1
  choose A pos val _ osc using fun j : J => cylinder_bound (F:=G j) hs ho
    (fun z hz => (cylinder_param_smooth (sm j z hz) n).of_le (by simp))
  obtain ⟨N,upper⟩ := (Set.finite_range A).bddAbove
  let M := max 1 N
  have hm : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M,hm,?_⟩
  intro q hq u hu j
  have up : A j ≤ M := (upper (Set.mem_range_self j)).trans (le_max_right _ _)
  have inc := closedBall_subset_closedBall (x:=o q) (half_lt_self hd).le
  refine ⟨hm.le,?_,?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (val j ((u,q),x) ⟨hu,hq,inc hx⟩).trans up
  · intro x hx y hy
    have size : dist x y ≤ 1 := by
      linarith [dist_triangle_right x y (o q),mem_closedBall.mp hx,mem_closedBall.mp hy]
    have pow : dist x y ≤ dist x y ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
    have scale : (δ/2)^α ≤ 1 :=
      Real.rpow_le_one (half_pos hd).le ((half_lt_self hd).le.trans le) ha.le
    rw [← Real.norm_eq_abs,← dist_eq_norm x y]
    refine (mul_le_of_le_one_left (norm_nonneg (G j ((u,q),x) - G j ((u,q),y))) scale).trans ?_
    exact (osc j q hq u hu x (inc hx) y (inc hy)).trans (mul_le_mul up pow dist_nonneg hm.le)

theorem period_gamma_box {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ)
    (le : δ ≤ 1/4) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}, SmallScale P r →
      (∀ y, (p y).valid P y δ) → ∀ u ∈ ball (0:ℝ) ρ, ∀ y i j k,
      (∀ x ∈ closedBall (p y).center (δ/2), ContDiffAt ℝ ∞
        (fun t => christoffel (areaPath P p (areaCoordinate t) y) x i j k) u) ∧
      ∀ n, Box (closedBall (p y).center (δ/2)) (δ/2) α
        (fun x => iteratedDeriv n
          (fun t => christoffel (areaPath P p (areaCoordinate t) y) x i j k) u) (D n) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  obtain ⟨ρ,_,hr,_,map,coordSm,_⟩ := area_parameter (η:=1/2) (by norm_num)
  have inc : closedBall (0:ℝ) (ρ/2) ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hr)
  let F (j : I × I × I) (z : (ℝ × AreaLabel) × E) :=
    christoffel (areaProfile (areaCoordinate z.1.1,z.1.2)) z.2 j.1 j.2.1 j.2.2
  have sm (j : I × I × I) (z) (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 0 (ρ/2) δ) :
      ContDiffAt ℝ ∞ (F j) z := by
    have hc := coordSm.contDiffAt (isOpen_ball.mem_nhds (inc hz.1))
    have d : ContDiffAt ℝ ∞ (fun w : (ℝ × AreaLabel) × E =>
        ((areaCoordinate w.1.1,w.1.2),w.2)) z :=
      ((hc.comp z (contDiffAt_fst.comp z contDiffAt_fst)).prodMk
        (contDiffAt_snd.comp z contDiffAt_fst)).prodMk contDiffAt_snd
    let w := ((areaCoordinate z.1.1,z.1.2),z.2)
    have hw : w ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ :=
      ⟨ball_subset_closedBall (map (inc hz.1)),hz.2⟩
    exact (gamma_profile_smooth (g:=areaProfile) (h.smooth w hw) (h.nonsingular w hw)
      j.1 j.2.1 j.2.2).comp z
        (f:=fun w : (ℝ × AreaLabel) × E => ((areaCoordinate w.1.1,w.1.2),w.2)) d
  choose D pos bound using cylinder_scalar_boxes ha hb hd (le.trans (by norm_num))
    h.compact h.centers sm
  refine ⟨min ε capScaleThreshold,ρ/2,D,lt_min he capScaleThreshold_pos,half_pos hr,pos,?_⟩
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
      (fun t => christoffel (areaPath P p (areaCoordinate t) y) x i j k) =ᶠ[𝓝 u]
        (fun t => F (i,j,k) ((t,q),x)) := by
    filter_upwards [isOpen_ball.mem_nhds (inc hu)] with t ht
    have germ : areaProfile (areaCoordinate t,q) =ᶠ[𝓝 x] areaPath P p (areaCoordinate t) y :=
      (areaPath_eq cs valid le (ball_subset_closedBall (map ht)) y).eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx))
    exact gamma_germ germ.symm i j k
  constructor
  · intro x hx
    have hx' : x ∈ closedBall (areaCenter q) δ := by
      rw [hc]
      exact closedBall_subset_closedBall (half_lt_self hd).le hx
    have d : ContDiffAt ℝ ∞ (fun t : ℝ => ((t,q),x)) u :=
      (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
    have hsm : ContDiffAt ℝ ∞ (fun t => F (i,j,k) ((t,q),x)) u :=
      (sm (i,j,k) ((u,q),x) ⟨hu,hq,hx'⟩).comp u (f:=fun t => ((t,q),x)) d
    exact hsm.congr_of_eventuallyEq (eq x hx)
  · intro n
    have b := bound n q hq u hu (i,j,k)
    rw [hc] at b
    exact b.of_eqOn fun x hx => ((eq x hx).iteratedDeriv n).self_of_nhds.symm

end Ricci5.Kummer.RealGeometry
