import Ricci5.KummerPhysicalValues

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A fixed smooth change of coordinates and a smooth reconstruction
of a four-component field preserve a uniform local Hölder bound. -/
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

variable {h s M H : ℝ} {T F : E → E}

theorem smooth_lip_ball (d : ContDiff ℝ (⊤ : ℕ∞) F) (o : E) (r : ℝ) :
    ∃ L : ℝ, 0≤L ∧ ∀ x∈closedBall o r, ∀ y∈closedBall o r,
      ‖F x-F y‖≤L*‖x-y‖ := by
  have d1 : ContDiff ℝ 1 F := d.of_le (by simp)
  obtain ⟨L,hL⟩ := (isCompact_closedBall o r).exists_bound_of_continuousOn
    (d1.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro x hx y hy
  exact (convex_closedBall o r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => d.differentiable (by norm_num) z)
    (fun z hz => (hL z hz).trans (le_max_right _ _)) hy hx

theorem read_estimate (ha : 0≤α) (hs : 0<s) (m : 0≤M) (k : 0≤H)
    (pos : MapsTo T (closedBall p s) (closedBall 0 h))
    (dt : ContDiff ℝ (⊤ : ℕ∞) T) (df : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ J : ℝ, ∀ a : E → E, (∀ j, (∀ x∈closedBall (0:E) h, |a x j|≤M) ∧
      HolderOn (entries a j) (closedBall 0 h) α H) →
      ∀ j, Box (closedBall p s) s α (entries (F ∘ a ∘ T) j) J := by
  obtain ⟨A,pa,la⟩ := smooth_lip_ball dt p s
  obtain ⟨B,pb,lb⟩ := smooth_lip_ball df 0 M
  obtain ⟨V,hV⟩ := (isCompact_closedBall (0:E) M).exists_bound_of_continuousOn df.continuous.continuousOn
  let N := s^α*(B*(H*A^α))
  have nn : 0≤N := by unfold N; positivity
  refine ⟨max V N,?_⟩
  intro a data j
  have fit (x : E) (hx : x∈closedBall p s) : a (T x) ∈ closedBall (0:E) M :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg m).mpr fun i => (data i).1 _ (pos hx))
  refine ⟨nn.trans (le_max_right _ _),fun x hx =>
    (norm_le_pi_norm (F (a (T x))) j).trans ((hV _ (fit x hx)).trans (le_max_left _ _)),?_⟩
  intro x hx y hy
  have ab : ‖a (T x)-a (T y)‖≤H*‖T x-T y‖^α :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (data i).2 _ (pos hx) _ (pos hy)
  have pow := Real.rpow_le_rpow (norm_nonneg _) (la _ hx _ hy) ha
  rw [Real.mul_rpow pa (norm_nonneg _)] at pow
  have z := (lb _ (fit x hx) _ (fit y hy)).trans (mul_le_mul_of_nonneg_left
    (ab.trans (mul_le_mul_of_nonneg_left pow k)) pb)
  calc
    _ ≤ s^α * (B * (H * (A^α * ‖x-y‖^α))) :=
      mul_le_mul_of_nonneg_left ((norm_le_pi_norm (F (a (T x))-F (a (T y))) j).trans z)
        (Real.rpow_nonneg hs.le _)
    _ = N * ‖x-y‖^α := by unfold N; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

end Physical
end Ricci5.Kummer.Concentration
