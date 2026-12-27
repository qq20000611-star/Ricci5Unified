import Ricci5.KummerPicardPotential
import Ricci5.KummerSecondJetLimit
import Ricci5.KummerPhysicalChartInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Telescoping the coordinate derivatives of the normalized Poisson
potentials and transferring their limits to any holomorphic frame. -/
noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms RadialHodge

theorem raw_jets_at_chart {P : BackgroundScale} {c : LocalPatch} {h : ℝ} (ok : Admissible P h c)
    [Nonempty (patchIndex c).domain] {y : Resolved} {u : ℕ → Resolved → ℝ}
    (sm : ∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) (ini : u 0=(fun _ => 0))
    (cover : ∀ x, Nonempty (PotentialSeriesChart (picardIncrement u) x))
    (C : PotentialSeriesChart (picardIncrement u) y) (chart : C.chart=realizedChart ok) (radius : C.radius=h/2)
    (base : Resolved) :
    let v := normalizedPotential (picardIncrement u) base
    let e := C.chart
    let z := C.center
    ContDiffAt ℝ 2 (v ∘ e) z ∧
      Tendsto (fun n => fderiv ℝ (u n ∘ e) z) atTop (𝓝 (fderiv ℝ (v ∘ e) z)) ∧
      Tendsto (fun n => fderiv ℝ (fderiv ℝ (u n ∘ e)) z) atTop (𝓝 (fderiv ℝ (fderiv ℝ (v ∘ e)) z)) := by
  dsimp only
  let e := C.chart
  let z := C.center
  let U := ball (0:E) C.radius
  have op : IsOpen U := isOpen_ball
  have inner : z∈U := C.inner
  have raw (n x) (hx : x∈U) : ContDiffAt ℝ (⊤:ℕ∞) (u n ∘ e) x := by
    have pos : 0<C.radius := (dist_nonneg.trans_lt (mem_ball.mp inner))
    have bound : C.radius≤h := by rw [radius] at pos ⊢; linarith
    rw [show e=realizedChart ok from chart]
    exact pulled_potential_smooth ok (ball_subset_closedBall (ball_subset_ball bound hx)) (sm n)
  have step (n x) (hx : x∈U) :
      fderiv ℝ (picardIncrement u n ∘ e) x=fderiv ℝ (u (n+1) ∘ e) x-fderiv ℝ (u n ∘ e) x := by
    exact (((raw (n+1) x hx).differentiableAt (by norm_num)).hasFDerivAt.sub
      ((raw n x hx).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have dd (n x) (hx : x∈U) := ((raw n x hx).fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiableAt (by norm_num)
  have step2 (n) : fderiv ℝ (fderiv ℝ (picardIncrement u n ∘ e)) z=
      fderiv ℝ (fderiv ℝ (u (n+1) ∘ e)) z-fderiv ℝ (fderiv ℝ (u n ∘ e)) z := by
    have germ : fderiv ℝ (picardIncrement u n ∘ e)=ᶠ[𝓝 z]
        fun x => fderiv ℝ (u (n+1) ∘ e) x-fderiv ℝ (u n ∘ e) x :=
      Filter.mem_of_superset (op.mem_nhds inner) (fun x hx => step n x hx)
    exact germ.fderiv_eq.trans ((dd (n+1) z inner).hasFDerivAt.sub (dd n z inner).hasFDerivAt).fderiv
  obtain ⟨cv,sums⟩ := normalizedPotential_chart cover base C
  obtain ⟨one,two⟩ := sums z inner
  refine ⟨cv.contDiffAt (op.mem_nhds inner),?_,?_⟩
  · rw [one]
    apply tendsto_of_summable_steps (inc:=fun n => step n z inner)
    · rw [ini]; simp [comp_def]
    · exact Summable.of_norm_bounded C.summable (fun n => C.first n z inner)
  · rw [two]
    apply tendsto_of_summable_steps (s:=fun n => fderiv ℝ (fderiv ℝ (u n ∘ e)) z)
      (b:=fun n => fderiv ℝ (fderiv ℝ (picardIncrement u n ∘ e)) z) (inc:=step2)
    · change fderiv ℝ (fderiv ℝ (u 0 ∘ e)) z=0
      rw [ini]; simp [comp_def]
    · exact Summable.of_norm_bounded C.summable (fun n => C.second n z inner)

theorem raw_jets_in_frame {P : BackgroundScale} {c : LocalPatch} {h : ℝ} (ok : Admissible P h c)
    [Nonempty (patchIndex c).domain] {y : Resolved} {u : ℕ → Resolved → ℝ}
    (sm : ∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) (ini : u 0=(fun _ => 0))
    (cover : ∀ x, Nonempty (PotentialSeriesChart (picardIncrement u) x))
    (C : PotentialSeriesChart (picardIncrement u) y) (chart : C.chart=realizedChart ok) (radius : C.radius=h/2)
    (base : Resolved) (F : SurfaceFrame y) :
    let v := normalizedPotential (picardIncrement u) base
    ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val ∧
      Tendsto (fun n => fderiv ℝ (fderiv ℝ (inCoordinates F (u n))) F.parameter.val) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (inCoordinates F v)) F.parameter.val)) := by
  let v := normalizedPotential (picardIncrement u) base
  let z := C.center
  have hp : 0<C.radius := dist_nonneg.trans_lt (mem_ball.mp C.inner)
  have b : C.radius≤h := by rw [radius] at hp ⊢; linarith
  have inside : z∈ball (0:E) h := ball_subset_ball b C.inner
  have ey : realizedChart ok z=y := chart ▸ C.represents
  obtain ⟨T,atp,ht,germ⟩ := inverse_physical_transition ok inside ey F
  obtain ⟨hv,first,second⟩ := raw_jets_at_chart ok sm ini cover C chart radius base
  rw [chart] at hv first second
  have reg (n : ℕ) : ContDiffAt ℝ 2 (u n ∘ realizedChart ok) (T F.parameter.val) := by
    rw [atp]; exact (pulled_potential_smooth ok (ball_subset_closedBall inside) (sm n)).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have vt : ContDiffAt ℝ 2 (v ∘ realizedChart ok) (T F.parameter.val) := by rw [atp]; exact hv
  change Tendsto _ atTop (𝓝 (fderiv ℝ (v ∘ realizedChart ok) z)) at first
  change Tendsto _ atTop (𝓝 (fderiv ℝ (fderiv ℝ (v ∘ realizedChart ok)) z)) at second
  change Tendsto (fun n => fderiv ℝ (u n ∘ realizedChart ok) z) _ _ at first
  change Tendsto (fun n => fderiv ℝ (fderiv ℝ (u n ∘ realizedChart ok)) z) _ _ at second
  rw [←atp] at first second
  refine ⟨(vt.comp _ ht).congr_of_eventuallyEq (germ v),?_⟩
  have limit := tendsto_hessian_comp ht reg vt first second
  simp_rw [hessian_germ (germ _)]
  exact limit

end Ricci5.Kummer.Variational
