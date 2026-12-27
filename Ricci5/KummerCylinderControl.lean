import Ricci5.KummerSpatialRows
import Ricci5.KummerDirectionalProduct

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform spatial control of all finite orders on a compact cylinder.
Each differentiation adds its unit vector as a compact parameter. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Spatial
local notation "∞" => (⊤ : ℕ∞)

set_option maxHeartbeats 1800000 in
theorem cylinder_control {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set X} {o : X → E}
    {t ρ δ α : ℝ} {F : (ℝ × X) × E → V}
    (hS : IsCompact S) (ho : Continuous o)
    (hf : ∀ z ∈ chartCylinder S o t ρ δ, ContDiffAt ℝ ∞ F z)
    (ha : 0 < α) (hb : α < 1) (small : δ ≤ 1/2) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      Control (closedBall (o q) δ) α k (fun x => F ((b,q),x)) M := by
  induction k generalizing X with
  | zero =>
    obtain ⟨M,hm,val,_,osc⟩ := cylinder_bound hS ho (F:=F) (t:=t) (ρ:=ρ) (δ:=δ)
      (fun z hz => (hf z hz).of_le (by simp))
    refine ⟨M,hm,?_⟩
    intro q hq b hbt
    rw [Control]
    refine ⟨hm.le,fun x hx => val _ ⟨hbt,hq,hx⟩,?_⟩
    intro x hx y hy
    have size : dist x y ≤ 1 := by
      linarith [dist_triangle_right x y (o q),mem_closedBall.mp hx,mem_closedBall.mp hy]
    have pow : dist x y ≤ dist x y ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
    exact (osc q hq b hbt x hx y hy).trans (mul_le_mul_of_nonneg_left pow hm.le)
  | succ n ih =>
    obtain ⟨A,ap,base⟩ := ih hS ho hf
    let K := S ×ˢ closedBall (0 : E) 1
    let c : X × E → E := fun z => o z.1
    let P : (ℝ × X × E) × E → (ℝ × X) × E := fun z => ((z.1.1,z.1.2.1),z.2)
    let D : (ℝ × X × E) × E → V := fun z => fderiv ℝ F (P z) (0,z.1.2.2)
    have sm (z) (hz : z ∈ chartCylinder K c t ρ δ) : ContDiffAt ℝ ∞ D z := by
      have dp : ContDiffAt ℝ ∞ P z :=
        (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.fst).prodMk contDiffAt_snd
      have hp : P z ∈ chartCylinder S o t ρ δ := ⟨hz.1,hz.2.1.1,hz.2.2⟩
      exact (((hf _ hp).fderiv_right (m:=∞) (by simp)).comp z dp).clm_apply
        (contDiffAt_const.prodMk contDiffAt_fst.snd.snd)
    obtain ⟨B,bp,step⟩ := ih (hS.prod (isCompact_closedBall _ _)) (ho.comp continuous_fst) sm
    refine ⟨max A B,ap.trans_le (le_max_left _ _),?_⟩
    intro q hq b hbt
    rw [Control]
    refine ⟨(base q hq b hbt).base.mono (Subset.refl _) (le_max_left _ _),?_,?_⟩
    · intro x hx
      exact ((hf ((b,q),x) ⟨hbt,hq,hx⟩).of_le (m:=1) (by simp)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    intro v hv
    have kv : (q,v) ∈ K := ⟨hq,by simpa using hv⟩
    apply ((step (q,v) kv b hbt).mono (Subset.refl _) (le_max_right _ _)).congr
    intro x hx
    have sm1 : ContDiffAt ℝ 1 F ((b,q),x) := (hf ((b,q),x) ⟨hbt,hq,hx⟩).of_le (by simp)
    have ct : ContinuousAt (fun y : E => ((b,q),y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ct.eventually (sm1.eventually (by simp))] with y hy
    have pair := (hasFDerivAt_const (𝕜:=ℝ) (b,q) y).prodMk (hasFDerivAt_id y)
    exact DFunLike.congr_fun (((hy.differentiableAt one_ne_zero).hasFDerivAt.comp y pair).fderiv) v

set_option synthInstance.maxSize 8192
local instance cylJet1 : NormedAddCommGroup FullJet := inferInstance
local instance cylJet2 : NormedSpace ℝ FullJet := inferInstance
local instance cylJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance cylJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1800000 in
theorem SmoothMetricBox.coefficient_control {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ α : ℝ} {g : (ℝ × X) → MetricField}
    (h : SmoothMetricBox S o t ρ δ g) (ha : 0 < α) (hb : α < 1) (small : δ ≤ 1/2) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ j : I,
      Control (closedBall (o q) δ) α k (roughCLM (g (b,q)) 1 j) M := by
  choose A pos bound using fun j : I =>
    cylinder_control (F:=fun w : (ℝ × X) × E => roughCLM (g w.1) 1 j w.2)
      h.compact h.centers
      (fun w hw => roughCLM_parametric_smooth (m:=g) (h.smooth w hw) (h.nonsingular w hw) 1 j)
      ha hb small k
  obtain ⟨M,upper⟩ := (Set.finite_range A).bddAbove
  have up (j : I) : A j ≤ M := upper (Set.mem_range_self j)
  exact ⟨M,(pos 0).trans_le (up 0),fun q hq b hit j =>
    (bound j q hq b hit).mono (Subset.refl _) (up j)⟩

end Ricci5.Kummer.RealGeometry
