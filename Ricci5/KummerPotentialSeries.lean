import Ricci5.KummerConnected
import Ricci5.KummerGradientPfaffian
import Mathlib.Analysis.Calculus.SmoothSeries

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Reconstruct a single twice differentiable real potential from a series
of local first and second derivatives. Connectedness propagates the choice
of additive constants from one point to the entire resolution. -/
noncomputable section
open Set Filter Function Metric Topology
namespace Ricci5.Kummer.Variational
open Schauder

theorem summable_after_normalizing {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (u : ℕ → X → ℝ) (base : X)
    (loc : ∀ x, ∃ s∈𝓝 x, ∀ y∈s, Summable (fun n => u n y-u n x)) :
    ∀ x, Summable (fun n => u n x-u n base) := by
  let S := {x | Summable (fun n => u n x-u n base)}
  have trans {x y z : X} (h : Summable (fun n => u n x-u n y)) (h' : Summable (fun n => u n y-u n z)) :
      Summable (fun n => u n x-u n z) := by
    convert h.add h' using 1
    funext n; change u n x-u n z=(u n x-u n y)+(u n y-u n z); ring
  have so : IsOpen S := isOpen_iff_mem_nhds.mpr (by
    intro x hx
    obtain ⟨s,hs,H⟩ := loc x
    exact Filter.mem_of_superset hs (fun y hy => trans (H y hy) hx))
  have co : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr (by
    intro x hx
    obtain ⟨s,hs,H⟩ := loc x
    refine Filter.mem_of_superset hs (fun y hy h => hx (trans ?_ h))
    simpa only [neg_sub] using (H y hy).neg)
  have eqn : S=univ := (IsClopen.eq_univ ⟨isOpen_compl_iff.mp co,so⟩
    ⟨base,by change Summable (fun n => u n base-u n base); simpa only [sub_self] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))⟩)
  intro x
  change x∈S
  rw [eqn]; exact mem_univ _

theorem chart_linear_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : E →L[ℝ] V) {A : ℝ} (hA : 0≤A) (bound : ∀ i : I, ‖D (Pi.single i 1)‖≤A) :
    ‖D‖≤4*A := by
  classical
  apply D.opNorm_le_bound (by positivity)
  intro x
  have dec : x=∑ i : I, x i • (Pi.single i 1 : E) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  calc
    ‖D x‖ = ‖∑ i : I, x i • D (Pi.single i 1)‖ := by conv_lhs => rw [dec,map_sum]; simp only [map_smul]
    _ ≤ ∑ i : I, ‖x i • D (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ‖x‖*A := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]; exact mul_le_mul (norm_le_pi_norm x i) (bound i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem chart_bilinear_norm (D : E →L[ℝ] E →L[ℝ] ℝ) {A : ℝ} (hA : 0≤A)
    (bound : ∀ i j : I, |D (Pi.single i 1) (Pi.single j 1)|≤A) : ‖D‖≤16*A :=
  (chart_linear_norm D (show 0≤4*A by positivity) (fun i => chart_linear_norm _ hA (bound i))).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem chart_potential_tsum {s : Set E} (ho : IsOpen s) (hc : IsPreconnected s) {o : E} (hin : o∈s)
    (v : ℕ → E → ℝ) (g : ℕ → E → E →L[ℝ] ℝ) (H : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ)
    (hv : ∀ n x, x∈s → HasFDerivAt (v n) (g n x) x)
    (hg : ∀ n x, x∈s → HasFDerivAt (g n) (H n x) x)
    (hH : ∀ n, ContinuousOn (H n) s)
    {A B : ℕ → ℝ} (sa : Summable A) (sb : Summable B)
    (ga : ∀ n x, x∈s → ‖g n x‖≤A n) (Hb : ∀ n x, x∈s → ‖H n x‖≤B n)
    (v0 : Summable (fun n => v n o)) :
    ContDiffOn ℝ 2 (fun x => ∑' n, v n x) s ∧
    ∀ x∈s, HasFDerivAt (fun z => ∑' n, v n z) (∑' n, g n x) x ∧
      HasFDerivAt (fun z => ∑' n, g n z) (∑' n, H n x) x := by
  let V := fun z => ∑' n, v n z
  let G := fun z => ∑' n, g n z
  let T := fun z => ∑' n, H n z
  have g0 : Summable (fun n => g n o) := Summable.of_norm_bounded sa (fun n => ga n o hin)
  have dV (x) (hx : x∈s) : HasFDerivAt V (G x) x :=
    hasFDerivAt_tsum_of_isPreconnected sa ho hc hv ga hin v0 hx
  have dG (x) (hx : x∈s) : HasFDerivAt G (T x) x :=
    hasFDerivAt_tsum_of_isPreconnected sb ho hc hg Hb hin g0 hx
  have ct : ContinuousOn T s := continuousOn_tsum (f:=H) (s:=s) hH sb Hb
  have cg : ContDiffOn ℝ 1 G s := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) ho).mpr
    refine ⟨fun x hx => (dG x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_zero.mpr ct).congr (fun x hx => (dG x hx).fderiv)
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) ho).mpr ⟨fun x hx => (dV x hx).differentiableAt.differentiableWithinAt,
    by simp,cg.congr (fun x hx => (dV x hx).fderiv)⟩,fun x hx => ⟨dV x hx,dG x hx⟩⟩

end Ricci5.Kummer.Variational
