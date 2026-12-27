import Ricci5.KummerLensMoving

/-! # Construction of strong changes from parameters and the inclusion of time intervals -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

variable {m : I → Map} {w : Y}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : I → P} {b : P}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

variable {φ : P → E → E} {u v : I → ℝ}

def entry (φ : P → E → E) (i j : Ix) (b : P) (x : E) := (fderiv ℝ (φ b) x (e i)) j

theorem entry_diff (h : ContDiffAt ℝ ∞ (Function.uncurry φ) (b,x)) (i j : Ix) :
    ContDiffAt ℝ ∞ (Function.uncurry (entry φ i j)) (b,x) := by
  have d : ContDiffAt ℝ ∞ (fun p : P × E => fderiv ℝ (φ p.1) p.2 (e i)) (b,x) :=
    (Horizon.partial_regular h).clm_apply contDiffAt_const
  exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.contDiffAt.comp _ d

def lands (l : Filter I) (T S : ℝ) (u v : I → ℝ) (z : Y) :=
  ∀ᶠ p in joint l T z, u p.1 + v p.1 * p.2.1 ∈ Icc 0 S

theorem moving (k : Fraction α) (e : Tendsto a l (𝓝 b))
    (c : Tendsto u l (𝓝 t)) (d : Tendsto v l (𝓝 r))
    (h : ContDiffAt ℝ ∞ (Function.uncurry φ) (b,z.2)) (j : lands l T S u v z) :
    Strong l T S α (move u v φ a) z (t+r*z.1,φ b z.2) := by
  refine ⟨⟨?_,distortion T e d h _⟩,varying d _ _ _,regular (G:=φ) (a:=a) T e h,fun i j =>
    static_first (H:=entry φ i j) (a:=a) T k e (entry_diff h i j)⟩
  have r : Tendsto (fun y : I × Y => y.2.1) (joint l T z) (𝓝 z.1) :=
    continuousAt_fst.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  refine Tendsto.prodMk joint_fst (tendsto_nhdsWithin_iff.mpr ⟨?_,j⟩)
  exact ((c.comp joint_fst).add ((d.comp joint_fst).mul r)).prodMk_nhds
    (h.continuousAt.tendsto.comp (tracked T z e))

theorem interior (T : ℝ) (z : Y) (c : Tendsto u l (𝓝 t)) (d : Tendsto v l (𝓝 r))
    (q : t+r*z.1 ∈ Ioo 0 S) : lands l T S u v z := by
  have a : Tendsto (fun y : I × Y => y.2.1) (joint l T z) (𝓝 z.1) :=
    continuousAt_fst.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  exact ((c.comp joint_fst).add ((d.comp joint_fst).mul a)).eventually
    (Icc_mem_nhds q.1 q.2)

end Ricci5.Lens
