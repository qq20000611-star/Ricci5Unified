import Ricci5.KummerLensStatic
import Ricci5.KummerHorizonJet

/-! # Spatial differentiation and uniform control of the full profile jet -/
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

variable {H : P → E → ℝ}

theorem regular {G : P → E → Q} (T : ℝ) (e : Tendsto a l (𝓝 b))
    (h : ContDiffAt ℝ ∞ (Function.uncurry G) (b,z.2)) :
    ∀ᶠ v in joint l T z, ContDiffAt ℝ 2 (G (a v.1)) v.2.2 := by
  filter_upwards [(tracked T z e).eventually ((h.of_le (by simp : 2 ≤ (∞:WithTop ℕ∞))).eventually
    (by simp))] with v u
  exact ContDiffAt.comp v.2.2 (f:=fun x => (a v.1,x)) (g:=Function.uncurry G) u
    (contDiffAt_const.prodMk contDiffAt_id)

def along (H : P → E → ℝ) (i : Ix) (b : P) (x : E) := fderiv ℝ (H b) x (e i)

theorem along_smooth (h : ContDiffAt ℝ ∞ (Function.uncurry H) (b,x)) (i : Ix) :
    ContDiffAt ℝ ∞ (Function.uncurry (along H i)) (b,x) :=
  (Horizon.partial_regular h).clm_apply contDiffAt_const

theorem static_first (T : ℝ) (k : Fraction α) (v : Tendsto a l (𝓝 b))
    (h : ContDiffAt ℝ ∞ (Function.uncurry H) (b,z.2)) :
    FirstBound l T α (staticField a H) z := by
  have r := static_control T v (h.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞)))
  refine ⟨(regular T v h).mono fun _ h => h.differentiableAt (by simp),r,?_,fun i => ?_⟩
  · obtain ⟨D,d,M,m,g⟩ := r
    refine ⟨_,d,M,m,?_⟩
    filter_upwards [g] with n l
    refine ⟨l.1,?_⟩
    intro x _ y _ t p _ u
    rw [staticField,staticField,u,sub_self,abs_zero]
    positivity
  exact (static_control T v ((along_smooth h i).of_le (by simp : 1 ≤ (∞:WithTop ℕ∞)))).drop
    k.pos k.lt.le

theorem static_jet (T : ℝ) (k : Fraction α) (v : Tendsto a l (𝓝 b))
    (h : ContDiffAt ℝ ∞ (Function.uncurry H) (b,z.2)) :
    JetBound l T α (staticField a H) z := by
  refine ⟨?_,static_first T k v h,fun i => static_first T k v (along_smooth h i),?_⟩
  · filter_upwards [regular T v h] with n c using ⟨c,differentiableWithinAt_const (H (a n.1) n.2.2)⟩
  apply (Controlled.const 0).congr
  filter_upwards with n
  simp [rate,staticField]

end Ricci5.Lens
