import Ricci5.KummerLensConstruct

/-! # Parabolic zooms including the initial face -/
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

def dilation (p : E × ℝ) (x : E) := p.1 + p.2 • x
def zoom (t r : ℝ) (x : E) : Map := ⟨t,r^2,dilation (x,r)⟩

variable {X : I → E}

theorem zooms (k : Fraction α) (c : Tendsto u l (𝓝 t)) (d : Tendsto v l (𝓝 r))
    (e : Tendsto X l (𝓝 x)) (j : lands l T S u (fun n => v n^2) z) :
    Strong l T S α (fun n => zoom (u n) (v n) (X n)) z ((zoom t r x).act z) := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry dilation) ((x,r),z.2) := by
    unfold Function.uncurry dilation; fun_prop
  exact moving k (e.prodMk_nhds d) c (d.pow 2) h j

theorem initial (T : ℝ) (d : Tendsto v l (𝓝 r)) (q : r*z.1 < S)
    (g : ∀ᶠ n in l, 0 ≤ v n) : lands l T S (fun _ => 0) v z := by
  have a : Tendsto (fun y : I × Y => y.2.1) (joint l T z) (𝓝 z.1) :=
    continuousAt_fst.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  unfold lands
  filter_upwards [((d.comp joint_fst).mul a).eventually (gt_mem_nhds q),
    joint_fst.eventually g,joint_snd.eventually self_mem_nhdsWithin] with n i j m
  rw [zero_add]
  exact ⟨mul_nonneg j m.1,le_of_lt i⟩

theorem finish (d : Tendsto v l (𝓝 r)) (q : 0 < S-T*r+r*z.1)
    (g : ∀ᶠ n in l, 0 ≤ v n) : lands l T S (fun i => S-T*v i) v z := by
  have a : Tendsto (fun y : I × Y => y.2.1) (joint l T z) (𝓝 z.1) :=
    continuousAt_fst.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  have b := ((d.const_mul T).const_sub S).comp (joint_fst (T:=T) (z:=z))
  unfold lands
  filter_upwards [(b.add ((d.comp joint_fst).mul a)).eventually (lt_mem_nhds q),
    joint_fst.eventually g,joint_snd.eventually self_mem_nhdsWithin] with n i j m
  exact ⟨le_of_lt i,by nlinarith [mul_le_mul_of_nonneg_left m.2 j]⟩

end Ricci5.Lens
