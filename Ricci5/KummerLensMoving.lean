import Ricci5.KummerLensProfile

/-! # Jointly smooth profiles and bounded clocks give controlled parabolic changes -/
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

def move (u v : I → ℝ) (φ : P → E → E) (a : I → P) (i : I) : Map :=
  ⟨u i,v i,φ (a i)⟩

theorem varying (d : Tendsto u l (𝓝 t)) (T α : ℝ) (z : Y) :
    Controlled l T α (fun i _ => u i) z := by
  refine ⟨_,univ_mem,|t|+1,by positivity,?_⟩
  filter_upwards [d.abs.eventually (gt_mem_nhds (lt_add_one _))] with i g
  exact ⟨fun _ _ => le_of_lt g,fun _ _ _ _ _ q _ => by rw [sub_self,abs_zero]; positivity⟩

theorem distortion (T : ℝ) (e : Tendsto a l (𝓝 b)) (d : Tendsto v l (𝓝 r))
    (h : ContDiffAt ℝ ∞ (Function.uncurry φ) (b,z.2)) (u : I → ℝ) :
    ∃ D ∈ 𝓝[slab T] z, ∃ R > 0, ∀ᶠ n in l, distorts (move u v φ a n) D R := by
  obtain ⟨D,m,K,j,g⟩ := track_lip T e (h.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞)))
  let c := K+|r|+1
  have b : 0 < c := by unfold c; positivity
  refine ⟨_,m,c,b,?_⟩
  filter_upwards [g,d.abs.eventually (gt_mem_nhds (lt_add_one _))] with i f w
  intro y l z n s t q
  constructor
  · rw [←dist_eq_norm]
    apply (f z n y l).trans
    rw [dist_eq_norm]
    exact mul_le_mul (by unfold c; linarith [abs_nonneg r]) q.space (norm_nonneg _) b.le
  change |u i + v i * z.1 - (u i + v i * y.1)| ≤ _
  rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,mul_pow]
  exact mul_le_mul (show |v i| ≤ c^2 by unfold c; nlinarith [abs_nonneg r])
    q.time (abs_nonneg _) (sq_nonneg _)

end Ricci5.Lens
