import Ricci5.KummerUniformSelection
import Ricci5.KummerUniformRows
import Ricci5.KummerValueAt
import Ricci5.KummerFrameOriginal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The three local estimates for every diagonal choice give a radius
independent of the approximating index. Only the derivative bounds
are rescaled by the positive row factors. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open ChartCompactness LocalMetric LocalMetric.ShiftedSlice
open Concentration.Physical

theorem OnBall.diagonal_rows {o : E} {α : ℝ} {v f : ℕ → E → E} {g : ℕ → MetricField}
    {w z : ℕ → ℕ → E → E} (ha : 0 < α) (A : ℕ → ℝ) (pos : ∀ n, 0 < A n)
    (reg : ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ x ∈ closedBall o R, RegularAt (g n) x)
    (tests : ∀ j : ℕ → ℕ, ValueAt o g (fun n => w n (j n)) ∧
      Frame.EquationAt o g (fun n => w n (j n)) (fun n => z n (j n)) ∧
      InteriorAt o α (fun n => (A n)⁻¹ • w n (j n)))
    (lim : ∀ n x, Tendsto (fun j => w n j x) atTop (𝓝 (v n x)))
    (rhs : ∀ n x, Tendsto (fun j => z n j x) atTop (𝓝 (f n x))) :
    ∃ s U : ℝ, 0 < s ∧ ∀ᶠ n in atTop, (∃ B, OnBall (v n) o s α B) ∧
      (∀ x ∈ closedBall o s, ‖v n x‖ ≤ U) ∧
      ∀ x ∈ closedBall o s, roughOne (g n) (v n) x = f n x := by
  obtain ⟨R,hR,regular⟩ := reg
  let Q (n j : ℕ) (t : ℝ) := OnBall (w n j) o t α (A n * t⁻¹) ∧
    (∀ x ∈ closedBall o t, ‖w n j x‖ ≤ t⁻¹) ∧
    ∀ x ∈ closedBall o t, roughOne (g n) (w n j) x = z n j x
  have anti (n j : ℕ) {t s : ℝ} (ht : 0 < t) (le : t ≤ s) (h : Q n j s) : Q n j t := by
    have inv : s⁻¹ ≤ t⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ht le
    have sub : closedBall o t ⊆ closedBall o s := closedBall_subset_closedBall le
    exact ⟨h.1.mono sub (mul_le_mul_of_nonneg_left inv (pos n).le),
      fun x hx => (h.2.1 x (sub hx)).trans inv,fun x hx => h.2.2 x (sub hx)⟩
  have sel (j : ℕ → ℕ) : ∃ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, Q n (j n) s := by
    obtain ⟨⟨r,U,hr,hu,value⟩,⟨s,hs,eq⟩,⟨d,C,hd,inside⟩⟩ := tests j
    have small (a : ℝ) (h : 0 < a) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ a :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)
    have large (a : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), a ≤ t⁻¹ :=
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop a)
    have good : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ R ∧ t ≤ r ∧ t ≤ s ∧ t ≤ d ∧
        U ≤ t⁻¹ ∧ C ≤ t⁻¹ := by
      filter_upwards [self_mem_nhdsWithin,small R hR,small r hr,small s hs,small d hd,
        large U,large C] with t ht a b c e l m
      exact ⟨ht,a,b,c,e,l,m⟩
    obtain ⟨t,ht,a,b,c,e,l,m⟩ := good.exists
    refine ⟨t,ht,?_⟩
    filter_upwards [regular,value,eq,inside] with n gn vn en hn
    have scaled := hn.smul (A n)
    change OnBall (A n • ((A n)⁻¹ • w n (j n))) o d α (|A n| * C) at scaled
    rw [smul_inv_smul₀ (pos n).ne',abs_of_pos (pos n)] at scaled
    refine ⟨scaled.mono (closedBall_subset_closedBall e)
      (mul_le_mul_of_nonneg_left m (pos n).le),?_,
      fun x hx => en x (closedBall_subset_closedBall c hx)⟩
    intro x hx
    have pd := (gn x (closedBall_subset_closedBall a hx)).at_point
    exact ((pi_norm_le_iff_of_nonneg hu).mpr
      (fun k => vn x (closedBall_subset_closedBall b hx) pd k)).trans l
  obtain ⟨s,hs,all⟩ := uniform_of_selection Q anti sel
  let t := min s R
  have ht : 0 < t := lt_min hs hR
  refine ⟨t/2,t⁻¹,half_pos ht,OnBall.uniform_rows ha ht ?_ lim rhs⟩
  filter_upwards [regular,all] with n gn hn
  exact ⟨fun x hx => gn x (closedBall_subset_closedBall (min_le_right _ _) hx),
    A n * t⁻¹,fun j => anti n j ht (min_le_left _ _) (hn j)⟩

end Ricci5.Kummer.Schauder.SecondOrder
