import Ricci5.KummerAreaCoeffJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The square root of the normalized volume and its inverse.
All positive-order derivatives in the relative scale vanish at zero
volume defect. A single compact rectangle controls every order. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Schauder

def volRoot (t b : ℝ) := Real.sqrt (1 - 8*Real.pi^2*t*b^4)

theorem scalar_profile_jet_bound {f : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (sm : ∀ t ∈ closedBall (0:ℝ) r, ∀ b ∈ closedBall (1:ℝ) (1/2),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => f w.1 w.2) (t,b))
    (base : f 0 = fun _ => 1) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc (0:ℝ) r, ∀ b ∈ ball (1:ℝ) (1/2),
      ‖iteratedDeriv n (f t) b‖ ≤ M ∧
      (n ≠ 0 → ‖iteratedDeriv n (f t) b‖ ≤ M * t) := by
  let G (w : (ℝ × ℝ) × E) := iteratedDeriv n (f w.1.1) w.1.2
  have smooth (w : (ℝ × ℝ) × E)
      (hw : w ∈ chartCylinder (closedBall (1:ℝ) (1/2)) (fun _ => (0:E)) 0 r 0) :
      ContDiffAt ℝ 1 G w := by
    let H (v : (ℝ × ℝ) × E) := f v.1.2 v.1.1
    let swap (v : (ℝ × ℝ) × E) := ((v.1.2,v.1.1),v.2)
    have sh : ContDiffAt ℝ (⊤ : ℕ∞) H (swap w) :=
      (sm w.1.1 hw.1 w.1.2 hw.2.1).comp (swap w)
        ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk (contDiffAt_fst.comp _ contDiffAt_fst))
    have ss : ContDiffAt ℝ (⊤ : ℕ∞) swap w := by unfold swap; fun_prop
    exact ((cylinder_param_smooth sh n).comp w ss).of_le (by simp)
  obtain ⟨M,hm,val,lip,_⟩ := cylinder_bound (isCompact_closedBall _ _) continuous_const smooth
  refine ⟨M,hm,?_⟩
  intro t ht b hb
  have hit : t ∈ closedBall (0:ℝ) r := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have hx : (0:E) ∈ closedBall (0:E) 0 := mem_closedBall_self le_rfl
  refine ⟨val ((t,b),0) ⟨hit,ball_subset_closedBall hb,hx⟩,?_⟩
  intro hn
  have est := lip b (ball_subset_closedBall hb) t hit 0 (mem_closedBall_self hr.le) 0 hx
  simpa only [G,base,iteratedDeriv_const,ite_eq_right hn,sub_zero,Real.dist_eq,abs_of_nonneg ht.1]
    using est

theorem volume_profile :
    ∃ (r : ℝ) (D : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < D n) ∧ ∀ t ∈ Set.Icc (0:ℝ) r,
      ContDiffOn ℝ (⊤ : ℕ∞) (volRoot t) (ball (1:ℝ) (1/2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun b => (volRoot t b)⁻¹) (ball (1:ℝ) (1/2)) ∧
      ∀ n, ∀ b ∈ ball (1:ℝ) (1/2),
        ‖iteratedDeriv n (volRoot t) b‖ ≤ D n ∧
        ‖iteratedDeriv n (fun z => (volRoot t z)⁻¹) b‖ ≤ D n ∧
        (n ≠ 0 → ‖iteratedDeriv n (volRoot t) b‖ ≤ D n*t ∧
          ‖iteratedDeriv n (fun z => (volRoot t z)⁻¹) b‖ ≤ D n*t) := by
  let r := 1 / (256 * Real.pi ^ 2)
  have hr : 0 < r := by unfold r; positivity
  have pos (t : ℝ) (ht : t ∈ closedBall (0:ℝ) r)
      (b : ℝ) (hb : b ∈ closedBall (1:ℝ) (1/2)) :
      0 < 1 - 8*Real.pi^2*t*b^4 := by
    rw [mem_closedBall, Real.dist_eq, sub_zero] at ht
    rw [mem_closedBall, Real.dist_eq] at hb
    have size : |b| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
    have pow : b^4 ≤ (2:ℝ)^4 := by
      simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg b) size 4
    apply sub_pos.mpr
    calc
      _ ≤ 8*Real.pi^2*r*b^4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) (by positivity)) (by positivity)
      _ ≤ 8*Real.pi^2*r*2^4 := mul_le_mul_of_nonneg_left pow (by positivity)
      _ = 1 / 2 := by unfold r; field_simp; ring
      _ < 1 := by norm_num
  have sm (t : ℝ) (ht : t ∈ closedBall (0:ℝ) r)
      (b : ℝ) (hb : b ∈ closedBall (1:ℝ) (1/2)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => volRoot w.1 w.2) (t,b) := by
    unfold volRoot
    exact ContDiffAt.sqrt (by fun_prop) (pos t ht b hb).ne'
  have si (t : ℝ) (ht : t ∈ closedBall (0:ℝ) r)
      (b : ℝ) (hb : b ∈ closedBall (1:ℝ) (1/2)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => (volRoot w.1 w.2)⁻¹) (t,b) :=
    (sm t ht b hb).inv (Real.sqrt_pos.mpr (pos t ht b hb)).ne'
  choose A ha a using scalar_profile_jet_bound (f:=volRoot) hr sm (by ext; simp [volRoot])
  choose B hB d using scalar_profile_jet_bound (f:=fun t b => (volRoot t b)⁻¹) hr si
    (by ext; simp [volRoot])
  refine ⟨r,fun n => max (A n) (B n),hr,fun n => (ha n).trans_le (le_max_left _ _),?_⟩
  intro t ht
  have hit : t ∈ closedBall (0:ℝ) r := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have sl (b : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (t,z)) b :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨fun b hb => ((sm t hit b (ball_subset_closedBall hb)).comp b (sl b)).contDiffWithinAt,
    fun b hb => ((si t hit b (ball_subset_closedBall hb)).comp b (sl b)).contDiffWithinAt,?_⟩
  intro n b hb
  obtain ⟨aa,da⟩ := a n t ht b hb
  obtain ⟨ab,db⟩ := d n t ht b hb
  exact ⟨aa.trans (le_max_left _ _),ab.trans (le_max_right _ _),fun hn =>
    ⟨(da hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1),
     (db hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1)⟩⟩

end Ricci5.Kummer.RealGeometry
