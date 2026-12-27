import Ricci5.KummerAreaHolder
import Ricci5.KummerAreaRate
import Ricci5.KummerAreaParameter
import Ricci5.KummerCompositeBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Bounds in space for every parameter derivative of the cut period metric.
Work with the error relative to the identity so that the fourth power of
the radius ratio factors out before the change of parameter. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight GaugeWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem mixD_parameter {V : Set ℝ} {F : ℝ × E → ℝ} {x : E} (hv : IsOpen V)
    (sm : ∀ b ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) F (b,x))
    (k : ℕ) (b : ℝ) (hb : b ∈ V) :
    iteratedDeriv k (fun t => F (t,x)) b = mixD (List.replicate k none) F (b,x) := by
  induction k generalizing b with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    have germ : iteratedDeriv k (fun t => F (t,x)) =ᶠ[𝓝 b]
        fun t => mixD (List.replicate k none) F (t,x) :=
      by filter_upwards [hv.mem_nhds hb] with t ht using ih t ht
    rw [iteratedDeriv_succ, germ.deriv_eq, List.replicate_succ]
    have h := mixD_smooth (sm b hb) (List.replicate k none)
    have path : HasDerivAt (fun t => (t,x)) ((1:ℝ),(0:E)) b :=
      (hasDerivAt_id b).prodMk (hasDerivAt_const b x)
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b path).deriv

theorem iterated_scaled_difference {a b : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (ha : ContDiffAt ℝ (⊤ : ℕ∞) a t)
    (hb : ContDiffAt ℝ (⊤ : ℕ∞) b t) (k : ℕ) :
    ‖iteratedDeriv k (fun u => s * (a u - b u)) t‖ =
      s * |iteratedDeriv k a t - iteratedDeriv k b t| := by
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (ha.of_le (by simp)) (hb.of_le (by simp)),
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hs]

theorem composite_mixed_box {U V : Set ℝ} {S : Set E} {s α ε : ℝ}
    {C D : ℕ → ℝ} {F : ℝ × E → ℝ} {φ : ℝ → ℝ}
    (hu : IsOpen U) (hv : IsOpen V) (hs : 0 ≤ s) (he : 0 ≤ ε)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (maps : MapsTo φ U V)
    (bp : ∀ n u, u ∈ U → ‖iteratedDeriv n φ u‖ ≤ D n)
    (sm : ∀ x ∈ S, ∀ b ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) F (b,x))
    (bf : ∀ n b, b ∈ V → Box S s α
      (fun x => mixD (List.replicate n none) F (b,x)) (C n * ε))
    (n : ℕ) (u : ℝ) (hit : u ∈ U) :
    Box S s α (fun x => iteratedDeriv n (fun t => F (φ t,x)) u)
      (compositeCost C D n * ε) := by
  let f (x : E) (t : ℝ) := F (t,x)
  have smooth (x : E) (hx : x ∈ S) : ContDiffOn ℝ (⊤ : ℕ∞) (f x) V := by
    intro b hb
    exact ((sm x hx b hb).comp b (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  refine ⟨mul_nonneg (compositeCost_pos C D n).le he,?_,?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    refine composite_bound hu hv hφ (smooth x hx) maps he ?_ bp n u hit
    intro k b hb
    rw [Real.norm_eq_abs,show iteratedDeriv k (f x) b = _ from mixD_parameter hv (sm x hx) k b hb]
    exact (bf k b hb).sup x hx
  · intro x hx y hy
    have sh := Real.rpow_nonneg hs α
    have g : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => s^α * (f x t - f y t)) V :=
      contDiffOn_const.mul ((smooth x hx).sub (smooth y hy))
    have est (k : ℕ) (b : ℝ) (hitb : b ∈ V) :
        ‖iteratedDeriv k (fun t => s^α * (f x t - f y t)) b‖ ≤ C k * (ε * ‖x-y‖^α) := by
      have nb := hv.mem_nhds hitb
      rw [iterated_scaled_difference sh ((smooth x hx).contDiffAt nb)
        ((smooth y hy).contDiffAt nb),← mul_assoc]
      unfold f
      rw [mixD_parameter hv (sm x hx) k b hitb,mixD_parameter hv (sm y hy) k b hitb]
      exact (bf k b hitb).osc x hx y hy
    have bound := composite_bound hu hv hφ g maps
      (mul_nonneg he (Real.rpow_nonneg (norm_nonneg _) α)) est bp n u hit
    have comp (z : E) (hz : z ∈ S) :=
      ((smooth z hz).comp hφ maps).contDiffAt (hu.mem_nhds hit)
    rw [mul_assoc]
    exact (iterated_scaled_difference sh (comp x hx) (comp y hy) n).symm.trans_le bound

set_option maxHeartbeats 1000000 in
theorem period_metric_box {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ)
    (le : δ ≤ 1/4) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ u ∈ ball (0:ℝ) ρ, ∀ n y i j,
        Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => iteratedDeriv n (fun t => areaPath P p (areaCoordinate t) y x i j) u)
          (D n * (if n = 0 then 1 else (P.a / radiusAt P.a y)^4)) := by
  obtain ⟨r,hr,est⟩ := area_error_decay hd le
  choose C hc bound using fun k : ℕ => est (List.replicate k none)
  obtain ⟨ρ,D,hρ,_,maps,sm,_,bp,_⟩ := area_parameter (by norm_num : (0:ℝ) < 1/2)
  refine ⟨min r capScaleThreshold,ρ,fun k => compositeCost C D k + 1,
    lt_min hr capScaleThreshold_pos,hρ,fun k => add_pos (compositeCost_pos C D k) one_pos,?_⟩
  intro P p small valid u hu n y i j
  have red {a : ℝ} (h : min r capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  let S := closedBall (p y).center (δ/2)
  let ε := (P.a / radiusAt P.a y)^4
  have he : 0 ≤ ε := by unfold ε; positivity
  have near : S ⊆ ball (p y).center δ := closedBall_subset_ball (half_lt_self hd)
  let F := areaEntryError P (p y) i j
  have smooth : ∀ x ∈ S, ∀ b ∈ ball (1:ℝ) (1/2), ContDiffAt ℝ (⊤ : ℕ∞) F (b,x) :=
    fun _ hx _ hit => area_error_smoothAt (red (min_le_right _ _)) (valid y) le hit (near hx) i j
  have boxes (k : ℕ) (b : ℝ) (hit : b ∈ ball (1:ℝ) (1/2)) :
      Box S (δ/2) α (fun x => mixD (List.replicate k none) F (b,x)) (C k * ε) :=
    AreaDecay.holder (f:=fun P A (ij : I × I) => areaEntryError P A ij.1 ij.2)
      (l:=List.replicate k none) (bound k) (hc k) hd le ha hb
      (red (min_le_left _ _)) (valid y) hit (i,j)
  have err := composite_mixed_box isOpen_ball isOpen_ball (half_pos hd).le he sm maps bp
    smooth boxes n u hu
  have eq (x : E) : (fun t => areaPath P p (areaCoordinate t) y x i j) =
      fun t => (1:Square) i j + F (areaCoordinate t,x) := by
    funext t
    simp only [F,areaEntryError,areaEntry,areaPath,add_sub_cancel]
  simp_rw [eq]
  split_ifs with hn
  · subst n
    rw [mul_one]
    have unit : Box S (δ/2) α (fun _ => (1:Square) i j) 1 := by
      refine ⟨zero_le_one,fun _ _ => ?_,?_⟩
      · by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
      · intro x _ z _
        simp only [sub_self,abs_zero,mul_zero,one_mul]
        exact Real.rpow_nonneg (norm_nonneg _) _
    have low := radius_lower P.ha y
    have pos := P.ha.trans_le low
    have q : ε ≤ 1 := pow_le_one₀ (div_nonneg P.ha.le pos.le)
      ((div_le_one pos).mpr low)
    have size := mul_le_of_le_one_right (compositeCost_pos C D 0).le q
    simp only [iteratedDeriv_zero] at err ⊢
    exact (unit.add err (half_pos hd).le).mono ((add_le_add_right size 1).trans_eq (add_comm _ _))
  · simp_rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hn)]
    exact err.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he)

end Ricci5.Kummer.RealGeometry
