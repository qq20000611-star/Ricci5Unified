import Ricci5.KummerFrameTensor

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Hölder estimates for pullbacks by a fixed linear map. The smaller
radius pays for the operator norm in the difference quotient. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}
variable {S : Set E} {s t α K M : ℝ}

theorem pull_sub {o : E} (T : E →L[ℝ] E) (fit : ‖T‖*t ≤ s) {p : E}
    (hp : p∈closedBall o t) : T p ∈ closedBall (T o) s :=
  mem_closedBall.mpr ((map_dist T p o).trans
    ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hp) (norm_nonneg _)).trans fit))

theorem pull_box {o : E} {f : E → ℝ} (T : E →L[ℝ] E)
    (hs : 0<s) (ht : 0<t) (fit : ‖T‖*t ≤ s) (ha : 0≤α)
    (h : Box (closedBall (T o) s) s α f M) :
    Box (closedBall o t) t α (fun p => f (T p)) M := by
  refine ⟨h.nonneg,fun _ hp => h.sup _ (pull_sub T fit hp),?_⟩
  intro p hp q hq
  have a := h.osc _ (pull_sub T fit hp) _ (pull_sub T fit hq)
  have b := (T.le_opNorm (p-q))
  rw [map_sub] at b
  have pow := Real.rpow_le_rpow (norm_nonneg _) b ha
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at pow
  have k := Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) ht.le) fit ha
  rw [Real.mul_rpow (norm_nonneg _) ht.le] at k
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hs α)
  calc
    _ = t^α*(s^α*|f (T p)-f (T q)|) := by ring
    _ ≤ t^α*(M*(‖T‖^α*‖p-q‖^α)) := mul_le_mul_of_nonneg_left
      (a.trans (mul_le_mul_of_nonneg_left pow h.nonneg)) (Real.rpow_nonneg ht.le _)
    _ = (‖T‖^α*t^α)*(M*‖p-q‖^α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k (mul_nonneg h.nonneg (Real.rpow_nonneg (norm_nonneg _) _))

def cost (K M : ℝ) := 4*(K*M)

theorem linear_box {f : I → E → ℝ} {b : I → ℝ} (ht : 0≤t) (hb : ∀ i, |b i|≤K)
    (h : ∀ i, Box S t α (f i) M) : Box S t α (fun x => ∑ i, b i*f i x) (cost K M) := by
  have kn := (abs_nonneg _).trans (hb 0)
  apply Box.sum (M:=K*M) _ ht
  intro i
  have mn := (h i).nonneg
  refine ⟨mul_nonneg kn mn,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul (hb i) ((h i).sup x hx) (abs_nonneg _) kn
  · intro x hx y hy
    rw [←mul_sub,abs_mul,mul_left_comm,mul_assoc K]
    exact mul_le_mul (hb i) ((h i).osc x hx y hy)
      (mul_nonneg (Real.rpow_nonneg ht _) (abs_nonneg _)) kn

theorem two_box {A : E → I → I → ℝ} (ht : 0≤t) (hc : ∀ a i, |C a i|≤K)
    (h : ∀ a b, Box S t α (fun x => A x a b) M) (i j : I) :
    Box S t α (fun x => two C (A x) i j) (cost K (cost K M)) := by
  simp only [two,mul_assoc,← Finset.mul_sum]
  exact linear_box ht (fun a => hc a i) (fun a => linear_box ht (fun b => hc b j) (h a))

theorem three_box {A : E → Triple} (ht : 0≤t) (hc : ∀ a i, |C a i|≤K)
    (h : ∀ a b d, Box S t α (fun x => A x a b d) M) (i j k : I) :
    Box S t α (fun x => three C (A x) i j k) (cost K (cost K (cost K M))) := by
  simp only [three,mul_assoc,← Finset.mul_sum]
  exact linear_box ht (fun a => hc a i) (fun a => linear_box ht (fun b => hc b j)
    (fun b => linear_box ht (fun d => hc d k) (h a b)))

end Ricci5.Kummer.Schauder.SecondOrder.Frame
