import Ricci5.KummerClassicalInterior
import Ricci5.KummerRoughLocalTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The original second-order norms may diverge along the sequence.
Uniform bounds on the values and the equations suffice in a smaller
ball. A single constant frame adapted to the limit works throughout. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

open Matrix ChartCompactness

structure ClassicalChart (m : MetricField) (v : E → E) (r : ℝ) (o : E)
    (R α U J L : ℝ) : Prop where
  finite : ∃ B, OnBall v o R α B
  value : ∀ x ∈ closedBall o R, ‖v x‖ ≤ U
  regular : ∀ x ∈ closedBall o R, RegularAt m x
  smooth : ∀ x ∈ closedBall o R, ∀ i k, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m y i k) x
  connection : ConnectionBounds m r (closedBall o R) R α L
  forcing : ∀ j, Box (closedBall o R) R α (fun x => r * roughOne m v x j) J

variable {m : MetricField} {v : E → E} {o : E} {R s α U J L r : ℝ}
    {g : ℕ → MetricField} {w : ℕ → E → E} {A : Square}

theorem ClassicalChart.restrict (h : ClassicalChart m v r o R α U J L)
    (hs : 0 < s) (le : s ≤ R) (ha : 0 ≤ α) : ClassicalChart m v r o s α U J L := by
  have sub : closedBall o s ⊆ closedBall o R := closedBall_subset_closedBall le
  obtain ⟨B,b⟩ := h.finite
  exact ⟨⟨B,fun x hx => b.value _ (sub hx),fun x hx => b.reg _ (sub hx),
    fun x hx => b.grad _ (sub hx),fun x hx => b.second _ (sub hx),
    fun x hx y hy => b.osc _ (sub hx) _ (sub hy)⟩,
    fun x hx => h.value _ (sub hx),fun x hx => h.regular _ (sub hx),
    fun x hx => h.smooth _ (sub hx),h.connection.restrict sub hs.le le ha,
    fun j => (h.forcing j).restrict sub hs.le le ha⟩

theorem classical_interior_at (ha : 0 < α) (hb : α < 1) (hs : 0 < s)
    (data : ∀ᶠ n in atTop, ClassicalChart (g n) (w n) r o s α U J L)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, AtCenter (g n) r o ε) :
    InteriorAt o α w := by
  obtain ⟨ε,K,δ,η,he,e⟩ := parameters ha hb
  let t := min s 1
  have ht : 0 < t := lt_min hs one_pos
  have ht' : t ≤ 1 := min_le_right _ _
  have H := data.mono fun n hn => hn.restrict ht (min_le_left s 1) ha.le
  obtain ⟨R,hR,sub,one,small,osc⟩ := radius_choice ha (half_pos ht) he e.eta L
  have lt : R < t := sub.trans_lt (half_lt_self ht)
  obtain ⟨n,h⟩ := H.exists
  have hu := (norm_nonneg _).trans (h.value o (mem_closedBall_self ht.le))
  obtain ⟨C,est⟩ := e.classical hR one hu (h.forcing 0).nonneg small o
  refine ⟨R/6,C,by positivity,?_⟩
  filter_upwards [H,lim (ε/2) (half_pos he)] with n b close
  obtain ⟨B,b'⟩ := b.finite
  have k := b.restrict (half_pos ht) (half_le_self ht.le) ha.le
  exact est lt ht' b' b.value b.regular b.smooth b.forcing (b.restrict hR lt.le ha.le).connection
    (k.connection.coeff (half_pos ht) hR sub ha he osc close)

def ClassicalTests (p : E) (α : ℝ) (g : ℕ → MetricField) (v : ℕ → E → E) (B : Square) : Prop :=
  ∃ s U J L : ℝ, 0 < s ∧ ∀ᶠ n in atTop,
    ClassicalChart (frameMetric B (g n)) (frameForm B (v n)) 1 (act B p) s α U J L

theorem ClassicalTests.interior (ha : 0 < α) (hb : α < 1) (hA : A.PosDef)
    (lim : Tendsto (fun n => g n o) atTop (𝓝 A))
    (h : ClassicalTests o α g w (frame hA)) : InteriorAt o α w := by
  let B := frame hA
  have unit := frame_unit hA
  have converges := frame_limit unit (frame_eq hA) lim
  obtain ⟨s,U,J,L,hs,H⟩ := h
  have bound := InteriorAt.change_frame (o:=o) (act Bᵀ) (act B)
    (classical_interior_at ha hb hs H (center_converges converges)) ha.le
  have back : (fun n x => act Bᵀ (frameForm B (w n) (act B x))) = w := by
    funext n x
    exact frame_recover unit (w n) x
  rw [back] at bound
  exact bound

end Ricci5.Kummer.Schauder.SecondOrder
