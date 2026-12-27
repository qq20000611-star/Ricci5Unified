import Ricci5.KummerClassicalTests
import Ricci5.KummerFrameOriginal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Change to a constant frame for classical covectors. The pullback
preserves finiteness of the second-order norm for each field separately.
Only the value, forcing and metric bounds are uniform in the sequence. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice

variable {C : Square} {g : MetricField} {v : E → E} {o p : E}
    {s t α K U J L : ℝ} {m : ℕ → MetricField} {b : ℕ → E → E}

/-- The existing coefficient estimate only uses the metric hypotheses
of a smooth chart, so it suffices to apply it to the zero covector. -/
private theorem classical_coefficients (hC : IsUnit C.det) (fit : ‖act C‖*t ≤ s)
    (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ α)
    (hc : ∀ a i, |C a i| ≤ K) (hi : ∀ a i, |C⁻¹ a i| ≤ K)
    (h : ClassicalChart g v 1 (act C o) s α U J L) :
    ConnectionBounds (metric C g) 1 (closedBall o t) t α (coeffCost K L) := by
  have z : RoughChart g (fun _ => 0) 1 univ (act C o) s α 0 0 L := by
    refine ⟨⟨hs,le_rfl,isOpen_univ,subset_univ _,fun _ => contDiffOn_const,
      by simp [entries]⟩,h.regular,h.connection,?_⟩
    intro j
    constructor <;> simp [roughOne,nablaTensor,gradOne,connOne]
  exact coefficients hC fit ht ha hc hi z

theorem transformed_classical (hC : IsUnit C.det) (fit : ‖act C‖*t ≤ s)
    (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ α)
    (hc : ∀ a i, |C a i| ≤ K) (hi : ∀ a i, |C⁻¹ a i| ≤ K)
    (h : ClassicalChart g v 1 (act C o) s α U J L) :
    ClassicalChart (metric C g) (form C v) 1 o t α
      (cost K U) (cost K J) (coeffCost K L) := by
  obtain ⟨B,finite⟩ := h.finite
  have sub (x : E) (hx : x ∈ closedBall o t) := pull_sub (act C) fit hx
  refine ⟨⟨_,finite.transport (act Cᵀ) (act C) ha sub⟩,?_,
    fun _ hx => regular hC (h.regular _ (sub _ hx)),?_,
    classical_coefficients hC fit hs ht ha hc hi h,?_⟩
  · intro x hx
    have kn := (abs_nonneg _).trans (hc 0 0)
    have un := (norm_nonneg _).trans (h.value _ (sub _ hx))
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ cost K U by unfold cost; positivity)).mpr
    intro j
    change |∑ a, C a j * v (act C x) a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : I, K*U := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul (hc a j) ((norm_le_pi_norm _ a).trans (h.value _ (sub x hx)))
          (abs_nonneg _) kn
      _ = _ := by simp [cost]
  · intro x hx i j
    simp only [metric_at,two]
    exact ContDiffAt.sum (s:=Finset.univ) fun a _ =>
      ContDiffAt.sum (s:=Finset.univ) fun d _ =>
        contDiffAt_const.mul ((h.smooth _ (sub x hx) a d).comp x (act C).contDiff.contDiffAt)
  · intro j
    have old (a : I) : Box (closedBall o t) t α
        (fun z => roughOne g v (act C z) a) J := by
      simpa only [one_mul] using! pull_box (act C) hs ht fit ha (h.forcing a)
    apply box_congr (linear_box ht.le (fun a => hc a j) old)
    intro z hz
    have d (a : I) : ContDiffAt ℝ 2 (entries v a) (act C z) :=
      contDiffAt_pi.mp (finite.reg _ (sub z hz)) a
    rw [one_mul,rough hC (h.regular _ (sub z hz)) d]
    rfl

theorem original_classical_tests {B : Square} (hB : IsUnit B.det) (ha : 0 < α)
    {s U J L : ℝ} (hs : 0 < s)
    (input : ∀ᶠ n in atTop, ClassicalChart (m n) (b n) 1 p s α U J L) :
    ClassicalTests p α m b B := by
  let C := B⁻¹
  have hC : IsUnit C.det := by
    rw [show C = B⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact hB.inv
  let t := s/(‖act C‖+1)
  have ht : 0 < t := by dsimp [t]; positivity
  have fit : ‖act C‖*t ≤ s := by
    have e : (‖act C‖+1)*t = s := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨K,hk⟩ := finite_entries C
  refine ⟨t,cost K U,cost K J,coeffCost K L,ht,?_⟩
  filter_upwards [input] with n hn
  have raw : ClassicalChart (m n) (b n) 1 (act C (act B p)) s α U J L := by
    rwa [show act C (act B p) = p from frame_point hB p]
  exact transformed_classical hC fit hs ht ha.le (fun a i => (hk a i).1) (fun a i => (hk a i).2) raw

end Ricci5.Kummer.Schauder.SecondOrder.Frame
