import Ricci5.KummerFrameRough
import Ricci5.KummerFrameBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smoothness, positivity and forcing in the new linear coordinates.
The right-hand side is evaluated before changing coordinates. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}
variable {S : Set E} {s t α K M : ℝ}
variable {o : E} {O : Set E} {U J L : ℝ}

theorem regular (hC : IsUnit C.det) (h : RegularAt g (act C x)) :
    RegularAt (metric C g) x := by
  constructor
  · filter_upwards [(act C).continuous.continuousAt.eventually h.positive] with y hy
    have inj : Function.Injective C.mulVec := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det C).mpr hC)
    have ht : Cᴴ=Cᵀ := by ext i j; simp
    simpa only [metric,ht] using! hy.conjTranspose_mul_mul_same inj
  · intro i j
    simp only [metric_at,two]
    exact ContDiffAt.sum (s:=Finset.univ) fun a _ =>
      ContDiffAt.sum (s:=Finset.univ) fun b _ =>
        contDiffAt_const.mul ((h.smooth a b).comp x (act C).contDiff.contDiffAt)

theorem field (fit : ‖act C‖*t≤s) (ht : 0<t) (hc : ∀ a i, |C a i|≤K)
    (h : LocalField O (act C o) s U (entries v)) :
    LocalField ((act C) ⁻¹' O) o t (cost K U) (entries (form C v)) := by
  have kn := (abs_nonneg _).trans (hc 0 0)
  have un := h.nonneg
  refine ⟨ht,by unfold cost; positivity,h.domain.preimage (act C).continuous,
    fun _ hx => h.inside (pull_sub _ fit hx),?_,?_⟩
  · intro j x hx
    have d (a : I) : ContDiffAt ℝ (⊤ : ℕ∞) (entries v a) (act C x) :=
      (h.smooth a _ hx).contDiffAt (h.domain.mem_nhds hx)
    have z : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => ∑ a, C a j * entries v a (act C y)) x :=
      ContDiffAt.sum (s:=Finset.univ) fun a _ =>
        contDiffAt_const.mul ((d a).comp x (act C).contDiff.contDiffAt)
    exact z.contDiffWithinAt
  · intro j p hp
    change |∑ a, C a j * v (act C p) a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : I, K*U := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul (hc a j) (h.bound a _ (pull_sub _ fit hp)) (abs_nonneg _) kn
      _ = _ := by simp [cost]

theorem forcing (hC : IsUnit C.det) (fit : ‖act C‖*t≤s) (ht : 0<t) (ha : 0≤α)
    (hc : ∀ a i, |C a i|≤K) (h : RoughChart g v 1 O (act C o) s α U J L) (j : I) :
    Box (closedBall o t) t α (fun x => 1*roughOne (metric C g) (form C v) x j) (cost K J) := by
  have old (a : I) : Box (closedBall o t) t α
      (fun z => roughOne g v (act C z) a) J := by
    simpa only [one_mul] using! pull_box (act C) h.field.radius ht fit ha (h.forcing a)
  have b := linear_box ht.le (fun a => hc a j) old
  have eq (z : E) (hz : z∈closedBall o t) :
      1*roughOne (metric C g) (form C v) z j = ∑ a, C a j*roughOne g v (act C z) a := by
    have inc := pull_sub _ fit hz
    have d (a : I) : ContDiffAt ℝ 2 (entries v a) (act C z) :=
      ((h.field.smooth a _ (h.field.inside inc)).contDiffAt
        (h.field.domain.mem_nhds (h.field.inside inc))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
    rw [one_mul,rough hC (h.regular _ inc) d]
    rfl
  refine ⟨b.nonneg,fun z hz => ?_,fun z hz y hy => ?_⟩
  · rw [eq z hz]
    exact b.sup z hz
  · rw [eq z hz,eq y hy]
    exact b.osc z hz y hy

end Ricci5.Kummer.Schauder.SecondOrder.Frame
