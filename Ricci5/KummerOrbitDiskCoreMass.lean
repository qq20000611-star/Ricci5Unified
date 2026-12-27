import Ricci5.KummerOrbitDiskModeMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instDiskCoreMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D θ r : ℝ}
    {s : Labels → ModeSlice P R} {S : Set Labels} {b : ModeSite}
    {K N O : ℕ → ℝ} {z : ScaleChart m D} {u : Labels}
    {F : Labels → C2 → Two}

def DiskJetEstimate (S : Set Labels) (r : ℝ) (F : Labels → C2 → Two) (K : ℕ → ℝ) : Prop :=
  ∃ X : Labels → DiskLp r Two, ContDiffOn ℝ ∞ X S ∧ ∀ v ∈ S,
    (∀ᵐ x ∂diskMeasure r, X v x = F v x) ∧ ∀ n, ‖iteratedFDeriv ℝ n X v‖^2 ≤ K n

theorem ModeGrid.disk_rep {X : Labels → DiskLp r Two} {t : List ModeIncrement}
    (grid : ModeGrid S t u)
    (eq : ∀ v ∈ S, ∀ᵐ x ∂diskMeasure r, X v x = F v x) :
    ∀ᵐ x ∂diskMeasure r, modeDelta t X u x = modeDelta t (fun v => F v x) u := by
  induction t generalizing S X F with
  | nil => exact eq _ grid.base
  | cons w t ih =>
    exact ih (S:=w.domain S) (X:=w.diff X) (F:=w.diff F) grid (by
      intro v hv
      filter_upwards [eq v hv.1,eq (w.move v) hv.2,Lp.coeFn_sub (X (w.move v)) (X v),
        Lp.coeFn_smul w.t⁻¹ (X (w.move v) - X v)] with x a d e q
      rw [ModeIncrement.diff,q,Pi.smul_apply,e,Pi.sub_apply,a,d]
      rfl)

theorem WindowJetEstimate.disk (h : WindowJetEstimate z.site S F K)
    (wide : z.width θ) (ht : 0 < θ) (op : IsOpen S) (cv : Convex ℝ S) (hr : r < 1/4) :
    DiskJetEstimate S r F (fun n => 2 / θ^4 * (K n / radiusAt z.a z.y ^ 2)^2) := by
  have smooth : DiskSmooth S r F := by
    obtain ⟨X,cx,bd⟩ := h
    exact ModeSite.disk_smooth (b:=z.site) op hr
      (fun v hv => (bd v hv).2.1.mono (closedBall_subset_ball hr)) cx (fun v hv => (bd v hv).1)
  obtain ⟨Y,cy,e⟩ := smooth
  refine ⟨Y,cy,?_⟩
  intro v hv
  refine ⟨e v hv,?_⟩
  intro n
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mp
  apply grid_frechet_bound (cy.contDiffAt (op.mem_nhds hv))
  intro l sh len
  apply modeDelta_jet op cy hv sh
  intro t grid tl
  have a := h.delta wide ht op cv hr grid
  have eq : (fun x => ‖modeDelta t Y v x‖^2) =ᵐ[diskMeasure r]
      fun x => ‖modeDelta t (fun w => F w x) v‖^2 :=
    (grid.disk_rep e).mono fun x hx => by simp only [hx]
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),window_ltwo_norm,integral_congr_ae eq,
    ←len,←tl]
  exact a.2

def diskErrorCost (z : ScaleChart m D) (θ : ℝ) (O : ℕ → ℝ) (n : ℕ) :=
  2 / θ^4 * (z.a^2 * O n / radiusAt z.a z.y ^ 2)^2

theorem ComparisonWindowOrders.disk_errors (h : ComparisonWindowOrders s S z.site K N O)
    (j : ModeJoint s S z.site) (wide : z.width θ) (ht : 0 < θ) (za : z.a = R^8)
    (op : IsOpen S) (cv : Convex ℝ S) (hr : r < 1/4) (i : Tip) :
    DiskJetEstimate S r (z.site.alphaRead s i - z.site.harmonicRead s i)
      (diskErrorCost z θ O) ∧
    DiskJetEstimate S r (z.site.alphaRead s i - z.site.omega s i)
      (diskErrorCost z θ (O+N)) := by
  obtain ⟨_,_,e,f⟩ := h.disk_fields j op i
  unfold diskErrorCost
  rw [←za] at e f
  exact ⟨f.disk wide ht op cv hr,e.disk wide ht op cv hr⟩


theorem ScaleChart.model_radius {i : Tip} {T : ℝ} (near : z.y ∈ modelZone i z.a T) :
    radiusAt z.a z.y ^ 2 ≤ (1+T^2) * z.a^2 := by
  obtain ⟨k,p,e,hp⟩ := near
  have hi := (cap_radius_bounds z.ha i k p).2.2
  rw [e] at hi
  linarith only [hi,hp]

theorem DiskMassBound.mono {f : C2 → Two} {B H : ℝ}
    (h : DiskMassBound r f B) (a : B ≤ H) : DiskMassBound r f H :=
  ⟨h.1,h.2.trans a⟩

theorem WindowJetEstimate.core (h : WindowJetEstimate z.site S F K)
    (wide : z.width θ) (ht : 0 < θ) (op : IsOpen S) (cv : Convex ℝ S)
    (sm : ∀ x ∈ ball (0:C2) (1/4), ContDiffOn ℝ ∞ (fun v => F v x) S)
    {T : ℝ} {i : Tip} (near : z.y ∈ modelZone i z.a T)
    (hr : r < 1/4) (hu : u ∈ S) {l : List Labels} (sh : ShortLabels l)
    {L : ℝ} (le : K l.length ≤ L) :
    DiskMassBound r (fun x => labelJet l (fun v => F v x) u)
      (2 / θ^4 * ((1+T^2)*L)^2 * (z.a^2 / radiusAt z.a z.y ^ 4)^2) := by
  apply (h.jet wide ht op cv sm hr hu sh).mono
  obtain ⟨X,_,k⟩ := h
  have kp := (norm_nonneg _).trans ((k u hu).2.2 l.length)
  have lp := kp.trans le
  have rp := z.ha.trans_le (radius_lower z.ha z.y)
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have a := mul_le_mul le (ScaleChart.model_radius near) (sq_nonneg _) lp
  exact (show K l.length * radiusAt z.a z.y ^ 4 =
    K l.length * radiusAt z.a z.y ^ 2 * radiusAt z.a z.y ^ 2 by ring).le.trans
    ((mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans_eq (by ring))

theorem ComparisonWindowOrders.core (h : ComparisonWindowOrders s S z.site K N O)
    (j : ModeJoint s S z.site) (op : IsOpen S) (cv : Convex ℝ S)
    (np : ∀ n, 0 ≤ N n) (za : z.a = R^8) (al : z.a ≤ 1)
    {i : Tip} {T : ℝ} (near : z.y ∈ modelZone i z.a T)
    (wide : z.width θ) (ht : 0 < θ)
    (hr : r < 1/4) (hu : u ∈ S) {l : List Labels} (sh : ShortLabels l) (b : Tip) :
    let cost := 2 / θ^4 * ((1+T^2)*(K l.length + N l.length))^2 *
      (z.a^2 / radiusAt z.a z.y ^ 4)^2
    DiskMassBound r (fun x => labelJet l (fun v => z.site.omega s b v x) u) cost ∧
    DiskMassBound r (fun x => labelJet l (fun v => z.site.harmonicRead s b v x) u) cost := by
  obtain ⟨o,a,_,_⟩ := h.disk_fields j op b
  obtain ⟨so,sa,_,_⟩ := j.slices op b
  refine ⟨o.core wide ht op cv so near hr hu sh ?_,
    a.core wide ht op cv sa near hr hu sh (le_add_of_nonneg_right (np _))⟩
  rw [←za]
  exact add_le_add le_rfl (mul_le_of_le_one_left (np _) (pow_le_one₀ z.ha.le al))

end Ricci5.Kummer.Forms.IndependentMarking
