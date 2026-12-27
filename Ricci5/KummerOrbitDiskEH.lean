import Ricci5.KummerOrbitDiskCoreMass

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
local instance instDiskEHTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

variable {P : BackgroundScale} {R m D θ r T : ℝ}
    {s : Labels → ModeSlice P R} {S : Set Labels} {b : ModeSite}
    {K N O : ℕ → ℝ} {z : ScaleChart m D} {u : Labels}
    {F : Labels → C2 → Two}

theorem DiskJetEstimate.rescaled (h : DiskJetEstimate S r F (diskErrorCost z θ O))
    (op : IsOpen S) (ht : 0 < θ) :
    DiskJetEstimate S r (z.a^2 • F)
      (fun n => 2 / θ^4 * (O n)^2 * z.a^4) := by
  obtain ⟨X,cx,bd⟩ := h
  refine ⟨z.a^2 • X,cx.const_smul (z.a^2),?_⟩
  intro v hv
  obtain ⟨eq,bound⟩ := bd v hv
  refine ⟨?_,?_⟩
  · filter_upwards [eq,Lp.coeFn_smul (z.a^2) (X v)] with x hx a
    exact a.trans (congrArg (z.a^2 • ·) hx)
  · intro n
    have sm : ContDiffAt ℝ n X v := (cx.contDiffAt (op.mem_nhds hv)).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply sm,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
    apply (mul_le_mul_of_nonneg_left (bound n) (sq_nonneg _)).trans
    have rp := z.ha.trans_le (radius_lower z.ha z.y)
    have l := (div_le_one (sq_pos_of_pos rp)).mpr
      (pow_le_pow_left₀ z.ha.le (radius_lower z.ha z.y) 2)
    have le := pow_le_one₀ (by positivity) l (n:=2)
    unfold diskErrorCost
    calc
      _ = (2 / θ^4 * O n ^ 2 * z.a^4) * (z.a^2 / radiusAt z.a z.y ^ 2)^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) le

/-- The chart parameters stay fixed while its marking and normalization vary. -/
theorem ScaleChart.slice_model (z : ScaleChart m D) (t : ModeSlice P R)
    (za : z.a = R^8) (hm : z.M.atlas = P) (band : t.inBand m D)
    {i : Tip} {j : Bool} (cap : z.i = .cap i j)
    (size : 2*radiusAt z.a z.y ^ 2 < m*z.a) :
    ∃ w : ScaleChart m D, w.M = t.M ∧ w.A = t.A ∧ w.a = z.a ∧ w.y = z.y ∧
      w.site = z.site ∧ w.InCore i j ∧ w.FramedModel i ∧
      EqOn (z.site.read t.M (t.M.comparisonField i)) (w.coreForm i) modeBall := by
  have dom : closedBall (0:C2) 2 ⊆ t.M.zoomDomain z.i z.o z.r z.t := by
    have l := z.dom
    unfold zoomDomain activeChart at l ⊢
    rwa [t.atlas,←hm]
  let w : ScaleChart m D :=
    ⟨t.M,t.p,t.σ,t.A,t.realises,t.det,t.normed,z.a,z.ha,by rw [za]; exact band,
      z.y,z.i,z.inst,z.o,z.r,z.t,z.eq,z.rp,z.tp,dom,by
        have g := z.geom; split at g <;> split <;> first | assumption | grind⟩
  have inner := w.in_core_of_small (b:=i) (j:=j) cap (t.shell i) size
  refine ⟨w,rfl,rfl,rfl,rfl,rfl,inner,inner.framed,?_⟩
  intro x hx
  rw [z.site.cap_comparison (t.shell i) (c:=i) (j:=j) cap hx]
  change _ = zoomTest (t.M.comparisonTest i) z.i z.o z.r z.t x
  simp only [zoomTest,comparisonTest,cap,fixedTest,ite_true]
  rfl


/-- The same normalized coordinate disk works for the entire period ball.
The two errors are measured after multiplication by the square of the
gluing scale. Bounds for the jets of Ω and H use unit parameter directions. -/
def DiskCoreOrders (s : Labels → ModeSlice P R) (S : Set Labels) (z : ScaleChart m D)
    (i : Tip) (T : ℝ) (K N O : ℕ → ℝ) : Prop :=
  ∃ j, z.i = .cap i j ∧
    (∀ v ∈ S, ∃ w : ScaleChart m D, w.M = (s v).M ∧ w.A = (s v).A ∧
      w.a = z.a ∧ w.y = z.y ∧ w.site = z.site ∧ w.InCore i j ∧ w.FramedModel i ∧
      EqOn (z.site.alphaRead s i v) (w.coreForm i) modeBall) ∧
    ∀ r < (1:ℝ)/4,
      DiskJetEstimate S r (z.a^2 • (z.site.alphaRead s i - z.site.omega s i))
        (fun n => 2 / (1/64:ℝ)^4 * (O n + N n)^2 * z.a^4) ∧
      DiskJetEstimate S r (z.a^2 • (z.site.alphaRead s i - z.site.harmonicRead s i))
        (fun n => 2 / (1/64:ℝ)^4 * (O n)^2 * z.a^4) ∧
      ∀ u ∈ S, ∀ l, ShortLabels l → ∀ b,
        let cost := 2 / (1/64:ℝ)^4 * ((1+T^2)*(K l.length + N l.length))^2 *
          (z.a^2 / radiusAt z.a z.y ^ 4)^2
        DiskMassBound r (fun x => labelJet l (fun v => z.site.omega s b v x) u) cost ∧
        DiskMassBound r (fun x => labelJet l (fun v => z.site.harmonicRead s b v x) u) cost

theorem ComparisonWindowOrders.core_orders (h : ComparisonWindowOrders s S z.site K N O)
    (j : ModeJoint s S z.site) (op : IsOpen S) (cv : Convex ℝ S)
    (np : ∀ n, 0 ≤ N n) (za : z.a = R^8) (al : z.a ≤ 1)
    (hm : z.M.atlas = P) (band : ∀ v ∈ S, (s v).inBand m D)
    (small : (T*z.a)^2 < (3*coreRadius/4)^2) (size : 2*(1+T^2)*z.a < m)
    {i : Tip} (near : z.y ∈ modelZone i z.a T) :
    DiskCoreOrders s S z i T K N O := by
  obtain ⟨⟨k,cap⟩,le⟩ := z.near_origin near small size
  refine ⟨k,cap,fun v hv => z.slice_model (s v) za hm (band v hv) cap le,?_⟩
  intro r hr
  have ht : 0 < (1:ℝ)/64 := by norm_num
  obtain ⟨a,o⟩ := h.disk_errors j (z.cap_width cap) ht za op cv hr i
  exact ⟨o.rescaled op ht,a.rescaled op ht,
    fun _ hu _ sh b => h.core j op cv np za al near (z.cap_width cap) ht hr hu sh b⟩

end Ricci5.Kummer.Forms.IndependentMarking
