import Ricci5.KummerOrbitLabelProduct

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
local instance instBackgroundMixedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {M : Labels → IndependentMarking} {A : Labels → Mat} {u : Labels}

theorem ModeSite.raw_smooth (b : ModeSite) (h : ∀ᶠ w in 𝓝 u, JointModel M A w) (x : C2) :
    ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ (fun z => b.rawFamily M z x) w := by
  filter_upwards [h] with w hw
  exact (hw b.i b.o b.r b.t x).1.comp (f:=fun z => (z,x)) w
    (contDiffAt_id.prodMk contDiffAt_const)

theorem ModeSite.raw_label (b : ModeSite) (h : ∀ᶠ w in 𝓝 u, JointModel M A w)
    (l : List Labels) (x : C2) : ContDiffAt ℝ ∞ (fieldLabel (b.rawFamily M) u l) x := by
  let F := uncurry (b.rawFamily M)
  have e : fieldLabel (b.rawFamily M) u l = fun y => relativeJet l F (u,y) := by
    funext y
    exact (relativeJet_slice (f:=F) (x:=y) l
      (h.mono fun w hw => (hw b.i b.o b.r b.t y).1)).self_of_nhds.symm
  rw [e]
  exact (relativeJet_smooth (f:=F) l (h.self_of_nhds b.i b.o b.r b.t x).1).comp
    (f:=fun y => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem raw_label_orders {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (C D : ℝ) (k n : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {R : ℝ}, 0 < R → ∀ (M : Labels → IndependentMarking)
      (s : Tip → Bool) (p u : Labels), p+u ∈ frameInterior C d s →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      (∀ᶠ w in 𝓝 u, JointModel M (fun q => normalizer (R^8) (p+q)) w) →
      ∀ b : ScaleChart m D, b.M = M u → b.a = R^8 →
      ∀ x ∈ modeBall, ∀ v, ShortLabels v → v.length ≤ k →
      ∀ l, Short l → l.length ≤ n →
      ‖jetList l (fieldLabel (b.site.rawFamily M) u v) x‖ ≤ H := by
  obtain ⟨G,gp,read⟩ := finite_order_bound k (fun i => frame_reading_rate_mixed hd hm C D i n)
  obtain ⟨K,kp,raw⟩ := ScaleChart.raw_bounds (D:=D) hm n
  refine ⟨max K G,le_max_of_le_left kp,?_⟩
  intro R rp N s p u mem ev h b em ea x hx v hv vk l hs hl
  by_cases ne : v = []
  · subst v
    have a := raw b x hx l hs hl
    rw [em] at a
    exact a.trans (le_max_left _ _)
  have sm := b.site.raw_label h v x
  apply le_trans _ (le_max_right _ _)
  apply frame_norm_read gp
  intro j a w ha hw
  have e : frameRead j a w ∘ fieldLabel (b.site.rawFamily N) u v =
      fieldLabel (spatialReading N b.i b.o b.r b.t j a w) u v := by
    funext y
    exact (labelJet_linear v (frameRead j a w) (b.site.raw_smooth h y)).self_of_nhds.symm
  rw [←jet_linear l _ sm,e]
  obtain ⟨_,le,bd⟩ := read v.length vk
  exact (bd rp N s p u v mem hv rfl ne ev b em ea x hx j a w ha hw l hs hl).trans le

theorem ModeSite.background_label (b : ModeSite) {R : ℝ} {p : Labels}
    (h : ∀ᶠ w in 𝓝 u, JointModel M (fun q => normalizer (R^8) (p+q)) w) (v : List Labels) :
    (fun x => relativeJet v (b.background M (fun q => normalizer (R^8) (p+q))) (u,x)) =
      fieldLabel (fun w y => axisAction R p w (b.rawFamily M w y)) u v := by
  funext x
  let A := fun q => normalizer (R^8) (p+q)
  have e : (fun w => b.background M A (w,x)) =
      fun w => axisAction R p w (b.rawFamily M w x) := by
    funext w j
    rw [show b.background M A (w,x) j =
      liftTwo b.r b.t ((M w).markedTest (axis (normalizer (R^8) (p+w) j)) b.i
        (zoom b.o b.r b.t x)) from rfl,axis,←(M w).plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  have a := (relativeJet_slice (f:=b.background M A) (x:=x) v
    (h.mono fun w hw => (hw b.i b.o b.r b.t x).2)).self_of_nhds
  rw [e] at a
  exact a


theorem background_mixed_orders {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (C D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k n : ℕ, ∃ G : ℝ, 0 ≤ G ∧ ∀ R ∈ Ioo (0:ℝ) ε,
      ∀ (M : Labels → IndependentMarking) (s : Tip → Bool) (p u : Labels),
      ‖p‖ ≤ C → u ∈ ball (0:Labels) (d/2) →
      (∀ w ∈ ball (0:Labels) d, (M w).Realizes (relativePeriod (R^8) p w) s) →
      let A := fun w => normalizer (R^8) (p+w)
      (∀ᶠ w in 𝓝 u, JointModel M A w) →
      ∀ b : ScaleChart m D, b.M = M u → b.a = R^8 →
      ∀ v, ShortLabels v → v.length ≤ k →
      ∀ x ∈ modeBall, ∀ l, Short l → l.length ≤ n →
      ‖jetList l (fun y => relativeJet v (b.site.background M A) (u,y)) x‖ ≤ G := by
  obtain ⟨ε,ep,axis⟩ := uniform_axis_orders (C+d)
  refine ⟨ε,ep,?_⟩
  intro k n
  obtain ⟨B,bp,ba⟩ := finite_order_bound k axis
  obtain ⟨H,hp,raw⟩ := raw_label_orders hd hm C D k n
  refine ⟨2^k*B*H,by positivity,?_⟩
  intro R hr N s p u hq hu real A joint b em ea v hv vk x hx l hs hl
  have mem := frameInterior_mem hd hr.1 hq real hu
  have big : u ∈ ball (0:Labels) d := ball_subset_ball (half_le_self hd.le) hu
  have ev : ∀ᶠ w in 𝓝 u, (N w).Realizes (relativePeriod (R^8) p w) s :=
    Eventually.mono (isOpen_ball.mem_nhds big) real
  have sa : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ (axisAction R p) w := by
    obtain ⟨_,_,bd⟩ := axis 0
    filter_upwards [isOpen_ball.mem_nhds big] with w hw
    exact (bd R hr p w ((norm_add_le _ _).trans
      (add_le_add hq (mem_ball_zero_iff.mp hw).le))).1
  rw [b.site.background_label joint]
  have z := labelJet_action_bound (H:=H) bp v hv _ _ sa (b.site.raw_smooth joint)
    (fun t ht len => by
      obtain ⟨_,le,bd⟩ := ba t.length (len.trans vk)
      exact ((bd R hr p u (mem_closedBall_zero_iff.mp mem.1)).2 t ht rfl).trans le) x l
    (fun t ht len => ⟨b.site.raw_label joint t x,
      raw hr.1 N s p u mem ev joint b em ea x hx t ht (len.trans vk) l hs hl⟩)
  exact z.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) vk) bp) hp)

end Ricci5.Kummer.Forms.IndependentMarking
