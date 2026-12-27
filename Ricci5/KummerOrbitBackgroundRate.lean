import Ricci5.KummerOrbitAxisRate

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
local instance instBackgroundRateTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Labels → IndependentMarking} {A : Labels → Mat} {u v p : Labels} {R : ℝ}

theorem paramRate_formula {X : Labels → C2 → E} {x : C2}
    (h : ContDiffAt ℝ ∞ (uncurry X) (u,x)) (v : Labels) :
    DifferentiableAt ℝ (fun w => X w x) u ∧
    paramRate X u v x = fderiv ℝ (uncurry X) (u,x) (v,0) := by
  have d := (h.differentiableAt (by simp)).hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜:=ℝ) u).prodMk (hasFDerivAt_const x u))
  exact ⟨d.differentiableAt,DFunLike.congr_fun d.fderiv v⟩

theorem paramRate_smooth {X : Labels → C2 → E}
    (h : ∀ x, ContDiffAt ℝ ∞ (uncurry X) (u,x)) (v : Labels) (x : C2) :
    ContDiffAt ℝ ∞ (paramRate X u v) x := by
  rw [show paramRate X u v = fun y => fderiv ℝ (uncurry X) (u,y) (v,0) from
    funext fun y => (paramRate_formula (h y) v).2]
  exact (((h x).fderiv_right (m:=∞) (by simp)).comp (f:=fun y => (u,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

def ModeSite.rawFamily (b : ModeSite) (M : Labels → IndependentMarking) (w : Labels) :=
  (M w).scaledFrame b.i b.o b.r b.t

theorem ModeSite.read_rate (b : ModeSite) (h : JointModel M A u) (v : Labels)
    (j : Fin 3) (a t : C2) :
    frameRead j a t ∘ paramRate (b.rawFamily M) u v =
      paramRate (spatialReading M b.i b.o b.r b.t j a t) u v := by
  funext x
  have d := (paramRate_formula (X:=b.rawFamily M) (h b.i b.o b.r b.t x).1 v).1
  exact (DFunLike.congr_fun ((frameRead j a t).hasFDerivAt.comp u d.hasFDerivAt).fderiv v).symm

theorem ModeSite.rate_product (b : ModeSite)
    (h : JointModel M (fun w => normalizer (R^8) (p+w)) u)
    (d : DifferentiableAt ℝ (axisAction R p) u) (v : Labels) :
    b.backgroundRate M (fun w => normalizer (R^8) (p+w)) v u =
      axisAction R p u ∘ paramRate (b.rawFamily M) u v +
      fderiv ℝ (axisAction R p) u v ∘ b.rawFamily M u := by
  let X := fun w => (M w).approximateTriple (normalizer (R^8) (p+w)) b.i b.o b.r b.t
  have eq (x : C2) : (fun w => X w x) = fun w => axisAction R p w (b.rawFamily M w x) := by
    funext w j
    rw [show X w x j =
      liftTwo b.r b.t ((M w).markedTest (axis (normalizer (R^8) (p+w) j)) b.i
        (zoom b.o b.r b.t x)) from rfl,axis,←(M w).plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  funext x
  have dx := (paramRate_formula (X:=b.rawFamily M) (h b.i b.o b.r b.t x).1 v).1
  have t := (paramRate_formula (X:=X) (h b.i b.o b.r b.t x).2 v).2
  apply t.symm.trans
  rw [paramRate,eq]
  exact DFunLike.congr_fun (d.hasFDerivAt.clm_apply dx.hasFDerivAt).fderiv v


theorem background_rate_orders {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (C D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ G : ℝ, 0 ≤ G ∧ ∀ R ∈ Ioo (0:ℝ) ε,
      ∀ (M : Labels → IndependentMarking) (s : Tip → Bool) (p u v : Labels),
      ‖p‖ ≤ C → u ∈ ball (0:Labels) (d/2) → ‖v‖ ≤ 1 →
      (∀ w ∈ ball (0:Labels) d, (M w).Realizes (relativePeriod (R^8) p w) s) →
      let A := fun w => normalizer (R^8) (p+w)
      JointModel M A u →
      ∀ b : ScaleChart m D, b.M = M u → b.a = R^8 →
      ∀ x ∈ modeBall, ∀ l, Short l → l.length ≤ n →
      ‖jetList l (b.site.backgroundRate M A v u) x‖ ≤ G := by
  obtain ⟨ε,B,ep,bp,axis⟩ := uniform_axis_action (C+d)
  refine ⟨ε,ep,?_⟩
  intro n
  obtain ⟨L,lp,read⟩ := frame_reading_rate hd hm C D n
  obtain ⟨K,kp,raw⟩ := ScaleChart.raw_bounds (D:=D) hm n
  refine ⟨B*L+B*K,by positivity,?_⟩
  intro R hr M s p u v hp hu hv real A joint b em ea x hx l hs hl
  have mem := frameInterior_mem hd hr.1 hp real hu
  have big : u ∈ ball (0:Labels) d := ball_subset_ball (half_le_self hd.le) hu
  have ev : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s :=
    Eventually.mono (isOpen_ball.mem_nhds big) real
  obtain ⟨da,ba,ga⟩ := axis R hr p u (mem_closedBall_zero_iff.mp mem.1)
  have h (y) : ContDiffAt ℝ ∞ (uncurry (b.site.rawFamily M)) (u,y) :=
    (joint b.i b.o b.r b.t y).1
  have t := paramRate_smooth h v x
  have z : ContDiffAt ℝ ∞ (b.site.rawFamily M u) x :=
    (M u).scaledFrame_smooth _ _ _ _ _
  have le : ‖jetList l (paramRate (b.site.rawFamily M) u v) x‖ ≤ L := by
    apply frame_norm_read lp
    intro j a w ha hw
    rw [←jet_linear l _ t,b.site.read_rate joint]
    exact read hr.1 M s p u v mem hv ev b em ea x hx j a w ha hw l hs hl
  have f : ‖jetList l (b.site.rawFamily M u) x‖ ≤ K := by
    have q := raw b x hx l hs hl
    rw [em] at q
    exact q
  rw [b.site.rate_product joint da,jet_add l ((axisAction R p u).contDiff.contDiffAt.comp x t)
    ((fderiv ℝ (axisAction R p) u v).contDiff.contDiffAt.comp x z),
    jet_linear l _ t,jet_linear l _ z]
  exact (norm_add_le _ _).trans (add_le_add
    (((axisAction R p u).le_opNorm _).trans (mul_le_mul ba le (norm_nonneg _) bp))
    (((fderiv ℝ (axisAction R p) u v).le_opNorm _).trans
      (mul_le_mul (ga v hv) f (norm_nonneg _) bp)))

end Ricci5.Kummer.Forms.IndependentMarking
