import Ricci5.KummerOrbitModeDifference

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
local instance instModeDualEnergyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} (s : ModeSlice P R)

/-- Reflection in the positive plane of the reference triple. -/
def ModeSlice.reflect (y : Resolved) (B : Two) : Two :=
  let F := s.M.atlas.frame y
  s.M.framePositive F B + s.M.framePositive F B - B

theorem ModeSlice.reflect_pair (y : Resolved) (B : Two) :
    let F := s.M.atlas.frame y
    framePair F (s.reflect y B) B = s.M.formEnergy F B ∧
    s.M.formEnergy F (s.reflect y B) = s.M.formEnergy F B := by
  intro F
  let U := s.M.framePositive F B
  have hf : y ∈ F.index.active s.M.atlas.S := s.M.atlas.frame_active y
  have eq : framePair F (B-U) U = 0 := by
    rw [framePair,show formPfCross (B-U) U = 0 from frame_orthogonal s.realises hf B _,zero_div]
  rw [framePair_sub,sub_eq_zero] at eq
  have pos : framePair F U U = s.M.frameCoeff F B ⬝ᵥ s.M.pairRows F.index F.parameter.val B := by
    rw [framePair,cross_diagonal,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact frame_positive_pf s.realises hf B
  have e : s.reflect y B = U + U - B := rfl
  have rows : s.M.pairRows F.index F.parameter.val (s.reflect y B) =
      s.M.pairRows F.index F.parameter.val B := by
    rw [e,map_sub,map_add,show s.M.pairRows F.index F.parameter.val U = _ from
      framePositive_rows s.realises hf B,add_sub_cancel_right]
  have coeff : s.M.frameCoeff F (s.reflect y B) = s.M.frameCoeff F B := by
    unfold frameCoeff
    rw [rows]
  constructor
  · rw [e,framePair_sub,framePair_add,framePair_swap _ U B,eq,pos,formEnergy,two_mul]
  · rw [formEnergy,rows,coeff,formEnergy,e,framePair_sub,framePair_add,
      framePair_swap _ U (U+U-B),framePair_swap _ B (U+U-B),
      framePair_sub,framePair_sub,framePair_add,framePair_add,framePair_swap _ U B,eq]
    ring

theorem ModeSlice.energy_dual {X : Resolved → Two} {y : Resolved} {C : ℝ}
    (h : ∀ V : Resolved → Two, (s.M.modePairing X V y)^2 ≤ C * s.energy V y) :
    s.energy X y ≤ C ∨ s.energy X y = 0 := by
  let V := fun z => s.reflect z (X z)
  have e := h V
  have k := s.reflect_pair y (X y)
  change (framePair (s.M.atlas.frame y) (X y) (s.reflect y (X y)))^2 ≤
    C * s.M.formEnergy (s.M.atlas.frame y) (s.reflect y (X y)) at e
  rw [framePair_swap,k.1,k.2,sq] at e
  rcases (s.energy_nonneg X y).eq_or_lt with z|p
  · exact Or.inr z.symm
  · exact Or.inl (le_of_mul_le_mul_right e p)

variable {d D : ℝ}

def ModeSlice.inBand (d D : ℝ) : Prop := ∀ b, (s.M.tip b).scale.a ∈ Icc (d*R^8) (D*R^8)


attribute [local instance] ScaleChart.inst

/-- The geometric part of the chart can be used at any other parameter. -/
theorem ScaleChart.reuse (z : ScaleChart d D) (ha : z.a = R^8)
    (hm : z.M.atlas = P) (h : s.inBand d D) :
    ∃ w : ScaleChart d D, w.M = s.M ∧ w.site = z.site ∧ w.y = z.y := by
  have dom : closedBall (0:C2) 2 ⊆ s.M.zoomDomain z.i z.o z.r z.t := by
    have l := z.dom
    unfold zoomDomain activeChart at l ⊢
    rwa [s.atlas,←hm]
  exact ⟨⟨s.M,s.p,s.σ,s.A,s.realises,s.det,s.normed,z.a,z.ha,by rw [ha]; exact h,
    z.y,z.i,z.inst,z.o,z.r,z.t,z.eq,z.rp,z.tp,dom,by have g := z.geom; split at g <;> split <;> first | assumption | grind⟩,rfl,rfl,rfl⟩

theorem mode_dual_control (hd : 0 < d) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {P R} (s : ModeSlice P R), s.inBand d D →
    ∀ z : ScaleChart d D, z.a = R^8 → z.M.atlas = P → ∀ V : Resolved → Two,
      ‖z.site.read s.M V 0‖ ≤ Real.sqrt (G * s.energy V z.y) := by
  obtain ⟨G,hg,bd⟩ := ScaleChart.field_control hd D
  refine ⟨G,hg,?_⟩
  intro P R t ht z ha hm V
  obtain ⟨w,em,es,ey⟩ := z.reuse t ha hm ht
  have h := bd w V 0 (mem_ball_self (by norm_num))
  rw [w.site_zero,ey,em,es] at h
  exact Real.le_sqrt_of_sq_le h

theorem ModeSite.read_same {M N : IndependentMarking} (w : ModeSite) (ha : M.atlas = N.atlas)
    (V : Resolved → Two) : w.read M V = w.read N V := by
  rcases M with ⟨m,A,l⟩
  rcases N with ⟨n,B,k⟩
  change A = B at ha
  subst B
  rfl

theorem ModeSlice.test_chart (t : ModeSlice P R) (z : ScaleChart d D)
    (hm : z.M.atlas = P) (j : Fin 3) (V : Resolved → Two) :
    t.M.modePairing (s.triple j) V z.y =
      axisCross (z.site.triple s.M s.A s.seq 0 j) (z.site.read t.M V 0) /
        (2 * Complex.normSq z.i.areaCoefficient) := by
  have hx : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  have act : z.site.active s.M := by
    have h := z.active
    unfold ModeSite.active zoomDomain activeChart at h ⊢
    rwa [s.atlas,←hm]
  have e := z.site.scaled_pairing t.M (s.triple j) V hx
  have eq : z.site.read t.M (s.triple j) 0 = z.site.triple s.M s.A s.seq 0 j := by
    rw [z.site.read_same (t.same_atlas s)]
    exact s.sol.zoom_fundamental (act hx) j
  rw [z.site_zero,eq] at e
  rw [axisCross_apply]
  exact e.symm

end Ricci5.Kummer.Forms.IndependentMarking
