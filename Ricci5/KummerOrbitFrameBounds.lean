import Ricci5.KummerOrbitCapFrame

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-- A finite-order bound on the explicit marked forms, with no ellipticity,
source, or iteration hypotheses. The empty list is the zeroth order bound. -/
def CapFrameBound (M : IndependentMarking) (a G θ : ℝ) : Prop :=
  ∀ (b : Tip) (s : Bool) (q : affineDomain), ‖q.val.1‖ ≤ 1 →
    radiusSq q.val < (3*coreRadius/4)^2 →
    let t := θ * radiusAt a (chartParam b s q)^2
    ∀ x ∈ closedBall (0:C2) 2, ∀ l : List C2, Short l → l.length ≤ 8 →
      ‖jetList l (M.scaledFrame (.cap b s) q.val θ t) x‖ ≤ G

theorem bounded_clm_sq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (G : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ z, ‖z‖ ≤ G → ‖f z‖^2 ≤ W :=
  ⟨(‖f‖*G)^2,sq_nonneg _,fun z hz => pow_le_pow_left₀ (norm_nonneg _) ((f.le_opNorm z).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) 2⟩

theorem frame_to_rows (G : ℝ) :
    ∃ (L : Set WedgeRows) (W : ℝ), IsCompact L ∧ (∀ z ∈ L, negativeKernel z) ∧ 0 ≤ W ∧
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose → ∀ {a θ : ℝ}, a ∈ Ioc (0:ℝ) coreRadius →
      θ ∈ Ioc (0:ℝ) (1/64) → M.CapFrameBound a G θ → M.CapRows a L W θ := by
  let L := capSymbol '' capFrameSet G
  have compact : IsCompact L := (cap_frame_compact G).image capSymbol.continuous
  have kn : ∀ z ∈ L, negativeKernel z := by
    rintro _ ⟨B,hb,rfl⟩
    exact cap_symbol_kernel hb
  obtain ⟨W,wp,op⟩ := bounded_clm_sq (E:=ChartTriple) (F:=WedgeRows) capSymbol G
  refine ⟨L,W,compact,kn,wp,?_⟩
  intro M p s h det a θ ha ht frame y hy
  obtain ⟨b,u,q,eq,hs,hp⟩ := capZone_short hy
  subst y
  let : Nonempty (ChartIndex.cap b u).domain := ⟨q⟩
  let i := ChartIndex.cap b u
  let t := θ * radiusAt a (chartParam b u q)^2
  have tp : 0 < t := mul_pos ht.1 (pow_pos (ha.1.trans_le (radius_lower ha.1 _)) _)
  refine ⟨b,u,q,rfl,hp,hs,?_⟩
  intro _ x hx
  have mem := (M.cap_zoom_active ha b u q hs hp ht).1 hx
  have bd := frame b u q hp hs x hx
  have zero : ‖M.scaledFrame i q.val θ t x‖ ≤ G := bd [] (by simp [Short]) (by simp)
  have e : M.scaledRows i q.val θ t = capSymbol ∘ M.scaledFrame i q.val θ t :=
    M.cap_scaled_symbol b u q.val ht.1 tp
  refine ⟨⟨_,M.cap_frame_member h det b u q.val ht.1 tp mem zero,congrFun e.symm x⟩,?_⟩
  intro l ls _ len
  change ‖jetList l (M.scaledRows i q.val θ t) x‖^2 ≤ _
  rw [e,jet_linear (E:=ChartTriple) (F:=WedgeRows) l capSymbol (M.scaledFrame_smooth i q.val θ t x)]
  exact op _ (bd l ls len)

end Ricci5.Kummer.Forms.IndependentMarking
