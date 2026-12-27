import Ricci5.KummerOrbitInterpolationSite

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


variable {b : ModeSite} {S : Set Labels} {f : Labels → C2 → ChartTriple}
    {X : Labels → b.Ltwo} {K : Set C2}

structure CubicSite (b : ModeSite) (S : Set Labels) (f : Labels → C2 → ChartTriple)
    (X : Labels → b.Ltwo) : Prop where
  reads : ∀ u ∈ S, b.represents (X u) (f u)
  regular : ∀ u ∈ S, ∀ x ∈ modeBall, ContDiffAt ℝ (↑(3:ℕ)) (f u) x
  joint : ContinuousOn (fun z : Labels × C2 => f z.1 z.2) (S ×ˢ modeBall)
  third : ContinuousOn (fun z : Labels × C2 => iteratedFDeriv ℝ 3 (f z.1) z.2)
    (S ×ˢ modeBall)

theorem CubicSite.bounds (a : CubicSite b S f X) (cp : IsCompact S)
    (hk : IsCompact K) (sub : K ⊆ modeBall) :
    ∃ R L : ℝ, 0 < R ∧ 0 ≤ L ∧ ∀ x ∈ K, closedBall x R ⊆ modeBall ∧
      ∀ v ∈ S, ‖f v x‖ ≤ L ∧ LocalOrder (f v) x R 3 L := by
  obtain ⟨R,rp,m⟩ := hk.exists_cthickening_subset_open isOpen_ball sub
  have c := cp.prod (hk.cthickening (r:=R))
  obtain ⟨L,hL⟩ := c.bddAbove_image (a.third.norm.mono (Set.prod_mono Subset.rfl m))
  obtain ⟨D,hD⟩ := (cp.prod hk).bddAbove_image (a.joint.norm.mono (Set.prod_mono Subset.rfl sub))
  refine ⟨R,max 0 (max D L),rp,le_max_left _ _,?_⟩
  intro x hx
  have n := closedBall_subset_cthickening hx R
  refine ⟨n.trans m,?_⟩
  intro v hv
  exact ⟨(hD (mem_image_of_mem _ (show (v,x) ∈ S ×ˢ K from ⟨hv,hx⟩))).trans
    ((le_max_left _ _).trans (le_max_right _ _)),fun y hy =>
      ⟨a.regular _ hv _ (m (n hy)),(hL (mem_image_of_mem _
        (show (v,y) ∈ S ×ˢ cthickening R K from ⟨hv,n hy⟩))).trans
          ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem LocalOrder.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : C2 → E} {x : C2} {R L D : ℝ} {k : ℕ}
    (a : LocalOrder f x R k L) (b : LocalOrder g x R k D) :
    LocalOrder (f-g) x R k (L+D) := by
  intro y hy
  obtain ⟨h,l⟩ := a y hy
  obtain ⟨j,m⟩ := b y hy
  refine ⟨h.sub j,?_⟩
  rw [iteratedFDeriv_sub_apply h j]
  exact (norm_sub_le _ _).trans (add_le_add l m)

theorem CubicSite.holder (a : CubicSite b S f X) (cp : IsCompact S)
    (hk : IsCompact K) (sub : K ⊆ modeBall) {D : ℝ}
    (lip : ∀ v ∈ S, ∀ w ∈ S, ‖X v-X w‖ ≤ D * ‖v-w‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ S, ∀ w ∈ S, ∀ x ∈ K,
      ‖f v x - f w x‖ ≤ C * ‖v-w‖^(3/5:ℝ) := by
  obtain ⟨R,L,rp,lp,h⟩ := a.bounds cp hk sub
  let C := max (cubicFactor (L+L) (D^2/b.massFactor)) ((L+L)/(R/3)^3)
  have le := le_max_right (cubicFactor (L+L) (D^2/b.massFactor)) ((L+L)/(R/3)^3)
  refine ⟨C,le_trans (by positivity) le,?_⟩
  intro v hv w hw x hx
  by_cases e : v = w
  · subst v;rw [sub_self,norm_zero];exact mul_nonneg (le_trans (by positivity) le) (by positivity)
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  let r := ‖v-w‖^(1/5:ℝ)
  have pos : 0 < r := by unfold r; positivity
  obtain ⟨eq,rate⟩ := cubic_rate p
  rw [←rate]
  obtain ⟨inside,m⟩ := h x hx
  obtain ⟨vb,vo⟩ := m v hv
  obtain ⟨wb,wo⟩ := m w hw
  by_cases hr : 3*r ≤ R
  · have ct (u) (hu : u ∈ S) : ContinuousOn (f u) modeBall :=
      fun y hy => (a.regular u hu y hy).continuousAt.continuousWithinAt
    have bd := b.cubic ((a.reads v hv).sub (a.reads w hw)) ((ct _ hv).sub (ct _ hw))
      inside (vo.sub wo) (add_nonneg lp lp) pos hr (D:=D) (by rw [eq];exact lip v hv w hw)
    exact bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg pos.le 3))
  · apply (norm_sub_le _ _).trans
    apply (add_le_add vb wb).trans
    have t : R/3 ≤ r := by linarith
    exact (div_le_iff₀ (by positivity : 0 < (R/3)^3)).mp le |>.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 3)
        (le_trans (by positivity) le))


variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}

theorem BalanceFamily.ltwo_lip (bal : BalanceFamily M A P S) (en : EnergyLipschitz M T S)
    (row : ∀ u ∈ S, ∀ v ∈ S, RowBounded (M u) (correctionOrbit T v))
    (act : ∀ u ∈ S, b.active (M u)) (hx : ∀ u ∈ S, b.reads (X u) (correctionOrbit T u)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ S, ∀ w ∈ S, ‖X v-X w‖ ≤ D * ‖v-w‖ := by
  obtain ⟨C,cp,bd⟩ := bal.site_variation b act
  obtain ⟨D,dp,e⟩ := en
  refine ⟨Real.sqrt (C*D),Real.sqrt_nonneg _,?_⟩
  intro v hv w hw
  obtain ⟨_,_,r,d,_⟩ := bal.data w hw
  have a := row w hw v hv
  have t := row w hw w hw
  have m := t.chord a
  have l : b.reads (X v-X w) (orbitChord (correctionOrbit T w) (correctionOrbit T v)) := by
    simpa only [one_smul,orbitChord] using b.reads_diff (hx v hv) (hx w hw) a.frames t.frames 1 1
  have le := b.reads_bound l (m.integral r d).2.1 (m.nonneg r) cp (bd w hw _ m.frames)
  have eq : (M w).variationDensity (orbitChord (correctionOrbit T w) (correctionOrbit T v)) =
      (M w).LimitGap (M v) (correctionOrbit T w) (correctionOrbit T v) := by
    funext y
    let F := (M w).atlas.frame y
    have z := tendsto_nhds_unique (m.frames F).limit
      (orbitDiff_limit a.frames t.frames 1 1 F)
    rw [one_smul,one_smul] at z
    unfold variationDensity LimitGap atlasLimit
    rw [show (M v).atlas = (M w).atlas from (bal.atlas v).trans (bal.atlas w).symm,z]
  rw [eq] at le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc,norm_sub_rev v w]
  exact le.trans (mul_le_mul_of_nonneg_left (e w hw v hv).2.2.2 cp)


def CorrectionHolder (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) (α : ℝ) :=
  ∀ b : ModeSite, (∀ u ∈ S, b.active (M u)) → ∀ K : Set C2, IsCompact K → K ⊆ modeBall →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ S, ∀ w ∈ S, ∀ x ∈ K,
      ‖b.correction (correctionOrbit T v) x - b.correction (correctionOrbit T w) x‖ ≤
        C * ‖v-w‖ ^ α

def CubicFamily (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) :=
  ∀ b : ModeSite, (∀ u ∈ S, b.active (M u)) →
    ∃ X : Labels → b.Ltwo, CubicSite b S (b.correction ∘ correctionOrbit T) X ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ S, ∀ w ∈ S, ‖X v-X w‖ ≤ D * ‖v-w‖

theorem CubicFamily.holder (a : CubicFamily M T S) (cp : IsCompact S) :
    CorrectionHolder M T S (3/5:ℝ) := by
  intro b act K hk sub
  obtain ⟨_,h,_,_,l⟩ := a b act
  exact h.holder cp hk sub l

end Ricci5.Kummer.Forms.IndependentMarking
