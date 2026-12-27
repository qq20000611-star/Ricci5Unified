import Ricci5.KummerResolutionCharts
import Mathlib.Geometry.Manifold.ChartedSpace

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Open coordinate balls on the regular sign quotient, and a single atlas
on the compact replacement with model space ℂ × ℂ. -/
noncomputable section
open Set Function Metric Topology
namespace Ricci5.Kummer
open Hopf

def complexCoordinates : Source ≃ₜ ℂ × ℂ where
  toFun x := (first x, second x)
  invFun p := pair p.1 p.2
  left_inv := pair_first_second
  right_inv _ := rfl
  continuous_toFun := continuous_first.prodMk continuous_second
  continuous_invFun := continuous_pair

theorem quotientPoint_open : IsOpenMap quotientPoint := by
  intro u hu
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have he : quotientPoint ⁻¹' (quotientPoint '' u) = u ∪ (fun x : Torus => -x) ⁻¹' u := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      rcases (Quotient.exact h : signSetoid.r y x) with h|h
      · exact Or.inl (h ▸ hy)
      · exact Or.inr (show -x ∈ u from h ▸ hy)
    · rintro (h|h)
      · exact ⟨x,h,rfl⟩
      · exact ⟨-x,h,Quotient.sound (show signSetoid.r (-x) x from Or.inr rfl)⟩
  change IsOpen (quotientPoint ⁻¹' (quotientPoint '' u))
  rw [he]
  exact hu.union (hu.preimage continuous_neg)

theorem wrap_open : IsOpenMap wrap := by
  have h : IsOpenMap basisWrap := IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact h.comp toBasis.toHomeomorph.isOpenMap

def regularRadius (t : Torus) : ℝ := min (1/8) (dist t (-t)/4)
theorem radius_pos_of_regular {t : Torus} (ht : quotientPoint t∈regular) : 0<regularRadius t := by
  have hn : t≠-t := by
    intro h
    obtain ⟨b,hb,_⟩ := (fixed_iff_halfPeriod t).mp h.symm
    exact ht ⟨b,congrArg quotientPoint hb⟩
  exact lt_min (by norm_num) (div_pos (dist_pos.mpr hn) (by norm_num))

def baseWindow (t : Torus) (p : ℂ × ℂ) := quotientPoint (t+wrap (pair p.1 p.2))
def windowDomain (t : Torus) : Set (ℂ × ℂ) := {p | ‖toBasis (pair p.1 p.2)‖ < regularRadius t}
theorem windowDomain_open (t : Torus) : IsOpen (windowDomain t) := isOpen_lt (toBasis.continuous.comp continuous_pair).norm continuous_const
theorem window_origin {t : Torus} (ht : quotientPoint t∈regular) : (0,0)∈windowDomain t := by
  have e : pair 0 0=0 := by ext i; fin_cases i <;> rfl
  change ‖toBasis (pair 0 0)‖ < regularRadius t
  rw [e,map_zero,norm_zero]
  exact radius_pos_of_regular ht

theorem baseWindow_open (t : Torus) : IsOpenMap (baseWindow t) :=
  quotientPoint_open.comp ((isOpenMap_add_left t).comp (wrap_open.comp complexCoordinates.symm.isOpenMap))

theorem in_window (t : Torus) (p : windowDomain t) :
    t+wrap (pair p.1.1 p.1.2) ∈ ball t (regularRadius t) := by
  have h := norm_basisWrap (toBasis (pair p.1.1 p.1.2))
  simpa only [wrap,mem_ball,dist_eq_norm,add_sub_cancel_left] using h.trans_lt p.property

theorem no_sign_in_window {t u v : Torus} (hu : u∈ball t (regularRadius t)) (hv : v∈ball t (regularRadius t)) :
    u≠-v := by
  have hd : Disjoint (ball t (regularRadius t)) (ball (-t) (regularRadius t)) := by
    apply ball_disjoint_ball
    have h : regularRadius t ≤ dist t (-t)/4 := min_le_right _ _
    linarith [show 0≤dist t (-t) from dist_nonneg]
  intro e
  apply disjoint_left.mp hd hu
  simpa only [e,mem_ball,dist_neg_neg] using (show dist v t<regularRadius t from hv)

theorem window_regular (t : Torus) (p : windowDomain t) : baseWindow t p.1∈regular := by
  rintro ⟨b,hb⟩
  let u := t+wrap (pair p.1.1 p.1.2)
  have eq : u=halfPeriod b := by
    rcases (Quotient.exact hb : signSetoid.r (halfPeriod b) u) with h|h
    · exact h.symm
    · exact (by simpa only [neg_neg,neg_halfPeriod] using congrArg Neg.neg h.symm)
  exact no_sign_in_window (in_window t p) (in_window t p) (by change u=-u; rw [eq,neg_halfPeriod])

theorem window_injective (t : Torus) : Injective (fun p : windowDomain t => baseWindow t p.1) := by
  intro p q he
  have liftCoord (a : windowDomain t) : centered (wrap (pair a.1.1 a.1.2)) = pair a.1.1 a.1.2 := by
    exact centered_small (a.property.le.trans ((min_le_left _ _).trans (by norm_num : (1:ℝ)/8≤1/4)))
  rcases (Quotient.exact he : signSetoid.r (t+wrap (pair p.1.1 p.1.2)) (t+wrap (pair q.1.1 q.1.2))) with h|h
  · have eq := congrArg centered (add_left_cancel h)
    rw [liftCoord,liftCoord] at eq
    exact Subtype.ext (complexCoordinates.symm.injective eq)
  · exact (no_sign_in_window (in_window t p) (in_window t q) h).elim

def windowBase (t : Torus) (p : windowDomain t) : regular := ⟨baseWindow t p.1,window_regular t p⟩
theorem windowBase_embedding (t : Torus) : IsOpenEmbedding (windowBase t) := by
  apply IsOpenEmbedding.of_comp (windowBase t) regular_open.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_quotient_mk'.comp (continuous_const.add (continuous_wrap.comp continuous_pair))).comp continuous_subtype_val)
    (window_injective t) ((baseWindow_open t).comp (windowDomain_open t).isOpenMap_subtype_val)

def windowParam (t : Torus) (p : windowDomain t) : Resolved := regularHomeomorph.symm (windowBase t p)
theorem windowParam_embedding (t : Torus) : IsOpenEmbedding (windowParam t) :=
  (regular_open.preimage continuous_blowdown).isOpenEmbedding_subtypeVal.comp
    (regularHomeomorph.symm.isOpenEmbedding.comp (windowBase_embedding t))
theorem affineParam_embedding (b : Tip) (side : Bool) : IsOpenEmbedding (chartParam b side) :=
  (chartSet_open b side).isOpenEmbedding_subtypeVal.comp (affineChart b side).symm.isOpenEmbedding

theorem two_kinds_of_charts (y : Resolved) :
    (∃ t : Torus, y∈range (windowParam t)) ∨ (∃ b side, y∈range (chartParam b side)) := by
  by_cases hr : blowdown y∈regular
  · left
    obtain ⟨t,ht⟩ := Quotient.exists_rep (blowdown y)
    have hrep : quotientPoint t=blowdown y := ht
    have hreg : quotientPoint t∈regular := hrep.symm ▸ hr
    refine ⟨t,⟨(0,0),window_origin hreg⟩,?_⟩
    have h0 : baseWindow t (0,0) = blowdown y := by
      have e : wrap (pair 0 0)=0 := by
        rw [show pair 0 0 = 0 by ext i;fin_cases i <;> rfl,wrap_origin_eq]
      change quotientPoint (t+wrap (pair 0 0))=_
      rw [e,add_zero,hrep]
    change lift Hopf.north (baseWindow t (0,0))=y
    rw [h0,lift_regular_inverse _ hr]
  · right
    obtain ⟨b,hb⟩ : blowdown y∈range tipPoint := not_not.mp hr
    have hd := (denominator_zero_iff b _).mpr hb.symm
    have hrad : radius b (blowdown y)=0 := hb ▸ radius_tip b
    rcases charts_cover_core b y (by rw [hrad]; norm_num [gateRadius])
        (by rw [hd]; exact pow_pos coreRadius_pos _) with h|h
    · exact ⟨b,false, (affineChart b false ⟨y,h⟩),congrArg Subtype.val ((affineChart b false).left_inv ⟨y,h⟩)⟩
    · exact ⟨b,true, (affineChart b true ⟨y,h⟩),congrArg Subtype.val ((affineChart b true).left_inv ⟨y,h⟩)⟩

theorem regularRadius_shift (b : Tip) (t : Torus) : regularRadius (halfPeriod b+t)=regularRadius t := by
  unfold regularRadius
  rw [neg_add,neg_halfPeriod,dist_add_left]

def shiftWindowInput (b : Tip) (t : Torus) (p : windowDomain t) : windowDomain (halfPeriod b+t) :=
  ⟨p.1,by change ‖toBasis (pair p.1.1 p.1.2)‖<regularRadius (halfPeriod b+t); rw [regularRadius_shift]; exact p.property⟩

theorem shift_windowParam (b : Tip) (t : Torus) (p : windowDomain t) :
    resolvedShift b (windowParam t p) = windowParam (halfPeriod b+t) (shiftWindowInput b t p) := by
  change resolvedShift b (lift Hopf.north (baseWindow t p.1)) = lift Hopf.north (baseWindow (halfPeriod b+t) p.1)
  rw [shift_lift]
  apply congrArg (lift Hopf.north)
  change quotientPoint (halfPeriod b+(t+wrap _)) = quotientPoint ((halfPeriod b+t)+wrap _)
  rw [add_assoc]

theorem shift_chartParam (b c : Tip) (side : Bool) (p : affineDomain) :
    resolvedShift b (chartParam c side p)=chartParam (b+c) side p := by
  have hy := (chartSet_shift_iff b c side _).mpr (param_mem c side p)
  let y : chartSet (b+c) side := ⟨resolvedShift b (chartParam c side p),hy⟩
  let w : chartSet (b+c) side := ⟨chartParam (b+c) side p,param_mem (b+c) side p⟩
  apply congrArg Subtype.val (show y=w from (affineChart (b+c) side).injective ?_)
  apply Subtype.ext
  change coordinates (b+c) side (resolvedShift b (chartParam c side p))=coordinates (b+c) side (chartParam (b+c) side p)
  rw [chart_shift,coordinates_param,coordinates_param]

/-- Every point has corresponding source and target charts in which the lift
preserves both complex coordinates. This includes the regular torus windows. -/
theorem shift_in_covering_charts (b : Tip) (y : Resolved) :
    (∃ (t : Torus) (p : windowDomain t), windowParam t p=y ∧
      resolvedShift b y=windowParam (halfPeriod b+t) (shiftWindowInput b t p)) ∨
    (∃ (c : Tip) (side : Bool) (p : affineDomain), chartParam c side p=y ∧
      resolvedShift b y=chartParam (b+c) side p) := by
  rcases two_kinds_of_charts y with ⟨t,p,rfl⟩|⟨c,s,p,rfl⟩
  · exact Or.inl ⟨t,p,rfl,shift_windowParam b t p⟩
  · exact Or.inr ⟨c,s,p,rfl,shift_chartParam b c s p⟩

def fromOpenParameter {D : Set (ℂ × ℂ)} [Nonempty D] (hD : IsOpen D) (f : D → Resolved)
    (hf : IsOpenEmbedding f) : OpenPartialHomeomorph Resolved (ℂ × ℂ) :=
  (hf.toOpenPartialHomeomorph f).symm.trans (hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑) : D → ℂ × ℂ))
theorem parameter_source {D : Set (ℂ × ℂ)} [Nonempty D] (hD : IsOpen D) (f : D → Resolved)
    (hf : IsOpenEmbedding f) (p : D) : f p ∈ (fromOpenParameter hD f hf).source := by
  constructor
  · simp only [OpenPartialHomeomorph.symm_symm,IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self p
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

def geometricAtlas : Set (OpenPartialHomeomorph Resolved (ℂ × ℂ)) :=
  {e | (∃ (t : Torus) (h : Nonempty (windowDomain t)), e = @fromOpenParameter _ _ h (windowDomain_open t) _ (windowParam_embedding t)) ∨
       (∃ (b : Tip) (side : Bool) (h : Nonempty affineDomain), e = @fromOpenParameter _ _ h affineDomain_open _ (affineParam_embedding b side))}

private theorem covered (y : Resolved) : ∃ e∈geometricAtlas, y∈e.source := by
  rcases two_kinds_of_charts y with ⟨t,p,h⟩|⟨b,side,p,h⟩
  · letI : Nonempty (windowDomain t) := ⟨p⟩
    exact ⟨_,Or.inl ⟨t,inferInstance,rfl⟩,h ▸ parameter_source _ _ (windowParam_embedding t) p⟩
  · letI : Nonempty affineDomain := ⟨p⟩
    exact ⟨_,Or.inr ⟨b,side,inferInstance,rfl⟩,h ▸ parameter_source _ _ (affineParam_embedding b side) p⟩

/-- The atlas uses only the torus windows and the two explicit exceptional charts. -/
instance resolvedChartedSpace : ChartedSpace (ℂ × ℂ) Resolved where
  atlas := geometricAtlas
  chartAt y := (covered y).choose
  mem_chart_source y := (covered y).choose_spec.2
  chart_mem_atlas y := (covered y).choose_spec.1

instance resolvedSecondCountable : SecondCountableTopology Resolved :=
  ChartedSpace.secondCountable_of_sigmaCompact (ℂ × ℂ) Resolved
end Ricci5.Kummer
