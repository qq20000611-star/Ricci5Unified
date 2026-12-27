import Ricci5.KummerAffineParam

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two genuine open charts of the replacement around every exceptional
sphere, and their holomorphic transition on the overlap. -/
noncomputable section
open Set Function Metric
namespace Ricci5.Kummer
open Hopf

theorem leading_neg (side : Bool) (x : Source) : leadingCoord side (-x) = -leadingCoord side x := by
  cases side <;> rfl

def leadingSquare (b : Tip) (side : Bool) (p : FlatQuotient) : ℂ :=
  descend (fun t => (leadingCoord side (centered t))^2)
    (by intro x; rw [centered_neg,leading_neg,neg_sq]) (translate b p)

@[fun_prop] theorem continuous_leadingSquare (b : Tip) (side : Bool) : Continuous (leadingSquare b side) :=
  (continuous_descend _ _ (((continuous_leadingCoord side).comp continuous_centered).pow 2)).comp (continuous_translate b)

def chartSet (b : Tip) (side : Bool) : Set Resolved := {y |
  radius b (blowdown y)<gateRadius ∧ denominator b (blowdown y)<coreRadius^2 ∧
  0<1+orient side (direction b y) 0}

theorem chartSet_open (b : Tip) (side : Bool) : IsOpen (chartSet b side) := by
  exact (isOpen_lt ((continuous_radius _).comp continuous_blowdown) continuous_const).inter
    ((isOpen_lt ((continuous_denominator _).comp continuous_blowdown) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.add
        ((continuous_apply 0).comp ((continuous_orient side).comp (continuous_direction b))))))

def coordinates (b : Tip) (side : Bool) (y : Resolved) : ℂ × ℂ :=
  (slope (orient side (direction b y)),leadingSquare b side (blowdown y))

theorem coordinates_continuous (b : Tip) (side : Bool) :
    Continuous (fun y : chartSet b side => coordinates b side y) := by
  apply Continuous.prodMk _ ((continuous_leadingSquare _ _).comp (continuous_blowdown.comp continuous_subtype_val))
  let f : chartSet b side → Ray := fun y => orient side (direction b y.1)
  have hc : Continuous f := (continuous_orient _).comp ((continuous_direction _).comp continuous_subtype_val)
  have h (y : chartSet b side) : 1+f y 0≠0 := y.property.2.2.ne'
  have hd : Continuous fun y => 1+f y 0 := continuous_const.add ((continuous_apply 0).comp hc)
  have hn (i : Fin 3) : Continuous fun y => f y i/(1+f y 0) := ((continuous_apply i).comp hc).div hd h
  change Continuous fun y => Complex.mk (f y 1/(1+f y 0)) (f y 2/(1+f y 0))
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp (hn 1)).add ((Complex.continuous_ofReal.comp (hn 2)).mul continuous_const)

theorem param_mem (b : Tip) (side : Bool) (p : affineDomain) : chartParam b side p∈chartSet b side := by
  have hm := (line_mass side p.1).trans_lt p.property
  obtain ⟨hr,_,hd,_⟩ := core_data b hm
  refine ⟨hr,hd.trans_lt hm,?_⟩
  change 0<1+orient side (if b=b then orient side (fromSlope p.1.1) else 0) 0
  rw [if_pos rfl,orient_twice]
  exact north_pos _

theorem coordinates_param (b : Tip) (side : Bool) (p : affineDomain) :
    coordinates b side (chartParam b side p) = p.1 := by
  have hm := (line_mass side p.1).trans_lt p.property
  refine Prod.ext ?_ ?_
  · change slope (orient side (if b=b then orient side (fromSlope p.1.1) else 0))=_
    rw [if_pos rfl,orient_twice,slope_fromSlope]
  · change (leadingCoord side (centered (halfPeriod b+(halfPeriod b+wrap (linePoint side p.1)))))^2=p.1.2
    rw [half_center,(small_coordinates hm).2,linePoint,leading_ordered,root_sq]

/-- Use the real lift of a sufficiently close torus representative. -/
theorem exists_centered_rep (b : Tip) (p : FlatQuotient) (hr : radius b p<gateRadius) :
    ∃ x : Source, flatPoint b x=p ∧ denominator b p=mass x ∧ numerator b p=vector x ∧ weight b p=1 ∧
      ∀ side, leadingSquare b side p=(leadingCoord side x)^2 := by
  induction p using Quotient.inductionOn with
  | _ t =>
    let u := halfPeriod b+t
    change ‖u‖<gateRadius at hr
    have hc : wrap (centered u)=u := wrap_centered_small (hr.le.trans gate_le_quarter)
    refine ⟨centered u,?_,?_,rfl,cut_one hr.le,fun _ => rfl⟩
    · change quotientPoint (halfPeriod b+wrap (centered u))=quotientPoint t
      rw [hc,half_center]
    · change denomAt u=mass (centered u)
      rw [denomAt,max_eq_left (sub_nonpos.mpr (hr.le.trans gate_le_eighth)),add_zero]

theorem recover_complex_line (side : Bool) (x : Source) (v : Ray) (hn : 1+orient side v 0≠0)
    (h : mass x • v=vector x) : otherCoord side x=slope (orient side v)*leadingCoord side x := by
  apply line_of_vector hn
  have he := congrArg (orient side) h
  rw [orient_smul] at he
  have hm := ordered_mass side (leadingCoord side x) (otherCoord side x)
  rw [ordered_coords] at hm
  have hv := orient_vector side (leadingCoord side x) (otherCoord side x)
  rw [ordered_coords] at hv
  rw [hv,orient_twice,hm] at he
  exact he

theorem chart_reconstruct (b : Tip) (side : Bool) (y : Resolved) (hy : y∈chartSet b side) :
    coordinates b side y∈affineDomain ∧ flatParam b side (coordinates b side y)=blowdown y ∧
    orient side (fromSlope (coordinates b side y).1)=direction b y ∧
    ∀ c, c≠b → direction c y=0 := by
  obtain ⟨x,hp,hm,hv,hw,hk⟩ := exists_centered_rep b (blowdown y) hy.1
  let v := direction b y
  let z := leadingCoord side x
  let s := slope (orient side v)
  have hnorm := (y.property b).1
  change size v = weight b (blowdown y)^2 at hnorm
  rw [hw,one_pow] at hnorm
  have he := (y.property b).2
  change denominator b (blowdown y) • v = weight b (blowdown y) • numerator b (blowdown y) at he
  rw [hm,hv,hw,one_smul] at he
  have hwz := recover_complex_line side x v hy.2.2.ne' he
  have hline : orderedPair side z (s*z)=x := by
    change orderedPair side (leadingCoord side x) (slope (orient side v)*leadingCoord side x)=_
    rw [← hwz,ordered_coords]
  have hsc : coordinates b side y = (s,z^2) := Prod.ext rfl (hk _)
  rw [hsc]
  refine ⟨?_,(flatParam_sq b side s z).trans ((congrArg (flatPoint b) hline).trans hp),?_,?_⟩
  · have hmass := ordered_mass side z (s*z)
    rw [hline,mass_pair,Complex.normSq_mul] at hmass
    change ‖z^2‖*(1+Complex.normSq s)<_
    rw [norm_pow,Complex.sq_norm]
    calc
      _ = mass x := by rw [hmass]; ring
      _ < _ := hm ▸ hy.2.1
  · change orient side (fromSlope (slope (orient side v)))=v
    rw [fromSlope_slope ((orient_size side v).trans hnorm) hy.2.2.ne',orient_twice]
  · intro c hc
    have hcb : blowdown y ∉ tipBall c := fun h => disjoint_left.mp (quotient_balls_disjoint hc) h
      ((mem_tipBall_iff b _).mpr (hy.1.trans_le gate_le_quarter))
    have hsize := (y.property c).1
    change size (direction c y) = weight c (blowdown y)^2 at hsize
    rw [weight_off_ball hcb,zero_pow (by decide : 2≠0)] at hsize
    exact (size_eq_zero_iff _).mp hsize

def affineChart (b : Tip) (side : Bool) : chartSet b side ≃ₜ affineDomain where
  toFun y := ⟨coordinates b side y.1,(chart_reconstruct b side y.1 y.property).1⟩
  invFun p := ⟨chartParam b side p,param_mem b side p⟩
  left_inv y := by
    obtain ⟨_,hp,hv,ho⟩ := chart_reconstruct b side y.1 y.property
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext hp ?_
    funext c
    change (if c=b then orient side (fromSlope (coordinates b side y.1).1) else 0)=direction c y.1
    by_cases h : c=b
    · simpa [h] using hv
    · rw [if_neg h,ho c h]
  right_inv p := Subtype.ext (coordinates_param b side p)
  continuous_toFun := (coordinates_continuous b side).subtype_mk _
  continuous_invFun := (continuous_chartParam b side).subtype_mk _

theorem charts_cover_core (b : Tip) (y : Resolved) (hr : radius b (blowdown y)<gateRadius)
    (hd : denominator b (blowdown y)<coreRadius^2) : y∈chartSet b false ∨ y∈chartSet b true := by
  by_cases h : 0<1+direction b y 0
  · exact Or.inl ⟨hr,hd,h⟩
  · refine Or.inr ⟨hr,hd,?_⟩
    change 0<1+ -(direction b y 0)
    linarith

theorem chart_transition (b : Tip) (y : Resolved) (hn : y∈chartSet b false) (hs : y∈chartSet b true) :
    coordinates b true y = ((coordinates b false y).1⁻¹,(coordinates b false y).1^2*(coordinates b false y).2) := by
  obtain ⟨x,_,hm,hv,hw,hk⟩ := exists_centered_rep b (blowdown y) hn.1
  let v := direction b y
  have hsize := (y.property b).1
  change size v=weight b (blowdown y)^2 at hsize
  rw [hw,one_pow] at hsize
  have hₙ : 0<1+v 0 := hn.2.2
  have hₛ : 0<1-v 0 := hs.2.2
  have he := (y.property b).2
  change denominator b (blowdown y) • v = weight b (blowdown y) • numerator b (blowdown y) at he
  rw [hm,hw,one_smul,hv] at he
  have hwz := recover_complex_line false x v hₙ.ne' he
  refine Prod.ext ?_ ?_
  · change slope (swapRay v)=(slope v)⁻¹
    exact eq_inv_of_mul_eq_one_left (overlap_slopes hsize hₙ.ne' hₛ.ne')
  · change leadingSquare b true (blowdown y) = (slope v)^2*leadingSquare b false (blowdown y)
    rw [hk,hk]
    change (otherCoord false x)^2 = (slope v)^2*(leadingCoord false x)^2
    rw [hwz,mul_pow]
    rfl

theorem leadingSquare_translate (b c : Tip) (side : Bool) (p : FlatQuotient) :
    leadingSquare c side (translate b p)=leadingSquare (b+c) side p := by
  unfold leadingSquare; rw [←translate_add,add_comm c b]

theorem chart_shift (b c : Tip) (side : Bool) (y : Resolved) :
    coordinates (b+c) side (resolvedShift b y)=coordinates c side y := by
  simp only [coordinates,direction_shift,blowdown_shift,leadingSquare_translate,shift_index]

theorem chartSet_shift_iff (b c : Tip) (side : Bool) (y : Resolved) :
    resolvedShift b y∈chartSet (b+c) side ↔ y∈chartSet c side := by
  simp only [chartSet,mem_setOf_eq,blowdown_shift,radius_translate,denominator_translate,direction_shift,shift_index]

end Ricci5.Kummer
