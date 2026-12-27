import Ricci5.KummerCoreArithmetic
import Ricci5.KummerComplexAtlas
import Ricci5.KummerBackgroundCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Changing the radius of an actual Kummer cap. The disk contains its
exceptional sphere and includes its lateral boundary. The fibre dilation
commutes with the two holomorphic charts of O(-2). -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.MovingDisk
open CanonicalForm CapMetric

/-- Positive squared radius below the edge of the resolved coordinate chart. -/
abbrev Cut := {A : ℝ // 0<A ∧ A<coreRadius^2}

def disk (b : Tip) (A : Cut) : Set Resolved :=
  {y | (∃ s, y∈chartSet b s) ∧ denominator b (blowdown y)≤A.val}

theorem disk_iff (b : Tip) (A : Cut) (y : Resolved) :
    y∈disk b A ↔ radius b (blowdown y)<gateRadius ∧ denominator b (blowdown y)≤A.val := by
  constructor
  · rintro ⟨⟨s,hs⟩,hd⟩
    exact ⟨hs.1,hd⟩
  · rintro ⟨hr,hd⟩
    refine ⟨?_,hd⟩
    rcases charts_cover_core b y hr (hd.trans_lt A.property.2) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem bolt_mem (b : Tip) (A : Cut) (v : Hopf.Sphere) : bolt b v∈disk b A := by
  rw [disk_iff]
  change radius b (tipPoint b)<gateRadius ∧ denominator b (tipPoint b)≤A.val
  rw [radius_tip,(denominator_zero_iff _ _).mpr rfl]
  exact ⟨by core_bound,A.property.1.le⟩

def multiplyFibre (k : ℝ) (p : C2) : C2 := (p.1,(k:ℂ)*p.2)

theorem multiply_change (k : ℝ) (s t : Bool) (u : C2) :
    capChange s t (multiplyFibre k u) = multiplyFibre k (capChange s t u) := by
  by_cases h : s=t
  · simp [capChange,h]
  · simp [capChange,h,affineChange,multiplyFibre]; ring

theorem radius_multiply (k : ℝ) (hk : 0≤k) (p : C2) :
    radiusSq (multiplyFibre k p)=k*radiusSq p := by
  simp [radiusSq,multiplyFibre,Real.norm_eq_abs,abs_of_nonneg hk,mul_assoc]

theorem multiply_comp (k l : ℝ) (p : C2) :
    multiplyFibre k (multiplyFibre l p)=multiplyFibre (k*l) p := by
  simp [multiplyFibre,mul_assoc]

private def parameter (b : Tip) (s : Bool) {y : Resolved} (hy : y∈chartSet b s) : affineDomain :=
  affineChart b s ⟨y,hy⟩

private theorem param_point (b : Tip) (s : Bool) {y : Resolved} (hy : y∈chartSet b s) :
    chartParam b s (parameter b s hy)=y :=
  congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨y,hy⟩)

private theorem radius_param (b : Tip) (s : Bool) {y : Resolved} (hy : y∈chartSet b s) :
    radiusSq (coordinates b s y)=denominator b (blowdown y) := by
  have e := (cap_radius_data b s (parameter b s hy)).2
  rw [param_point] at e
  exact e.symm

private def scaled (b : Tip) (s : Bool) (A B : Cut) (y : disk b A) (hs : y.val∈chartSet b s) : affineDomain :=
  ⟨multiplyFibre (B.val/A.val) (coordinates b s y),by
    change radiusSq (multiplyFibre _ _) < coreRadius^2
    rw [radius_multiply _ (div_pos B.property.1 A.property.1).le,radius_param b s hs]
    have e := mul_le_mul_of_nonneg_left y.property.2 (div_pos B.property.1 A.property.1).le
    rw [div_mul_cancel₀ _ A.property.1.ne'] at e
    exact e.trans_lt B.property.2⟩

private def inChart (b : Tip) (s : Bool) (A B : Cut) (y : disk b A) (hs : y.val∈chartSet b s) : Resolved :=
  chartParam b s (scaled b s A B y hs)

private theorem stays (b : Tip) (s t : Bool) (A B : Cut) (y : disk b A)
    (hs : y.val∈chartSet b s) (ht : y.val∈chartSet b t) : inChart b s A B y hs∈chartSet b t := by
  have m := param_mem b s (scaled b s A B y hs)
  refine ⟨m.1,m.2.1,?_⟩
  have d : direction b (inChart b s A B y hs)=direction b y.val := by
    calc
      _ = direction b (chartParam b s (parameter b s hs)) := rfl
      _ = _ := congrArg (direction b) (param_point b s hs)
  rw [d]
  exact ht.2.2

private theorem inChart_coordinates (b : Tip) (s t : Bool) (A B : Cut) (y : disk b A)
    (hs : y.val∈chartSet b s) (ht : y.val∈chartSet b t) :
    coordinates b t (inChart b s A B y hs)=multiplyFibre (B.val/A.val) (coordinates b t y) := by
  rw [(cap_coordinates_change b s t _ (stays b s s A B y hs hs) (stays b s t A B y hs ht)).1]
  rw [show coordinates b s (inChart b s A B y hs)=(scaled b s A B y hs).val from coordinates_param ..]
  change capChange s t (multiplyFibre _ _)=_
  rw [multiply_change,←(cap_coordinates_change b s t y hs ht).1]

def scale (b : Tip) (A B : Cut) (y : disk b A) : disk b B := by
  let s := y.property.1.choose
  have hs : y.val∈chartSet b s := y.property.1.choose_spec
  refine ⟨inChart b s A B y hs,⟨s,stays b s s A B y hs hs⟩,?_⟩
  rw [←radius_param b s (stays b s s A B y hs hs),inChart_coordinates b s s A B y hs hs,
    radius_multiply _ (div_pos B.property.1 A.property.1).le,radius_param b s hs]
  simpa only [div_mul_cancel₀ _ A.property.1.ne'] using
    mul_le_mul_of_nonneg_left y.property.2 (div_pos B.property.1 A.property.1).le

theorem scale_mem (b : Tip) (A B : Cut) (y : disk b A) (s : Bool) (hs : y.val∈chartSet b s) :
    (scale b A B y).val∈chartSet b s := stays b _ s A B y y.property.1.choose_spec hs

theorem scale_coordinates (b : Tip) (A B : Cut) (y : disk b A) (s : Bool) (hs : y.val∈chartSet b s) :
    coordinates b s (scale b A B y)=multiplyFibre (B.val/A.val) (coordinates b s y) :=
  inChart_coordinates b _ s A B y y.property.1.choose_spec hs

theorem scale_radius (b : Tip) (A B : Cut) (y : disk b A) :
    denominator b (blowdown (scale b A B y))=B.val/A.val * denominator b (blowdown y) := by
  obtain ⟨s,hs⟩ := y.property.1
  rw [←radius_param b s (scale_mem b A B y s hs),scale_coordinates b A B y s hs,
    radius_multiply _ (div_pos B.property.1 A.property.1).le,radius_param b s hs]

theorem scale_boundary (b : Tip) (A B : Cut) (y : disk b A) :
    denominator b (blowdown (scale b A B y))=B.val ↔ denominator b (blowdown y)=A.val := by
  rw [scale_radius]
  calc
    _ ↔ B.val/A.val*denominator b (blowdown y)=B.val/A.val*A.val := by rw [div_mul_cancel₀ _ A.property.1.ne']
    _ ↔ _ := mul_right_inj' (div_pos B.property.1 A.property.1).ne'

private theorem coordinates_injective (b : Tip) (s : Bool) {y z : Resolved} (hy : y∈chartSet b s)
    (hz : z∈chartSet b s) (e : coordinates b s y=coordinates b s z) : y=z := by
  rw [←param_point b s hy,←param_point b s hz]
  exact congrArg (chartParam b s) (Subtype.ext e)

theorem fixes_bolt (b : Tip) (A B : Cut) (v : Hopf.Sphere) :
    (scale b A B ⟨bolt b v,bolt_mem b A v⟩).val=bolt b v := by
  let y : disk b A := ⟨bolt b v,bolt_mem b A v⟩
  obtain ⟨s,hs⟩ := y.property.1
  apply coordinates_injective b s (scale_mem b A B y s hs) hs
  rw [scale_coordinates b A B y s hs]
  have hz : radiusSq (coordinates b s y)=0 :=
    (radius_param b s hs).trans ((denominator_zero_iff b _).mpr rfl)
  change ‖(coordinates b s y).2‖*CapMetric.weight (coordinates b s y).1=0 at hz
  have z := norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (weight_pos _).ne')
  exact Prod.ext rfl (by simp [multiplyFibre,z])

/-- On the flat double cover the same line-bundle dilation is ordinary
radial dilation, independent of the chosen square root. -/
theorem flat_dilation (b : Tip) (side : Bool) (u z : ℂ) (k : ℝ) :
    flatParam b side (multiplyFibre (k^2) (u,z^2)) =
      flatPoint b (k • orderedPair side z (u*z)) := by
  have e : multiplyFibre (k^2) (u,z^2) = (u,((k:ℂ)*z)^2) := by
    refine Prod.ext ?_ ?_
    · rfl
    · simp [multiplyFibre,mul_pow]
  rw [e,flatParam_sq]
  apply congrArg (flatPoint b)
  cases side <;> ext j <;> fin_cases j <;>
    simp [orderedPair,Hopf.pair,Complex.mul_re,Complex.mul_im,smul_eq_mul] <;> ring

theorem scale_inverse (b : Tip) (A B : Cut) (y : disk b A) : scale b B A (scale b A B y)=y := by
  obtain ⟨s,hs⟩ := y.property.1
  have h := scale_mem b A B y s hs
  apply Subtype.ext
  apply coordinates_injective b s (scale_mem b B A _ s h) hs
  rw [scale_coordinates b B A _ s h,scale_coordinates b A B y s hs,multiply_comp]
  have e : A.val/B.val*(B.val/A.val)=1 := by field_simp [A.property.1.ne',B.property.1.ne']
  simp [e,multiplyFibre]

theorem scale_param (b : Tip) (A B : Cut) (y : disk b A) (s : Bool) (hs : y.val∈chartSet b s) :
    (scale b A B y).val=chartParam b s (scaled b s A B y hs) := by
  apply coordinates_injective b s (scale_mem b A B y s hs) (param_mem ..)
  rw [scale_coordinates b A B y s hs,coordinates_param]
  rfl

/-- Joint continuity includes the moving boundary, the zero section,
and any continuous choice of the positive source and target radii. -/
theorem scale_continuous {X : Type*} [TopologicalSpace X] (b : Tip) {A B : X → Cut}
    {u : X → Resolved} (hA : Continuous A) (hB : Continuous B) (hu : Continuous u)
    (hm : ∀ x,u x∈disk b (A x)) :
    Continuous (fun x => (scale b (A x) (B x) ⟨u x,hm x⟩).val) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs⟩ := (hm x).1
  let O := u ⁻¹' chartSet b s
  have ho : IsOpen O := (chartSet_open b s).preimage hu
  apply ContinuousOn.continuousAt (s:=O) _ (ho.mem_nhds hs)
  apply continuousOn_iff_continuous_restrict.mpr
  let v : O → chartSet b s := fun z => ⟨u z,z.property⟩
  have hᵥ : Continuous v := (hu.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (fun z : O => coordinates b s (u z)) := (coordinates_continuous b s).comp hᵥ
  have hk : Continuous (fun z : O => ((B z).val/(A z).val)) :=
    ((continuous_subtype_val.comp hB).comp continuous_subtype_val).div
      ((continuous_subtype_val.comp hA).comp continuous_subtype_val) (fun z => (A z).property.1.ne')
  have hd : Continuous (fun z : O => multiplyFibre ((B z).val/(A z).val) (coordinates b s (u z))) :=
    hc.fst.prodMk ((Complex.continuous_ofReal.comp hk).mul hc.snd)
  have hpar : Continuous (fun z : O => scaled b s (A z) (B z) ⟨u z,hm z⟩ z.property) :=
    hd.subtype_mk _
  exact ((affineParam_embedding b s).continuous.comp hpar).congr
    (fun z => (scale_param b (A z) (B z) ⟨u z,hm z⟩ s z.property).symm)

def family {X : Type*} (b : Tip) (A : X → Cut) : Set (X × Resolved) := {p | p.2∈disk b (A p.1)}

/-- A fixed cylinder and the actual family of closed Kummer disks have
the same topology by a map preserving the base coordinates. -/
def trivialize {X : Type*} [TopologicalSpace X] (b : Tip) (A : Cut) (B : X → Cut) (hc : Continuous B) :
    (X × disk b A) ≃ₜ family b B where
  toFun v := ⟨(v.1,scale b A (B v.1) v.2),(scale b A (B v.1) v.2).property⟩
  invFun v := (v.val.1,scale b (B v.val.1) A ⟨v.val.2,v.property⟩)
  left_inv v := Prod.ext rfl (scale_inverse b A (B v.1) v.2)
  right_inv v := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (scale_inverse b (B v.val.1) A ⟨v.val.2,v.property⟩)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_fst.prodMk
    exact scale_continuous b continuous_const (hc.comp continuous_fst) (continuous_subtype_val.comp continuous_snd) _
  continuous_invFun := by
    apply (continuous_fst.comp continuous_subtype_val).prodMk
    apply Continuous.subtype_mk
    exact scale_continuous b (hc.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
      (continuous_snd.comp continuous_subtype_val) _

end Ricci5.Kummer.MovingDisk
