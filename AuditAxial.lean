import Ricci5.KummerAxialHeat
import Lean.Util.CollectAxioms

/- Independent applications of the public interface. -/
noncomputable section
namespace AxialApplications
open Set Filter Topology Ricci5.Kummer

section Chart
open AxisChart AxisHeat

/-- Use the chart produced by A1 on the sharpness example itself. -/
theorem chart_obstruction :
    ∃ G, Hypotheses Sharp.unitCyl (1/2) G ∧
      ∃ U L r Z A φ, Quantitative (-1/2) 0 1 U L r (1/2) G Z A φ ∧
        AxisFlat (cyl U 0 L) (pulled G φ) ∧
        ¬ ∃ C, ∀ i : N, Whole (cyl U 0 L) (jet (gauge φ i.succ)) 2 (1/2) C := by
  obtain ⟨_,⟨G,h,charts,sharp⟩,_⟩ := a1 (a:=1/2) ⟨by norm_num,by norm_num⟩
  obtain ⟨U,p,L,r,Z,A,φ,q⟩ := charts (-1/2) (by constructor <;> norm_num)
  exact ⟨G,h,U,L,r,Z,A,φ,q,q.flatAxis,sharp.no_second (by linarith [p.2])
    (q.positive.trans_le q.smaller) (Sharp.admissible_chart q.toRegularChart)⟩

end Chart

section Heat
open AxisHeat

def ramp : Tower
  | [] => fun z => z.1
  | [none] => fun _ => 1
  | _ => fun _ => 0

theorem ramp_forward (L : Cover) : Forward L 1 ramp (fun _ => 1) := by
  refine ⟨⟨⟨?_,?_⟩,fun _ => rfl,?_⟩,continuous_fst.continuousOn,fun _ _ _ _ => rfl⟩
  · intro w h i t _ x
    cases w with
    | nil => exact hasDerivAt_const _ _
    | cons d w =>
      cases d with
      | none => simp [cost] at h; omega
      | some j => exact hasDerivAt_const _ _
  · intro w h x t _
    cases w with
    | nil => exact (hasDerivAt_id' t).hasDerivWithinAt
    | cons d w => cases d <;> simp [cost] at h
  intro z _
  simp [P,dt,second,ramp]

/-- Nonzero source on any marked cover. At the terminal time the actual
    reconstructed solution is one, including at the orbifold axes. -/
theorem heat_one (L : Cover) (s : Collar) :
    ∃ B C A U W, Exterior L 0 1 B (1/4) (1/4+1/4) C 1 0 .even
      (fun _ => 1) (fun _ => 0) A U W ∧
      ∀ x, ((A+W)+(U-W)) [] (1,x) = 1 := by
  obtain ⟨B,C,_,_,_,v⟩ := a2 L s (τ:=0) (T:=1) (α:=1/4) (β:=1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f : Regular (1-0) (1/4) 1 (fun _ => 1) (fun _ _ => 0) := by
    refine ⟨⟨by norm_num,by norm_num⟩,zero_le_one,fun _ _ _ _ => hasDerivAt_const _ _,
      fun _ _ => by norm_num,?_,fun _ _ _ => by norm_num,?_⟩
    · intro z _ y _ h p _ _
      simp only [sub_self,abs_zero]
      positivity
    intro i z _ y _ h p _
    simp only [sub_self,abs_zero]
    positivity
  have t : Tail L.radius s (1-0) (1/4) (1/4+1/4) 0 (fun _ => 0) := by
    refine ⟨⟨by norm_num,by norm_num,by norm_num⟩,le_rfl,fun _ _ _ => rfl,?_,?_,?_,?_⟩ <;>
      simp [Bdd,Osc]
  obtain ⟨A,U,W,h⟩ := v .even (fun _ => 1) (fun _ => 0) (fun _ _ => 0) 1 0 f t
    ⟨fun _ _ _ _ => rfl,fun _ _ => (one_mul _).symm⟩
    ⟨fun _ _ _ _ => rfl,fun _ _ => (one_mul _).symm⟩
  refine ⟨B,C,A,U,W,h,?_⟩
  have r : Forward L (1-0) ramp (clock 0 (fun _ => 1) + clock 0 (fun _ => 0)) := by
    simpa [clock,Pi.add_def] using ramp_forward L
  intro x
  have e := h.elapsed.unique ramp r (show ((1:ℝ),x) ∈ slab (1-0) from
    ⟨zero_le_one,by simp⟩)
  simpa only [ramp,Pi.add_apply,Pi.sub_apply,reset,clock,Function.comp_apply,shift,
    add_zero] using e.symm

end Heat

section Cap
open MovingCap MeasureTheory
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  [∀ n, CompleteSpace (X n)] [∀ n, CompleteSpace (Y n)] [∀ n, CompleteSpace (Z n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {b : ∀ n, Boundary (P n) V (Y n)} {d : ∀ n, Ordinary (b n) (X n) (Z n)}
  {K α : ℝ}
open scoped RealInnerProductSpace
open Fibre
variable {U E : Type} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure U} [IsFiniteMeasure μ] {ι : Type*}
variable {m : ∀ n, Model (d n).problem ι μ E}


/-- Lipschitz dependence on the right-hand side with the same constants
    as for the projected inverse, including the multiplier term. -/
theorem difference [∀ n, Nonempty (A n)] [Fintype ι]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K) (q : ∀ n, SliceData s m α K n)
    (u : Cylinders a (fun n => (d n).problem) K) (geometry : u.Geometry)
    (r : ∀ n, Realization (d n) (m n).material) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀,
      ∀ (f g : Y n) (w w' : X n) (v v' : Z n), (b n).Away f → (b n).Away g →
      Fibre.Solves (r n) f w v → Fibre.Solves (r n) g w' v' →
      ‖w-w'‖ + ‖v-v'‖ ≤ C * ‖f-g‖ ∧
      ‖v-v'‖ ≤ constant K s.σ * ‖f-g‖ + constant K s.σ * s.ε n * ‖w-w'‖ := by
  obtain ⟨_,C,c,n₀,e⟩ := inverse_of_slices hal hk q u geometry
  refine ⟨C,c,n₀,?_⟩
  intro n hn f g w w' v v' hf hg l l'
  obtain ⟨W,R,y⟩ := e n hn
  obtain ⟨rfl,rfl⟩ := (y _).2.1 _ _ ((Fibre.solution (r n) hf _ _).mp l)
  obtain ⟨rfl,rfl⟩ := (y _).2.1 _ _ ((Fibre.solution (r n) hg _ _).mp l')
  let h : (b n).compatible := ⟨f,hf.mem⟩ - (⟨g,hg.mem⟩ : (b n).compatible)
  have est := (y h).2.2
  rw [←map_sub,←map_sub]
  exact ⟨est.1,est.2.1⟩


/-- For a forcing lying entirely in the added horizontal modes, the
    field vanishes and the multiplier is precisely the negative input. -/
theorem pure_mode [∀ n, Nonempty (A n)] [Fintype ι]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K) (q : ∀ n, SliceData s m α K n)
    (u : Cylinders a (fun n => (d n).problem) K) (geometry : u.Geometry)
    (r : ∀ n, Realization (d n) (m n).material) :
    ∃ n₀, ∀ n ≥ n₀, ∀ z : Z n,
      ((d n).M z ≠ 0 ↔ z ≠ 0) ∧
        Fibre.Solves (r n) ((d n).M z) 0 (-z) ∧
        ∀ w v, Fibre.Solves (r n) ((d n).M z) w v → w = 0 ∧ v = -z := by
  obtain ⟨_,_,_,n₀,H⟩ := a3_material hal hk q u geometry r
  refine ⟨n₀,?_⟩
  intro n hn z
  have sol : Fibre.Solves (r n) ((d n).M z) 0 (-z) := by
    rw [Fibre.solves_iff]
    refine ⟨by simp,((m n).projected 0).mpr ?_⟩
    simp [Problem.Projected]
  obtain ⟨W,R,F⟩ := H n hn
  have only := (F ((d n).M z) ((d n).modes z)).1
  refine ⟨?_,sol,?_⟩
  · refine ⟨fun h e => h (by rw [e,map_zero]),?_⟩
    intro h e
    apply h
    have eq : ((d n).C.comp (d n).M) z = ((d n).C.comp (d n).M) 0 := by
      simp [e]
    exact (d n).invertible.1 eq
  intro w v h'
  have eq : (w,v) = (0,-z) := only.unique h' sol
  exact Prod.mk.inj eq

end Cap

section Wind
open MeasureTheory Residual Residual.FlatCylinder
open Ricci5.Kummer.AxisHeat.ProductLattice
open Residual.Weak

/-- A translation depending on the axial and time variables. Its two
    shifts are precisely the axial and time derivatives of the path. -/
def translation : Coefficient Four Four := (ContinuousLinearMap.id ℝ _,0,0,0)

def expanding (p : Weak.Chart (Space Four)) : Raw (Space Four) :=
  (Jet.const metric,sharp,Jet.const metric,sharp,0,1,p.2,ContinuousLinearMap.id ℝ _)

theorem expanding_strip : Strip univ (fun _ => translation) expanding := by
  refine ⟨isOpen_univ,continuous_const,?_,?_,?_⟩
  · unfold expanding
    fun_prop
  · intro p _
    exact ⟨fun _ => hasDerivAt_const _ _,fun _ _ => hasDerivAt_const _ _,
      hasDerivAt_const _ _,fun _ _ => rfl⟩
  intro p _
  have e : Realizes (fun _ => Jet.const metric) (fun _ => sharp) p :=
    ⟨⟨fun _ => hasDerivAt_const _ _,fun _ => hasDerivAt_const _ _⟩,
      Eventually.of_forall fun _ => standard⟩
  exact ⟨e,e,fun _ _ => hasDerivAt_const _ _,fun v => (ray_diff p (0,v)).snd,
    fun _ => hasDerivAt_const _ _⟩

theorem flat_translation (u : Low Four) :
    (translation.shift u 0).split (Jet.const metric) = Jet.const metric := by
  let b := translation.shift u 0
  have d (x : Space Four) : b.d x = q x • u.2.1 := by
    simp [b,translation,Coefficient.shift,Shift.d,Coefficient.ds,
      Coefficient.d,Coefficient.val]
  have e (x y : Space Four) : b.dd x y = 0 := by
    simp [b,translation,Coefficient.shift,Shift.dd,Coefficient.dd,
      Coefficient.d,Coefficient.val]
  have f (x y : Space Four) : b.normal.B x y = 0 := by
    simp [Shift.normal_B,Shift.first_apply,d]
  have g (x y z : Space Four) : b.normal.C x y z = 0 := by
    simp [Shift.normal_C,Shift.second_apply,d,e]
  change b.split _ = _
  apply jet_ext
  · intro x y; rfl
  · intro x y z
    rw [Shift.split_d,f,f]
    simp [Jet.d,Jet.const,Jet.val]
  intro t x y z
  simp only [Shift.split_dd,f,g]
  simp [Jet.d,Jet.dd,Jet.const,Jet.val]

theorem expanding_value (k : Weak.Path Four) (p : Weak.Chart (Space Four)) (x y : Four) :
    tensor (fun _ => translation) expanding (euclidean five) k p (up x) (up y) =
      -2 * metric (up x) (up y) := by
  rw [tensor,Coefficient.coordinateForm_apply,Coefficient.coord,shear_up,shear_up,
    Coefficient.splitValue,Shift.operator]
  have e (u : Low Four) (x : Four) :
      Shift.transportRate (translation.mixed u) (translation.dc u 0) (up x) = 0 := by
    simp [Shift.transportRate,translation,Coefficient.dc,Coefficient.val,Coefficient.d]
  simp only [expanding,Raw.back,Raw.g,Raw.refInv,Raw.b,Raw.k,Raw.u,Raw.du,Raw.dt,
    flat_translation,modified,const_ricci,vector,sub_self,Frame.trace]
  simp [Shift.evolution,e,lie,vectorD,Frame.trace,Shift.insert_apply,Jet.d,Jet.const,Jet.val]
  ring

/-- A nonzero distributional check, with no third derivative of the path
    and no mixed axial-time derivative. -/
theorem moving_translation (k : Weak.Path Four) (μ : Measure (Weak.Chart (Space Four)))
    [μ.IsAddHaarMeasure] :
    ∃! F, Computes (euclidean five) μ univ
      (data (fun _ => translation) expanding (euclidean five) k) F ∧
      (∀ p x y, F p (up x) (up y) = -2 * metric (up x) (up y)) ∧
      ∀ p x, x ≠ 0 → F p (up x) (up x) < 0 := by
  refine ⟨_,⟨expanding_strip.computes,expanding_value k,?_⟩,?_⟩
  · intro p x hx
    have a : up x ≠ (0 : Space Four) := fun e => hx (congrArg Prod.snd e)
    rw [expanding_value]
    exact mul_neg_of_neg_of_pos (by norm_num) (standard.positive _ a)
  intro F h
  exact funext fun p => h.1.unique isOpen_univ expanding_strip.computes (mem_univ p)

end Wind

section EdgeSource
open AxisHeat

/-- A genuine tail at the exact exponent. No regular input is used. -/
def edgeSource (L : Cover) (θ : ℝ) : Field := fun z => L.radius.ρ z.2 ^ (1+θ)

def price (θ : ℝ) := (2:ℝ)^(1+θ) + 2*((1+θ)*2^θ)

variable {α θ r : ℝ} {D : Set Y}

theorem edge_box (L : Cover) (f : Gap α θ) (p : 0 < r)
    (b : ∀ z ∈ D, L.radius.ρ z.2 ≤ 2*r) :
    Bdd D (edgeSource L θ) (price θ*r^(1+θ)) ∧
    Osc D (edgeSource L θ) α (price θ*r^(1+θ-α)) := by
  have t := f.theta.pos
  have m : 1 ≤ 1+θ := by linarith
  constructor
  · intro z hz
    rw [edgeSource,abs_of_nonneg (Real.rpow_nonneg (L.radius.nn _) _)]
    apply (Real.rpow_le_rpow (L.radius.nn _) (b z hz) f.source.le).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) p.le]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  intro x hx y hy h h₀ e
  have a : ∀ u ∈ Icc 0 (2*r),
      HasDerivWithinAt (fun v : ℝ => v^(1+θ)) ((1+θ)*u^(1+θ-1)) (Icc 0 (2*r)) u :=
    fun _ _ => (Real.hasDerivAt_rpow_const (Or.inr m)).hasDerivWithinAt
  have c : ∀ u ∈ Icc 0 (2*r), ‖(1+θ)*u^(1+θ-1)‖ ≤ (1+θ)*(2*r)^θ := by
    intro u hu
    rw [show 1+θ-1 = θ by ring, Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg f.source.le (Real.rpow_nonneg hu.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.1 hu.2 t.le) f.source.le
  have diff := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le a c
    (show L.radius.ρ x.2 ∈ Icc 0 (2*r) from ⟨L.radius.nn _,b x hx⟩)
    (show L.radius.ρ y.2 ∈ Icc 0 (2*r) from ⟨L.radius.nn _,b y hy⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at diff
  have k : |L.radius.ρ y.2 - L.radius.ρ x.2| ≤ 2*r^(1-α)*h^α := by
    rcases le_total h r with le|le
    · have q : |L.radius.ρ y.2-L.radius.ρ x.2| ≤ h :=
        abs_sub_le_iff.mpr ⟨by linarith [L.radius.shift e],by linarith [L.radius.shift e.symm]⟩
      apply q.trans
      have d := Real.rpow_le_rpow h₀.le le (sub_nonneg.mpr f.alpha.lt.le)
      calc
        h = h^(1-α)*h^α := by rw [←Real.rpow_add h₀,sub_add_cancel,Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.rpow_pos_of_pos p (1-α)])
          (by positivity)
    have q : |L.radius.ρ y.2-L.radius.ρ x.2| ≤ 2*r :=
      abs_sub_le_iff.mpr ⟨by linarith [L.radius.nn x.2,b y hy],
        by linarith [L.radius.nn y.2,b x hx]⟩
    apply q.trans
    calc
      2*r = 2*r^(1-α)*r^α := by rw [mul_assoc,←Real.rpow_add p,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow p.le le f.pos.le) (by positivity)
  apply diff.trans
  apply (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (1+θ)*(2*r)^θ)).trans
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) p.le,show 1+θ-α = θ+(1-α) by ring,
    Real.rpow_add p]
  unfold price
  have pos : 0 ≤ (2:ℝ)^(1+θ) * (r^θ*r^(1-α)) * h^α := by positivity
  linarith

def band : Collar := ⟨1,1,one_pos,one_pos⟩

theorem exact_tail (L : Cover) (f : Gap α θ) (T : ℝ) :
    Tail L.radius band T α θ (price θ * L.radius.R^(1+θ)) (edgeSource L θ) := by
  have t := f.theta.pos
  have c : 0 ≤ price θ := by unfold price; positivity
  have m := L.radius.pos
  have h := mul_le_mul_of_nonneg_left (Real.one_le_rpow L.radius.size f.source.le) c
  rw [mul_one] at h
  have near (z : Y) (p : 0 < L.radius.ρ z.2) := edge_box (D:=box T z (band.κ*L.radius.ρ z.2))
    L f p (fun x hx => by
      have a := L.radius.shift hx.2
      simpa [band,two_mul] using a)
  have far := edge_box (D:=exterior L.radius band T) L f m
    (fun x _ => by linarith [L.radius.bound x.2])
  refine ⟨f,c.trans h,?_,?_,?_,far.1,far.2.mono
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L.radius.size
      (sub_le_self _ f.pos.le)) c)⟩
  · intro z _ u
    rw [edgeSource,u,Real.zero_rpow f.source.ne']
  · intro z _ p _
    exact (near z p).1.mono (mul_le_mul_of_nonneg_right h (by positivity))
  intro z _ p _
  exact (near z p).2.mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem radial_value (L : Cover) {r : ℝ} (p : 0 < r) (h : r ≤ L.ι) (θ : ℝ) :
    edgeSource L θ (0,r • e 1) = r^(1+θ) := by
  have t : normalPart (r • e 1) = r • e 1 := by
    simp [normalPart,e]
  have s : ‖normalPart (r • e 1)‖ = r := by
    rw [t,norm_smul,norm_e,mul_one,Real.norm_of_nonneg p.le]
  exact congrArg (fun d : ℝ => d ^ (1+θ)) ((L.chart _ (s.trans_le h)).trans s)

/-- Test the stated source exponent at every positive radius in the
    injectivity chart. The time-zero interface is retained. -/
theorem edge_solution (L : Cover) {β : ℝ} (a : 0 < α) (b : 0 < β) (u : α+β < 1) :
    (∀ r ∈ Ioc 0 L.ι, edgeSource L (α+β) (0,r • e 1) = r^(1+(α+β)) ∧
      0 < edgeSource L (α+β) (0,r • e 1)) ∧
    ∃ B C M A U W, Exterior L 0 1 B α (α+β) C 0 M .even 0
      (edgeSource L (α+β)) A U W ∧
      Reproduces L 1 B (α+β) (C*M) .even (edgeSource L (α+β)) U W ∧
      ∀ z ∈ L.radius.axis, z ∈ slab 1 → Removable 1 (U-W) z := by
  constructor
  · intro r p
    have h := radial_value L p.1 p.2 (α+β)
    exact ⟨h,h.symm ▸ Real.rpow_pos_of_pos p.1 _⟩
  have g : Gap α (α+β) := ⟨a,by linarith,u⟩
  obtain ⟨B,C,_,_,_,sol⟩ := a2 L band (τ:=0) (T:=1) zero_le_one a b u
  have f : Regular (1-0) α 0 (fun _ => 0) (fun _ _ => 0) := by
    refine ⟨g.alpha,le_rfl,fun _ _ _ _ => hasDerivAt_const _ _,?_,?_,?_,?_⟩ <;>
      simp [Bdd,Tick,Osc]
  have j : Lift L (1-0) .even (edgeSource L (α+β)) :=
    ⟨fun _ h z _ => by simp only [edgeSource,L.periodic h],
      fun z _ => by simp only [edgeSource,L.even,Parity.val,one_mul]⟩
  obtain ⟨A,U,W,h⟩ := sol .even 0 (edgeSource L (α+β)) (fun _ _ => 0) 0 _
    f (exact_tail L g (1-0)) ⟨fun _ _ _ _ => rfl,fun _ _ => (one_mul _).symm⟩ j
  have e (V : Tower) : reset 0 V = V := by funext _ z; simp [reset,clock,shift]
  have l := h.elapsed.roughHeat
  rw [e,e,sub_zero] at l
  exact ⟨B,C,price (α+β) * L.radius.R^(1+(α+β)),A,U,W,h,l.reconstruction,l.removable⟩

end EdgeSource

section ResidualTest
open Residual
open Residual.Testing Residual.FlatCylinder
open Ricci5.Kummer.AxisHeat.ProductLattice
open MeasureTheory
variable {Ξ : Type*} {L : Submodule ℤ Four} [DiscreteTopology L] [IsZLattice ℝ L]
  {circ : ℝ} {p : 0 < circ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {I J M U Y : Type*} [MeasurableSpace U]
  {d : Slabs Ξ} {a : Frame Four ι}
  {g : Mesh I (J × U)} {l : Mesh M d.Domain} {z : J × U → Zone}
  {T : Transfer z d.Domain (Form (Space Four)) (Form (Space Four))}
  {P : J × U → Form (Space Four)} {S : d.Domain → Form (Space Four)}
  {D B K : ℝ} {h v : d.Domain → Jet (Space Four)} {k : d.Domain → ℝ}
  {dt : d.Domain → Form (Space Four)}
  {y : Rows Y U J} {μ : Measure U} [IsFiniteMeasure μ] {C : ℝ}
  {Z : Testing.Field J U (Dual (Form Four))} {w : Testing.Field J U (Form Four)}
  {A Hcut : J → U → Form Four}
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {sites : J × U → Weak.Site Four N}

/-- Test the combined theorem for any choice of weak representative.
    An exterior error on either bounding sphere alone is excluded. -/
theorem strict_support (ν : Measure (Weak.Chart (Space Four))) [ν.IsAddHaarMeasure]
    (mark : d.L = simultaneous L p) (data : (d.grid five).Inputs h v k)
    (symmetric : ∀ j, (v j).Sym) (jets : d.Differentiated five v dt)
    (size : (d.grid five).Amplitudes h v B)
    (small : ∀ ξ, d.ε ξ ≤ tolerance 1 B)
    (source : RegularGrid.Operator a.axial metric sharp v dt k S)
    (cover : Mesh.Input g l a T (Weak.evaluate a sites) S P D d.α d.β)
    (geometry : y.Geometry μ C) (moment : Observed κ a μ Z w (hh (Weak.evaluate a sites)) A Hcut)
    (tests : (y.samples d.α).Atlas (fun q => Patch q a Z w (hh (Weak.evaluate a sites)) A Hcut))
    (samples : d.Coverage l T.active K)
    (positive : 0 < d.T) (even : d.Invariant five fun j => (v j).val)
    (r : d.Deck T) (rx : r.Tensor five (Weak.evaluate a sites)) (px : r.Tensor five P) :
    ∀ R, Weak.Represents a ν sites R →
      d.MarkedSolutions L p (d.budget D)
        ((S - RegularGrid.heatTensor a.axial sharp v dt) + T.exteriorError R S P) ∧
      ∀ x, T.exteriorError R S P x ≠ 0 →
        ∃ i, T.Φ i = x ∧ (z i).A^(46/100:ℝ) < (z i).r ∧ (z i).r < (z i).A^(43/100:ℝ) := by
  intro R seen
  obtain ⟨F,⟨w,h⟩,_⟩ := b4_distributional ν mark data symmetric jets size small
    source cover geometry moment tests samples positive even r rx px
  rw [seen.eq,←w.eq]
  exact ⟨h.2.2.2.2.2,fun _ e => h.2.1.strict e⟩

end ResidualTest
end AxialApplications

#print axioms AxialApplications.chart_obstruction
#print axioms AxialApplications.ramp_forward
#print axioms AxialApplications.heat_one
#print axioms AxialApplications.difference
#print axioms AxialApplications.pure_mode
#print axioms AxialApplications.expanding_strip
#print axioms AxialApplications.flat_translation
#print axioms AxialApplications.expanding_value
#print axioms AxialApplications.moving_translation
#print axioms AxialApplications.edge_box
#print axioms AxialApplications.exact_tail
#print axioms AxialApplications.radial_value
#print axioms AxialApplications.edge_solution
#print axioms AxialApplications.strict_support
#print axioms Ricci5.Kummer.AxisChart.a1
#print axioms Ricci5.Kummer.AxisChart.a1_charts
#print axioms Ricci5.Kummer.AxisHeat.a2
#print axioms Ricci5.Kummer.AxisHeat.a2_sum
#print axioms Ricci5.Kummer.AxisHeat.a2_kummer
#print axioms Ricci5.Kummer.MovingCap.a3
#print axioms Ricci5.Kummer.MovingCap.a3_away
#print axioms Ricci5.Kummer.MovingCap.a3_classical
#print axioms Ricci5.Kummer.MovingCap.a3_material
#print axioms Ricci5.Kummer.Residual.b4
#print axioms Ricci5.Kummer.Residual.b4_uniform
#print axioms Ricci5.Kummer.Residual.b4_to_a2
#print axioms Ricci5.Kummer.Residual.b4_components
#print axioms Ricci5.Kummer.Residual.b4_kummer
#print axioms Ricci5.Kummer.Residual.b4_distributional

/- Audit the chapter and all imported project modules, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let sectionFile := fun (stem : String) =>
    stem.startsWith "KummerA1" || stem.startsWith "KummerA2" ||
    stem.startsWith "KummerA3" || stem.startsWith "KummerB4" || stem == "KummerAxialHeat"
  for term in [`AxialApplications.chart_obstruction,
      `AxialApplications.ramp,
      `AxialApplications.ramp_forward,
      `AxialApplications.heat_one,
      `AxialApplications.difference,
      `AxialApplications.pure_mode,
      `AxialApplications.translation,
      `AxialApplications.expanding,
      `AxialApplications.expanding_strip,
      `AxialApplications.flat_translation,
      `AxialApplications.expanding_value,
      `AxialApplications.moving_translation,
      `AxialApplications.edgeSource,
      `AxialApplications.price,
      `AxialApplications.edge_box,
      `AxialApplications.band,
      `AxialApplications.exact_tail,
      `AxialApplications.radial_value,
      `AxialApplications.edge_solution,
      `AxialApplications.strict_support] do
    unless env.contains term do throwError "Missing client proof {term}"
    for ax in ← collectAxioms term do
      unless allowed.contains ax do throwError "{term} depends on {ax}"
  let mut seen : NameSet := {}
  let mut checked : NameSet := {}
  let mut chapter : NameSet := {}
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  let mut mods : Nat := 0
  let mut localThms : Nat := 0
  let mut localDecls : Nat := 0
  let mut localMods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Ricci5).isPrefixOf mod then
      let here := sectionFile mod.getString!
      if here then localMods := localMods + 1
      mods := mods + 1
      for ci in data.constants do
        if checked.contains ci.name then continue
        if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
        if let .thmInfo _ := ci then
          thms := thms + 1
          if here then localThms := localThms + 1
        unless env.contains ci.name do throwError "Missing declaration {ci.name}"
        checked := checked.insert ci.name
        decls := decls + 1
        if here then
          chapter := chapter.insert ci.name
          localDecls := localDecls + 1
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
          seen := seen.insert ax
  let mut files : Nat := 0
  for f in ← System.FilePath.readDir "Ricci5" do
    if f.path.extension == some "lean" then
      let some stem := f.path.fileStem | throwError "Invalid file {f.path}"
      if sectionFile stem then
        unless env.header.moduleNames.contains (Name.str `Ricci5 stem) do
          throwError "Unimported A1, A2, A3 or B4 module {stem}"
        files := files + 1
  unless files = localMods ∧ localMods > 0 do throwError "Module count mismatch"
  let mut listed : NameSet := {}
  let mut cnt : Nat := 0
  for line in (← IO.FS.readFile "AuditNames.txt").splitOn "\n" do
    let name := line.trimAscii.toString.toName
    if chapter.contains name then
      if listed.contains name then throwError "Duplicate entry {name}"
      listed := listed.insert name
      cnt := cnt + 1
  let required : List Name := [
    `Ricci5.Kummer.AxisChart.a1,
    `Ricci5.Kummer.AxisChart.a1_charts,
    `Ricci5.Kummer.AxisChart.AxisCharts,
    `Ricci5.Kummer.AxisChart.AxisFlat.dx,
    `Ricci5.Kummer.AxisChart.Quantitative,
    `Ricci5.Kummer.AxisChart.Invariant.coordinates,
    `Ricci5.Kummer.AxisChart.RegularChart.diffeo,
    `Ricci5.Kummer.AxisChart.RegularChart.bounds,
    `Ricci5.Kummer.AxisChart.ChartBounds,
    `Ricci5.Kummer.AxisChart.GaugeBounds,
    `Ricci5.Kummer.AxisChart.GaugeJet.pointwise,
    `Ricci5.Kummer.AxisChart.Sharp.gauge_counterexample,
    `Ricci5.Kummer.AxisChart.Sharp.GaugeFailure.no_second,
    `Ricci5.Kummer.AxisChart.Sharp.second_counterexample,
    `Ricci5.Kummer.AxisHeat.a2,
    `Ricci5.Kummer.AxisHeat.a2_sum,
    `Ricci5.Kummer.AxisHeat.a2_kummer,
    `Ricci5.Kummer.AxisHeat.Exterior,
    `Ricci5.Kummer.AxisHeat.MarkedHeat,
    `Ricci5.Kummer.AxisHeat.Forward.unique,
    `Ricci5.Kummer.AxisHeat.Split,
    `Ricci5.Kummer.AxisHeat.Weighted.removable,
    `Ricci5.Kummer.AxisHeat.Removable.spatial,
    `Ricci5.Kummer.AxisHeat.Tail.result,
    `Ricci5.Kummer.AxisHeat.reconstruction,
    `Ricci5.Kummer.AxisHeat.whitney_past,
    `Ricci5.Kummer.AxisHeat.Lift.reconstruction,
    `Ricci5.Kummer.AxisHeat.SumSpace.characters,
    `Ricci5.Kummer.AxisHeat.ProductLattice.sixteen,
    `Ricci5.Kummer.AxisHeat.ProductLattice.every,
    `Ricci5.Kummer.AxisHeat.ProductLattice.descends,
    `Ricci5.Kummer.MovingCap.a3,
    `Ricci5.Kummer.MovingCap.a3_away,
    `Ricci5.Kummer.MovingCap.a3_classical,
    `Ricci5.Kummer.MovingCap.a3_material,
    `Ricci5.Kummer.MovingCap.moving_cap_heat_inverse,
    `Ricci5.Kummer.MovingCap.projected_moving_cap_inverse,
    `Ricci5.Kummer.MovingCap.Ordinary.problem,
    `Ricci5.Kummer.MovingCap.Gram.bijective,
    `Ricci5.Kummer.MovingCap.Gram.action,
    `Ricci5.Kummer.MovingCap.ModeAtlas.action,
    `Ricci5.Kummer.MovingCap.Cylinders.coercive,
    `Ricci5.Kummer.MovingCap.Core.Interior.ancient,
    `Ricci5.Kummer.MovingCap.Core.Atlas.Windows.extract,
    `Ricci5.Kummer.MovingCap.Core.ancient_liouville,
    `Ricci5.Kummer.MovingCap.Flat.Comparison.vanish,
    `Ricci5.Kummer.MovingCap.Fibre.Solves,
    `Ricci5.Kummer.MovingCap.Fibre.solution,
    `Ricci5.Kummer.MovingCap.Fibre.Model.constraint,
    `Ricci5.Kummer.MovingCap.Fibre.Model.Strip.lower,
    `Ricci5.Kummer.MovingCap.SliceData.truncation,
    `Ricci5.Kummer.MovingCap.Problem.absorb,
    `Ricci5.Kummer.MovingCap.Scales.ε,
    `Ricci5.Kummer.MovingCap.inverse_of_estimate,
    `Ricci5.Kummer.MovingCap.inverse_of_slices,
    `Ricci5.Kummer.Residual.b4,
    `Ricci5.Kummer.Residual.b4_uniform,
    `Ricci5.Kummer.Residual.b4_to_a2,
    `Ricci5.Kummer.Residual.b4_components,
    `Ricci5.Kummer.Residual.b4_kummer,
    `Ricci5.Kummer.Residual.b4_distributional,
    `Ricci5.Kummer.Residual.Mesh.Input.canonical,
    `Ricci5.Kummer.Residual.Mesh.Canonical.strict,
    `Ricci5.Kummer.Residual.Mesh.physical_evaluation,
    `Ricci5.Kummer.Residual.Mesh.distributional_evaluation,
    `Ricci5.Kummer.Residual.Mesh.scaled_lift,
    `Ricci5.Kummer.Residual.Transfer.exact_split,
    `Ricci5.Kummer.Residual.Transfer.multiplier,
    `Ricci5.Kummer.Residual.Jet.Orthogonal.ricci_split,
    `Ricci5.Kummer.Residual.Shift.Exact.split,
    `Ricci5.Kummer.Residual.SliceData.Exact.uncut_bound,
    `Ricci5.Kummer.Residual.Change.Pulls.time,
    `Ricci5.Kummer.Residual.RegularGrid.Inputs.quadratic_of_size,
    `Ricci5.Kummer.Residual.RegularGrid.Operator.split,
    `Ricci5.Kummer.Residual.Weak.Strip.finite_strip,
    `Ricci5.Kummer.Residual.Weak.Strip.classical,
    `Ricci5.Kummer.Residual.Weak.Representative.unique,
    `Ricci5.Kummer.Residual.Weak.Computes.unique,
    `Ricci5.Kummer.Residual.Weak.unique_evaluation,
    `Ricci5.Kummer.Residual.Weak.Represents.normalized,
    `Ricci5.Kummer.Residual.Testing.true_mode,
    `Ricci5.Kummer.Residual.Testing.Observed.formula,
    `Ricci5.Kummer.Residual.Testing.test_motion,
    `Ricci5.Kummer.Residual.Zone.strict]
  for name in required do
    unless listed.contains name do throwError "Missing audited declaration {name}"
  logInfo m!"A1, A2, A3 and B4 passed. {localMods} modules, {localDecls} declarations, {localThms} theorems, {cnt} named checks including {required.length} key declarations."
  logInfo m!"Import closure passed. {mods} modules, {decls} declarations, {thms} theorems. Transitive axioms {seen.toList}."
