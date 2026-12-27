import Ricci5.KummerOrbitFamilyJets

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
local instance instGluingChartTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator

theorem family_constant {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set Labels) (p : ι → E) {D : ℝ} (bd : ∀ i, ‖p i‖ ≤ D) :
    FamilyJets S (fun _ => 1) (fun i _ _ => p i) := by
  apply family_unit (H:=fun _ _ => D)
  intro i
  apply chart_constant_space (J:=fun _ => D)
  intro u _
  refine ⟨contDiffAt_const,?_⟩
  intro n
  cases n with
  | zero => simpa using bd i
  | succ n =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans (bd i)

theorem family_zero {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set Labels) :
    FamilyJets S (fun _ : ι => 1) (fun _ _ _ => (0:E)) :=
  family_constant S _ (D:=0) (fun _ => norm_zero.le)

theorem FamilyJets.factor {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set Labels} {δ η : ι → ℝ} {U : ι → Labels → C2 → E}
    (h : FamilyJets S δ U) (dp : ∀ i, 0 ≤ δ i) {L : ℝ} (le : ∀ i, δ i ≤ L * η i) :
    FamilyJets S η U := by
  obtain ⟨H,b⟩ := h
  refine ⟨fun k n => |H k n| * L,fun i => (b i).mono fun k n => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (le i) (dp i) (abs_nonneg _)

/-- The chart is frozen throughout the relative parameter ball. Its center
and radii refer to the atlas, while the markings and the solutions vary. -/
structure GluingChart {c C : ℝ} (a : ModeConstants c C) (ε : ℝ) where
  P : BackgroundScale
  R : ℝ
  p : Labels
  s : Labels → ModeSlice P R
  z : ScaleChart (relativeFloor c) (shiftFactor c C)
  central : ∀ b, magnitude (p b) ∈ Icc c C
  family : ControlledModes a p s
  small : z.small
  upper : z.a < ε
  za : z.a = R^8
  atlas : z.M.atlas = P
  width : z.width a.θ
  active : z.site.active z.M.collarAtlas

variable {c C ε : ℝ} {a : ModeConstants c C}

theorem GluingChart.ctrl (i : GluingChart a ε) : ControlledSite a i.s i.z :=
  i.family.estimates i.z i.za i.atlas i.width i.active

def GluingChart.mode (i : GluingChart a ε) (b : Tip) : ModeChart a :=
  ⟨i.P,i.R,i.s,i.z,b,i.ctrl⟩

def GluingChart.wt (i : GluingChart a ε) := i.z.weight
def GluingChart.square (i : GluingChart a ε) := i.z.a^2

theorem GluingChart.le_one (i : GluingChart a ε) : i.z.a ≤ 1 :=
  i.small.1.trans core_le_one

theorem GluingChart.square_pos (i : GluingChart a ε) : 0 < i.square := pow_pos i.z.ha _
theorem GluingChart.wt_pos (i : GluingChart a ε) : 0 < i.wt := i.z.weight_pos
theorem GluingChart.wt_le (i : GluingChart a ε) : i.wt ≤ i.square := i.z.weight_two i.small

theorem GluingChart.fourth_le (a : ModeConstants c C) (ε : ℝ) :
    ∃ L : ℝ, ∀ i : GluingChart a ε, i.z.a^4 ≤ L * i.wt := by
  obtain ⟨D,dp,h⟩ := RealGeometry.GaugeWeight.radius_upper
  refine ⟨D^(5/4:ℝ),?_⟩
  intro i
  have rp := i.z.ha
  have r := rp.trans_le (radius_lower rp i.z.y)
  have b : i.z.a^4 ≤ errorSize i.z.a := by
    rw [errorSize,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge rp i.le_one (by norm_num)
  have w : physicalWeight i.z.a i.z.y ≤ D^(5/4:ℝ) :=
    Real.rpow_le_rpow r.le (h rp i.le_one _) (by norm_num)
  rw [wt,ScaleChart.weight,←mul_div_assoc,le_div_iff₀ (physicalWeight_pos rp _),mul_comm]
  exact mul_le_mul w b (by positivity) (by positivity)

def GluingChart.frame (i : GluingChart a ε) := i.z.site.familyFrame i.s
def GluingChart.raw (i : GluingChart a ε) (u : Labels) :=
  (i.s u).M.scaledFrame i.z.i i.z.o i.z.r i.z.t
def GluingChart.base (i : GluingChart a ε) (u : Labels) :=
  (i.s u).M.approximateTriple (i.s u).A i.z.i i.z.o i.z.r i.z.t
def GluingChart.shift (i : GluingChart a ε) := preimageShift (i.R^8) i.p
def GluingChart.arg (i : GluingChart a ε) (u : Labels) :=
  (-(i.z.a^4)) • scatter (i.p + i.shift u)

theorem GluingChart.frame_jets (a : ModeConstants c C) (ε : ℝ) :
    FamilyJets a.ball (fun _ => 1) (GluingChart.frame (a:=a) (ε:=ε)) :=
  family_unit fun i => i.ctrl.jets

theorem GluingChart.correction_jets (a : ModeConstants c C) (ε : ℝ) :
    FamilyJets a.ball GluingChart.wt (fun i : GluingChart a ε => i.frame - i.base) := by
  let F := fun i : GluingChart a ε => fun u => i.wt⁻¹ • i.z.site.correction (i.s u).seq
  have b : FamilyJets a.ball (fun _ => 1) F := family_unit fun i => i.ctrl.correction
  apply (b.scale isOpen_ball (t:=GluingChart.wt) (fun i => (abs_of_pos i.wt_pos).le)).congr isOpen_ball
  intro i u _ x _
  change i.frame u x - i.base u x = i.wt • i.wt⁻¹ • i.z.site.correction (i.s u).seq x
  rw [smul_inv_smul₀ i.wt_pos.ne']
  exact congrFun ((i.s u).M.tripleDifference_eq (i.s u).A (i.s u).seq i.z.i i.z.o i.z.r i.z.t) x


theorem GluingChart.central_bound (i : GluingChart a ε) (hC : 0 < C) : ‖i.p‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC.le).mpr fun b =>
    (mag_sup _).1.trans (i.central b).2

theorem GluingChart.shift_data (i : GluingChart a ε) {u : Labels} (hu : u ∈ a.ball) :
    i.shift u ∈ a.e.domain c ∧ LabelBounds i.shift u a.Z ∧
    (i.s u).A = PeriodChart.frame (i.arg u) := by
  obtain ⟨_,_,_,_,f⟩ := i.family.marked
  obtain ⟨m,d,bd,_,eq,_⟩ := f u hu
  refine ⟨m,⟨d,bd⟩,?_⟩
  rw [eq,arg,i.za]
  rfl

theorem GluingChart.arg_jets (a : ModeConstants c C) (ε : ℝ) (hC : 0 < C) :
    FamilyJets a.ball GluingChart.wt (fun i : GluingChart a ε => fun u _ => i.arg u) := by
  have p := family_constant a.ball (fun i : GluingChart a ε => i.p) (fun i => i.central_bound hC)
  have sh : FamilyJets a.ball (fun _ => 1) (fun i : GluingChart a ε => fun u _ => i.shift u) :=
    family_unit (H:=fun k _ => a.Z k) fun i =>
      chart_constant_space (g:=i.shift) fun _ hu => (i.shift_data hu).2.1
  have sc := (p.add sh isOpen_ball).smooth isOpen_ball (scatter_smooth.of_le (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤))
  obtain ⟨L,bd⟩ := GluingChart.fourth_le a ε
  apply (sc.smul isOpen_ball (fun i => -(i.z.a^4))).factor (L:=L) (fun _ => by positivity)
  intro i
  rw [one_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ i.z.a^4)]
  exact bd i

theorem GluingChart.base_jets (a : ModeConstants c C) (ε : ℝ) :
    FamilyJets a.ball (fun _ => 1) (GluingChart.base (a:=a) (ε:=ε)) := by
  have d := (GluingChart.correction_jets a ε).grow (fun i => i.wt_pos.le)
    (η:=fun _ => 1) (fun i => i.z.weight_le_one i.small)
  apply ((GluingChart.frame_jets a ε).sub d isOpen_ball).congr isOpen_ball
  intro i u _ x _
  simp

/-- A single compact neighborhood of the identity branch works at all scales. -/
theorem gluing_root_range (a : ModeConstants c C) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : Set Mat, IsCompact K ∧ (0:Mat) ∈ K ∧
      (∀ X ∈ K, ContDiffAt ℝ ∞ PeriodChart.root X ∧ IsUnit (PeriodChart.root X)) ∧
      ∀ i : GluingChart a ε, ∀ u ∈ a.ball, i.arg u ∈ K := by
  have e : ∀ᶠ X in 𝓝 (0:Mat), ContDiffAt ℝ ∞ PeriodChart.root X ∧ IsUnit (PeriodChart.root X) :=
    ((PeriodChart.root_smooth.eventually (by simp)).mono
      fun _ h => h.of_le (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).and (PeriodChart.root_smooth.continuousAt.eventually
        (Units.isOpen.eventually_mem (by simp)))
  obtain ⟨r,rp,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp e
  obtain ⟨D,bd⟩ := (isCompact_closedBall (0:Labels) (C+a.e.d)).exists_bound_of_continuousOn
    scatter_smooth.continuous.continuousOn
  obtain ⟨ε,ep,hε⟩ := Metric.mem_nhds_iff.mp (show {t : ℝ | t^4 * D < r} ∈ 𝓝 0 from
    ((continuous_id.pow 4).mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using rp))
  refine ⟨ε,ep,closedBall 0 r,isCompact_closedBall _ _,mem_closedBall_self rp.le,
    fun _ hx => inc hx,?_⟩
  intro i u hu
  have d := a.e.dp
  have m := (lt_min_iff.mp (mem_ball_zero_iff.mp (i.shift_data hu).1)).1
  have p : ‖i.p + i.shift u‖ ≤ C + a.e.d :=
    (norm_add_le _ _).trans (add_le_add (i.central_bound hC) (by linarith))
  have b : i.z.a^4 * D < r := hε (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos i.z.ha]; exact i.upper))
  rw [mem_closedBall_zero_iff,GluingChart.arg,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ i.z.a^4)]
  exact (mul_le_mul_of_nonneg_left (bd _ (mem_closedBall_zero_iff.mpr p)) (by positivity)).trans b.le

end Ricci5.Kummer.Forms.IndependentMarking
