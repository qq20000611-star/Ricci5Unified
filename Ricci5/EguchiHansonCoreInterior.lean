import Ricci5.KummerCoreArithmetic
import Ricci5.EguchiHansonCenteredInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The compact-center estimate in physical coordinates and its use on all
sixteen exceptional loci of the actual Kummer resolution. A radial bound
is taken in units of the cap scale. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.CenteredCap
open CanonicalForm Wirtinger ChartCompactness Schauder CapHodgeScale

def physicalRows (a : ℝ) (ha : 0<a) (p : C2) (w : C2 → C2) (k : I) (x : E) : ℝ :=
  let y := linear a (location p x)
  ComplexChart.realOutput (hodgeRows (fun i b => (EHMaximum.inverse a ha i b).val y) (fderiv ℝ w y)) k

theorem physical_rows_scale {a : ℝ} (ha : 0<a) {p : C2} {w : C2 → C2} (k : I) {x : E}
    (hw : DifferentiableAt ℝ w (linear a (location p x))) :
    unitRows p (pull a w) k x=a^2*physicalRows a ha p w k x := by
  have hom (t : ℝ) (v : C2) : ComplexChart.realOutput (t • v) k=t*ComplexChart.realOutput v k := by
    fin_cases k <;> simp [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring
  simp only [unitRows,physicalRows,Bolt.unitInverse,CapHodgeScale.pull_derivative hw,rows_scale ha,hom]

/-- The form is measured in its normalized frame. The Hölder seminorm of
the original physical residual is taken in the same normalized variable x. -/
def InteriorAt (α r C a : ℝ) (ha : 0<a) (p : C2) : Prop :=
  ∀ (Ω : Set C2) (w : C2 → C2) {R U J : ℝ},
    0<R → R≤r → 0≤U → 0≤J → IsOpen Ω → (∀ x∈closedBall 0 R, linear a (location p x)∈Ω) →
    ContDiffOn ℝ (⊤ : ℕ∞) w Ω →
    (∀ j x, x∈closedBall 0 R → |ComplexChart.realForm (pullForm p (pull a w)) j x|≤U) →
    (∀ k, HolderOn (physicalRows a ha p w k) (closedBall 0 R) α J) →
    ∀ j i, ScaledBounds (chartGrad (ComplexChart.realForm (pullForm p (pull a w))) j i)
      (closedBall 0 (R/2)) R α (C*(U+R^(1+α)*(a^2*J)))

theorem scale_interior {K : Set C2} (hK : IsCompact K) {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ p∈K, ∀ a (ha : 0<a), InteriorAt α r C a ha p := by
  obtain ⟨r,C,hr,hC,H⟩ := compact_interior hK hα hα'
  refine ⟨r,C,hr,hC,?_⟩
  intro p hp a ha Ω w R U J hR hfit hU hJ ho inc hw hu hj
  apply H p hp (linear a ⁻¹' Ω) (pull a w) hR hfit hU (mul_nonneg (sq_nonneg a) hJ)
    (ho.preimage (linear a).continuous) (fun x hx => inc x hx) (pull_smoothOn hw a) hu
  intro k x hx y hy
  have diff (z : E) (hz : z∈closedBall 0 R) : DifferentiableAt ℝ w (linear a (location p z)) :=
    ((hw _ (inc z hz)).contDiffAt (ho.mem_nhds (inc z hz))).differentiableAt (by simp)
  rw [physical_rows_scale ha k (diff x hx),physical_rows_scale ha k (diff y hy),
    ←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg a),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj k x hx y hy) (sq_nonneg a)

/-- A bounded normalized core has a bounded representative in a genuine
Kummer chart. The chosen chart depends only on the projective direction. -/
theorem core_representative {a L : ℝ} (ha : 0<a) (b : Tip) (y : Resolved)
    (hr : radius b (blowdown y)<gateRadius) (hd : denominator b (blowdown y)<coreRadius^2)
    (hl : denominator b (blowdown y)≤a^2*L) :
    ∃ (s : Bool) (p : C2), y∈chartSet b s ∧ linear a p=coordinates b s y ∧
      ‖p.1‖≤1 ∧ CapMetric.radiusSq p≤L ∧ p∈closedBall 0 (max 1 L) := by
  obtain ⟨s,hs⟩ : ∃ s : Bool, 0≤orient s (direction b y) 0 := by
    by_cases h : 0≤direction b y 0
    · exact ⟨false,h⟩
    · exact ⟨true,neg_nonneg.mpr (le_of_not_ge h)⟩
  have hy : y∈chartSet b s := ⟨hr,hd,by linarith⟩
  let f := affineChart b s ⟨y,hy⟩
  have fy : chartParam b s f=y := congrArg Subtype.val ((affineChart b s).left_inv ⟨y,hy⟩)
  have eqs : Hopf.fromSlope f.val.1=orient s (direction b y) :=
    (orient_twice s _).symm.trans (congrArg (orient s) (chart_reconstruct b s y hy).2.2.1)
  have hfrac : 0≤(1-Complex.normSq f.val.1)/(1+Complex.normSq f.val.1) := by
    change 0≤Hopf.fromSlope f.val.1 0
    rwa [eqs]
  have hden : 0<1+Complex.normSq f.val.1 := by linarith [Complex.normSq_nonneg f.val.1]
  have hnum : 0≤1-Complex.normSq f.val.1 := by
    simpa only [zero_mul] using (le_div_iff₀ hden).mp hfrac
  rw [Complex.normSq_eq_norm_sq] at hnum
  have hslope : ‖f.val.1‖≤1 := by nlinarith [norm_nonneg f.val.1]
  let p : C2 := (f.val.1,(a^2)⁻¹ • f.val.2)
  have hp : linear a p=f.val := by
    change (f.val.1,a^2 • ((a^2)⁻¹ • f.val.2))=f.val
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 ha.ne'),one_smul]
  have d := (cap_radius_data b s f).2
  rw [fy,←hp,linear_apply,CapScale.dilate_radius] at d
  have hrad : CapMetric.radiusSq p≤L := (mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp (d ▸ hl)
  have hweight : 1≤CapMetric.weight p.1 := by
    unfold CapMetric.weight; linarith [Complex.normSq_nonneg p.1]
  have hfibre : ‖p.2‖≤L :=
    (le_mul_of_one_le_right (norm_nonneg _) hweight).trans hrad
  refine ⟨s,p,hy,hp,hslope,hrad,?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact max_le (hslope.trans (le_max_left _ _)) (hfibre.trans (le_max_right _ _))

private theorem neighborhood_bound (L : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ p∈closedBall (0:C2) (max 1 L), ∀ x∈closedBall (0:E) 1,
      CapMetric.radiusSq (location p x)≤B := by
  have hc := CapMetric.radiusSq_continuous.comp location_smooth.continuous
  obtain ⟨M,hm⟩ := ((isCompact_closedBall (0:C2) (max 1 L)).prod
    (isCompact_closedBall (0:E) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 M,lt_max_of_lt_left (by norm_num),?_⟩
  exact fun p hp x hx => (le_abs_self _).trans ((hm (p,x) ⟨hp,hx⟩).trans (le_max_right _ _))

/-- Each point of a normalized radial sublevel in any one of the sixteen
Kummer neighborhoods has a uniform physical Hodge estimate. The whole
coordinate cube is inside the pure cap of the global background whenever
a²B is below the stated threshold. -/
theorem kummer_core_interior (L : ℝ) {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ r C B : ℝ, 0<r ∧ 0<C ∧ 0<B ∧ ∀ (P : BackgroundScale) (b : Tip) (y : Resolved),
      radius b (blowdown y)<gateRadius → denominator b (blowdown y)<coreRadius^2 →
      denominator b (blowdown y)≤P.a^2*L → P.a^2*B<min P.S (coreRadius^2) →
      ∃ (s : Bool) (p : C2), y∈chartSet b s ∧ linear P.a p=coordinates b s y ∧
        ‖p.1‖≤1 ∧ CapMetric.radiusSq p≤L ∧ InteriorAt α r C P.a P.ha p ∧ ∀ x∈closedBall (0:E) r,
          ∃ z : affineDomain, z.val=linear P.a (location p x) ∧
            ∀ v : C2, P.energy (chartParam b s z)
              (((ChartIndex.cap b s).atParam z).components.symm (linear P.a v)) =
                P.a^2*CapScale.unitEnergy (location p x) v := by
  obtain ⟨r,C,hr,hC,H⟩ := scale_interior (isCompact_closedBall (0:C2) (max 1 L)) hα hα'
  obtain ⟨B,hB,hbound⟩ := neighborhood_bound L
  refine ⟨min r 1,C,B,lt_min hr (by norm_num),hC,hB,?_⟩
  intro P b y hradius hden hrad hsmall
  obtain ⟨s,p,hy,hp,hslope,hlevel,hK⟩ := core_representative P.ha b y hradius hden hrad
  refine ⟨s,p,hy,hp,hslope,hlevel,?_,?_⟩
  · intro Ω w R U J hR hR' hU hJ ho inc hw hu hj
    exact H p hK _ P.ha Ω w hR (hR'.trans (min_le_left _ _)) hU hJ ho inc hw hu hj
  · intro x hx
    let q := location p x
    have bound := hbound p hK x (closedBall_subset_closedBall (min_le_right r 1) hx)
    have hl : P.a^2*CapMetric.radiusSq q<min P.S (coreRadius^2) :=
      (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_lt hsmall
    have hdom : linear P.a q∈affineDomain := by
      change CapMetric.radiusSq (CapScale.dilate P.a q)<coreRadius^2
      rw [CapScale.dilate_radius]
      exact hl.trans_le (min_le_right _ _)
    let z : affineDomain := ⟨linear P.a q,hdom⟩
    refine ⟨z,rfl,?_⟩
    intro v
    let i := ChartIndex.cap b s
    have he := P.energy_in_frame (i.atParam z) (mem_univ _)
      ((i.atParam z).components.symm (linear P.a v))
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    apply he.trans
    change CapMetric.backgroundEnergy P.a P.S (CapScale.dilate P.a q) (CapScale.dilate P.a v)=P.a^2*CapScale.unitEnergy q v
    simpa only [CapScale.dilate_derivative] using CapScale.core_energy P.ha P.hS (hl.trans_le (min_le_left _ _)) v

/-- In particular every point over every singular point of the flat
quotient has a centered estimate, with the same constants and bounded slope. -/
theorem exceptional_interior {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ a (ha : 0<a) (b : Tip) (y : Resolved), blowdown y=tipPoint b →
      ∃ (s : Bool) (z : ℂ), y∈chartSet b s ∧ coordinates b s y=(z,0) ∧ ‖z‖≤1 ∧
        InteriorAt α r C a ha (z,0) := by
  obtain ⟨r,C,hr,hC,H⟩ := scale_interior (isCompact_closedBall (0:C2) (max 1 (0:ℝ))) hα hα'
  refine ⟨r,C,hr,hC,?_⟩
  intro a ha b y hy
  have hden := (denominator_zero_iff b _).mpr hy
  obtain ⟨s,p,hs,hp,hslope,hrad,hK⟩ := core_representative (L:=0) ha b y
    (by rw [hy,radius_tip]; core_bound) (by rw [hden]; core_bound) (by rw [hden,mul_zero])
  have hk : p.2=0 := norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_left hrad (CapMetric.weight_pos p.1)) (norm_nonneg _))
  have he : p=(p.1,0) := Prod.ext rfl hk
  refine ⟨s,p.1,hs,?_,hslope,he ▸ H p hK a ha⟩
  rw [←hp]
  change (p.1,a^2 • p.2)=(p.1,0)
  rw [hk,smul_zero]

end Ricci5.Kummer.CenteredCap
