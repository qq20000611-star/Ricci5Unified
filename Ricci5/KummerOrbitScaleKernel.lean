import Ricci5.KummerOrbitScaleHolder

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 320000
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
local instance instScaleKernelTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem UnitWedge.zero_negative {W : ChartTriple} (h : UnitWedge W) :
    coupledNegative (coupledSymbol W 0) := by
  intro Y ker ne
  have z (i : Fin 3) : capSymbol W (Y i) = 0 := by
    funext j
    have k := congrFun (congrFun ker i) j
    rw [coupledSymbol_apply] at k
    simp only [balanceVariation,map_zero,_root_.zero_apply,add_zero,smul_zero,
      Pi.zero_apply] at k
    change 2 * formPfCross (Y i) (W j) = 0
    rw [show formPfCross (Y i) (W j) = 0 from k,mul_zero]
  have nz : ∃ i, Y i ≠ 0 := by
    by_contra! e
    exact ne (funext e)
  obtain ⟨i,hi⟩ := nz
  apply Finset.sum_neg'
  · intro j _
    by_cases e : Y j = 0
    · rw [e];exact le_of_eq (by simp [formPf,pf])
    exact (capSymbol_negative h _ (z j) e).le
  exact ⟨i,Finset.mem_univ _,capSymbol_negative h _ (z i) hi⟩

theorem compact_negative_tube (G : ℝ)
    (g : ChartTriple × ChartTriple → CoupledRows) (cg : Continuous g)
    (neg : ∀ V ∈ unitRegion G, coupledNegative (g (V,0))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Set CoupledRows, IsCompact L ∧
      (∀ P ∈ L, coupledNegative P) ∧
      ∀ W X : ChartTriple, W ∈ unitRegion G → ‖X‖ ≤ ε → g (W,X) ∈ L := by
  let _ := two_finite
  let S := sphere (0:ChartTriple) 1 ∩ {Y | 0 ≤ totalPf Y}
  have cs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const totalPf_cont)
  let f := fun z : (ChartTriple × ChartTriple) × ChartTriple =>
    g (z.1.1,z.2) z.1.2
  have cf : Continuous f := by
    have c : Continuous (fun z : (ChartTriple × ChartTriple) × ChartTriple =>
        (z.1.1,z.2)) := by fun_prop
    exact (cg.comp c).clm_apply (by fun_prop)
  have sub : (unitRegion G ×ˢ S) ×ˢ {(0:ChartTriple)} ⊆ {z | f z ≠ 0} := by
    rintro ⟨⟨V,Y⟩,X⟩ ⟨⟨hv,hy⟩,hx⟩
    change X = 0 at hx
    subst X
    intro eq
    change g (V,0) Y = 0 at eq
    have ny := mem_sphere_zero_iff_norm.mp hy.1
    exact neg V hv Y eq (norm_ne_zero_iff.mp (by rw [ny];norm_num))
      |>.not_ge hy.2
  obtain ⟨U,V,_,vo,su,sv,uv⟩ := generalized_tube_lemma
    ((unitRegion_compact G).prod cs) isCompact_singleton (isOpen_ne_fun cf continuous_const) sub
  obtain ⟨ε,ep,hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (vo.mem_nhds (sv (mem_singleton (0:ChartTriple))))
  refine ⟨ε,ep,_,((unitRegion_compact G).prod (isCompact_closedBall 0 ε)).image cg,?_,?_⟩
  · rintro _ ⟨⟨B,X⟩,⟨hb,hx⟩,rfl⟩ Y ker ne
    by_contra! hp
    let Z := ‖Y‖⁻¹ • Y
    have hz : Z ∈ S := by
      refine ⟨mem_sphere_zero_iff_norm.mpr ?_,?_⟩
      · exact norm_smul_inv_norm ne
      change 0 ≤ totalPf (‖Y‖⁻¹ • Y)
      rw [totalPf_scale]
      positivity
    have bad : f ((B,Z),X) ≠ 0 := uv ⟨su ⟨hb,hz⟩,hε hx⟩
    apply bad
    change g (B,X) (‖Y‖⁻¹ • Y) = 0
    rw [map_smul,ker,smul_zero]
  exact fun W X hw hx => ⟨(W,X),⟨hw,mem_closedBall_zero_iff.mpr hx⟩,rfl⟩

theorem scale_kernel_compact (G : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Set CoupledRows, IsCompact L ∧
      (∀ P ∈ L, coupledNegative P) ∧
      ∀ W X : ChartTriple, W+X ∈ unitRegion G → ‖X‖ ≤ ε → coupledSymbol W X ∈ L := by
  let g := (fun p : ChartTriple × ChartTriple => coupledSymbol p.1 p.2) ∘ (fun z : ChartTriple × ChartTriple => (z.1-z.2,z.2))
  have cg := coupledSymbol_smooth.continuous.comp
    (show Continuous (fun z : ChartTriple × ChartTriple => (z.1-z.2,z.2)) by fun_prop)
  have neg (V) (hv : V ∈ unitRegion G) : coupledNegative (g (V,0)) := by
    simpa only [g,Function.comp_apply,sub_zero] using (unitRegion_unit hv).zero_negative
  obtain ⟨ε,ep,L,cp,n,m⟩ := compact_negative_tube G g cg neg
  refine ⟨ε,ep,L,cp,n,?_⟩
  intro W X hw hx
  simpa only [g,Function.comp_apply,add_sub_cancel_right] using m (W+X) X hw hx

end Ricci5.Kummer.Forms.IndependentMarking
