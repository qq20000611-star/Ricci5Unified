import Ricci5.KummerOrbitCriticalSeed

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
local instance instLinearPatchTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D B ε : ℝ}

def ScalePatch.symbol (z : ScalePatch d D B ε) (x : C2) :=
  coupledSymbol (z.b.model x) (z.X x)

theorem scale_patch_system (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      InteriorSystem (ScalePatch.symbol (d:=d) (D:=D) (B:=B) (ε:=ε)) ScalePatch.X ∧
      ∀ n, UniformJetSup (ScalePatch.symbol (d:=d) (D:=D) (B:=B) (ε:=ε)) n := by
  obtain ⟨G,_,bg⟩ := ScaleChart.model_bounds (D:=D) hd 0
  obtain ⟨ε,ep,sys⟩ := scale_interior (G+1)
  obtain ⟨η,hp,est⟩ := scale_patch_orders hd hD B
  let τ := min η (min ε 1)
  let I := ScalePatch d D B τ
  let u : I → ScalePatch d D B η := fun z =>
    ⟨z.b,z.seq,z.sol,z.small,z.size.trans (min_le_left _ _),z.reg,z.low⟩
  let W : I → C2 → ChartTriple := fun z => z.b.model
  let X : I → C2 → ChartTriple := ScalePatch.X
  have wx (n) : UniformJetSup W n := (ScaleChart.model_uniform hd n).reindex (fun z : I => z.b)
  have xx (n) : UniformJetSup X n := by
    intro r hr
    obtain ⟨R,lt,hh⟩ := exists_between hr.2
    obtain ⟨K,kp,hK⟩ := est R ⟨hr.1.trans lt,hh⟩ n
    refine ⟨K^2,sq_nonneg _,?_⟩
    intro z l hs hl x hx
    obtain ⟨m,hm,_,v,hv,e⟩ := all_list_directions
      (f:=X z) (fun y hy => (z.reg y hy).contDiffWithinAt) l hs hl
    rw [e x (closedBall_subset_ball hr.2 hx)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    let L := iteratedFDeriv ℝ m (X z) x
    exact (L.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j))).trans
      ((hK (u z) m hm x (closedBall_subset_ball lt hx)).1.trans
        (mul_le_of_le_one_right kp (z.b.weight_le_one z.small))))
  have sm (z : I) (x) (hx : x ∈ modeBall) : ‖X z x‖ ≤ min ε 1 := by
    have e : ‖X z x‖ ≤ B*z.b.weight := by simpa [X,ScalePatch.X] using z.low x hx 0 (by decide)
    exact e.trans (z.size.trans (min_le_right _ _))
  have sw (z : I) (x) (_ : x ∈ modeBall) := z.b.model_smooth x
  have sx (z : I) (x) (hx : x ∈ modeBall) := z.reg x hx
  have ss : InteriorSystem (ScalePatch.symbol (d:=d) (D:=D) (B:=B) (ε:=τ)) X := by
    refine sys W X ?_ (fun z x hx => (sm z x hx).trans
      (min_le_left _ _)) ScalePatch.closed sw (wx 1) (xx 1)
    intro z x hx
    apply gram_region z.b.i (z.gram hx)
    exact (norm_add_le _ _).trans (add_le_add (bg z.b x hx [] (by simp [Short]) le_rfl)
      ((sm z x hx).trans (min_le_right _ _)))
  refine ⟨τ,lt_min hp (lt_min ep one_pos),ss,?_⟩
  intro n
  have cw := (wx n).compact (fun i x hx => (sw i x hx).contDiffWithinAt)
  have cx := (xx n).compact (fun i x hx => (sx i x hx).contDiffWithinAt)
  have c : CompactJets (fun z : I => z.symbol) n := (cw.prod cx).post coupledSymbol_smooth
  exact c.sup (fun i x hx => (ss.reg i x hx).contDiffWithinAt)


theorem linear_patch_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ι : Type} (z : ι → ScalePatch d D B ε)
      (Y : ι → C2 → ChartTriple) (δ : ι → ℝ), (∀ i, 0 < δ i) →
      (∀ i, RowsClosed (Y i)) →
      (∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
        (∫ x in closedBall (0:C2) r, ‖Y i x‖^2 ∂windowHaar) ≤ C*(δ i)^2) →
      (∀ n, UniformMass (fun i => applyTriple (z i).symbol (removeWeight δ Y i)) n) →
      ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ Y r n := by
  obtain ⟨ε,ep,ss,ps⟩ := scale_patch_system hd hD B
  refine ⟨ε,ep,?_⟩
  intro ι z Y δ dp cl seed src r hr n
  have sys : InteriorSystem (fun i => (z i).symbol) (removeWeight δ Y) := by
    refine ⟨fun i => ss.reg (z i),removeWeight_closed δ cl,?_⟩
    intro a ha
    obtain ⟨L,cp,neg,h⟩ := ss.cover a ha
    exact ⟨L,cp,neg,fun i => h (z i)⟩
  have base : UniformMass (removeWeight δ Y) 0 := by
    intro a ha
    obtain ⟨C,cp,hC⟩ := seed a ha
    refine ⟨C,cp,?_⟩
    intro i l _ hl
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp only [jetList,massOf,Pi.one_apply,one_pow,one_mul,removeWeight,Pi.smul_apply,
      norm_smul,norm_inv,mul_pow,inv_pow,Real.norm_eq_abs,abs_of_pos (dp i)]
    rw [integral_const_mul,inv_mul_le_iff₀ (pow_pos (dp i) 2),mul_comm]
    exact hC i
  have m := sys.linear base (src (n+1+4)) ((ps _).reindex z)
  have b := m.embed (fun i x hx => ((sys.closed i).reg x hx).contDiffWithinAt)
  exact weighted_interior dp (fun i => (cl i).reg) b hr


open Ricci5.EguchiHanson

theorem relative_critical_region {c : ℝ} (hc : 0 < c) (C K : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ R ∈ Ioo (0:ℝ) t,
      |K*gain (R^8)| ≤ 1/8 ∧ criticalRate (shiftFactor c C) * (K*gain (R^8))^2 ≤ 1/4 ∧
      ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) → ∀ u : Labels, ‖u‖ ≤ c/4 →
      ∀ (M : IndependentMarking) (s : Tip → Bool),
      M.Realizes (relativePeriod (R^8) p u) s →
      M.ShiftRegion (coreFactor c) (shiftFactor c C * R^8) R := by
  have hk := coreFactor_pos hc
  obtain ⟨z,zp,tiny⟩ := critical_tiny K (shiftFactor c C)
  obtain ⟨r,rp,sm⟩ := shifted_smooth hk
  obtain ⟨t,tp,cover⟩ := small_sublevel_charts (coreFactor c)
  refine ⟨min z (min r t),lt_min zp (lt_min rp tp),?_⟩
  intro R hr
  obtain ⟨hz,ht⟩ := lt_min_iff.mp hr.2
  obtain ⟨hs,hc'⟩ := lt_min_iff.mp ht
  obtain ⟨a,b⟩ := tiny R ⟨hr.1,hz⟩
  refine ⟨a,b,?_⟩
  intro p hp u hu M s hm
  have bd := scale_strip hc hr.1 hp hu hm
  have dp : 0 < shiftFactor c C := one_pos.trans_le (le_max_left _ _)
  have ap := mul_pos dp (pow_pos hr.1 8)
  refine ⟨sm R ⟨hr.1,hs⟩ _ ap, bd, ?_⟩
  intro β y hn
  have lvl := shifted_flux_level hk ap hr.1 hn
  obtain ⟨b,side,x,rfl⟩ := cover R ⟨hr.1,hc'⟩ _ y lvl
  let P := (M.tip b).scale
  obtain ⟨lt,mo,de⟩ := exact_core_of_level ap P (bd b).2 b side x lvl
  exact ⟨b,side,x,rfl,lt,mo,de, sub_nonneg.mpr (pow_le_pow_left₀ P.ha.le (bd b).1 4),
    fun r h => shifted_chart ap _ _ _ r b side x h⟩


end Ricci5.Kummer.Forms.IndependentMarking
