import Ricci5.KummerOrbitTensorSlots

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
local instance instTensorCompactTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D B ε η L : ℝ}

def ScalePatch.loosen (z : ScalePatch d D B ε) (le : ε ≤ η) : ScalePatch d D B η :=
  ⟨z.b,z.seq,z.sol,z.small,z.size.trans le,z.reg,z.low⟩

def NormalSection.loosen (z : NormalSection d D B ε L) (le : ε ≤ η) :
    NormalSection d D B η L :=
  ⟨z.patch.loosen le,z.V,z.δ,z.pos,z.reg,z.mass⟩

theorem frame_compact_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ η G : ℝ, 0 < η ∧ ∀ ε ≤ η,
      (∀ n, CompactJets (ScalePatch.exactFrame (d:=d) (D:=D) (B:=B) (ε:=ε)) n) ∧
      ∀ z : ScalePatch d D B ε, ∀ x ∈ modeBall, z.exactFrame x ∈ unitRegion G := by
  obtain ⟨G,_,bg⟩ := ScaleChart.model_bounds (D:=D) hd 0
  obtain ⟨η,hp,est⟩ := scale_patch_orders hd hD B
  refine ⟨min η 1,G+1,lt_min hp one_pos,?_⟩
  intro ε he
  let I := ScalePatch d D B ε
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
      ((hK (z.loosen (he.trans (min_le_left _ _))) m hm x (closedBall_subset_ball lt hx)).1.trans
        (mul_le_of_le_one_right kp (z.b.weight_le_one z.small))))
  constructor
  · intro n
    have cw := (wx n).compact (fun i x _ => (i.b.model_smooth x).contDiffWithinAt)
    have cx := (xx n).compact (fun i x hx => (i.reg x hx).contDiffWithinAt)
    have ad : ContDiff ℝ ∞ (fun z : ChartTriple × ChartTriple => z.1+z.2) := contDiff_fst.add contDiff_snd
    exact (cw.prod cx).post ad
  intro z x hx
  have e : ‖z.X x‖ ≤ B*z.b.weight := by simpa [ScalePatch.X] using z.low x hx 0 (by decide)
  exact gram_region z.b.i (z.gram hx) ((norm_add_le _ _).trans
    (add_le_add (bg z.b x hx [] (by simp [Short]) le_rfl)
      (e.trans (z.size.trans (he.trans (min_le_right _ _))))))

theorem normal_compact_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε ≤ η, ∀ L : ℝ, 0 ≤ L → ∀ n,
      CompactJets (fun z : NormalSection d D B ε L => z.δ⁻¹ • z.V) n := by
  obtain ⟨η,hp,est⟩ := normal_section_orders hd hD B
  refine ⟨η,hp,?_⟩
  intro ε he L lp n
  let I := NormalSection d D B ε L
  let Y : I → C2 → ChartTriple := fun z x _ => z.V x
  let X := removeWeight (NormalSection.δ (d:=d) (D:=D) (B:=B) (ε:=ε) (L:=L)) Y
  have sm (z : I) (x) (hx : x ∈ modeBall) := z.reg.1.contDiffAt (isOpen_ball.mem_nhds hx)
  have sy (z : I) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (Y z) x :=
    contDiffAt_pi.mpr fun _ => sm z x hx
  have xx : UniformJetSup X n := by
    intro r hr
    obtain ⟨R,lt,hh⟩ := exists_between hr.2
    obtain ⟨K,_,hK⟩ := est L lp R ⟨hr.1.trans lt,hh⟩ n
    refine ⟨K^2,sq_nonneg _,?_⟩
    intro z l hs hl x hx
    have xb : x ∈ modeBall := closedBall_subset_ball hr.2 hx
    let H := z.δ⁻¹ • ContinuousLinearMap.id ℝ ChartTriple
    change ‖jetList l (H ∘ Y z) x‖^2 ≤ _
    rw [jet_linear l H (sy z x xb)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖z.δ⁻¹ • jetList l (Y z) x‖ ≤ K
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos z.pos,inv_mul_le_iff₀ z.pos,mul_comm]
    have nv : ‖jetList l (Y z) x‖ ≤ ‖jetList l z.V x‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
      let P : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj j
      change ‖P (jetList l (Y z) x)‖ ≤ _
      rw [←jet_linear l P (sy z x xb)]
      exact le_rfl
    apply nv.trans
    obtain ⟨m,hm,_,v,hv,e⟩ := all_list_directions z.reg.1 l hs hl
    rw [e x xb]
    exact ((iteratedFDeriv ℝ m z.V x).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j))).trans
      (hK (z.loosen he) m hm x (closedBall_subset_ball lt hx)).1)
  let P : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj 0
  exact (xx.compact (fun i x hx => ((sy i x hx).const_smul i.δ⁻¹).contDiffWithinAt)).post P.contDiff

end Ricci5.Kummer.Forms.IndependentMarking
