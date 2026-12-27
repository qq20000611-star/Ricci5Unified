import Ricci5.KummerOrbitExceptionalProduct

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


variable {S : Set C2} {P : C2 → WedgeRows} {w : C2 → Two} {κ : C2 → ℝ}

def RowSource (n : ℕ) (S : Set C2) (P : C2 → WedgeRows) (w : C2 → Two) : Prop :=
  ∀ j, ∃ f : C2 → ℝ, ChartOrder n f ∧ HasCompactSupport f ∧
    EqOn f (fun y => P y (w y) j) S

def sourceConstant := ∑ i, ‖jetBasis i‖

theorem sourceConstant_nonneg : 0 ≤ sourceConstant :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem RowSource.envelope (hw : MemLp w 2 windowHaar) (h : RowSource 1 S P w) :
    ∃ (f : Fin 3 → C2 → ℝ) (G : C2 → ℝ), MemLp G 2 windowHaar ∧
      (∀ x, ‖w x‖ ≤ G x) ∧
      (∀ j, MemLp (f j) 2 windowHaar ∧ EqOn (f j) (fun y => P y (w y) j) S) ∧
      ∀ κ, ContDiff ℝ ∞ κ → HasCompactSupport κ → ∀ x v : C2, ‖v‖ ≤ 1 → ∀ j,
        |chartMollify (f j) (jetKernelDir κ v) x| ≤
          sourceConstant * chartMollify G (jetKernelCost κ) x := by
  choose f e using h
  have hf (j) := (e j).1.mem
  have jet (j) (i) : ∃ g, ChartWeakDerivative (f j) (tangentBasis i) g := by
    have a := (e j).1
    rw [ChartOrder] at a
    obtain ⟨g,dg,_⟩ := a.2 i
    exact ⟨g,dg⟩
  choose g dg using jet
  let T (j) (x) := ∑ i, |g j i x|
  let G (x) := ‖w x‖ + ∑ j, T j x
  have tn (j x) : 0 ≤ T j x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have mw : MemLp G 2 windowHaar := by
    apply MemLp.add hw.norm
    apply memLp_finsetSum
    intro j _
    apply memLp_finsetSum
    intro i _
    simpa only [Real.norm_eq_abs] using (dg j i).1.norm
  have gb (j i x) : |g j i x| ≤ G x := by
    have a : |g j i x| ≤ T j x :=
      Finset.single_le_sum (f:=fun k => |g j k x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact a.trans ((Finset.single_le_sum (f:=fun k => T k x) (fun k _ => tn k x)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (norm_nonneg _)))
  refine ⟨f,G,mw,fun x => le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => tn j x),
    fun j => ⟨hf j,(e j).2.2⟩,?_⟩
  intro k hs hc x v hv j
  obtain ⟨ct,cp,_⟩ := jetKernelCost_properties hs hc
  let L := fderiv ℝ (chartMollify (f j) k) x
  have l (u) : L u = chartMollify (f j) (jetKernelDir k u) x :=
    chartMollify_derivative ((hf j).locallyIntegrable (by norm_num)) hs hc x u
  have a (i) : |L (tangentBasis i)| ≤ chartMollify G (jetKernelCost k) x := by
    rw [l,(dg j i).reflected hs hc]
    exact chartMollify_compare (dg j i).1 mw (gb j i) hs.continuous hc ct cp
      (fun y => le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))) _
  rw [←l,←tangentBasis.sum_repr v,map_sum,sourceConstant,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul,abs_mul]
  have z : |tangentBasis.repr v i| ≤ ‖jetBasis i‖ := by
    rw [←Real.norm_eq_abs]
    exact ((jetBasis i).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  exact mul_le_mul z (a i) (abs_nonneg _) (norm_nonneg _)

end Ricci5.Kummer.Forms.IndependentMarking
