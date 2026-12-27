import Ricci5.KummerInsertionFibre

/-! # Pullback of the genuine global insertion on an affine patch -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Insertion

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt Kummer.CapScale
open PeriodFrame (lift magnitude)
open ALE (Spin)
open CapWrite (put axes emission)
variable [FlatShape] {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

open ProductAtlas Kummer.AxisHeat Parametrix AtlasHeat
open BaseMetric (lateral height)
open CapLens (frame)
open CapWrite (column embed send)
variable {t l : ℝ} {x y : E} {i₀ : Tip} {f : BaseMetric.Path} {V : Tip → BaseMetric.Path}

theorem plate (s₀ : Collar.Fits S) (h : CapWrite.Small S (f t (Circle.exp l)))
    (m : p ∈ affineDomain) (i₀ : Tip) (d : Bool) (V : Tip → BaseMetric.Path) :
    Reframe.plate i₀ d (send s₀ f V) t l p = embed (put (f t (Circle.exp l))
      (V i₀ t (Circle.exp l)) d p) := by
  let A := CapRead.site i₀ d (arc_at l).choose
  have v : flat (p,l) ∈ A.chart.target := CapRead.place i₀ d m (arc_at l).choose_spec
  have k : flat (p,l) ∈ BaseMetric.domain S A := ⟨v,A.chart.map_target v,mem_univ _⟩
  have w : CapWrite.Small S (BaseMetric.period f (t,flat (p,l))) := by
    simpa only [BaseMetric.period,height,flat.symm_apply_apply] using h
  have a := CapWrite.read_send s₀ V w k
  simp only [BaseMetric.period,lateral,height,flat.symm_apply_apply] at a
  rw [Reframe.plate,← CapRead.realPoint_eq i₀ d (arc_at l).choose]
  exact a

theorem column_eq (d : Bool) (v u : Spin) (p : C2) :
    column d (v,flat (p,0)) u = embed (put v u d p) := by
  simp only [column,LinearMap.comp_apply,lateral,flat.symm_apply_apply]
  rfl

theorem read (s₀ : Collar.Fits S) (h : CapWrite.Small S (f t (Circle.exp l)))
    (m : dilate r p ∈ affineDomain) (i₀ : Tip) (d : Bool) (V : Tip → BaseMetric.Path)
    (a : 0 < r) :
    (r^2:ℝ) • Reframe.record r i₀ d (send s₀ f V) t l p =
      column d ((r^2)⁻¹ • f t (Circle.exp l),flat (p,0)) (V i₀ t (Circle.exp l)) := by
  rw [Reframe.record,plate s₀ h m,column_eq]
  have e := sq_pos_of_pos a
  have k := fibre a (h.toBand.rescale (inv_pos.mpr e)) d (V i₀ t (Circle.exp l)) p
  rw [smul_inv_smul₀ e.ne'] at k
  exact k

end Ricci5.Insertion
