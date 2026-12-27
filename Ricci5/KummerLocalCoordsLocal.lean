import Ricci5.KummerLocalCoordsBasis

/-! # Five independent solutions for globally adapted coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

structure Around (T α : ℝ) (q : Coeff J) (b φ : Ix → Field) (z : Y) : Prop where
  basis : Bochner.invertible (jacobian φ z)
  near : ∀ᶠ y in 𝓝 z, ∀ i, Second T α (φ i) y ∧
    q.principal T (φ i) y = advect b (φ i) y

theorem add_coord (k : Fraction α) (p : 0 < T) (m : z ∈ slab T)
    (a : Second T α F z) (i : Ix)
    (e : q.principal T F z = b i z + advect b F z) :
    q.principal T (coord i+F) z = advect b (coord i+F) z := by
  have d := (coord_second k p i).smooth.self_of_nhdsWithin m
  have h := a.smooth.self_of_nhdsWithin m
  rw [q.principal_add d h p m,coord_principal,zero_add,e]
  simp only [advect,d.ds_add h,coord_ds,mul_add,mul_ite,mul_one,mul_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem Global.chart (g : Global T α B q b) (m : slab T ∈ 𝓝 z) (w : 0 < z.1) :
    ∃ φ, Around T α q b φ z := by
  have h := mem_of_mem_nhds m
  have t := w.trans_le h.2
  choose f u d a using fun i => g.correct m w (g.lower i)
    (show (0:ℝ) < 1/10 by norm_num)
  refine ⟨fun i => coord i+f i,?_,?_⟩
  · have r : mat (jacobian (fun i => coord i+f i) z) = 1+mat (jacobian f z) := by
      ext i j
      have l := (coord_second g.frac t i).smooth.self_of_nhdsWithin h
      have v := (u i z).smooth.self_of_nhdsWithin h
      rw [mat_apply,jacobian,l.ds_add v,coord_ds,Matrix.add_apply,Matrix.one_apply]
      rfl
    rw [Bochner.invertible,r]
    exact small_matrix d
  filter_upwards [m,eventually_all.mpr a] with y l e i
  exact ⟨(coord_second g.frac t i).add (u i y) t,add_coord g.frac t l (u i y) i (e i)⟩

end Ricci5.LocalCoords
