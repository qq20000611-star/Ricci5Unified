import Ricci5.KummerLocalCoordsBasisChange

/-! # A local parabolic chart for a pointwise positive symbol and Hölder drift -/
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

theorem change_at (L : BasisChange) (x : Y) : ContinuousAt (change L) x :=
  continuousAt_fst.prodMk_nhds (L.continuous.continuousAt.comp continuousAt_snd)

theorem frame_at (k : Fraction α) (m : slab T ∈ 𝓝 z) (s : 0 < z.1)
    (h : ∀ᶠ y in 𝓝 z, DataAt T α q b y) :
    ∃ φ, Around T α q b φ z := by
  obtain ⟨L,r⟩ := normalize h.self_of_nhds.1.1
  have t := (change_at L.symm (change L z)).tendsto
  rw [change_inv] at t
  have a : ∀ᶠ y in 𝓝 (change L z), DataAt T α (q.transform L) (rotated L b) y :=
    (t.eventually h).mono fun _ l => rotate_data L l
  have e i j : (q.transform L).excess i j (change L z) = 0 := by
    simp only [Coeff.excess,Coeff.transform,change_inv]
    exact sub_eq_zero.mpr (r i j)
  obtain ⟨φ,u⟩ := normalized_chart k (show slab T ∈ 𝓝 (change L z) from t m) s a e
  refine ⟨fun i => φ i ∘ change L,rotate_basis L (mem_of_mem_nhds m) u,?_⟩
  filter_upwards [m,(change_at L z).eventually u.near] with x l g i
  have w := (g i).1
  have v := w.smooth.self_of_nhdsWithin (show change L x ∈ slab T from l)
  refine ⟨w.comp k (g:=L) L.contDiff.contDiffAt,?_⟩
  rw [q.principal_transform L v,(g i).2]
  exact rotated_drift L (v.space.differentiableAt (by simp)) b

theorem sheet_at (o : Interior T α D) (x : z ∈ D)
    (h : ∀ y ∈ D, DataAt T α q b y) :
    ∃ φ ψ S R, z ∈ S ∧ S ⊆ D ∧ Sheet T α φ ψ S R ∧
      ∀ y ∈ S, ∀ i, q.principal T (φ i) y = advect b (φ i) y := by
  obtain ⟨φ,w⟩ := frame_at o.frac (slab_mem o x) (o.after z x)
    ((o.openSet.eventually_mem x).mono h)
  obtain ⟨V,e,j,d⟩ := mem_nhds_iff.mp ((o.openSet.eventually_mem x).and w.near)
  have l : V ⊆ D := fun _ v => (e v).1
  obtain ⟨S,R,ψ,p,u,g⟩ := exists_sheet (φ:=φ) (restrict_interior o j l)
    (fun i _ v => ((e v).2 i).1) d w.basis
  exact ⟨φ,ψ,S,R,p,u.trans l,g,fun _ a i => ((e (u a)).2 i).2⟩

end Ricci5.LocalCoords
