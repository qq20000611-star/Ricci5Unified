import Ricci5.KummerUpgradeTransform

/-! # Transporting local approximations and their defects -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {I : Type*} {l : Filter I} {f g : I → Field}

variable (L : BasisChange)

@[simp] theorem change_cancel (F : Field) : F ∘ change L.symm ∘ change L = F := by
  funext z
  simp only [Function.comp_apply,change_inv]

theorem principal_change (a : Smooth T F (change L.symm z)) :
    (q.transform L).principal T (F ∘ change L.symm) z =
      q.principal T F (change L.symm z) := by
  have b : Smooth T (F ∘ change L.symm) (change L (change L.symm z)) := by
    rw [change_inv']
    exact a.comp (g:=L.symm) L.symm.contDiff.contDiffAt
  have g := q.principal_transform L (F:=F ∘ change L.symm) (z:=change L.symm z) b
  rw [change_inv',Function.comp_assoc,change_cancel] at g
  exact g.symm

theorem smooth_change (a : Approx l T q f F G (change L z)) :
    ∀ᶠ p in joint l T z, Smooth T (f p.1) (change L p.2) ∧
      ContinuousWithinAt (f p.1) (slab T) (change L p.2) :=
  (joint_map L).eventually a.smooth

theorem Approx.transform (m : z ∈ slab T) (a : Approx l T q f F G (change L.symm z))
    (h : First T α F (change L.symm z)) :
    Approx l T (q.transform L) (fun i => f i ∘ change L.symm)
      (F ∘ change L.symm) (G ∘ change L.symm) z := by
  have s := smooth_change L.symm a
  refine ⟨?_,a.value.change L.symm,fun i => ?_,?_⟩
  · filter_upwards [s] with p b
    exact ⟨b.1.comp (g:=L.symm) L.symm.contDiff.contDiffAt,
      b.2.tendsto.comp (change_lim (g:=L.symm) L.symm.continuous.continuousAt)⟩
  · have c := Converges.total fun j =>
      ((a.space j).change L.symm).mul (Converges.const (L.symm (e i) j))
    apply c.congr
    · filter_upwards [s] with p b
      exact (ds_linear L.symm (F:=f p.1) (z:=p.2) (b.1.space.differentiableAt (by simp)) i).symm
    exact (ds_linear L.symm (F:=F) (z:=z) (h.near.self_of_nhdsWithin m) i).symm
  apply (a.equation.change L.symm).congr _ rfl
  filter_upwards [s] with p b
  exact (principal_change L (q:=q) b.1).symm

theorem Data.transform (k : Fraction α) (m : z ∈ slab T)
    (a : Data l T α q f F G (change L.symm z)) :
    Data l T α (q.transform L) (fun i => f i ∘ change L.symm)
      (F ∘ change L.symm) (G ∘ change L.symm) z :=
  ⟨a.elliptic.change L,a.first.comp k (g:=L.symm) L.symm.contDiff.contDiffAt,
    a.source.comp (g:=L.symm) L.symm.contDiff.contDiffAt,a.approx.transform L m a.first⟩

end Ricci5.Upgrade
