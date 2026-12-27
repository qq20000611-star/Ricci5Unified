import Ricci5.KummerUpgradeDisk

/-! # Localized sources associated to limits of classical approximations -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {I : Type*} {l : Filter I} {f g : I → Field}

open Metric
variable {r : ℝ}

structure Approx (l : Filter I) (T : ℝ) (q : Coeff J) (f : I → Field)
    (F G : Field) (z : Y) : Prop where
  smooth : ∀ᶠ p in joint l T z, Smooth T (f p.1) p.2 ∧ ContinuousWithinAt (f p.1) (slab T) p.2
  value : Converges l T f F z
  space : ∀ i, Converges l T (fun a => ds i (f a)) (ds i F) z
  equation : Converges l T (fun a => q.principal T (f a)) G z

structure Data (l : Filter I) (T α : ℝ) (q : Coeff J) (f : I → Field)
    (F G : Field) (z : Y) : Prop where
  elliptic : Elliptic T α q z
  first : First T α F z
  source : Local T α G z
  approx : Approx l T q f F G z

def forcing (T : ℝ) (q : Coeff J) (H F G : Field) (z : Y) :=
  H z * G z + q.principal T H z * F z - ∑ i, q.cross H i z * ds i F z

namespace Elliptic
variable (d : Elliptic T α q z) (k : Fraction α) (h : ContDiff ℝ ∞ H)
include d k h

theorem cross (i : Ix) : Local T α (q.cross H i) z :=
  Local.total fun j => ((d.2 i j).add (d.2 j i)).mul (smooth_local k (ds_smooth h j))

theorem principal (t : 0 < T) : Local T α (q.principal T H) z :=
  (rate_local k t h).sub (Local.total fun i => Local.total fun j =>
    (d.2 i j).mul (smooth_local k (ds_smooth (ds_smooth h j) i)))

theorem holder (t : 0 < T) (a : First T α F z) (b : Local T α G z) :
    Local T α (forcing T q H F G) z :=
  (((smooth_local k h).mul b).add ((d.principal k h t).mul a.zero)).sub
    (Local.total fun i => (d.cross k h i).mul (a.one i))

theorem limit (t : 0 < T) (a : Approx l T q f F G z) :
    Converges l T (fun i => q.principal T (H*f i)) (forcing T q H F G) z := by
  have u := (Converges.fixed l h.continuous.continuousWithinAt).mul a.equation
  have v := (Converges.fixed l ((d.principal k h t).cont k)).mul a.value
  have b := Converges.total fun i =>
    (Converges.fixed l ((d.cross k h i).cont k)).mul (a.space i)
  apply ((u.add v).sub b).congr _ rfl
  filter_upwards [a.smooth,joint_snd.eventually self_mem_nhdsWithin] with p y j
  exact (q.principal_mul (Smooth.of_c2 (h.contDiffAt.of_le (by simp))) y.1 t j).symm

end Elliptic

theorem principal_off (T : ℝ) (q : Coeff J) (h : H =ᶠ[𝓝 z] 0) (F : Field) :
    q.principal T (H*F) z = 0 := by
  have w : H*F =ᶠ[𝓝 z] 0 := (h.mul (EventuallyEq.refl _ F)).trans (by simp)
  have g (i j : Ix) := (same_ds (same_ds w j) i).eq_of_nhds
  simp [Coeff.principal,(same_rate (T:=T) w).eq_of_nhds,g]

theorem forcing_off (T : ℝ) (q : Coeff J) (h : H =ᶠ[𝓝 z] 0) (F G : Field) :
    forcing T q H F G z = 0 := by
  have g (i j : Ix) := (same_ds (same_ds h j) i).eq_of_nhds
  simp [forcing,Coeff.principal,(same_rate (T:=T) h).eq_of_nhds,g,h.eq_of_nhds,
    Coeff.cross,fun i => (same_ds h i).eq_of_nhds]

end Ricci5.Upgrade
