import Ricci5.KummerCompensateRecover

/-! # A differentiated equation without differentiating the top phase jets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Compensate

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {I : Type*} [Fintype I] {A ξ : I → Field}

def liftD (i : Ix) (A ξ : I → Field) (F : Field) : Field :=
  fun y => ds i F y + ∑ d, A d y * ds i (ξ d) y

def liftP (T : ℝ) (q : Coeff J) (A ξ : I → Field) (F : Field) : Field :=
  fun y => q.principal T F y + ∑ d, A d y * q.principal T (ξ d) y

def fluctuation (T : ℝ) (q : Coeff J) (i : Ix) (A ξ : I → Field) (F : Field) : Field :=
  fun y => variation q i F y + ∑ d, correction T q i (A d) (ds i (ξ d))
    (q.principal T (ξ d)) (variation q i (ξ d)) y

def probe (i : Ix) (A ξ : I → Field) (F : Field) : ℝ → Field :=
  fun s y => diff i F s y + ∑ d, A d y * diff i (ξ d) s y

theorem compensated (k : Fraction α) (p : 0 < T) (m : z ∈ slab T) (v : 0 < z.1)
    (a : ∀ᶠ y in 𝓝[slab T] z, System T α q y)
    (h : ∀ᶠ y in 𝓝[slab T] z, Second T α F y)
    (u : ∀ d, ∀ᶠ y in 𝓝[slab T] z, Second T α (A d) y)
    (b : ∀ d, ∀ᶠ y in 𝓝[slab T] z, Second T α (ξ d) y)
    (e : ∀ᶠ y in 𝓝[slab T] z, liftP T q A ξ F y = G y)
    (c : ∀ᶠ y in 𝓝[slab T] z, First T α G y) (i : Ix) :
    Second T α (liftD i A ξ F) z ∧
    q.principal T (liftD i A ξ F) z = ds i G z + fluctuation T q i A ξ F z := by
  apply recover_first (f:=probe i A ξ F) m k p _ e c (a.mono fun _ w => w.elliptic) v
  filter_upwards [self_mem_nhdsWithin,a,eventually_eventually_nhdsWithin.mpr h,
    eventually_all.mpr u,eventually_all.mpr (fun d => eventually_eventually_nhdsWithin.mpr (b d))]
    with y s l t r j
  have w d := (differentiating s k p l (j d) i).mul (r d) l.elliptic p k s
  exact (differentiating s k p l t i).add (Defect.total w p s) p s

end Ricci5.Compensate
