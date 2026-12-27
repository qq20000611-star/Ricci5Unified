import Ricci5.KummerBootstrapSmooth

/-! # Keeping a rough differentiated source in exact difference form -/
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

variable {f g : ℝ → Field} {A B' L : Field}

/-- A sequence with a differentiated defect.  The fields with only Hölder
regularity occur inside the forward difference of G. -/
structure Defect (T α : ℝ) (q : Coeff J) (i : Ix) (f : ℝ → Field)
    (F G H : Field) (z : Y) : Prop where
  first : First T α F z
  rough : Local T α G z
  rest : Local T α H z
  smooth : ∀ᶠ p in joint right T z,
    Smooth T (f p.1) p.2 ∧ ContinuousWithinAt (f p.1) (slab T) p.2
  value : Converges right T f F z
  space : ∀ j, Converges right T (fun s => ds j (f s)) (ds j F) z
  equation : Converges right T (fun s => q.principal T (f s) - diff i G s) H z

theorem principal_local (a : Elliptic T α q z) (b : Second T α F z) :
    Local T α (q.principal T F) z :=
  b.time.sub (Local.total fun i => Local.total fun j =>
    (a.2 i j).mul ((b.space j).one i))

theorem cross_local (a : Elliptic T α q z) (b : First T α F z) (i : Ix) :
    Local T α (q.cross F i) z :=
  Local.total fun j => ((a.2 i j).add (a.2 j i)).mul (b.one j)

theorem differentiating (m : z ∈ slab T) (k : Fraction α) (p : 0 < T)
    (a : System T α q z) (b : ∀ᶠ y in 𝓝[slab T] z, Second T α F y) (i : Ix) :
    Defect T α q i (diff i F) (ds i F) (q.principal T F) (variation q i F) z := by
  have u := b.self_of_nhdsWithin m
  refine ⟨u.space i,principal_local a.elliptic u,variation_local (fun j l => (a.first j l).one i) u,
    diff_smooth k b i,diff_first k u.value i,diff_space k u m i,?_⟩
  apply (variation_lim k a.first u i).congr _ rfl
  filter_upwards [(shift_lim i).eventually u.smooth,joint_snd.eventually u.smooth,
    joint_snd.eventually self_mem_nhdsWithin] with y l e j
  rw [Pi.sub_apply,defect q l e p j,add_sub_cancel_left]

end Ricci5.Compensate
