import Ricci5.KummerCompensateSum
import Ricci5.KummerCompensateMultiply

/-! # Gain for any combination whose rough sources cancel -/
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

theorem Defect.close (a : Defect T α q i f F G H z)
    (e : ∀ᶠ y in 𝓝[slab T] z, G y = A y)
    (w : ∀ᶠ y in 𝓝[slab T] z, Direction i A L y) (u : Local T α L z)
    (k : Fraction α) : Approx right T q f F (L+H) z := by
  refine ⟨a.smooth,a.value,a.space,?_⟩
  apply ((diff_lim w (u.cont k)).add a.equation).congr _ rfl
  filter_upwards [(shift_lim i).eventually e,joint_snd.eventually e] with y x h
  simp only [Pi.sub_apply,diff,x,h,add_sub_cancel]

theorem recover (m : z ∈ slab T) (k : Fraction α) (p : 0 < T)
    (a : ∀ᶠ y in 𝓝[slab T] z, Defect T α q i f F G H y)
    (e : ∀ᶠ y in 𝓝[slab T] z, G y = A y)
    (w : ∀ᶠ y in 𝓝[slab T] z, Direction i A L y)
    (u : ∀ᶠ y in 𝓝[slab T] z, Local T α L y)
    (r : ∀ᶠ y in 𝓝[slab T] z, Elliptic T α q y) (v : 0 < z.1) :
    Second T α F z ∧ q.principal T F z = L z + H z := by
  apply upgrade (l:=right) (q:=q) (F:=F) (G:=L+H) (f:=f) k p m _ (Start.inside v)
  filter_upwards [a,eventually_eventually_nhdsWithin.mpr e,eventually_eventually_nhdsWithin.mpr w,
    u,r] with y b c d l t
  exact ⟨t,b.first,l.add b.rest,b.close c d l k⟩

theorem recover_first (m : z ∈ slab T) (k : Fraction α) (p : 0 < T)
    (a : ∀ᶠ y in 𝓝[slab T] z, Defect T α q i f F G H y)
    (e : ∀ᶠ y in 𝓝[slab T] z, G y = A y)
    (u : ∀ᶠ y in 𝓝[slab T] z, First T α A y)
    (r : ∀ᶠ y in 𝓝[slab T] z, Elliptic T α q y) (v : 0 < z.1) :
    Second T α F z ∧ q.principal T F z = ds i A z + H z :=
  recover m k p a e ((u.self_of_nhdsWithin m).near.mono fun _ d => spatial_direction d i)
    (u.mono fun _ b => b.one i) r v

end Ricci5.Compensate
