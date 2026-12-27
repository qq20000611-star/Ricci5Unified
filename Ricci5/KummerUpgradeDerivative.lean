import Ricci5.KummerUpgradePassage

/-! # One full parabolic derivative gain for a spatially differentiated equation -/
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

variable {i j : Ix}

structure System (T α : ℝ) (q : Coeff J) (z : Y) : Prop where
  positive : pos q z
  first : ∀ k j, First T α (q.A k j) z

theorem System.elliptic (a : System T α q z) : Elliptic T α q z :=
  ⟨a.positive,fun l j => (a.first l j).zero⟩

theorem principal_diff_lim (k : Fraction α) (t : 0 < T)
    (a : System T α q z) (b : Second T α F z)
    (g : ∀ᶠ y in 𝓝[slab T] z, q.principal T F y = G y)
    (r : ∀ᶠ y in 𝓝[slab T] z, Direction i G H y) (u : Local T α H z) :
    Converges right T (fun s => q.principal T (diff i F s)) (H + variation q i F) z := by
  apply ((diff_lim r (u.cont k)).add (variation_lim k a.first b i)).congr _ rfl
  filter_upwards [(shift_lim i).eventually (b.smooth.and g),joint_snd.eventually (b.smooth.and g),
    joint_snd.eventually self_mem_nhdsWithin] with y x l d
  rw [defect q x.1 l.1 t d,diff,diff,x.2,l.2]

theorem derivative (k : Fraction α) (t : 0 < T) (h : z ∈ slab T)
    (a : ∀ᶠ y in 𝓝[slab T] z, System T α q y)
    (b : ∀ᶠ y in 𝓝[slab T] z, Second T α F y)
    (g : ∀ᶠ y in 𝓝[slab T] z, q.principal T F y = G y)
    (r : ∀ᶠ y in 𝓝[slab T] z, Direction i G H y)
    (u : ∀ᶠ y in 𝓝[slab T] z, Local T α H y)
    (s : Start right T (diff i F) z) :
    Second T α (ds i F) z ∧ q.principal T (ds i F) z = H z + variation q i F z := by
  apply upgrade (q:=q) (F:=ds i F) (G:=H+variation q i F) k t h _ s
  filter_upwards [a,b,u,self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr b,
    eventually_eventually_nhdsWithin.mpr g,eventually_eventually_nhdsWithin.mpr r] with y A f v m e d w
  exact ⟨A.elliptic,f.space i,v.add (variation_local (fun l j => (A.first l j).one i) f),
    diff_smooth k e i,diff_first k f.value i,diff_space k f m i,principal_diff_lim k t A f d w v⟩

theorem derive (k : Fraction α) (t : 0 < T) (h : z ∈ slab T)
    (a : ∀ᶠ y in 𝓝[slab T] z, System T α q y)
    (b : ∀ᶠ y in 𝓝[slab T] z, Second T α F y)
    (g : ∀ᶠ y in 𝓝[slab T] z, q.principal T F y = G y)
    (r : ∀ᶠ y in 𝓝[slab T] z, First T α G y) (v : 0 < z.1) (i : Ix) :
    Second T α (ds i F) z ∧ q.principal T (ds i F) z = ds i G z + variation q i F z := by
  apply derivative k t h a b g _ (r.mono (fun _ d => d.one i)) (Start.inside v)
  exact (r.self_of_nhdsWithin h).near.mono fun _ u => spatial_direction u i

end Ricci5.Upgrade
