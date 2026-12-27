import Ricci5.KummerCylinderStationary
import Ricci5.KummerCylinderCompact

/-! # Uniform bounds on a compact cylinder by testing pairs along an ultrafilter -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {p : Ultrafilter I} {b : I → ℝ} {x₀ y₀ : I → Y}

theorem Envelope.sample (a : Envelope l T α f z)
    (q : Tendsto x₀ l (𝓝[slab T] z)) (h : Tendsto b l atTop) :
    ∀ᶠ i in l, ∀ w, degree w ≤ 2 → |tower T (f i) w (x₀ i)| ≤ b i := by
  obtain ⟨D,d,M,_,u⟩ := a
  filter_upwards [q.eventually d,u,h.eventually (eventually_ge_atTop M)]
    with i k m e w v using (m.2.sup w v _ k).trans e

theorem pair_finite (k : Fraction α) (a : Envelope l T α f z) (c : Envelope l T α f y)
    (q : Tendsto x₀ l (𝓝[slab T] z)) (r : Tendsto y₀ l (𝓝[slab T] y))
    (h : Tendsto b l atTop) :
    ∀ᶠ i in l, Pair (tower T (f i)) α (b i) (x₀ i) (y₀ i) := by
  by_cases e : y = z
  · subst y
    obtain ⟨D,d,M,_,u⟩ := a
    filter_upwards [q.eventually d,r.eventually d,u,h.eventually (eventually_ge_atTop M)]
      with i x y m e using pairs.mp (whole_mono m.2 e) _ x _ y
  let δ := min (dist y z/2) 1
  have j := dist_pos.mpr e
  have w : 0 < δ := lt_min (half_pos j) one_pos
  have m : δ < dist y z := (min_le_left _ _).trans_lt (half_lt_self j)
  have u := (r.mono_right nhdsWithin_le_nhds).dist (q.mono_right nhdsWithin_le_nhds)
  have t : Tendsto (fun i => b i*δ^(1+α)/2) l atTop :=
    (h.atTop_mul_const (by positivity : 0 < δ^(1+α))).atTop_div_const (by norm_num)
  filter_upwards [u.eventually (le_mem_nhds m),h.eventually (eventually_gt_atTop 0),
    a.sample q t,c.sample r t] with i m v x y using far k v w (min_le_right _ _) m x y

theorem compact_bound (k : Fraction α) (c : IsCompact D) (d : D ⊆ slab T)
    (a : ∀ y ∈ D, Envelope p T α f y) (h : Tendsto b p atTop) :
    ∀ᶠ i in p, Whole D (tower T (f i)) 2 α (b i) := by
  have j : ∀ᶠ i in p, ∀ u ∈ D ×ˢ D, Pair (tower T (f i)) α (b i) u.1 u.2 := by
    apply sweep (c.prod c)
    intro u w m t e
    exact pair_finite k (a _ m.1) (a _ m.2)
      (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.comp t,e.mono fun _ j => d j.1⟩)
      (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.tendsto.comp t,e.mono fun _ j => d j.2⟩) h
  exact j.mono fun _ b => pairs.mpr fun x e y l => b (x,y) ⟨e,l⟩

end Ricci5.Cylinder
