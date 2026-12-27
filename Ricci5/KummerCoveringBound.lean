import Ricci5.KummerCoveringWideLimit
import Ricci5.KummerCoveringNarrowLimit
import Ricci5.KummerCoveringCoreLimit
import Ricci5.KummerCoveringEpoch
import Ricci5.KummerCoveringWindow

/-! # Uniform scalar curvature bound along the repaired solution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

theorem annulus_limit (m : L.p.m = 1000) (w : Run L order p) (W : ∀ i, Probe (w.index i)) :
    ∀ᶠ i in p, satisfied (.inl (W i)) (w.state i) := by
  obtain ⟨z,d,o⟩ := Flux.select (B:=w.index) p (fun i => .inl (W i))
  rcases Spoke.divide p W with g|a
  · exact narrow_limit w W d o g
  obtain ⟨r,b,h⟩ := Spoke.Wide.radius p W
  rcases Spoke.positions d h b.1 with k|k
  · filter_upwards [o.eventually k] with i e
    have q : Dial.Annulus.place (W i) (center (.inl (W i))) = (W i).x :=
      congrArg Prod.snd (Flux.reconstruct (.inl (W i)))
    change (project (Dial.Annulus.place (W i) (center (.inl (W i))))).1 ∈ Kummer.exterior patch at e
    rw [q] at e
    exact outside _ _ _ (W i).valid.regular e
  exact wide_limit m w W d o a h b.1 k

theorem limits (m : L.p.m = 1000) (w : Run L order p) (A : ∀ i, RingAt (w.index i)) :
    ∀ᶠ i in p, satisfied (A i) (w.state i) := by
  rcases Optics.alternatives p A with ⟨P,h⟩|⟨Q,h⟩
  · filter_upwards [h,annulus_limit m w P] with i j k
    rwa [←j]
  filter_upwards [h,core_limit w Q] with i j k
  rwa [←j]

theorem uniform (m : L.p.m = 1000) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ a : Stage L, a.l = l → a.size ≤ 2*l → Uniform a := by
  apply Safety.eventually_small
  intro p u g f
  unfold Uniform at f
  push Not at f
  choose B _e b V k q n using f
  have a : Tendsto (fun i => (B i).size) p (𝓝 0) := by
    have j := (g.mono_right nhdsWithin_le_nhds).const_mul 2
    rw [mul_zero] at j
    exact squeeze_zero (fun i => add_nonneg (B i).small.le (B i).positive.le) b j
  let w : Run L order p := ⟨by norm_num [order],by rw [m]; norm_num [order],B,V,a,k⟩
  obtain ⟨i,h⟩ := (limits m w q).exists
  exact n i h

open Epoch (stop)

theorem small (L : Setup) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ s₀ : Solution L l,
      Estimate s₀ (potential s₀) 1 (heightBound l) := by
  by_cases h : L.p.m = 1000
  · filter_upwards [uniform h] with l u s₀ using estimate s₀ u
  filter_upwards with l s₀
  exact (h (by rw [s₀.parameters]; rfl)).elim

theorem bounded (L : Setup) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ s₀ : Solution L l, Identified s₀ →
      ∀ C : ℝ, 0 < C → Energy s₀ C →
        ∀ t ∈ Ioo 0 (stop L), ∃ M, World.Bounded (Weld.atlas s₀).atlas t M := by
  filter_upwards [small L] with l h s₀ j C e f t m using (h s₀).bound j e f m

end Ricci5.Covering
