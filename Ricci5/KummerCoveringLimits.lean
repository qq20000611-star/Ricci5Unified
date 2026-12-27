import Ricci5.KummerCoveringRing

/-! # Scalar limits for the two families of rescaled annular metrics -/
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
open Dial.Annulus
open Outside (Stem)
variable {η β : ℝ} {H : Sheet C2} {u : Stroke} {X : ℕ → C2}

abbrev Rings := ℝ × ℝ × ℝ

def family (x : Rings) := Shelter.modelAt x.1 x.2.2
def truncation (x : Rings) := capped x.2.1 x.2.2

theorem family_smooth (h : Mark.Band v) (k : 0 < flatNorm q) (η β : ℝ) :
    Sheet.Moving family (η,0,β) v q := by
  let f : Rings × Spin × C2 → (ℝ × ℝ) × Spin × C2 :=
    fun p => ((p.1.1,p.1.2.2),p.2)
  let a : Rings × Spin × C2 := ((η,0,β),v,q)
  have c : ContDiffAt ℝ ∞ f a :=
    (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.snd).prodMk contDiffAt_snd
  have j := Shelter.family h k η β
  exact ⟨j.metric.comp a (f:=f) c,j.lift.comp a (f:=f) c⟩

theorem truncation_smooth (k : 0 < flatNorm q) (v : Spin) (η β : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry truncation) ((η,0,β),v,q) :=
  (capped_smooth k v 0 β).comp (((η,0,β) : Rings),v,q)
    (f:=fun p => (p.1.2,p.2)) (contDiffAt_fst.snd.prodMk contDiffAt_snd)

variable {u₀ : Stroke} {u' : ℕ → Stroke} {s' e' b' : ℕ → ℝ} {M' : ℕ → Form Room}

theorem shell_limit (k : 0 < flatNorm q)
    (l₁ : Tendsto u' p (𝓝 u₀)) (l₂ : Tendsto X p (𝓝 q)) (l₃ : Tendsto b' p (𝓝 β)) :
    Tendsto (fun i => shellRadius (b' i) ((u' i).value,X i)) p
      (𝓝 (shellRadius β (u₀.value,q))) :=
  (shell_smooth (b:=β) k u₀.value).continuousAt.tendsto.comp
    (l₃.prodMk_nhds (l₁.fst_nhds.prodMk_nhds l₂))

theorem narrow_price (h : Mark.Band u₀.value) (k : 0 < flatNorm q)
    (l₁ : Tendsto u' p (𝓝 u₀)) (l₂ : Tendsto X p (𝓝 q)) (l₃ : Tendsto b' p (𝓝 β))
    (l₄ : Tendsto e' p (𝓝 η)) (l₅ : Tendsto s' p (𝓝 0)) (l₆ : Tendsto M' p (𝓝 0)) :
    Tendsto (fun i => price (Shelter.modelAt (e' i) (b' i))
      (capped (s' i) (b' i)) (u' i) (X i) (M' i)) p
      (𝓝 (price (Shelter.modelAt η β) (shellRadius β) u₀ q 0)) := by
  have m := price_tendsto (W:=truncation) (J:=family) (θ:=fun i => (e' i,s' i,b' i)) (u:=u₀)
    (family_smooth h k η β) (Shelter.valid h k η β) (truncation_smooth k _ _ _)
    (l₄.prodMk_nhds (l₅.prodMk_nhds l₃)) l₁ l₂ l₆
  rw [←capped_zero β]
  exact m

theorem wide_price (k : 0 < flatNorm q)
    (l₁ : Tendsto u' p (𝓝 u₀)) (l₂ : Tendsto X p (𝓝 q))
    (l₃ : Tendsto b' p (𝓝 0)) (l₅ : Tendsto s' p (𝓝 s)) (l₆ : Tendsto M' p (𝓝 0)) :
    Tendsto (fun i => price (Bearing.sheet (s' i) (b' i))
      (capped (s' i) (b' i)) (u' i) (X i) (M' i)) p
      (𝓝 (price (Bearing.sheet s 0) (capped s 0) u₀ q 0)) := by
  have m : (Bearing.sheet s 0).Sound u₀.value q := by
    rw [Bearing.at_zero]
    exact Shelter.plain_sound _ _
  have g := price_tendsto (a:=(s,0)) (x:=q) (U':=u') (X':=X) (M':=M') (W:=fun y : ℝ × ℝ => capped y.1 y.2)
    (J:=fun y : ℝ × ℝ => Bearing.sheet y.1 y.2) (θ:=fun i => (s' i,b' i)) (u:=u₀)
    (Bearing.family k s 0 u₀.value) m (capped_smooth k u₀.value s 0)
    (l₅.prodMk_nhds l₃) l₁ l₂ l₆
  exact g

end Ricci5.Covering
