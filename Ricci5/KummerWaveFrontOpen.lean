import Ricci5.KummerWaveFrontPass

/-! # A solution on the full open time interval with prescribed period and source -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.WaveFront

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {n : ℕ} {δ s : ℝ} {e : 0 ≤ c+1}

def Controlled (L : Setup) (e : 0 ≤ c+1) (l s K : ℝ) (X : Setup.Triple) (F : Tensor) :=
  ∀ a : Stage L, a.l = l → a.H = X → a.size ≤ s →
    (CapLens.scope e a).data (TestZone.erase fits a.path F) K

theorem solve (q : Prepared L l) (i : Convey.Inverse L n e s δ)
    (b : l < s) (m : 0 < M) (h : X ∈ L.ball l) (f : ProductAtlas.Symmetric F)
    (d : Controlled L e l s (M*δ) X F) :
    ∃ U ∈ states L c l M, Matches L l X F U (duration L) := by
  have w : ∀ᶠ T in 𝓝[<] (duration L), ∃ U ∈ Pond.supply L c l M T, Matches L l X F U T := by
    filter_upwards [q.phase b h] with T g
    obtain ⟨a,k,y,x,r⟩ := g
    obtain ⟨u,W,z,p⟩ := i a r _ M (TestZone.symmetric fits a.valid.ready f) m (d a k x r)
    rw [←k,←y,←x]
    exact ⟨Pond.trim L W,Pond.add_trim z.symmetric p,reply z⟩
  obtain ⟨v,U,j,p,g,k,r⟩ := (q.tight c M).choose
    (P:=fun T U => Matches L l X F U T) w
  exact ⟨U,j,pass q h g k r⟩

end Ricci5.WaveFront
