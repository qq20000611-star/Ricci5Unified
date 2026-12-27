import Ricci5.KummerCascadeData
import Ricci5.KummerMainInputPhase
import Ricci5.KummerMainRawProjection

/-! # The common phase correction at every tip, with its reflection symmetry -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cascade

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
open WaveFront (left right Matches late)
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {B δ s C : ℝ} {n : ℕ} {e : 0 ≤ c+1}
open Kummer.Terminal
variable {N : Box L c l M B → Tensor} {j₀ : Box L c l M B} {u : Point} {b : Tip}

def correction (L : Setup) (l : ℝ) (X : Setup.Triple) (U F : Tensor) (b : Tip)
    (t : ℝ) (y : Circle) :=
  TestZone.read patch (raw L l X) F b t y + feedback L l X U b t y

def project (L : Setup) (l : ℝ) (X : Setup.Triple) (U F : Tensor) (i : Fin 3) (u : Point) :=
  Assembly.diffusion L.slab 0 u (L.field l X) i +
    correction L l X U F 0 (u.1-L.b) (Circle.exp u.2) i

def force (N : Box L c l M B → Tensor) (j : Box L c l M B) :=
  project L l (phase j) (state j) (N j)

omit [FlatShape] in
theorem start (m : u ∈ L.domain) : u.1-L.b ∈ Ico 0 (duration L) :=
  ⟨sub_nonneg.mpr m.1,sub_lt_sub_right m.2 _⟩

theorem correction_eq (m : t ∈ Icc 0 a.T) (U F : Tensor) (b : Tip) (y : Circle) :
    correction L a.l a.H U F b t y =
      TestZone.read patch a.path F b t y + CapRead.moment a.path a.T patch U b t y := by
  rw [correction,MomentFlow.feedback_eq m]
  simp only [TestZone.read,MomentFlow.path m]

theorem covariance (q : Prepared L l) (s : X ∈ L.ball l)
    (k : ProductAtlas.Symmetric U) (h : ProductAtlas.Symmetric F)
    (m : t ∈ Ico 0 (duration L)) (g : G) (b : Tip) (y : Circle) :
    correction L l X U F (g.toAdd.1 + b) t (mirror g y) = correction L l X U F b t y := by
  obtain ⟨a,r,j,z⟩ := MomentFlow.selected q s m.2
  have d : t ∈ Icc 0 a.T := ⟨m.1,z.le⟩
  rw [←r,←j,correction_eq d,correction_eq d,←CapRead.covariance fits a.valid.ready.toThin,
    k g]
  have e := congrFun (congrFun (congrFun (TestZone.reads_action fits a.valid.ready g F) b) t) y
  rw [h g] at e
  exact congrArg (· + _) e.symm

theorem common (q : Prepared L l) (s : X ∈ L.ball l) (k : ProductAtlas.Symmetric U)
    (h : ProductAtlas.Symmetric F) (m : t ∈ Ico 0 (duration L)) (b : Tip) (y : Circle) :
    correction L l X U F b t y = correction L l X U F 0 t y := by
  simpa [mirror] using covariance q s k h m (Multiplicative.ofAdd (b,0)) 0 y

theorem reflect (q : Prepared L l) (s : X ∈ L.ball l) (k : ProductAtlas.Symmetric U)
    (h : ProductAtlas.Symmetric F) (m : t ∈ Ico 0 (duration L)) (y : Circle) :
    correction L l X U F 0 t y⁻¹ = correction L l X U F 0 t y := by
  simpa [mirror] using covariance q s k h m (Multiplicative.ofAdd (0,1)) 0 y

end Ricci5.Cascade
