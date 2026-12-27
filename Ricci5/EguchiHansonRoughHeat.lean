import Ricci5.KummerRoughRows
import Ricci5.EguchiHansonFormAncient

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Rigidity for covariant heat in the uncut Eguchi–Hanson metric. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

open Wirtinger
variable {a c T : ℝ} {ha : 0<a} {f : FormField}

/-- The equation uses the symmetrized mixed covariant trace. -/
def RoughEquation (h : Mat) (c : ℝ) (w d b : Vec) : Prop :=
  ∀ i p, (d i).val p=(c:ℂ)*(b i).val p+(roughCovector h w i).val p

theorem RoughEquation.rows {h : Mat} (m : KahlerVolume h) {w d b : Vec}
    (e : RoughEquation h c w d b) : RowEquation h c w d b := by
  intro j p
  have r := congrArg (atPoint p) (raise_rough m w j)
  simp only [atPoint_apply,mul_apply,C_apply] at r
  rw [←r]
  unfold RoughEquation at e
  simp only [raise,Fin.sum_univ_two,add_apply,mul_apply,e]
  ring

structure RoughHeat (ha : 0<a) (c T : ℝ) (f : FormField) where
  ft : FormField
  fz : FormField
  fzz : FormField
  continuous : ∀ i j, ContinuousOn
    (fun q : HeatPoint => (f q.1 q.2.1 i j).val q.2.2) (pastSet T)
  glue : ∀ t≤T, ∀ z, CoordinateAgreement (f t z)
  dt : ∀ t≤T, ∀ z i, FormDeriv (fun r => f r z i) (ft t z i) (Iic T) t
  dz : ∀ t≤T, ∀ z i, FormDeriv (fun y => f t y i) (fz t z i) univ z
  dzz : ∀ t≤T, ∀ z i, FormDeriv (fun y => fz t y i) (fzz t z i) univ z
  equation : ∀ t≤T, ∀ z i, RoughEquation (inverse a ha) c (f t z i) (ft t z i) (fzz t z i)

def RoughHeat.ancient (h : RoughHeat ha c T f) : AncientForm ha c T f :=
  ⟨h.ft,h.fz,h.fzz,h.continuous,h.glue,h.dt,h.dz,h.dzz,
    fun t ht z i => (h.equation t ht z i).rows (inverse_volume ha)⟩

theorem RoughHeat.zero (h : RoughHeat ha c T f) (hc : 0≤c)
    (b : UpperBound T (height ha f)) (d : VanishingEnd T (height ha f)) :
    ∀ t≤T, ∀ z i, f t z i=0 := h.ancient.zero hc b d

def squareForm (ha : 0<a) (f : FormField) : Quantity :=
  fun t z i p => dualSquare a p (onFrame (f t z i) p)

theorem squareForm_height (ha : 0<a) (f : FormField) (t z i p) :
    squareForm ha f t z i p=2*height ha f t z i p := dual_frame_energy ha _ _

theorem RoughHeat.zero_square (h : RoughHeat ha c T f) (hc : 0≤c)
    (b : UpperBound T (squareForm ha f)) (d : VanishingEnd T (squareForm ha f)) :
    ∀ t≤T, ∀ z i p, squareForm ha f t z i p=0 := by
  have ub : UpperBound T (height ha f) := by
    obtain ⟨M,H⟩ := b
    refine ⟨M/2,?_⟩
    intro t ht z i p
    have e := H t ht z i p
    rw [squareForm_height] at e
    linarith only [e]
  have de : VanishingEnd T (height ha f) := by
    intro ε he
    obtain ⟨R,m⟩ := d (2*ε) (by positivity)
    refine ⟨R,?_⟩
    intro t ht z i p hp
    have e := m t ht z i p hp
    rw [squareForm_height] at e
    linarith only [e]
  intro t ht z i p
  unfold squareForm
  rw [h.zero hc ub de t ht z i]
  simp [dualSquare,onFrame,evaluate]

end Ricci5.Kummer.EHMaximum
