import Ricci5.KummerMatchFlowFrozen

/-! # Transport of the exact frozen heat operator, including the reference inverse -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MatchFlow

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Residual (lich)

omit [FlatShape] in
theorem decode_sub (h k : Fibre) : decode (h-k) = decode h - decode k := by
  have j : build (h-k) = build h - build k := by
    apply Spatial.ext
    intro a
    apply Spatial.ext
    intro b
    simp only [sub_apply,build_unit,Pi.sub_apply]
  rw [decode,j]
  rfl

omit [FlatShape] in
theorem laplace {G : Jet Room} {B : Sharp Room} (v : ∀ j, Smooth T (V j) z)
    (w : ∀ j, Smooth T (W j) z) (d : (ProductAtlas.sq (live W z)).PosDef)
    (g : sample W z = G) (h : G.Metric B) (x y : Room) :
    decode (diffused (layer W z) (raise W z) (layer V z)) x y =
      lich frame G B (sample V z) x y := by
  have b := Canvas.carries w
  rw [g] at b
  rw [Canvas.decode_apply,value_lap (layer_sym v)]
  rw [Relabel.transport b (layer_metric w d) h frame (Spatial.standard 5) (Canvas.carries v)]
  change lich _ _ _ _ (eu.symm (eu (tangent x))) (eu.symm (eu (tangent y))) = _
  rw [eu.symm_apply_apply,eu.symm_apply_apply]

theorem flow (k : Fraction α) (d : 0 < T) (l : z ∈ slab T)
    (m : z.2 ∈ BaseMetric.domain patch A) (a : Mark.Band u.value)
    (e : Canvas.Ready T (plate patch A.index) u V z)
    (q : heat T V (layer (frozen A u.value)) (raise (frozen A u.value)) z =
      output (plate patch A.index) u V z) (x y : Room) :
    let G := (plate patch A.index).input u (lateral z.2)
    decode (timeRate T V z) x y + G.flow frame (sample V z) x y = 0 := by
  have b := (Frozen.admissible fits a k d).point A z m.1 l
  have j := congrArg (fun h => decode h x y) q
  simp only [ProductAtlas.heat,decode_sub,sub_apply,e.value,Input.source_eq] at j
  rw [laplace (W:=frozen A u.value) e.smooth b.1 b.2.1 (fixed m a) e.valid.frozen] at j
  rw [show (plate patch A.index).lock u (lateral z.2) =
    ((plate patch A.index).input u (lateral z.2)).fixed from rfl] at j
  dsimp only
  linarith only [j]

end Ricci5.MatchFlow
