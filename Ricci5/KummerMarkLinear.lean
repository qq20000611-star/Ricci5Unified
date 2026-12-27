import Ricci5.KummerMarkDeck

/-! # The marked shifts are one-forms on period space -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

def coverMap (b : ℝ) (x : C2) : Spin →L[ℝ] C2 :=
  Kummer.Residual.bundle (fun u => ALE.coverShift b u x)
    (by
      intro u w
      apply Prod.ext <;>
        simp [ALE.coverShift,ALE.coverVector,ALE.twist,ALE.slant] <;> ring)
    (by
      intro r w
      apply Prod.ext <;>
        simp [ALE.coverShift,ALE.coverVector,ALE.twist,ALE.slant,Complex.real_smul] <;> ring)

def innerMap (d : Bool) (b : ℝ) (x : C2) : Spin →L[ℝ] C2 :=
  Kummer.Residual.bundle (fun u => ALE.affineField d b u x)
    (by
      intro u w
      cases d <;> apply Prod.ext <;>
        simp [ALE.affineField,ALE.fibreVector,ALE.twist,ALE.signedSlant,ALE.slant] <;> ring)
    (by
      intro r w
      cases d <;> apply Prod.ext <;>
        simp [ALE.affineField,ALE.fibreVector,ALE.twist,ALE.signedSlant,ALE.slant,Complex.real_smul] <;> ring)

theorem cover_add (b : ℝ) (u w : Spin) (x : C2) :
    ALE.coverShift b (u+w) x = ALE.coverShift b u x + ALE.coverShift b w x :=
  map_add (coverMap b x) u w
theorem cover_smul (b r : ℝ) (w : Spin) (x : C2) :
    ALE.coverShift b (r • w) x = r • ALE.coverShift b w x := map_smul (coverMap b x) r w

def outer (v : Spin) (x : C2) : Spin →L[ℝ] C2 :=
  Kummer.Residual.bundle (fun w => generator v w x)
    (by intro a b; rw [generator,generator,generator,arm,arm,arm,map_add,spin_add,
        cover_add,map_add]; abel)
    (by intro r a; rw [generator,generator,arm,arm,map_smul,spin_smul,cover_smul,map_smul,smul_sub])

def innerMap' (d : Bool) (v : Spin) (x : C2) : Spin →L[ℝ] C2 :=
  Kummer.Residual.bundle (fun w => innerField d v w x)
    (by
      intro a b
      unfold innerField
      rw [spin_add,show ∀ a b, ALE.affineField d (magnitude v) (a+b) x =
        ALE.affineField d (magnitude v) a x + ALE.affineField d (magnitude v) b x from
          map_add (innerMap d (magnitude v) x)]
      abel)
    (by
      intro r a
      unfold innerField
      rw [spin_smul,show ∀ r : ℝ, ∀ a, ALE.affineField d (magnitude v) (r • a) x =
        r • ALE.affineField d (magnitude v) a x from map_smul (innerMap d (magnitude v) x),smul_neg])

end Ricci5.Mark
