import Ricci5.KummerCenterOnto
import Ricci5.KummerRoughSite

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The point underlying a patch centre is characterized by evaluation on
arbitrary one-forms. A rough site reads only the fibre at its parameter. -/
open Matrix Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem center_site_eq {P : BackgroundScale} {δ : ℝ} {y z : Resolved} {A : SchauderPatch}
    (valid : A.valid P y δ) (hd : 0 < δ)
    (h : ∀ f g : OneForm, f z = g z → A.read P 1 f A.center = A.read P 1 g A.center) :
    z = y := by
  classical
  by_contra ne
  obtain ⟨f,hf⟩ := center_read_onto valid hd 1 (1:E)
  obtain ⟨g,hg⟩ := center_read_onto valid hd 1 (0:E)
  let F : OneForm := fun w => if w = y then f w else 0
  let G : OneForm := fun w => if w = y then g w else 0
  have eq : f y = g y := by
    have eq' := (patch_read_center_iff valid hd 1 F G).mp (h F G (by simp [F,G,ne]))
    simpa [F,G] using eq'
  have atCenter := (patch_read_center_iff valid hd 1 f g).mpr eq
  rw [hf,hg] at atCenter
  exact one_ne_zero atCenter

theorem site_read_point {Q : BackgroundScale} {g : R → Mat} {u : OneForm → R → R}
    {x : R} (s : RoughSite Q g u x) (p : s.index.domain) (hp : s.param x = p.val) :
    ∀ f h : OneForm, f (s.index.param p) = h (s.index.param p) → u f x = u h x := by
  obtain ⟨q,hq,_,test⟩ := s.data.self_of_nhds
  have eq : q = p := Subtype.ext (hq.symm.trans hp)
  subst q
  intro f h same
  funext j
  have ev : u f x ⬝ᵥ coord (coord.symm (ax j)) = u h x ⬝ᵥ coord (coord.symm (ax j)) := by
    rw [test f,test h,same]
  simpa [ax] using ev

end Ricci5.Kummer.RealGeometry

