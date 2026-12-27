import Ricci5.KummerShellCapRead
import Ricci5.KummerShellCapBounds
import Ricci5.KummerInnerSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The remaining shell case. The affine side is chosen by the solution
chart at the first endpoint. The whole construction is independent of
the one-form. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine Annular

theorem shell_cap_transitions {ν δ s D : ℝ}
    (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s) (hD : 0 < D) :
    ∃ θ H : ℝ, 0 < θ ∧ 0 < H ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      (∀ y, (p y).valid P y δ) → ∀ {b : Tip} {i : Bool} {r : ℝ} {a : C2} {h : ℝ},
      0 < h → h ≤ 1 → Admissible P h (.shell b i r a) →
      ∀ j, ∀ x ∈ closedBall (0:E) h, ∀ z ∈ closedBall (0:E) h, ‖x-z‖ < θ*h →
        InnerTest P p D (.shell b i r a) x → ReadsPair P p ν s H (.shell b i r a) h j x z := by
  obtain ⟨θ,H,ht,hH,bound⟩ := shell_cap_bounds hd hD hs (show 0 < ν+2 by positivity)
  refine ⟨θ,H,ht,hH,?_⟩
  intro P p valid b i r a h hh one ad j x hx z hz close inner
  obtain ⟨limit,y,base,cap⟩ := inner
  have good := valid y
  cases e : p y with
  | cone => rw [e] at cap; exact cap.elim
  | flat => rw [e] at cap; exact cap.elim
  | cap c k q =>
    rw [e] at good
    obtain ⟨tip,nz,center⟩ := shell_cap_site ad hx base good.1
    subst c
    let t := r/P.a
    let X := t • location a x
    let Z := t • location a z
    let v := coord (encodeFlat k X)
    let w := coord (encodeFlat k Z)
    have vq : v = coord q := congrArg coord center
    have vc : v = (p y).center := by rw [e]; exact vq
    have small : ‖v‖ ≤ δ⁻¹ := by rw [vq]; exact good.2.1
    obtain ⟨_,_,low,high⟩ := ad.2.2.2 x hx
    obtain ⟨nz',mem,nL,diff,move⟩ := bound hh one ((one_le_div P.ha).mpr ad.1)
      ((div_le_iff₀ P.ha).mpr limit) k j a x z close low high nz small
    refine ⟨y,v,w,t^(ν+2) • encodeRow k j X,t^(ν+2) • encodeRow k j Z,?_,?_,nL,diff,move,?_⟩
    · rw [vc]; exact mem_closedBall_self hs.le
    · rw [← vc]; exact mem
    · intro u
      rw [rowWeight,one_mul,one_mul,e]
      exact ⟨shell_cap_read ad hx nz (ν+2) u j q,shell_cap_read ad hz nz' (ν+2) u j q⟩

end Ricci5.Kummer.RealGeometry
