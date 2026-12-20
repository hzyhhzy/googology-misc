import RiseOut
/-! Every compressed recursive block can replace its initial chain
in any permitted context, preserving ordinary legality and rank. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


theorem identity (w : Detached P a d x) (hd : d ≤ h) : Frame P P a x x := by
  have l := loosen w (Nat.le_refl _) w.base hd
  refine ⟨w.base,w.base,w.le,w.le,rfl,fun _ => rfl,?_⟩
  intro i hi hi' r hr
  by_cases f : P.p (x+i) r ≤ x
  · exact .fixed (l.safe (by omega) hi' hr f)
  exact .inr ⟨P.p (x+i) r-x,by omega,by omega,by omega⟩

theorem Work.form [R : Rank h] (w : Work P a m s p S T) :
    ∃ Q, Frame P Q a (a+S.span) (a+S.width s p-1) ∧
      P ≈ʳ Q ∧ Q.Ordinary ∧ Out Q a s p S T := by
  induction S generalizing P a s p T with
  | tip d b =>
    refine ⟨P,?_,.refl _,w.ord,.tip w.toRaw s p⟩
    rw [show a+(Spine.tip d b).width s p-1 = a+(Spine.tip d b).span by
      rw [Spine.tip_width,Spine.span];omega]
    exact identity w.post w.legal.depth_le
  | more d b S ih =>
    by_cases e : branch s p b
    · obtain ⟨X,f₀,r₀,u⟩ := w.fork e
      obtain ⟨Y,f₁,r₁,o₁,l⟩ := ih u
      obtain ⟨g,hd,v'⟩ := w.right e (f₀.trans f₁) o₁
      have hw := S.wide (s+b) b
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a+S.width (s+b) b)] at g hd v'
      obtain ⟨Q,f₂,r₂,o₂,r⟩ := ih v'
      have gj := via f₂ g.flip.detached (by omega)
      have eq := Spine.two (d := d) e S
      have eq' : a+(Spine.more d b S).width s p-1 = a+S.width (s+b) b+S.width (s+b) b-1 := by omega
      refine ⟨Q,by rw [eq'];exact g.trans gj,(r₀.trans r₁).trans r₂,o₂,(Out.fork e).mpr ⟨?_,?_,r⟩⟩
      · exact l.fixed (by have := r.le;omega)
          (fun _ hi => common_initial f₂.common.symm (by omega))
      intro j hj
      rw [←common_initial f₂.common (Nat.le_refl _),hd hj]
    obtain ⟨X,f₀,t,r₀,u⟩ := w.erase e
    obtain ⟨Q,f₁,r₁,o₁,v⟩ := ih u
    refine ⟨Q,?_,r₀.trans r₁,o₁,(Out.stay e).mpr v⟩
    rw [Spine.one e]
    exact (frame f₀ t w.legal.depth_le).trans f₁

end BM.Table.Rise
