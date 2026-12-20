import BMHeadLast
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Head.slide (w : Head X P G d) (lx : Slide X U u k m)
    (lp : Slide P V u k m) (safe : Safe G.root G.top m u)
    (same : ∀ ⦃i r⦄, Safe (G.root+k) G.top r i → U.p i r = V.p i r)
    (mu : U.Marked) (mv : V.Marked) :
    ∃ A, Head U V A d ∧ A.root = G.root+k ∧ A.top = G.top := by
  have hu := safe.le
  have gr := w.live.lt
  have hu' : u < G.n := Nat.lt_of_le_of_lt hu w.live.lt
  have hm : u = G.root → m ≤ G.top := safe.limit lx.pos
  have h1 := w.left
  have h2 := w.endX
  have h3 := w.len
  have hi : u < X.n := by omega
  obtain ⟨A,g,old⟩ := lx.lift hu (Nat.le_of_lt h1) (Nat.le_of_lt gr) w.common.symm
  have ma := g.shared_mark lx hu old (by omega) w.mg mu
  have ea := g.root w.live hu'
  rw [move_ge hu] at ea
  have ta := g.top hu'
  have wa := g.width w.live hu
  have na : A.n = G.n+k := g.len
  have atA : (A.take A.root).n = G.root+k := by rw [take_n,ea,na];omega
  have atV : V.n = G.root+k := by rw [lp.len,h3]
  have comp : SameLow (A.take A.root) V A.top := by
    refine ⟨⟨atA.trans atV.symm,?_⟩,?_⟩
    · intro i h r
      rw [atA] at h
      rw [A.take_p (by omega : i ≤ A.root),common_initial old (Nat.le_of_lt h),
        same (.inl h)]
    intro r h
    rw [ta] at h
    rw [atA,atV,A.take_p (by omega : G.root+k ≤ A.root),
      common_initial old (Nat.le_refl _),same (.of_le (Nat.le_refl _) h)]
  have first : HeadSupply V A := by
    obtain ⟨Y,Z,t,f,my,ofr,mask,b,v⟩ := w.data
    refine ⟨mv,ma,g.live w.live hu',atV.trans ea.symm,comp,Y,Z,t,move u k ∘ f,my,?_,?_,?_,?_⟩
    · rw [ta];exact ofr
    · rw [ta];exact mask.slide lp (by rw [h3];exact safe)
    · rw [ea];exact b.slide g hu
    rw [ea,ta]
    exact v.slide (g.cut hu (Nat.le_of_lt gr)) (by rw [w.prefix];exact safe)
  have p := g.pump w.live hu hm d
  refine ⟨A,⟨first,mu,w.nonzero,by rw [ea,wa,lx.len];omega,?_,?_,?_⟩,ea,ta⟩
  · intro i eh r
    apply lx.past p hu _ (by rw [w.live.pump_n];omega) (fun _ h => w.orig h) eh
    rw [take_same (P := A.pump d) (Q := A) (G.root+k)
      (by rw [(g.live w.live hu').pump_n,g.len];omega)
      (by rw [g.len];omega) (fun i _ => pump_old (by rw [g.len];omega : i < A.n) d)]
    exact old.symm
  · intro r hr
    rw [ta] at hr
    rw [lx.len,lx.copy hi (Nat.le_refl _),p.copy hi (by rw [w.live.pump_n];omega),
      w.terminal hr]
  intro r hr
  rw [ta] at hr
  rw [lx.len,lp.len,lx.copy hi (Nat.le_refl _),w.upper hr,
    lp.row (by omega : u ≤ P.n) (Nat.le_refl _) (by
      intro he;exact Nat.le_trans (hm (by omega)) hr)]

end BM.Table
