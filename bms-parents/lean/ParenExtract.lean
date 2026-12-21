import ParenPortableSupply
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Crown.takeOld (c : Crown P j m u) (aj : a<j) :
    (P.capAt j m u).take a=P.take a :=
  take_same _ (by rw [c.n];omega) (Nat.le_trans (Nat.le_of_lt aj) c.le)
    (fun _ hy => c.prior (by omega))

theorem Route.endCap (w : Route P m t u) : Crown P P.n m u :=
  w.ground.crown w.last w.length

theorem Route.uncap (w : Route P m t u) (ua : u≤a) (an : a<P.n)
    (v : Chart (P.capAt P.n m u) V a k f) (mv : V.Marked) :
    ∃ Q, Stretch P Q m t u k a f ∧ Q.capAt (P.n+k) m (f u)=V ∧ V.drop=Q.drop := by
  have c := w.endCap
  obtain ⟨Q,q,bg⟩ := v.freshWith (c.takeOld an) (Nat.le_of_lt an)
  have z : Stretch P Q m t u k a f :=
    ⟨w,ua,by omega,q,q.marked w.mp (by rw [←bg];exact mv.take _)⟩
  have g := z.crown w.last w.length an
  have vn := v.len.trans (by rw [c.n] : (P.capAt P.n m u).n+k=P.n+k)
  have n := q.len
  have old : ∀ ⦃i⦄, i<V.n → ∀ r, V.p i r=Q.p i r :=
    fun {_} hi r => v.past q bg hi (Nat.le_of_eq c.n) (fun {_} hl => c.prior (by rw [c.n] at hl;exact hl)) r
  refine ⟨Q,z,Table.ext (g.n.trans vn.symm) ?_,?_⟩
  · intro i _ hi r hr _
    rw [g.n] at hi
    rcases Nat.eq_or_lt_of_le hi with h|h
    · subst i
      rw [v.outside an (Nat.le_of_eq c.n.symm) hr]
      rcases Nat.lt_trichotomy r m with l|l|l
      · rw [g.beforeRow l,c.beforeRow l,q.outside an (Nat.le_refl _) hr]
      · rw [l,g.hit,c.hit]
      rw [g.above l,c.above l,v.zero]
    rw [g.prior h,old (by omega : i<V.n)]
  rw [drop,drop,←show V.n=Q.n by omega]
  exact take_same _ (by omega) (by omega) (fun _ hi => old (by omega))

theorem Piece.extract [R : Rank h] (w : Piece P m t u i P.n d y z s)
    (ua : u≤a) (ai : a<i) (v : Chart (P.capAt P.n m u) V a k f) (mv : V.Marked) :
    ∃ Z, Rebase (P.actualTree m t u d z s) Z (P.n-1) (P.n-1+k) f ∧
      Pre V.drop Z ∧ Z.Marked ∧ Z ≼ʳ V := by
  have an := Nat.lt_trans ai w.lt
  obtain ⟨Q,q,e,dr⟩ := w.uncap ua an v mv
  obtain ⟨Z,b,l,mz⟩ := q.fresh w.rawBallot
  have en : Entrant P Q (P.actualTree m t u d z s) Z m t u k a f := ⟨q,w.trunk,b,l,mz⟩
  refine ⟨Z,b,by rw [dr];exact en.drop,mz,?_⟩
  rw [←e]
  exact .of_terms (fun n _ => w.under w.last (Nat.le_refl _) (.inr rfl)
    (fun _ => ai) (Nat.lt_trans ai w.arm.gt) n en)

end BM.Table
