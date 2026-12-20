import BMQFit
/-! The two reference updates with their exact cut positions. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}



structure Edit (P Q X Z C G : Table h) (d a s p q : Nat) : Prop extends Pivot P X C G d where
  via : Fall X Z
  z : Stage Z C G d
  result : Q.Ordinary
  fresh : Pre (Z.quotient G d) Q
  slot : Slot P Q a s p q
  kind : (G.top = 1 ∧ a = G.root-1 ∧ s = h ∧ p = G.root-1 + d*G.w ∧ q = a ∧ Z = X) ∨
    (1 < G.top ∧ a = G.root ∧ s = G.top ∧ p = P.retain X Z G d ∧ q = (Z.quotient G d).n ∧
      Reference P X Z C G d)

theorem Stripped.edit (w : Stripped P Q X C G d) :
    Edit P Q X X C G d (G.root-1) h (G.root-1+d*G.w) (G.root-1) :=
  ⟨w.toPivot,.refl _,w.toStage,w.result,w.fresh,w.slot,.inl ⟨w.one,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Reference.edit (w : Reference P X Z C G d) {e : Nat → Nat} (book : Book P e f) :
    Edit P (P.edited X Z G d) X Z C G d G.root G.top (P.retain X Z G d)
      (Z.quotient G d).n := by
  have r := w.authorized book
  exact ⟨w.toPivot,w.via,w.z,r.ordinaryQ,r.fresh,r.slot,.inr ⟨w.highRow,rfl,rfl,rfl,rfl,w⟩⟩

namespace Edit

theorem width (w : Edit P Q X Z C G d a s p q) :
    (Z.quotient G d).n + d*G.w = X.n := by
  rw [w.z.width,w.via.size];have := w.hv;omega

theorem span (w : Edit P Q X Z C G d a s p q) :
    G.root-1 ≤ a ∧ a ≤ G.root ∧ p ≤ X.n ∧ q ≤ (Z.quotient G d).n := by
  have := w.live.pos
  have := w.hv
  have := w.width
  rcases w.kind with ⟨_,_,_,_,_,_⟩|⟨_,_,_,_,_,ref⟩
  · omega
  have := ref.kept;omega

theorem large (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top) :
    a = G.root ∧ s = G.top ∧ p = P.retain X Z G d ∧ q = (Z.quotient G d).n ∧
      Reference P X Z C G d := by
  rcases w.kind with ⟨h,_⟩|⟨_,e⟩
  · omega
  exact e

theorem small (w : Edit P Q X Z C G d a s p q) (hs : G.top = 1) :
    a = G.root-1 ∧ s = h ∧ p = G.root-1+d*G.w ∧ q = a ∧ Z = X := by
  rcases w.kind with ⟨_,e⟩|⟨h,_⟩
  · exact e
  omega

theorem one (w : Edit P Q X Z C G d a s p q) : 0 < s := by
  have l : 0 < h := Nat.lt_of_lt_of_le w.live G.top_le
  rcases w.kind with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega

theorem frame (w : Edit P Q X Z C G d a s p q) (hi : i < G.root) (r : Nat) :
    P.p i r = Q.p i r := by
  rcases w.kind with ⟨_,ea,es,_⟩|⟨_,ea,_⟩
  · by_cases e : r ≤ h
    · exact w.slot.fixed (.of_le (by omega) (by omega))
    rw [P.above (by omega : h < r),Q.above (by omega : h < r)]
  exact w.slot.fixed (.inl (by omega))

theorem first_row (w : Edit P Q X Z C G d a s p q) :
    P.p G.root 1 = Q.p G.root 1 := by
  have hr := w.live.pos
  rcases w.kind with ⟨hs,ha,_,hp,hq,_⟩|⟨_,ha,_⟩
  · have z := w.slot.first (by have := w.hv';omega)
    rw [show q+1=G.root by omega,show p+1=G.root+d*G.w by omega,w.first hs] at z
    exact z.symm
  exact w.slot.fixed (.of_le (by omega) w.one)

end Edit
end BM.Table
