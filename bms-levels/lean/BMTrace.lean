import BMOrigin
/-! An inherited suffix has a source in the selected child, or at
the anchor. In particular, it cannot come from an older tree. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


structure Source (P Q X Z G : Table h) (d y z k : Nat) : Prop where
  lower : G.root ≤ z
  upper : z ≤ X.n
  branch : G.root < z → P.childStart X G ≤ z
  actual : z = X.n → y = (Z.quotient G d).n ∧ Z = X
  interior : y < (Z.quotient G d).n → z = y+d*G.w
  copy : ∀ ⦃t⦄, k ≤ t → P.p z t = Q.p y t
  path : ∀ ⦃r i⦄, 0 < r → k ≤ r+1 → i ≤ G.root → (i = G.root → r < G.top) →
    Chain Q r y i → Chain P r z i

theorem Live.source_path (l : Y.Live) (m : Y.Marked)
    (hi : i ≤ Y.root) (c : Chain Y.lower r Y.lower.n i) : Chain Y r Y.root i := by
  have lt := l.lt
  have up := l.lower_n
  have z := (Fall.lower l).common.flip.path (Y.lower.lt (by omega : 0 < Y.lower.n) r)
    (c.next (by omega))
  rcases Nat.lt_or_ge r Y.top with low|high
  · rw [l.lower_low low] at z
    have p := m.parents (Nat.le_refl _) (Nat.le_of_lt low)
    rw [←l.root_eq] at p
    exact z.squeeze p hi
  rw [l.lower_high high] at z
  exact .step z

namespace Edit

theorem prior_edge (w : Edit P Q X Z C G d a s p q) (hy : y < X.n) (r : Nat) :
    P.p y r = Z.p y r :=
  ((w.via.old hy r).trans (w.beginX.eq (Nat.le_of_lt hy) r)).symm

theorem old_anchor (w : Edit P Q X Z C G d a s p q)
    (hy : G.root < (Z.quotient G d).n ∨ r ≤ G.top) : P.p G.root r = Q.p G.root r := by
  rw [← w.fresh.eq w.z.extent.1,w.prior_edge w.anchor]
  rcases hy with lt|le
  · rw [w.z.past lt]
  rw [w.z.common (Nat.le_refl _) (fun _ => le)]

theorem source_front (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top)
    (eq : G.root = (Z.quotient G d).n) (hk : G.top ≤ k) :
    Source P Q X Z G d G.root X.n k := by
  have front : C.n = G.root+d*G.w := by have := w.width;have := w.n;omega
  obtain ⟨_,_,_,_,ref⟩ := w.large hs
  have ex := ref.actual front
  have cp : ∀ t, G.top ≤ t → P.p X.n t = Q.p G.root t := by
    intro t ht
    rw [←w.fresh.eq w.z.extent.1,ex,w.toStage.front front,(w.head_ready front).high ht,
      w.beginX.eq (Nat.le_refl _)]
  refine ⟨Nat.le_of_lt w.anchor,Nat.le_refl _,fun _ => ref.cut.path.le,fun _ => ⟨eq,ex⟩,
    by omega,fun _ he => cp _ (by omega),?_⟩
  intro r i hr ht hi h c
  by_cases low : r < G.top
  · apply ((w.head_path front low).pre w.beginX (Nat.le_refl _)).trans
    apply c.same
    intro j _ le
    rcases Nat.eq_or_lt_of_le le with e|lt
    · subst j;rw [←w.fresh.eq w.z.extent.1,ex,w.toStage.front front,X.raise_low _ (Nat.le_of_lt low),
        w.beginX.eq (Nat.le_of_lt w.anchor)]
    exact w.frame lt _
  have lt : i < G.root := by omega
  apply Chain.step
  rw [cp r (by omega)]
  exact (c.next (by omega)).same fun _ _ he =>
    w.frame (Nat.lt_of_le_of_lt he (Q.lt w.live.pos _)) _

theorem source_copy (w : Edit P Q X Z C G d a s p q)
    (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n)
    (hk : 0 < k) (old : Q.p y k < G.root)
    (pos : y = (Z.quotient G d).n → 0 < Q.p y k) :
    ∀ ⦃t⦄, k ≤ t → Z.p (y+d*G.w) t = Q.p y t := by
  intro t ht
  have le := w.result.marked.row_le (Nat.le_trans hy' w.fresh.le) ht
  rw [w.source_edge hy hy' (by omega : 0 < t) (fun h _ => ⟨k,hk,pos h,old⟩),
     move_lt (by omega : Q.p y t < G.root)]

end Edit
end BM.Table
