import BMTrace
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}

variable {e : Nat → Nat}


namespace Edit

theorem direct (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top)
    (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n)
    (hk : 0 < k) (old : Q.p y k < G.root)
    (pos : y = (Z.quotient G d).n → 0 < Q.p y k)
    (actual : y = (Z.quotient G d).n → Z = X) :
    Source P Q X Z G d y (y+d*G.w) k := by
  have eq := w.width
  have fixed : ∀ i, i ≤ y+d*G.w → ∀ r, P.p i r = Z.p i r := by
    intro i hi r
    by_cases lt : i < X.n
    · exact w.prior_edge lt r
    rw [actual (by omega),w.beginX.eq (by omega : i ≤ X.n)]
  refine ⟨by omega,by omega,by have := w.b_le_v hs;omega,
    fun h => ⟨by omega,actual (by omega)⟩,fun _ => rfl,?_,?_⟩
  · intro t ht
    rw [fixed _ (Nat.le_refl _),w.source_copy hy hy' hk old pos ht]
  intro r i hr _ hi ht c
  exact (w.source_path hy hy' hi ht hr (fun he => ⟨k,hk,pos he,old⟩) c).same
    (fun _ _ le => fixed _ le _)

theorem from_virtual (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top)
    (hy : G.root < y) (eq : y = (Z.quotient G d).n)
    (hk : 0 < k) (old : Q.p y k < G.root)
    (pos : 0 < Q.p y k) (ne : Z ≠ X) :
    ∃ z, Source P Q X Z G d y z k := by
  have body := w.body_case (by omega)
  have st := (w.large hs).2.2.2.2.choose body
  have len : y+d*G.w = Z.n := by rw [eq,w.width,w.via.size]
  have cp := w.source_copy hy (Nat.le_of_eq eq) hk old (fun _ => pos)
  rw [len] at cp
  obtain ⟨Y,b,l,hz,ha,ht⟩ := st.source w.ordinary.marked hk
    (by rw [cp (Nat.le_refl _)];exact pos) (by rw [cp (Nat.le_refl _)];exact old) ne
  have step : Fall Y C := (Fall.lower l).trans (by rw [hz];exact w.z.steps)
  have g : Stage Y C G d := ⟨w.toOrbit,b.plain w.input,step⟩
  have m := g.input.marked
  have lt := l.lt
  have n := b.size
  have same : ∀ i, i ≤ Y.root → ∀ r, P.p i r = Y.p i r :=
    fun i hi t => ((b.old (by omega : i < X.n) t).trans (w.beginX.eq (by omega) t)).symm
  refine ⟨Y.root,ha,by omega,?_,by omega,by omega,?_,?_⟩
  · intro he
    have d := m.first (Nat.le_refl _) l
    rw [←l.root_eq] at d
    exact (w.marked_tree hs g).low d he
  · intro t he
    rw [same _ (Nat.le_refl _),←l.lower_high (by omega : Y.top ≤ t),hz,cp he]
  intro r i hr _ hi htop c
  have z := w.source_path hy (Nat.le_of_eq eq) hi htop hr (fun _ => ⟨k,hk,pos,old⟩) c
  rw [len,←hz] at z
  exact (l.source_path m (by omega) z).same (fun _ _ hb => same _ hb _)

theorem source_body (w : Edit P Q X Z C G d a s p q) (hs : 1 < G.top)
    (hy : G.root < y) (hy' : y ≤ (Z.quotient G d).n)
    (hk : 0 < k) (old : Q.p y k < G.root)
    (pos : y = (Z.quotient G d).n → 0 < Q.p y k) :
    ∃ z, Source P Q X Z G d y z k := by
  by_cases endZ : y = (Z.quotient G d).n
  · by_cases ex : Z = X
    · exact ⟨_,w.direct hs hy hy' hk old pos (fun _ => ex)⟩
    exact w.from_virtual hs hy endZ hk old (pos endZ) ex
  exact ⟨_,w.direct hs hy hy' hk old pos (fun h => False.elim (endZ h))⟩

end Edit
end BM.Table
