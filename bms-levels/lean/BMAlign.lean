import BMContext
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m g : Nat} {P Q U V : Table h}
  {f F : Nat → Nat}

namespace Emb

theorem extend_same (e : Emb P Q f) (hp : P.Live) (he : f P.n = Q.n)
    (hu : f P.root = Q.root) (hi : i ≤ P.n) :
    extendTurn P Q f i = f i := by
  rcases Nat.eq_or_lt_of_le hi with h|h
  · subst i
    unfold extendTurn
    have hq : Q.root+Q.w=Q.n := (e.live hp he).root_w
    rw [if_neg (Nat.lt_irrefl _),show P.n-P.w=P.root by have := hp.root_w;omega,hu,hq,he]
  exact if_pos h

theorem aligned_old (e : Emb P Q f) (hp : P.Live) (he : f P.n = Q.n)
    (ht : P.top = Q.top) (hu : f P.root = Q.root) (hm : Q.Marked) (k : Nat) :
    ∃ g, Emb (P.expand k) (Q.expand k) g ∧ ∀ i, i ≤ P.n → g i = f i := by
  have hq := e.live hp he
  have aux : ∃ g, Emb (P.pump k) (Q.pump k) g ∧ g (P.pump k).n = (Q.pump k).n ∧
      g (P.pump k).root = (Q.pump k).root ∧ ∀ i, i ≤ P.n → g i = f i := by
    induction k with
    | zero => exact ⟨f,e,he,hu,fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨g,b,n,u,old⟩ := ih
      obtain ⟨ec,hc,rc⟩ := b.turn (hp.pump k) n
        (by rw [hp.pump_top,hq.pump_top,ht]) u (hm.pump hq k)
      refine ⟨_,ec,hc,rc,?_⟩
      intro i hi
      exact (b.extend_same (hp.pump k) n u (by rw [hp.pump_n];omega)).trans (old _ hi)
  obtain ⟨g,b,_,_,old⟩ := aux
  rw [hp.expand,hq.expand]
  exact ⟨_,b.drop (hp.pump k).npos,old⟩

theorem of_pos (hz : f 0 = 0) (bound : f P.n ≤ Q.n)
    (mono : ∀ ⦃x y⦄, x < y → y ≤ P.n → f x < f y)
    (edge : ∀ i, 0 < i → i ≤ P.n → ∀ r, 0 < r → P.p i r ≠ 0 →
      Chain Q r (f i) (f (P.p i r))) : Emb P Q f := by
  refine ⟨hz,bound,fun a b => mono a b,?_⟩
  intro i hi r hr
  by_cases he : P.p i r = 0
  · rw [he,hz]
    exact .zero _ _ _
  exact edge _ (by have := P.lt_of_ne he;omega) hi _ hr he

theorem congr (e : Emb P Q f) (eq : ∀ i, i ≤ P.n → F i = f i) : Emb P Q F := by
  refine ⟨by rw [eq 0 (Nat.zero_le _),e.zero],by rw [eq _ (Nat.le_refl _)];exact e.bound,?_,?_⟩
  · intro i j hij hj
    rw [eq i (by omega),eq j hj]
    exact e.mono hij hj
  intro i hi r _
  rw [eq i hi,eq _ (Nat.le_trans (P.le _ _) hi)]
  exact e.hit hi _

theorem initial (f : Pre P Q) : Emb P Q _root_.id := (Emb.id P).extend f

end Emb
end BM.Table
