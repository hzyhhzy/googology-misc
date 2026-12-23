import ParenRead
/-!
Direct edges can be embedded in any backwards table, including
targets that need not satisfy the cross-row condition.
-/
namespace BM.Table.Free
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

structure Thin (P Q : Table h) (f : Nat → Nat)  : Prop extends Emb P Q f where
  link : ∀ {i}, i ≤ P.n → ∀ r, 0 < r → 0 < P.p i r → Q.p (f i) r = f (P.p i r)

namespace Thin
open Emb

theorem ofEdges (zero : f 0 = 0) (bound : f P.n ≤ Q.n)
    (mono : ∀ {i j}, i < j → j ≤ P.n → f i < f j)
    (link : ∀ {i}, i ≤ P.n → ∀ r, 0 < r → 0 < P.p i r →
      Q.p (f i) r = f (P.p i r)) : Thin P Q f := by
  refine ⟨⟨zero,bound,mono,?_⟩,link⟩
  intro i hi r hr
  by_cases d : P.p i r = 0
  · rw [d,zero]; exact .zero _ _ _
  rw [←link hi r hr (Nat.pos_of_ne_zero d)]
  exact .one _ _ _

theorem cut (a : Thin A C f) (b : Pre B C) (hn : f A.n ≤ B.n) : Thin A B f := by
  refine ⟨a.toEmb.cut b hn,?_⟩
  intro i hi r hr pos
  rw [b.eq (Nat.le_trans (a.weak hi (Nat.le_refl _)) hn)]
  exact a.link hi _ hr pos

theorem drop (a : Thin A B f) (hx : 0 < A.n) : Thin A.drop B.drop f := by
  have p : Pre A.drop A := A.take_pre (A.n-1)
  refine cut (B := B.drop) (C := B) ?_ (B.take_pre _) (a.toEmb.drop hx).bound
  · refine ⟨a.toEmb.pre p,?_⟩
    intro i hi r hr pos
    rw [p.eq hi] at pos ⊢
    exact a.link (Nat.le_trans hi p.le) _ hr pos

theorem lower (a : Thin A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top < B.top) : Thin A B.lower f := by
  refine ⟨a.toEmb.lower hl he (by omega),?_⟩
  intro i hi r hr pos
  have e := a.link hi r hr pos
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · have hrt : r ≤ A.top := by
      apply Classical.byContradiction; intro g
      rw [top_zero (by omega : A.top < r)] at pos;omega
    rw [he] at e ⊢
    rw [(a.live hl he).lower_last,seam,if_pos (by omega : r < B.top),e]
  have ff := a.mono lt (Nat.le_refl _)
  rw [he] at ff
  rw [lower_old ff,e]

theorem turn (a : Thin A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) :
    Thin A.turn B.turn (extendTurn A B f) ∧ extendTurn A B f A.turn.n = B.turn.n ∧
    extendTurn A B f A.turn.root = B.turn.root := by
  have hb := a.live hl he
  let F := extendTurn A B f
  have hn := hl.npos
  have hW := hl.root_w
  have hW' := hb.root_w
  have hs : F A.n = B.n := by
    unfold F extendTurn
    rw [if_neg (Nat.lt_irrefl _),show A.n-A.w=A.root by omega,hu,hW']
  have hn' : F A.turn.n = B.turn.n := by
    simp [F,extendTurn,he,show ¬A.n+A.w<A.n by omega]
  have ho : ∀ i, i < A.n → F i = f i := fun i hi => if_pos hi
  have hnew : ∀ i, A.n ≤ i → F i = f (i-A.w) + B.w :=
    fun _ hi => if_neg (Nat.not_lt.mpr hi)
  have shift : ∀ j, j ≤ A.n → F (move A.root A.w j) = move B.root B.w (f j) := by
    intro j hj
    by_cases hlt : j < A.root
    · have hj' := a.mono hlt (Nat.le_of_lt hl.lt)
      rw [hu] at hj'
      rw [move_lt hlt,ho _ (Nat.lt_trans hlt hl.lt),move_lt hj']
    have hj' := a.weak (by omega : A.root ≤ j) hj
    rw [hu] at hj'
    rw [move_ge (by omega : A.root ≤ j),hnew _ (by omega),Nat.add_sub_cancel,move_ge hj']
  change Thin A.turn B.turn F ∧ F A.turn.n = B.turn.n ∧ F A.turn.root = B.turn.root
  refine ⟨ofEdges (by rw [ho _ hn,a.zero]) (Nat.le_of_eq hn') ?_ ?_,hn',?_⟩
  · intro i j hij hj
    rw [turn_n] at hj
    by_cases hy : j < A.n
    · rw [ho _ (by omega),ho _ hy]; exact a.mono hij (by omega)
    rw [hnew j (by omega)]
    by_cases hx : i < A.n
    · rw [ho _ hx]
      have h1 := a.mono hx (Nat.le_refl _)
      have h2 := a.weak (by omega : A.root ≤ j-A.w) (by omega)
      omega
    rw [hnew _ (by omega)]
    exact Nat.add_lt_add_right (a.mono (by omega) (by omega)) _
  · intro i hi r hr pos
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i A.n with hx | hx | hx
    · rw [turn_old hx] at pos ⊢
      have hy : f i < B.n := by rw [←he]; exact a.mono hx (Nat.le_refl _)
      rw [ho _ hx,turn_old hy,ho _ (Nat.lt_of_le_of_lt (A.le _ _) hx)]
      exact a.link (Nat.le_of_lt hx) _ hr pos
    · subst i
      rw [hl.turn_seam,seam] at pos ⊢
      rw [hs,hb.turn_seam,seam,←ht]
      by_cases hy : r < A.top
      · simp only [if_pos hy] at pos ⊢
        rw [ho _ (A.lt hn _),←he]
        exact a.link (Nat.le_refl _) _ hr pos
      simp only [if_neg hy] at pos ⊢
      rw [ho _ (Nat.lt_trans (A.lt hl.pos _) hl.lt),←hu]
      exact a.link (Nat.le_of_lt hl.lt) _ hr pos
    let j := i-A.w
    have hj : A.root < j := by unfold j; omega
    have hj' : j ≤ A.n := by unfold j; omega
    rw [show i = j+A.w by unfold j; omega,hl.turn_copy hj hj'] at pos ⊢
    have p : 0 < A.p j r := by
      apply Classical.byContradiction; intro g
      rw [show A.p j r = 0 by omega,move_lt hl.pos] at pos
      omega
    have u' := a.mono hj hj'
    rw [hu] at u'
    rw [←move_ge (Nat.le_of_lt hj) A.w,shift _ hj',shift _ (Nat.le_trans (A.le _ _) hj'),
      move_ge (Nat.le_of_lt u'),hb.turn_copy u' (a.size hj'),a.link hj' _ hr p]
  rw [hl.turn_root,hb.turn_root,hs]

theorem aligned (a : Thin A B f) (hl : A.Live) (he : f A.n = B.n)
    (ht : A.top = B.top) (hu : f A.root = B.root) (k : Nat) :
    ∃ g, Thin (A.expand k) (B.expand k) g := by
  have hb := a.live hl he
  have aux : ∃ g, Thin (A.pump k) (B.pump k) g ∧ g (A.pump k).n = (B.pump k).n ∧
      g (A.pump k).root = (B.pump k).root := by
    induction k with
    | zero => exact ⟨f,a,he,hu⟩
    | succ k ih =>
      obtain ⟨g,b,n,u⟩ := ih
      exact ⟨_,b.turn (hl.pump k) n (by rw [hl.pump_top,hb.pump_top,ht]) u⟩
  obtain ⟨g,b,_⟩ := aux
  rw [hl.expand,hb.expand]
  exact ⟨_, b.drop (hl.pump k).npos⟩


variable [R : Rank h]

theorem rank (a : Thin A B f) : A ≼ʳ B := by
  induction B using (Below.wellFounded h).induction generalizing A f with
  | h B ih =>
    rcases Nat.eq_or_lt_of_le a.bound with he|lt
    · by_cases hl : A.Live
      · rcases Nat.eq_or_lt_of_le (a.top_le hl he) with ht|small
        · have hu : f A.root = B.root := by
            have p := hl.pos
            rw [hl.root_eq] at p ⊢
            rw [←a.link (Nat.le_refl _) _ hl p,he,ht,←(a.live hl he).root_eq]
          apply Weak.of_terms
          intro k _
          obtain ⟨g,e⟩ := a.aligned hl he ht hu k
          have t := expand_below (a.live hl he).npos k
          exact (ih _ t e).thenBelow t
        have t := (a.live hl he).lower_below
        exact (ih _ t (a.lower hl he small)).trans t.weak
      apply Weak.of_terms
      intro k hn
      have hp := a.pos hn (Nat.le_refl _)
      have t := (drop_step (by omega : 0 < B.n)).below
      rw [inert hl]
      exact (ih _ t (a.drop hn)).thenBelow t
    have hd : (B.take (f A.n)).n = f A.n := Nat.min_eq_left (Nat.le_of_lt lt)
    have p := B.take_pre (f A.n)
    have db : B.take (f A.n) ≺ʳ B := p.desc.strict (fun e => by rw [e] at lt; omega)
    exact (ih _ db (a.cut p (by omega))).trans db.weak

end Thin
end BM.Table.Free
