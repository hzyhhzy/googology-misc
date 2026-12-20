import BMProjected
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v : Nat} {P Q A B C G : Table h}

namespace Stage

theorem body_up (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    ∃ r, Diff P (P.project G.root (G.root+d*G.w)) (P.project G.root (G.root+d*G.w)).n r := by
  obtain ⟨r,g⟩ := (w.body_fall e).after_live (w.base.deck e).positive
  have z := (G.lower.take_pre (C.project G.root (G.root+d*G.w)).n).trans (w.behind e)
  rw [←w.body_lower e] at z
  exact ⟨_,g.leftExt z⟩

theorem body_ge (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    P.project G.root (G.root+d*G.w) = G ∨ G ≺ₗ P.project G.root (G.root+d*G.w) := by
  rcases Nat.eq_or_lt_of_le w.right with eq|lt
  · have z := w.body_fall e
    rw [w.body_full eq] at z
    by_cases he : P.project G.root (G.root+d*G.w) = G
    · exact .inl he
    exact .inr (z.desc.lex he)
  right
  obtain ⟨r,z⟩ := w.body_up e
  have hi : (P.project G.root (G.root+d*G.w)).n < G.n := by
    rw [project_n,Nat.add_sub_cancel_left,w.n]
    have := w.live.npos;omega
  exact (Diff.lex (P := G) (Q := P.project G.root (G.root+d*G.w))
    (i := (P.project G.root (G.root+d*G.w)).n) (r := r)
    ⟨z.pos,Nat.le_of_lt hi,z.right,
     fun j hj s => by rw [←w.prior (Nat.lt_trans hj hi),z.cols _ hj],
     fun s hs => by rw [←w.prior hi,z.rows _ hs],
     by rw [←w.prior hi];exact z.lt⟩)

theorem body_go [R : Rank h] (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    Desc (P.project G.root (G.root+d*G.w)) G := by
  rcases w.body_ge e with eq|lt
  · rw [eq];exact .refl _
  exact (w.deck e).valid.reaches w.std lt.asymm

theorem body_forest (w : Stage P C G d) (e : G.root+d*G.w < C.n)
    (hi : G.root+d*G.w < i) (hi' : i ≤ P.n) :
    G.root+d*G.w ≤ P.p i 1 := by
  rcases Nat.eq_or_lt_of_le hi' with eq|lt
  · subst i;exact (w.deck e).first
  have hn := w.n
  have he := w.right
  rw [(w.deck e).copy hi lt,Nat.add_sub_cancel_left,
    w.prior (by omega : i-d*G.w < G.n)]
  have h1 := w.live.inside w.std.ordinary (by omega : G.root < i-d*G.w) (by omega)
  rw [move_ge h1];omega

theorem body_stream (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    Stream P (G.root+d*G.w) (P.n-(G.root+d*G.w)) := by
  have := w.n
  exact fun _ _ _ => w.body_forest e (by omega) (by omega)

theorem body_path (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    Chain P 1 P.n (G.root+d*G.w) := by
  have c := (w.body_stream e).chain
  rw [Nat.add_sub_of_le (Nat.le_of_lt (w.deck e).endV)] at c
  exact c

end Stage

namespace Deck

theorem pair (w : Deck P a v s) (hh : s ≤ h) : Pair P (s-1) a v := by
  have hp := w.row
  exact ⟨by omega,w.pos,w.lt,Nat.le_of_lt w.endV,w.back (by omega), (w.high (by omega)).symm⟩

theorem matching (w : Deck P a v s) : Match P a v (P.n-v) := by
  have ht := w.endV
  have ha := w.av
  intro u hu hu' j _
  rw [w.copy (by omega : v < v+u) (by omega),show v+u-(v-a)=a+u by omega]

theorem last_diff (w : Deck P a v s) (z : Diff P (P.project a v) (P.project a v).n r) :
    (∀ j, 0 < j → j < r →
      P.p P.n j = move a (v-a) (P.p (P.project a v).n j)) ∧
    move a (v-a) (P.p (P.project a v).n r) < P.p P.n r := by
  have ht := z.lt
  have hc : 0 < P.cutAt a v → r ≤ P.cutAt a v := by
    intro h1
    by_cases hz : P.cutAt a v < r
    · rw [w.zeroed h1 hz] at ht;omega
    omega
  refine ⟨fun j hj hj' => ?_,?_⟩
  · rw [z.rows _ hj',w.exact hj (by omega)]
  by_cases e : r = P.cutAt a v
  · have hm := z.rpos
    subst r
    rw [w.atCut hm] at ht
    rw [move_lt ht]
    exact Nat.lt_of_lt_of_le ht (cutAt_hit hm).1
  exact Nat.lt_of_lt_of_eq (move_mono ht) (w.exact z.rpos (by omega))

theorem rival_bad (w : Deck P a v s) (st : Stream P v (P.n-v))
    (z : Diff P (P.project a v) (P.project a v).n r) : ¬Rival P a v := by
  have hv := w.endV
  have ha := w.av
  have hi : v+(P.n-v)=P.n := by omega
  have he : a+(P.n-v)=(P.project a v).n := by rw [project_n];omega
  intro f
  have h2 := f _ (by omega) (by omega) st w.matching r z.rpos (by
    rw [hi,he];exact (w.last_diff z).1)
  rw [hi,he] at h2
  exact Nat.not_le_of_lt (w.last_diff z).2 h2

end Deck

theorem Stage.body_bad (w : Stage P C G d) (e : G.root+d*G.w < C.n) :
    ¬InOrder P (G.top-1) G.root (G.root+d*G.w) := by
  intro ok
  obtain ⟨r,z⟩ := w.body_up e
  have hp : 0 < G.top := w.live
  have c := w.deck e
  exact c.rival_bad (w.body_stream e) z (ok.next (fun _ _ => c.high (by omega)))

end BM.Table
