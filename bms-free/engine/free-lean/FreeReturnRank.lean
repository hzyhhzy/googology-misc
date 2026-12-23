import FreeReturnReveal
import FreeReturnTurn
/-! Rank comparison for maps which can represent a source block by a call. -/
namespace BM.Table.Free.Return
open Emb
set_option autoImplicit false
variable {h i j k a b r s t u : Nat} {A B C P Q : Table h} {f g D E : Nat → Nat}

theorem Sync.expand (m : Sync A B f D) (k : Nat) : ∃ g E, Maps (A.expand k) (B.expand k) g E := by
  have p : ∃ g E, Sync (A.pump k) (B.pump k) g E := by
    induction k with
    | zero => exact ⟨f,D,m⟩
    | succ k ih =>
      obtain ⟨_,_,q⟩ := ih
      exact ⟨_,_,q.turn⟩
  obtain ⟨g,E,w⟩ := p
  rw [m.live.expand,m.active.expand]
  exact ⟨g,E,w.drop w.head⟩

theorem Maps.control (m : Maps A B f D) (v : Head f A.n) (l : A.Live) (e : f A.n = B.n) :
    A.top ≤ B.top := by
  apply Nat.le_of_not_lt
  intro a
  have p := l.pos
  rw [l.root_eq] at p
  obtain ⟨d,_,t⟩ := m.edge (Nat.le_refl _) v A.top l p
  rw [e,top_zero a] at t
  have := d.image
  omega

theorem Maps.lower (m : Maps A B f D) (v : Head f a) (n : a ≤ A.n) (l : B.Live)
    (e : f a = B.n) (x : ∀ r, 0 < r → 0 < A.p a r → r < B.top)
    (y : a < A.n → D a < B.top) : Maps A B.lower f D := by
  have b := m.bound
  refine ⟨m.zero,by rw [l.lower_n];exact b,m.mono,?_,?_⟩
  · intro i hi d r hr z
    obtain ⟨p,q,g⟩ := m.edge hi d r hr z
    refine ⟨p,q,?_⟩
    rcases Nat.eq_or_lt_of_le (m.within hi) with w|w
    · have j := m.unique d v hi n (w.trans e.symm)
      subst i
      rw [e] at g ⊢
      rw [l.lower_last,seam,if_pos (x r hr z),g]
    rw [lower_old w,g]
  intro i pi hi d
  obtain ⟨j,s,w⟩ := m.body pi hi d
  have u := w.lt
  have k := w.before
  have f1 := m.within (by omega : j ≤ A.n)
  refine ⟨j,s,w.first,w.lt,w.same,w.level,w.flat,?_,w.pos,k,?_⟩
  · rcases Nat.eq_or_lt_of_le f1 with h|h
    · have q := m.unique w.first v (by omega) n (h.trans e.symm)
      subst j
      rw [e,l.lower_last,seam,if_pos (y (by omega)),←e,w.call]
    rw [lower_old h,w.call]
  intro r hr p
  rw [lower_old (by omega : s+(i-j) < B.n)]
  exact w.link r hr p

theorem Maps.rank [Rank h] (m : Maps A B f D) : A ≼ʳ B := by
  induction B using (Below.wellFounded h).induction generalizing A f D with
  | h B ih =>
    rcases Nat.eq_or_lt_of_le m.bound with e|lt
    · by_cases n : 0 < A.n
      · by_cases v : Head f A.n
        · have y : 0 < B.n := e ▸ v.image
          by_cases live : A.Live
          · rcases Nat.eq_or_lt_of_le (m.control v live e) with z|z
            · have q : Sync A B f D := ⟨m,v,live,e,z⟩
              apply Weak.of_terms
              intro k _
              obtain ⟨_,_,p⟩ := q.expand k
              have w := expand_below y k
              exact (ih _ w p).thenBelow w
            have d : B.Live := Nat.lt_trans live z
            have w : Maps A B.lower f D := by
              apply m.lower v (Nat.le_refl _) d e _ (fun a => False.elim (Nat.lt_irrefl _ a))
              intro r _ nz
              apply Nat.lt_of_le_of_lt _ z
              apply Nat.le_of_not_lt; intro s
              rw [top_zero s] at nz;omega
            exact (ih _ d.lower_below w).trans d.lower_below.weak
          apply Weak.of_terms
          intro k _
          rw [inert live]
          have w := (drop_step y).below
          exact (ih _ w (m.drop v)).thenBelow w
        obtain ⟨a,t,w⟩ := m.body n (Nat.le_refl _) v
        have y := w.same.trans e
        have u := w.lt
        have p : D a ≤ B.top := by
          apply Nat.le_of_not_lt;intro k
          have z := w.call
          rw [y,top_zero k] at z
          have := w.pos
          omega
        rcases Nat.eq_or_lt_of_le p with z|z
        · obtain ⟨l,_,q⟩ := m.reveal w e z.symm
          have b := expand_below l.npos 1
          exact (ih _ b q).trans b.weak
        have d : B.Live := Nat.lt_trans w.level z
        have b : Maps A B.lower f D := by
          apply m.lower w.first (Nat.le_of_lt u) d y _ (fun _ => z)
          intro r _ nz
          by_cases k : D a ≤ r
          · rw [w.flat r k] at nz;omega
          omega
        exact (ih _ d.lower_below b).trans d.lower_below.weak
      apply Weak.of_terms
      intro _ hn; exact False.elim (n hn)
    have hd : (B.take (f A.n)).n = f A.n := Nat.min_eq_left (Nat.le_of_lt lt)
    have p := B.take_pre (f A.n)
    have db : B.take (f A.n) ≺ʳ B := p.desc.strict (fun h => by rw [←h] at hd; omega)
    exact (ih _ db (m.cut p (Nat.le_of_eq hd.symm))).trans db.weak

end BM.Table.Free.Return
#print axioms BM.Table.Free.Return.Maps.rank
