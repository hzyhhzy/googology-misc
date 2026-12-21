import ParenPowerUnder
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-! The maximum in virtual coordinates computes the rank of
the capped table at every noninitial station. -/
variable [R : Rank h]

theorem Poll.witness (q : Poll P m t u j X) (pt : P.Station m u l)
    (jl : j≤l) (ul : u<l) :
    ∃ Y, Ballot P Y m t u ∧
      Tucked (Y.repin P.n t u) (X.repin P.n t u) (P.n-1) ∧
      ∀ n, Under P (Y.repin P.n t u) m t u (P.child u P.n-1) l n := by
  induction q with
  | unit w =>
    exact ⟨_,w.unit.toBallot,.refl w.unit.trunk.mx (by have := w.unit.trunk.start;have := w.length;omega),
      single_under w pt ul (.inl rfl)⟩
  | step q p ih =>
    unfold larger
    split
    · exact ⟨_,p.rawBallot,p.tucked,p.under pt jl (.inl rfl) (fun lt => by have := p.child.low (p.mp.mono (Nat.le_refl _) p.src.2.1 (by have := p.high;omega)) lt;omega)
        (by have := p.vd;have := p.child.gt;omega)⟩
    exact ih (Nat.le_trans (Nat.le_of_lt p.lt) jl)

theorem Arena.lower (w : Arena P Q X U m t u k f)
    (q : Poll P m t u j X) (pt : P.Station m u l) (jl : j≤l) (ul : u<l) :
    U ≼ʳ Q.capAt (l+k) m (f u) := by
  obtain ⟨Y,y,v,under⟩ := q.witness pt jl ul
  obtain ⟨V,e,b,mv⟩ := w.fresh y
  have ent : Entrant P Q (Y.repin P.n t u) V m t u k (P.child u P.n-1) f := ⟨w.stretch,y.trunk,e,b,mv⟩
  have eq := v.compare e w.entry (b.symm.trans w.bg) (fun _ _ => rfl) mv w.mu
  exact eq.2.trans (.of_terms (fun n _ => under n ent))

theorem Ground.elected (w : Ground P Q m t u k f)
    (q : Poll P m t u j X) (pt : P.Station m u j) (uj : u<j)
    (e : Rebase (X.repin P.n t u) U (P.n-1) (P.n-1+k) f)
    (bg : Q.take (P.n-1+k)=U.take (P.n-1+k)) (mu : U.Marked) :
    Q.capAt (j+k) m (f u) ≈ʳ U := by
  have v : Arena P Q X U m t u k f := ⟨w,q.candidate.toBallot,q.win,e,bg,mu⟩
  exact ⟨v.upper q pt uj,v.lower q pt (Nat.le_refl _) uj⟩

omit R in
theorem Route.ground (w : Route P m t u) : Ground P P m t u 0 id :=
  ⟨w,⟨Rebase.id _ (Nat.le_trans (Nat.sub_le _ _) w.child.path.le),fun _ _ => rfl⟩,w.mp⟩

theorem Poll.rank (q : Poll P m t u j X) (pt : P.Station m u j) (uj : u<j) :
    P.capAt j m u ≈ʳ X.repin P.n t u := by
  have c := q.candidate
  exact c.ground.elected q pt uj
    (.id _ (Nat.le_trans (Nat.sub_le _ _) c.trunk.start)) c.actual.symm c.trunk.mx

theorem Track.elect_rank (w : Track P m t u) (pt : P.Station m u j) (uj : u<j) :
    P.capAt j m u ≈ʳ (P.elect m t u j).repin P.n t u :=
  (w.elect pt).rank pt uj

end BM.Table
