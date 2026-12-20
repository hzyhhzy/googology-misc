import BMEmbed

namespace BM.Table
set_option autoImplicit false
variable {h i j k x y z t r s : Nat} {P Q A B C : Table h} {f g : Nat → Nat}

theorem diag_chain {n : Nat} (hx : x ≤ n) (hr : r ≤ h) (hy : y ≤ x) :
    Chain (diag h n) r x y := by
  induction x with
  | zero => rw [show y = 0 by omega]; exact .refl _
  | succ x ih =>
    by_cases e : y = x+1
    · subst y; exact .refl _
    apply Chain.step
    rw [diag_p hx hr]
    exact ih (by omega) (by omega)

theorem Emb.diag (P : Table h) : Emb P (diag h P.n) _root_.id := by
  refine ⟨rfl,Nat.le_refl _,fun hij _ => hij,?_⟩
  intro i hi r _
  by_cases hr : r ≤ h
  · exact diag_chain hi hr (P.le _ _)
  rw [P.above (by omega : h < r)]
  exact .zero _ _ _

variable [R : Rank h]

/-- Given a cover, each genuine move can be matched by a nonempty path. -/
theorem Emb.simulate (a : Emb A B f) (hm : B.Marked) (hn : 0 < A.n) (k : Nat) :
    ∃ C g, Desc B C ∧ C ≺ʳ B ∧ Emb (A.expand k) C g := by
  induction B using (Below.wellFounded h).induction with
  | h B ih =>
    have hp := a.pos hn (Nat.le_refl _)
    have hb := a.bound
    have hn' : 0 < B.n := by omega
    rcases Nat.eq_or_lt_of_le hb with he | hlt
    · by_cases hl : A.Live
      · have hbl := a.live hl he
        by_cases halign : A.top = B.top ∧ f A.root = B.root
        · obtain ⟨g,e⟩ := a.aligned hl he halign.1 halign.2 hm k
          exact ⟨B.expand k, g, expand_desc hn' k,expand_below hn' k,e⟩
        obtain ⟨C,g,d,b,e⟩ := ih _ hbl.lower_below (a.lower hl he halign) hm.lower_table
        exact ⟨C,g,hbl.lower_desc.trans d,b.trans hbl.lower_below,e⟩
      rw [inert hl]
      exact ⟨B.drop,f,(drop_step hn').desc,(drop_step hn').below,a.drop hn⟩
    let D := B.take (f A.n)
    have hd : D.n = f A.n := Nat.min_eq_left (Nat.le_of_lt hlt)
    have pd : Pre D B := B.take_pre _
    have db : D ≺ʳ B := pd.desc.strict fun e => by rw [e] at hlt; omega
    obtain ⟨C,g,d,b,e⟩ := ih D db (a.cut pd (Nat.le_of_eq hd.symm)) (hm.pre pd)
    exact ⟨C,g,pd.desc.trans d,b.trans db,e⟩

theorem Emb.rank (a : Emb A B f) (hm : B.Marked) : A ≼ʳ B := by
  induction B using (Below.wellFounded h).induction generalizing A f with
  | h B ih =>
    apply Weak.of_terms
    intro k hn
    obtain ⟨C,g,d,b,e⟩ := a.simulate hm hn k
    exact (ih C b e (hm.desc d)).thenBelow b

theorem diag_bound (P : Table h) : P ≼ʳ diag h P.n :=
  (Emb.diag P).rank (diag_ordinary _ _).marked

/-- Noncomputable existence and uniqueness, independently of normalization. -/
theorem standard_existence (P : Table h) :
    ∃ S, Standard S ∧ P ≈ʳ S ∧ ∀ T, Standard T → P ≈ʳ T → S = T := by
  obtain ⟨S,d,e⟩ := P.diag_bound.reachable
  have hs := (diag_standard _ _).desc d
  exact ⟨S,hs,e,fun _ ht et => hs.unique ht (e.symm.trans et)⟩

end BM.Table
