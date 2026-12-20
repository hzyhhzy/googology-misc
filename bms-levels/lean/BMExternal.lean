import BMProjection
/-!
The reference projection uses the first column along the lowering
chain which already agrees through the internal rows and has a
positive external parent in the next row.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h}

structure OutAt (P C : Table h) (a r : Nat) : Prop where
  row : 0 < r
  src : 0 < P.p P.n r
  left : P.p P.n r < a
  ref : 0 < C.p C.n r
  right : C.p C.n r < a
  low : ∀ j, j < r → P.p P.n j = C.p C.n j

def Fits (P C : Table h) (a : Nat) := P = C ∨ ∃ r, OutAt P C a r

theorem OutAt.hh (w : OutAt P C a r) : r ≤ h :=
  (P.bound w.row (Nat.ne_of_gt w.src)).2.1

theorem OutAt.mono (w : OutAt P C a r) (ha : a ≤ b) : OutAt P C b r :=
  ⟨w.row,w.src,Nat.lt_of_lt_of_le w.left ha,w.ref,Nat.lt_of_lt_of_le w.right ha,w.low⟩

theorem Fits.mono (e : Fits P C a) (ha : a ≤ b) : Fits P C b := by
  rcases e with e|⟨r,z⟩
  · exact .inl e
  exact .inr ⟨r,z.mono ha⟩

def canUse (P C : Table h) (a : Nat) : Bool :=
  P.same C || (List.range (h+1)).any fun r =>
    decide (0 < r ∧ 0 < P.p P.n r ∧ P.p P.n r < a ∧ 0 < C.p C.n r ∧ C.p C.n r < a) &&
    (List.range r).all fun j => P.p P.n j == C.p C.n j

theorem canUse_iff : P.canUse C a = true ↔ Fits P C a := by
  simp only [canUse,Bool.or_eq_true,same_iff,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq]
  unfold Fits
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,_,⟨lo,p,x,q,y⟩,eq⟩
    exact ⟨r,lo,p,x,q,y,eq⟩
  rintro ⟨r,o⟩
  exact ⟨r,Nat.lt_succ_of_le o.hh,⟨o.row,o.src,o.left,o.ref,o.right⟩,o.low⟩

instance : Decidable (Fits P C a) := decidable_of_iff _ canUse_iff

def external (P C : Table h) (a : Nat) : Table h :=
  if _e : P.Live ∧ ¬Fits P C a then P.lower.external C a else P
termination_by P.score P.n
decreasing_by
  rw [_e.1.lower_n]
  exact _e.1.lower_diff.lex.score (Nat.le_refl _)

structure Selected (X Z C : Table h) (a : Nat) : Prop where
  first : Fall X Z
  second : Fall Z C
  fits : Fits Z C a
  now : Fits X C a → Z = X
  prev : Z = X ∨ ∃ Y, Fall X Y ∧ Y.Live ∧ Y.lower = Z ∧ ¬ Fits Y C a

theorem external_correct (w : Fall X C) (a : Nat) : Selected X (X.external C a) C a := by
  induction X using external.induct C a with
  | case1 X e ih =>
    rw [external,dif_pos e]
    have z := ih ((w.eq_or_lower.resolve_left (fun eq => e.2 (.inl eq))).2)
    refine ⟨.step e.1 z.first,z.second,z.fits,fun q => False.elim (e.2 q),.inr ?_⟩
    rcases z.prev with he|⟨Y,b,l,eq,nf⟩
    · exact ⟨X,.refl _,e.1,he.symm,e.2⟩
    exact ⟨Y,.step e.1 b,l,eq,nf⟩
  | case2 X e =>
    rw [external,dif_neg e]
    have h : Fits X C a := by
      rcases w.eq_or_lower with eq|f
      · exact .inl eq
      by_cases t : Fits X C a
      · exact t
      exact False.elim (e ⟨f.1,t⟩)
    exact ⟨.refl _,w,h,fun _ => rfl,.inl rfl⟩

theorem Selected.stage (w : Selected X Z C a) (x : Stage X C G d) :
    Stage Z C G d := ⟨x.toOrbit,w.first.plain x.input,w.second⟩

theorem Selected.witness (w : Selected X Z C a)
    (hp : 0 < r) (h1 : 0 < Z.p Z.n r) (h2 : Z.p Z.n r < a) :
    ∃ t, OutAt Z C a t := by
  rcases w.fits with eq|z
  · subst Z
    exact ⟨r,hp,h1,h2,h1,h2,fun _ _ => rfl⟩
  exact z

end BM.Table
