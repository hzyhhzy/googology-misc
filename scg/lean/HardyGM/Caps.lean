import HardyGM.Pool

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

/-- A quantitative meter. It is harmless to take the cap itself as the
    empty-list rank, whereas subsequent ranks must be strictly smaller. -/
structure Metered (D : Family P A) (R : A → A → Prop) (M : P.Pt → ℕ) (d : ℕ)
    (f : A → ℕ) (a : O) : Prop where
  small : a < κo (j+1)
  rate : ∀ s, Sized D R Λ M f s [] a (M s+d)

theorem Rooted.cap (h : Rooted D R M f) : Metered D R M 0 f (κo j) :=
  ⟨level_lt (Nat.lt_succ_self _),h⟩

namespace Metered

theorem shown (h : Metered D R M d f a) : Shown P M a d :=
  ⟨fun s => (h.rate s).name,fun s => (h.rate s).size⟩

theorem priced (h : Metered D R M d f a) : Priced D R Λ M d f :=
  fun s => ⟨a,h.small,h.rate s⟩

theorem widen (h : Metered D R M d f a) (c : d ≤ e) (u : a ≤ b)
    (v : b < κo (j+1)) (z : Shown P M b e) : Metered D R M e f b := by
  refine ⟨v,fun s => Sized.mk (z.ctrl s) (z.short s) ?_⟩
  intro s' x t w l
  obtain ⟨a',m,r⟩ := (h.rate s).step t w l
  exact ⟨a',m.trans_le u,r.more (by omega)⟩

theorem relax {N : P.Pt → ℕ} (u : Metered D R M d f a)
    (v : d ≤ e) (p : ∀ s, M s ≤ N s) (w : ∀ x, f x ≤ h x) : Metered D R N e h a :=
  ⟨u.small,fun s => (u.rate s).relax (Nat.add_le_add (p s) v) le_rfl p w⟩

theorem pull (h : Metered D R M d f a) (q : Base P Q) (r : ∀ t, M (q.atP t) ≤ N t) :
    Metered (D.pull q) R N d f a := by
  refine ⟨?_,fun t => ((h.rate _).pull q r).more (Nat.add_le_add_right (r t) _)⟩
  rcases q.le.eq_or_lt with e|e
  · exact h.small.trans_eq (congrArg (fun i => κo (i+1)) e)
  exact h.small.trans (level_lt (Nat.succ_lt_succ e))

theorem encode (h : Metered E S M d g a) (e : Encoding D R E S)
    (get : ∀ s x, D.on s x → ∃ b, E.on s b ∧ e.rep s x b ∧ g b ≤ f x) :
    Metered D R M d f a :=
  ⟨h.small,fun s => (h.rate s).encode e get (by intro _ _ _ _ _ _ _ l;cases l)⟩

theorem rename (h : Metered E S M d g a) (r : A → B)
    (on : ∀ s x, D.on s x → E.on s (r x))
    (cost : ∀ s x, D.on s x → g (r x) ≤ f x)
    (back : ∀ s x y, D.on s x → D.on s y → S (r x) (r y) → R x y) :
    Metered D R M d f a := by
  let w : Encoding D R E S := {
    rep s x b := D.on s x ∧ r x = b
    grow q u := ⟨D.grow q u.1,u.2⟩
    pick h := ⟨_,on _ _ h,h,rfl⟩
    reflect := by rintro s x y _ _ ⟨d,rfl⟩ ⟨e,rfl⟩; exact back _ _ _ d e }
  exact h.encode w fun _ _ l => ⟨_,on _ _ l,⟨l,rfl⟩,cost _ _ l⟩

end Metered

/-- The inverse to Sized.later for a fixed residual rank. -/
theorem Sized.after {l : List A} {t : (future s).Pt} {a : O} {d : ℕ}
    (z : Sized D R γ M f t.val (l++[x]) a d) (n : ℕ) :
    Sized (D.rest R s x) R γ (carryTo M s n) f t l a d := by
  refine Sized.mk z.name z.size ?_
  intro i y e m r
  obtain ⟨b,v,h'⟩ := z.step (s' := i.val) e m.1
    (r.append (by simpa [Fresh] using m.2))
  exact ⟨b,v,(after (t := i) h' n).more (Nat.add_le_add_right
    (max_le_max le_rfl (le_max_left ..)) _)⟩
termination_by a
decreasing_by exact v

theorem Metered.next (h : Metered D R M d f a) (w : D.on s x) (u : d+f x ≤ n) :
    ∃ b < a, Metered (D.rest R s x) R (carryTo M s n) 0 f b := by
  obtain ⟨b,v,z⟩ := (h.rate s).step (P.refl s) w (by simp [Fresh])
  refine ⟨b,v,v.trans h.small,fun t => ?_⟩
  have l : max (M s+d) (M s)+f x ≤ M s+n := by omega
  exact ((z.grow t.property).after (l := []) (t := t) n).more (l.trans (le_max_right ..))

#print axioms Metered.next
#print axioms Metered.rename

end
end SCG.Hardy
