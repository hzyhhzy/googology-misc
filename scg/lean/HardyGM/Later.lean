import HardyGM.Unload
import GM.FirstRule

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

/-- Frame budget after a first move, keeping both its input allowance and
    the complexity of the new parameters visible throughout the tail. -/
def carryTo (M : P.Pt → ℕ) (s : P.Pt) (n : ℕ) (t : (future s).Pt) :=
  max (M t.val) (M s+n)

theorem Shown.later (v : Shown P M γ c) (s : P.Pt) (n : ℕ) :
    Shown (future s) (carryTo M s n) γ c :=
  v.pull (forgetState s) (fun _ => le_max_left ..)

theorem shown_after (u : Hull Λ (P.names s) a) (v : Short (M s+n) a) :
    Shown (future s) (carryTo M s n) a 0 :=
  ⟨fun t => u.mono le_rfl (P.grow t.property),
    fun _ => v.more (le_max_right ..)⟩

theorem Sized.later {l : List A} {t : (future s).Pt} {a : O} {d : ℕ}
    (z : Sized (D.rest R s x) R γ (carryTo M s n) h t l a d) (u : M s+n ≤ d)
    (p : ∀ t y, (D.rest R s x).on t y → h y ≤ f y) :
    Sized D R γ M f t.val (l++[x]) a d := by
  refine Sized.mk z.name z.size ?_
  intro i y e m r
  let q : (future s).Pt := ⟨i,P.trans t.property e⟩
  have y' : (D.rest R s x).on q y := ⟨m,r x (by simp)⟩
  obtain ⟨b,v,h'⟩ := z.step (s' := q) e y' (fun w h => r w (List.mem_append_left _ h))
  have hm : d ≤ max d (carryTo M s n q)+h y := by omega
  refine ⟨b,v,(later h' (u.trans hm) p).more ?_⟩
  have pv := p q y y'
  change max d (max (M i) (M s+n))+h y ≤ max d (M i)+f y
  omega
termination_by a
decreasing_by exact v

/-- A startup cost depending arbitrarily on the first object is charged to
    that object. Tail costs are only checked on actual successors. -/
theorem first_price (b : Λ ≤ γ) (v : Shown P M γ c)
    (u : ∀ s x, D.on s x →
      ∃ n d h, n+d ≤ f x ∧
      Priced (D.rest R s x) R γ (carryTo M s n) d h ∧
      ∀ t y, (D.rest R s x).on t y → h y ≤ f y) :
    Priced D R (γ+1) M (c+j+2) f := by
  intro s
  have e : γ < γ+1 := Order.lt_succ _
  have l := b.trans_lt e
  have h : C (γ+1) ↑j (γ+1) :=
    (v.ctrl s _ _ l (fun m => C.base (P.small m))).add (C.one ((Ω_pos _).trans l))
  have c' : Hull (γ+1) (P.names s) (γ+1) :=
    ((v.ctrl s).mono l.le (Set.Subset.refl _)).add (Hull.one ((Ω_pos _).trans l))
  have a : Short (M s+c+j+1) (γ+1) := (v.short s).add_one.more (by omega)
  refine ⟨ψ j (γ+1),ψ_small _ _,Sized.mk (c'.psi le_rfl h)
    ((a.psi h (by omega)).more (by omega)) ?_⟩
  intro t x _ m _
  obtain ⟨n,d,g,hd,u,hs⟩ := u t x m
  let q : (future t).Pt := ⟨t,P.refl _⟩
  obtain ⟨a,r,z⟩ := u q
  have h' := C.lower (z.name ↑j _ e (fun m => C.base ((future t).small m))) r
  have k : M t+n ≤ carryTo M t n q+d := (le_max_right ..).trans (Nat.le_add_right ..)
  refine ⟨a,h',(z.later k hs).relax ?_ e.le (fun _ => le_rfl) (fun _ => le_rfl)⟩
  change max (M t) (M t+n)+d ≤ max (M s+(c+j+2)) (M t)+f x
  omega

#print axioms first_price

end
end SCG.Hardy
