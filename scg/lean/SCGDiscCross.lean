import SCGAlternate

namespace SCG.Graph
noncomputable section
open Finset SCG.Bit
open scoped Classical Fin.CommRing
variable {V : Type} {G : Graph V} {s t : Set V} {u v w : V} {p q : Dart V}
  {x y : Dart V → Bit}
variable {a b c d : List (Dart V)} {A : Set V} {x' y' : Dart V → Bit}

theorem wire_out (h : G.Out s p) (l : q.1 ∈ s) :
    G.wireBit p q = pulse p q := by
  have n : q ≠ G.mate p := by
    rintro rfl
    exact h.2 l
  rw [wireBit,Pi.add_apply,pulse_off n,add_zero]

theorem Signal.out (k : G.Signal t u v x) (m : t ⊆ s) (e : G.Out s p) : x p = 0 := by
  rw [← k.symm p]
  exact k.inside _ (fun l => e.2 (m l))

theorem extend_signal (h : Joined G.Adj t) (m : t ⊆ s) (l : p.1 ∈ t) (r : q.1 ∈ t)
    (hp : G.Out s p) (hq : G.Out s q) :
    ∃ x, G.Balanced s x ∧ (∀ z, G.Out s z → x z = (pulse p + pulse q) z) ∧
      ∀ w ∈ s, w ∉ t → ∀ i, x (w,i) = 0 := by
  obtain ⟨x,g⟩ := connect h l r
  refine ⟨x + (G.wireBit p + G.wireBit q),
    ⟨g.symm.add ((G.wire_sym _).add (G.wire_sym _)),?_⟩,?_,?_⟩
  · intro v n
    have a : v ≠ (G.mate p).1 := fun e => hp.2 (e ▸ n)
    have b : v ≠ (G.mate q).1 := fun e => hq.2 (e ▸ n)
    rw [charge_add,charge_add,g.ends,charge_wire,charge_wire,pulse_off a,pulse_off b,
      add_zero,add_zero,twice]
  · intro z w
    rw [Pi.add_apply,g.out m w,zero_add,Pi.add_apply,wire_out hp w.1,wire_out hq w.1]
    rfl
  intro w u a i
  have f : (w,i) ≠ p := fun e => a ((show p.1 = w from (congrArg Prod.fst e).symm) ▸ l)
  have k : (w,i) ≠ q := fun e => a ((show q.1 = w from (congrArg Prod.fst e).symm) ▸ r)
  rw [Pi.add_apply,Pi.add_apply,g.inside _ a,wire_out hp u,wire_out hq u,pulse_off f,pulse_off k]
  rfl

def doors (G : Graph V) (s : Set V) (f : Dart V → ℕ) (i : ℕ) : Set V :=
  {v | ∃ p, G.Out s p ∧ p.1 = v ∧ f p = i}

theorem through_door {f : Dart V → ℕ} {i : ℕ} (h : Meets t (G.doors s f i)) :
    ∃ p, G.Out s p ∧ p.1 ∈ t ∧ f p = i := by
  obtain ⟨v,w,p,k,rfl,e⟩ := h
  exact ⟨p,k,w,e⟩

variable [Fintype V]
theorem Disc.cross (l : G.Disc s a) {f : Dart V → ℕ} (ord : Bit.Ordered f a) :
    AlternationFree G.Adj s (G.doors s f) := by
  intro i j k n ij jk kn U W u w c d ai bj ak bn
  obtain ⟨p,hp,pU,ep⟩ := through_door ai
  obtain ⟨q,hq,qW,eq⟩ := through_door bj
  obtain ⟨r,hr,rU,er⟩ := through_door ak
  obtain ⟨t,ht,tW,et⟩ := through_door bn
  obtain ⟨x,g,h,x0⟩ := extend_signal c u pU rU hp hr
  obtain ⟨y,e,m,y0⟩ := extend_signal d w qW tW hq ht
  by_contra bad
  have z : inter x y a = 0 := by
    apply l.separate g e
    intro v n
    by_cases hv : v ∈ U
    · exact Or.inr (y0 v n (fun b => bad ⟨v,hv,b⟩))
    exact Or.inl (x0 v n hv)
  rw [inter_congr (fun v b => h v ((l.spec v).mp b))
    (fun v b => m v ((l.spec v).mp b))] at z
  rw [alternating l.nd ord ((l.spec _).mpr hp) ((l.spec _).mpr hq) ((l.spec _).mpr hr)
    ((l.spec _).mpr ht) (by rwa [ep,eq]) (by rwa [eq,er]) (by rwa [er,et])] at z
  exact (by decide : (1 : Bit) ≠ 0) z

#print axioms Disc.cross

end
end SCG.Graph
