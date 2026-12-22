import HardyUpper

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F
variable {h i j b c m n k : ℕ} {x : F} {l : List Trees} {P f : ℕ → ℕ}

/-- The bound on notation length may itself grow by a whole tower at *each* step. -/
def Local (h : ℕ) : ℕ → F → List Trees → Prop
  | _,_,[] => True
  | b,x,y::l => y.val < x ∧ y.val.count ≤ b ∧ Local h (tower h b) y.val l

theorem Local.mono (u : Local h b x l) (v : b ≤ c) (p : h ≤ k) : Local k c x l := by
  induction l generalizing x b c with
  | nil => trivial
  | cons y l ih => exact ⟨u.1,u.2.1.trans v,ih u.2.2 ((tower.rise h v).trans (tower.height p _))⟩

theorem global_local (bound : ∀ t, f t ≤ tower h t)
    (u : Below f i x l) (v : tower h i ≤ b) : Local (h+1) b x l := by
  induction l generalizing i x b with
  | nil => trivial
  | cons y l ih =>
    exact ⟨u.1,(u.2.1.trans (bound _)).trans v,
      ih u.2.2 ((tower.shift h i).trans (Nat.pow_le_pow_right Nat.zero_lt_two
        (v.trans (tower.id_le h b))))⟩

theorem budget_grow (h : ℕ) (e : b ≤ m) (p : c ≤ m) :
    4*tower h b+c+1 ≤ tower (h+4) m := by
  have t := tower.rise h e
  have y := p.trans (tower.id_le h _)
  have z : tower h m < 2^(tower h m) := Nat.lt_two_pow_self
  have q : tower h m + 3 ≤ tower (h+3) m := by
    have a := tower.step h m
    have d := tower.step (h+1) m
    have b := tower.step (h+2) m
    exact (Nat.succ_le_succ (Nat.succ_le_succ a)).trans ((Nat.succ_le_succ d).trans b)
  refine le_trans ?_ (Nat.pow_le_pow_right Nat.zero_lt_two q)
  rw [Nat.pow_add]
  omega

theorem follow_local (run : Local h b x l) (ex : Rooted x) (e : 4*b+3*(h+4)+j ≤ m) :
    j+l.length ≤ value (stretch x) m := by
  induction l generalizing j b x m with
  | nil =>
    rw [List.length_nil,Nat.add_zero,value_eq (stretch_root ex)]
    exact (show j ≤ m by omega).trans (input_le ..)
  | cons y l ih =>
    obtain ⟨v,s,q⟩ := run
    have u := stretch_room y.property (h+4)
    have a : (stretch y.val ++ padTail (h+4)).count ≤ m :=
      (room_count y.val _).trans (by omega)
    obtain ⟨w,p,r⟩ := value_stop (stretch_root ex) u (spaced v _).le a
    obtain ⟨c,d,t⟩ := wait_many u w
    have g := (budget_grow h (b := b) (c := 3*(h+4)+j) (m := w) (by omega) (by omega)).trans d
    rw [r,t,List.length_cons,show j+(l.length+1) = (j+1)+l.length by omega]
    exact ih q y.property (by omega)

theorem spend_local (run : Local h (tower h n) x l) (ex : Rooted x)
    (c : 4*x.count+3*(h+4)+n ≤ m) : n+l.length ≤ hardy m := by
  have u := stretch_room ex (h+4)
  have q : (stretch x ++ padTail (h+4)).count ≤ m := (room_count x _).trans (by omega)
  obtain ⟨b,p,r⟩ := enter_hardy ⟨_,u⟩ q
  obtain ⟨d,w,t⟩ := wait_many u b
  have g := (budget_grow h (b := n) (c := 3*(h+4)+n) (m := b) (by omega) (by omega)).trans w
  rw [r,← value_eq u,t]
  exact follow_local run ex (by omega)

def LocalControl (P : ℕ → ℕ) : Prop :=
  ∃ h, ∀ n t, Multi (n+1) t →
    ∃ l, Local h (tower h n) (first (P n)) l ∧ t.length ≤ l.length

theorem Controlled.localControl (v : Controlled P) : LocalControl P := by
  obtain ⟨f,⟨h,b⟩,u⟩ := v
  refine ⟨h+1,fun n t e => ?_⟩
  obtain ⟨l,r,s⟩ := u n t e
  exact ⟨l,global_local b r (tower.step ..).le,s⟩

theorem local_certificate (v : LocalControl P) :
    ∃ h, ∀ n t, Multi (n+1) t → n+t.length ≤ hardy (12*P n+n+3*h+48) := by
  obtain ⟨h,u⟩ := v
  refine ⟨h+4,fun n t e => ?_⟩
  obtain ⟨l,r,s⟩ := u n t e
  refine (Nat.add_le_add_left s n).trans (spend_local r (first_rooted _) ?_)
  rw [first_count]
  omega

theorem local_upper [IsWellFounded _ (Next subcubic)] (v : LocalControl P) :
    ∃ h, ∀ n, n+scg n ≤ hardy (12*P n+n+3*h+48) := by
  obtain ⟨h,p⟩ := local_certificate v
  refine ⟨h,fun n => ?_⟩
  obtain ⟨t,q,e⟩ := scg_has n
  rw [← e]
  exact p n t q

#print axioms spend_local
#print axioms local_certificate
#print axioms local_upper

end
end SCG.Hardy
