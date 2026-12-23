import FreeForkTurn
/-!
The first open three-column family. Each fixed term has an exact
finite maximum for the length of a shared row-1 and row-2 chain.
-/
namespace BM.Table.Free.Fork
set_option autoImplicit false
variable {P Q : Table 3} {i j k r : Nat} {d : Nat → Nat}

def seed : Table 3 := ofList 3 [[0,0,0],[0,1,1],[2,2,2]]

theorem seed_live : seed.Live := by decide
theorem diag_live : (diag 3 2).Live := by decide

theorem size (k : Nat) : (seed.expand k).n = k+2 := by
  rw [seed_live.expand_n]
  change 3-1+k*1 = k+2
  omega

theorem diag_size (k : Nat) : ((diag 3 2).expand k).n = k+1 := by
  rw [diag_live.expand_n]
  change 2-1+k*1 = k+1
  omega

theorem first (k r : Nat) : (seed.expand k).p 1 r = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((seed.expand k).lt (by decide : 0 < 1) r))

theorem third (hi : 2 ≤ i) (hn : i ≤ k+2) : (seed.expand k).p i 3 = 1 := by
  have h := seed_live.expand_head (show i-2 ≤ k by omega) (show seed.top ≤ 3 by decide)
  change (seed.expand k).p (2+(i-2)*1) 3 = 1 at h
  rwa [show 2+(i-2)*1 = i by omega] at h

theorem link (hi : 3 ≤ i) (hn : i ≤ k+2) (hr : 1 ≤ r) (hl : r ≤ 2) :
    (seed.expand k).p i r = i-1 := by
  have h := seed_live.expand_link (show i-3+1 ≤ k by omega)
    (show r < seed.top by change r < 3;omega)
  have t : seed.p seed.n r = 2 := by
    rcases (show r=1 ∨ r=2 by omega) with a|a <;> rw [a] <;> rfl
  rw [t] at h
  change (seed.expand k).p (2+(i-3+1)*1) r = move 2 ((i-3)*1) 2 at h
  rwa [show 2+(i-3+1)*1=i by omega,move_self,show 2+(i-3)*1=i-1 by omega] at h

theorem diag_link (hi : 2 ≤ i) (hn : i ≤ k+1) (hr : 1 ≤ r) (hl : r ≤ 2) :
    ((diag 3 2).expand k).p i r = i-1 := by
  have h := diag_live.expand_link (show i-2+1 ≤ k by omega)
    (show r < (diag 3 2).top by change r < 3;omega)
  rw [diag_p (by simp) (by omega)] at h
  change ((diag 3 2).expand k).p (1+(i-2+1)*1) r = move 1 ((i-2)*1) 1 at h
  rwa [show 1+(i-2+1)*1=i by omega,move_self,show 1+(i-2)*1=i-1 by omega] at h

theorem diag_zero (hi : 1 ≤ i) (hn : i ≤ k+1) :
    ((diag 3 2).expand k).p i 3 = 0 := by
  have h := diag_live.expand_head (show i-1 ≤ k by omega) (show (diag 3 2).top ≤ 3 by decide)
  change ((diag 3 2).expand k).p (1+(i-1)*1) 3 = 0 at h
  rwa [show 1+(i-1)*1=i by omega] at h

def shift (i : Nat) := if i = 0 then 0 else i+1

theorem exact_lower (k : Nat) :
    Thin ((diag 3 2).expand k) (seed.expand k) shift := by
  apply Thin.ofEdges
  · rfl
  · rw [diag_size,size];simp [shift]
  · intro i j h _
    unfold shift;split <;> split <;> omega
  intro i hi r hr hp
  rw [diag_size] at hi
  have h := ((diag 3 2).expand k).lt_of_ne (Nat.ne_of_gt hp)
  have r3 := (((diag 3 2).expand k).bound hr (Nat.ne_of_gt hp)).2.1
  have r2 : r ≤ 2 := by
    by_cases b : r=3
    · rw [b,diag_zero (by omega) hi] at hp;omega
    omega
  rw [diag_link (by omega) hi hr r2,shift,if_neg (by omega),
      link (by omega) (by omega) hr r2,shift,if_neg (by omega)]
  omega

theorem lower [Rank 3] : diag 3 2 ≼ʳ seed := by
  apply Weak.of_terms
  intro i _
  exact (exact_lower i).rank.thenBelow (expand_below seed_live.npos i)

theorem line (k : Nat) : Cert (seed.expand k) (fun i => i-2) k := by
  intro i hi
  rw [size] at hi
  have base : home (seed.expand k) 1 = 1 := by simp only [home,first,if_true]
  by_cases t : i = 0
  · subst i;constructor <;> simp
  by_cases u : i = 1
  · subst i;constructor <;> simp [first]
  by_cases v : i = 2
  · subst i
    have l : (seed.expand k).p 2 1 = 0 := expand_old (by decide : 2 < seed.n) k 1
    have m : (seed.expand k).p 2 2 = 1 := expand_old (by decide : 2 < seed.n) k 2
    have g : (seed.expand k).p 2 3 = 1 := third (by decide) hi
    constructor <;> simp [l,m,g,base]
  have b : home (seed.expand k) (i-1) = 1 := by
    unfold home
    rw [third (by omega) (by omega),if_neg (by decide)]
  constructor
  · omega
  all_goals simp only [link (by omega : 3 ≤ i) hi (by decide : 1 ≤ 1) (by decide : 1 ≤ 2),
    link (by omega : 3 ≤ i) hi (by decide : 1 ≤ 2) (by decide : 2 ≤ 2),
    third (by omega : 2 ≤ i) hi,b,base,implies_true] <;> omega

/-- Even arbitrary ancestor hits in a descendant cannot extend that diagonal. -/
theorem longest (s : Desc (seed.expand k) P)
    {f : Nat → Nat} (e : Emb ((diag 3 2).expand j) P f) : j ≤ k := by
  obtain ⟨d,c⟩ := (line k).desc s
  have v := diag_size j
  have r (i : Nat) (hi : i < j) (w : Nat) (a : 1 ≤ w) (b : w ≤ 2) :
      Chain P w (f (i+1+1)) (f (i+1)) := by
    have m := e.edge (show i+1+1 ≤ ((diag 3 2).expand j).n by omega) w a
    rw [diag_link (by omega) (by omega) a b,Nat.add_sub_cancel] at m
    exact m
  exact c.bound (e := fun i => f (i+1)) (e.size (by omega)) (e.pos (by omega) (by omega))
    (fun _ h => e.mono (by omega) (by omega)) (fun i h => r i h 1 (by decide) (by decide))
    (fun i h => r i h 2 (by decide) (by decide))

#print axioms exact_lower
#print axioms lower
#print axioms longest

end BM.Table.Free.Fork
