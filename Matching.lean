import Capacity
import Bounds
namespace FE
variable {P S : Type} {m r : Market P S} {x y : Pay P S} {k : P} {s : S}

-- Sharpness of the smallest market. With a single agent on either side
-- even changing the stable selection cannot help a receiver.
theorem minimal (small : Subsingleton P ∨ Subsingleton S) (hx : Stable m x)
    (ch : Changes m r s) (hy : Stable r y) (p : Pair r y k s) : m.b s k ≤ x.v s := by
  by_contra! gain
  have pos : 0 < m.a k s := by rw [← ch.1]; exact p.1
  have u := le_of_not_gt fun w => hx.2 k s ⟨w,gain⟩
  obtain ⟨t,q⟩ := hx.1.1 k (pos.trans_le u)
  have ne : t ≠ s := by rintro rfl; exact gain.ne q.2.2.2.symm
  rcases small with a|a
  · have top : y.u k < m.a k t := by
      rw [← p.2.2.1,ch.1]
      exact (u.trans q.2.2.1.ge).lt_of_ne fun e => ne (m.left k s t pos e).symm
    obtain ⟨i,b⟩ := hy.1.2 t (q.2.1.trans_le (localize ch hy ne k top))
    have e := a.elim i k
    subst i
    exact ne (b.slot p)
  exact ne (a.elim t s)

def SafeR (m r : Market P S) (x y : Pay P S) :=
  ∀ s, Changes m r s → ∀ i, Pair r y i s → m.b s i ≤ x.v s

def SafeP (m r : Market P S) (x y : Pay P S) :=
  SafeR m.rev r.rev x.rev y.rev

namespace Chain
abbrev Two := Fin 2
abbrev M2 := Market Two Two
def drop : M2 where
  a := fun i t => if i = 0 then (if t = 0 then 3 else 0) else pref i t
  b := priority
  left := by
    intro i s t
    by_cases e : i = 0
    · simp only [if_pos e]; split_ifs <;> simp_all
    · simp only [if_neg e]; exact (truth 1).left i s t
  right := (truth 1).right

theorem dropStable : Stable drop (diag 1) := by
  have p (i : Two) : Pair drop (diag 1) i i := by
    by_cases e : i = 0 <;> simp [Pair,drop,diag,pref,priority,e]
  refine ⟨⟨fun i _ => ⟨_,p i⟩,fun i _ => ⟨_,p i⟩⟩,?_⟩
  rintro i s ⟨l,_⟩
  simp only [drop,diag,pref] at l
  split_ifs at l <;> omega

theorem receiverLie {x y : Pay Two Two} (da : DA (truth 1) x)
    (h : Stable (only (1 : Two)) y) : ¬ SafeR (truth 1) (only (1 : Two)) x y := by
  intro safe
  rw [truthful da] at safe
  have bad := safe 0 (changed 1) 1 (force (by decide) h)
  exact (by decide : ¬ (truth 1).b 0 1 ≤ (diag 1).v 0) bad

theorem impossible (F : M2 → Pay Two Two) (h : ∀ m, Stable m (F m)) :
    ¬ ((∀ m r, SafeP m r (F m) (F r)) ∧ (∀ m r, SafeR m r (F m) (F r))) := by
  rintro ⟨pro,rec⟩
  have c : Changes (truth 1).rev drop.rev 0 :=
    ⟨rfl,fun _ ne => by simp [drop,Market.rev,ne,truth]⟩
  have pos : 0 < (F drop).u 0 :=
    (loneWolf dropStable (h drop) 0).mp (by decide)
  obtain ⟨t,p⟩ := (h drop).1.1 0 pos
  have eq : t = 0 := by
    by_contra ne
    have := p.1
    simp [drop,ne] at this
  subst t
  have a : 3 ≤ (F (truth 1)).u 0 := pro _ _ 0 c 0 p.rev
  have b : 2 ≤ (F (truth 1)).v 0 :=
    rec _ _ 0 (changed (1 : Two)) 1 (force (by decide) (h _))
  obtain ⟨s,q⟩ := (h (truth 1)).1.1 0 (by omega)
  have e : s = 0 := by
    by_contra ne
    rw [← q.2.2.1] at a
    simp [truth,pref,ne] at a
    split_ifs at a <;> omega
  subst s
  rw [← q.2.2.2] at b
  exact (by decide : ¬ 2 ≤ (truth 1).b 0 0) b
end Chain
end FE
