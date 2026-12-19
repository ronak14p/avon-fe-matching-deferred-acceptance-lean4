import Incentives
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
namespace FE
open Finset
variable {P S : Type} {m r : Market P S} {x y : Pay P S} {s : S} {k : P}

def Changes (m r : Market P S) (s : S) := r.a = m.a ∧ ∀ t, t ≠ s → r.b t = m.b t

theorem localize (change : Changes m r s) (hy : Stable r y) {t : S} (ne : t ≠ s)
    (i : P) (w : y.u i < m.a i t) : m.b t i ≤ y.v t := by
  rw [← change.2 t ne]
  exact le_of_not_gt fun h => hy.2 i t ⟨by rw [change.1]; exact w,h⟩

variable [Fintype P]
def blockers (m : Market P S) (u : P → ℕ) (s : S) (b : ℕ) :=
  univ.filter fun i => u i < m.a i s ∧ b < m.b s i

-- Scores are true even if the reported scale or acceptability changed.
theorem budget (m : Market P S) (u : P → ℕ) (s : S) (old now cap : ℕ)
    (bound : ∀ i, m.b s i ≤ cap) (gain : old ≤ now) (top : now ≤ cap) :
    now - old + (blockers m u s now).card ≤ cap - old := by
  have h : (blockers m u s now).card ≤ (Ioc now cap).card := by
    apply card_le_card_of_injOn (m.b s)
    · intro i hi
      exact mem_Ioc.mpr ⟨(mem_filter.mp hi).2.2,bound i⟩
    · intro i hi j _ e
      exact m.right s i j (Nat.zero_lt_of_lt (mem_filter.mp hi).2.2) e
  rw [Nat.card_Ioc] at h
  omega

open scoped Classical in
noncomputable def truePay (m : Market P S) (y : Pay P S) (s : S) (k : P) : Pay P S :=
  ⟨y.u,fun t => if t = s then m.b s k else y.v t⟩

def gap [Fintype S] (m : Market P S) (z : Pay P S) :=
  ((univ : Finset (P × S)).filter fun w =>
    z.u w.1 < m.a w.1 w.2 ∧ z.v w.2 < m.b w.2 w.1).card

theorem revalue [Fintype S] (ch : Changes m r s) (hy : Stable r y)
    (p : Pair r y k s) (pos : 0 < m.b s k) :
    IR m (truePay m y s k) ∧
    gap m (truePay m y s k) = (blockers m y.u s (m.b s k)).card := by
  classical
  have pull {i t} (a : Pair r y i t) : Pair m (truePay m y s k) i t := by
    by_cases e : t = s
    · subst t
      have eq := a.agent p
      subst i
      exact ⟨by rw [← ch.1]; exact p.1,pos,by rw [← ch.1]; exact p.2.2.1,
        by simp [truePay]⟩
    · exact ⟨by rw [← ch.1]; exact a.1,by rw [← ch.2 t e]; exact a.2.1,
        by rw [← ch.1]; exact a.2.2.1,by simp [truePay,e,← ch.2 t e,a.2.2.2]⟩
  refine ⟨⟨fun i h => (hy.1.1 i h).imp fun _ a => pull a,?_⟩,?_⟩
  · intro t h
    by_cases e : t = s
    · subst t; exact ⟨_,pull p⟩
    simp [truePay,e] at h
    exact (hy.1.2 t h).imp fun _ a => pull a
  · symm
    apply card_bij (fun i _ => (i,s))
    · intro i h
      exact mem_filter.mpr ⟨mem_univ _,by simpa [truePay] using (mem_filter.mp h).2⟩
    · intro i _ j _ e
      exact congrArg Prod.fst e
    · rintro ⟨i,t⟩ h
      have a := (mem_filter.mp h).2
      by_cases e : t = s
      · subst t; exact ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa [truePay] using a⟩,rfl⟩
      simp [truePay,e] at a
      exact (a.2.not_ge (localize ch hy e i a.1)).elim

theorem gainGap [Fintype S] (change : Changes m r s) (hy : Stable r y) (p : Pair r y k s)
    (pos : 0 < m.b s k) (x : Pay P S) (cap : ℕ) (bound : ∀ i, m.b s i ≤ cap)
    (gain : x.v s ≤ m.b s k) :
    IR m (truePay m y s k) ∧
    m.b s k - x.v s + gap m (truePay m y s k) ≤ cap - x.v s := by
  obtain ⟨ir,e⟩ := revalue change hy p pos
  rw [e]
  exact ⟨ir,budget m y.u s _ _ _ bound gain (bound k)⟩

namespace Chain
variable {n : ℕ}
def pref (i t : Fin (n+1)) : ℕ :=
  if t = i then 3 else if t = 0 then 2 else if t.val = i.val + 1 then 1 else 0
def priority (t i : Fin (n+1)) : ℕ :=
  if t = 0 then (if i = 0 then 1 else n+2-i.val)
  else if t.val = i.val + 1 then 2 else if t = i then 1 else 0

def truth (n : ℕ) : Market (Fin (n+1)) (Fin (n+1)) where
  a := pref
  b := priority
  left := by
    intro i s t
    have zero : (0 : Fin (n+1)).val = 0 := rfl
    unfold pref
    split_ifs <;> intro a b <;> try omega
    all_goals contradiction
  right := by
    intro t i j
    have zero : (0 : Fin (n+1)).val = 0 := rfl
    unfold priority
    split_ifs <;> intro a b <;> try omega
    all_goals contradiction

def diag (n : ℕ) : Pay (Fin (n+1)) (Fin (n+1)) := ⟨fun _ => 3,fun _ => 1⟩
theorem diagonal (n : ℕ) : Stable (truth n) (diag n) := by
  have p (i : Fin (n+1)) : Pair (truth n) (diag n) i i := by
    by_cases h : i = 0 <;> simp [Pair,truth,diag,pref,priority,h]
  exact ⟨⟨fun i _ => ⟨_,p i⟩,fun i _ => ⟨_,p i⟩⟩,by
    rintro i s ⟨h,_⟩
    change 3 < pref i s at h
    unfold pref at h
    split_ifs at h <;> omega⟩

theorem truthful {x : Pay (Fin (n+1)) (Fin (n+1))} (hx : DA (truth n) x) : x = diag n := by
  apply unique hx.stable (diagonal n) (optimal hx (diagonal n))
  intro i
  by_contra! h
  obtain ⟨t,p⟩ := hx.stable.1.1 i (Nat.zero_lt_of_lt h)
  rw [← p.2.2.1] at h
  change 3 < pref i t at h
  unfold pref at h
  split_ifs at h <;> omega

def only (k : Fin (n+1)) : Market (Fin (n+1)) (Fin (n+1)) where
  a := pref
  b := fun t i => if t = 0 then (if i = k then 1 else 0) else priority t i
  left := (truth n).left
  right := by
    intro t i j
    by_cases e : t = 0
    · simp [e]; split_ifs <;> simp_all
    · simp only [if_neg e]; exact (truth n).right t i j

theorem changed (k : Fin (n+1)) : Changes (truth n) (only k) 0 :=
  ⟨rfl,fun _ ne => by simp [only,ne,truth]⟩

def shift (k : Fin (n+1)) : Pay (Fin (n+1)) (Fin (n+1)) :=
  ⟨fun i => if i < k then 1 else if i = k then 2 else 3,
   fun t => if t = 0 then 1 else if t ≤ k then 2 else 1⟩

theorem shifted {k : Fin (n+1)} (hk : k ≠ 0) : Stable (only k) (shift k) := by
  have zero : (0 : Fin (n+1)).val = 0 := rfl
  have first : Pair (only k) (shift k) k 0 := by
    simp [Pair,only,shift,pref, Ne.symm hk]
  have mid (i t : Fin (n+1)) (l : i < k) (e : t.val = i.val + 1) :
      Pair (only k) (shift k) i t := by
    have a : t ≠ 0 := by omega
    have b : t ≠ i := by omega
    have c : t ≤ k := by omega
    simp [Pair,only,shift,pref,priority,a,b,c,l,e]
  have last (i : Fin (n+1)) (l : k < i) : Pair (only k) (shift k) i i := by
    have a : i ≠ 0 := by omega
    simp [Pair,only,shift,pref,priority,a,l.not_ge,l.ne',l.not_gt]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i _
    rcases lt_trichotomy i k with l|e|l
    · exact ⟨_,mid i ⟨i.val+1,by omega⟩ l rfl⟩
    · subst i; exact ⟨_,first⟩
    · exact ⟨_,last i l⟩
  · intro t _
    by_cases z : t = 0
    · subst t; exact ⟨_,first⟩
    rcases le_or_gt t k with l|l
    · exact ⟨_,mid ⟨t.val-1,by omega⟩ t (by change t.val - 1 < k.val; omega) (by change t.val = t.val - 1 + 1; omega)⟩
    · exact ⟨_,last t l⟩
  · intro i t
    simp only [Block,only,shift,pref,priority]
    split_ifs <;> omega

variable {q : Market (Fin (n+1)) (Fin (n+1))} {z : Pay (Fin (n+1)) (Fin (n+1))}
    {k : Fin (n+1)}

theorem force (hk : k ≠ 0) (h : Stable (only k) z) : Pair (only k) z k 0 := by
  have pos : 0 < z.v 0 := (loneWolf (shifted hk).rev h.rev 0).mp (by simp [Pay.rev,shift])
  obtain ⟨i,p⟩ := h.1.2 0 pos
  have e := p.2.1
  simp [only] at e
  split at e
  · rename_i eq; subst i; exact p
  · contradiction

theorem cascade (ch : Changes (truth n) q 0) (h : Stable q z) (p : Pair q z k 0)
    (i : Fin (n+1)) (l : i < k) :
    ∃ t, t.val = i.val + 1 ∧ Pair q z i t := by
  have zero : (0 : Fin (n+1)).val = 0 := rfl
  have nothome : ¬ Pair q z i i := by
    intro home
    by_cases e : i = 0
    · have a := home.agent (show Pair q z k i by rw [e]; exact p)
      exact l.ne a
    let j : Fin (n+1) := ⟨i.val-1,by omega⟩
    have a : j.val = i.val - 1 := rfl
    obtain ⟨t,b,r⟩ := cascade ch h p j (by omega)
    have eq : t = i := by omega
    subst t
    have := r.agent home
    omega
  let t : Fin (n+1) := ⟨i.val+1,by omega⟩
  have a : t.val = i.val+1 := rfl
  have b : t ≠ 0 := by omega
  have c : t ≠ i := by omega
  have up : 1 ≤ z.u i := by
    by_contra! low
    have w : z.u i < (truth n).a i t := by simp [truth,pref,a,b,c,low]
    have high := localize ch h b i w
    have two : 2 ≤ z.v t := by simpa [truth,priority,b,a] using high
    obtain ⟨j,r⟩ := h.1.2 t (by omega)
    have e := r.2.2.2
    rw [ch.2 t b] at e
    have ji : j = i := by
      simp only [truth,priority,if_neg b] at e
      split_ifs at e <;> omega
    subst j
    exact low.not_ge r.up
  obtain ⟨s,r⟩ := h.1.1 i up
  have d : s ≠ i := by rintro rfl; exact nothome r
  have e : s ≠ 0 := by rintro rfl; exact l.ne (r.agent p)
  have pos := r.1
  rw [ch.1] at pos
  simp [truth,pref,d,e] at pos
  split at pos
  · exact ⟨s,by assumption,r⟩
  · contradiction
termination_by i.val

theorem frontier (ch : Changes (truth n) q 0) (h : Stable q z) (p : Pair q z k 0)
    (hk : k ≠ 0) :
    blockers (truth n) z.u 0 (priority 0 k) = Ioo 0 k ∧
    priority 0 k - 1 + (blockers (truth n) z.u 0 (priority 0 k)).card = n := by
  have zero : (0 : Fin (n+1)).val = 0 := rfl
  have setEq : blockers (truth n) z.u 0 (priority 0 k) = Ioo 0 k := by
    ext i
    simp only [blockers,mem_filter,mem_univ,true_and,mem_Ioo]
    constructor
    · rintro ⟨_,b⟩
      simp only [truth,priority,if_neg hk] at b
      split_ifs at b <;> omega
    · rintro ⟨lo,hi⟩
      obtain ⟨t,e,r⟩ := cascade ch h p i hi
      have a : t ≠ i := by omega
      have b : t ≠ 0 := by omega
      have u := r.2.2.1
      rw [ch.1] at u
      simp [truth,pref,a,b,e] at u
      simp [truth,pref,priority,hk,lo.ne,lo.ne',← u]
      omega
  refine ⟨setEq,?_⟩
  rw [setEq,Fin.card_Ioo]
  simp [priority,hk]
  omega

theorem attainable (hk : k ≠ 0) :
    ∃ y, DA (only k) y ∧ Pair (only k) y k 0 ∧
      blockers (truth n) y.u 0 (priority 0 k) = Ioo 0 k ∧
      priority 0 k - 1 + (blockers (truth n) y.u 0 (priority 0 k)).card = n := by
  obtain ⟨y,h⟩ := existsDA (only k)
  have p := force hk h.stable
  exact ⟨y,h,p,frontier (changed k) h.stable p hk⟩
theorem exactTradeoff {x : Pay (Fin (n+1)) (Fin (n+1))} (da : DA (truth n) x)
    (g : ℕ) (pos : 0 < g) (le : g ≤ n) :
    ∃ k y, Changes (truth n) (only k) 0 ∧ DA (only k) y ∧ Pair (only k) y k 0 ∧
      (truth n).b 0 k - x.v 0 = g ∧
      gap (truth n) (truePay (truth n) y 0 k) = n - g := by
  let k : Fin (n+1) := ⟨n+1-g,by omega⟩
  have val : k.val = n+1-g := rfl
  have ne : k ≠ 0 := by
    have zero : (0 : Fin (n+1)).val = 0 := rfl
    omega
  obtain ⟨y,d,p,_,e⟩ := attainable ne
  have gain : priority 0 k - 1 = g := by simp [priority,ne]; omega
  rw [truthful da]
  refine ⟨k,y,changed k,d,p,gain,?_⟩
  have priorityPos : 0 < (truth n).b 0 k := by
    change 0 < priority 0 k
    omega
  rw [(revalue (changed k) d.stable p priorityPos).2]
  change (blockers (truth n) y.u 0 (priority 0 k)).card = n-g
  omega

end Chain
end FE
