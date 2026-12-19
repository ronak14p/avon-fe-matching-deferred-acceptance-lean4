import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sups

namespace FE
open Finset
variable {P S : Type}

structure Market (P S : Type) where
  a : P → S → ℕ
  b : S → P → ℕ
  left : ∀ i s t, 0 < a i s → a i s = a i t → s = t
  right : ∀ s i j, 0 < b s i → b s i = b s j → i = j

structure Pay (P S : Type) where
  u : P → ℕ
  v : S → ℕ

variable (m : Market P S) (x : Pay P S)
def Pair (i : P) (s : S) : Prop :=
  0 < m.a i s ∧ 0 < m.b s i ∧ m.a i s = x.u i ∧ m.b s i = x.v s

def IR : Prop :=
  (∀ i, 0 < x.u i → ∃ s, Pair m x i s) ∧ (∀ s, 0 < x.v s → ∃ i, Pair m x i s)

def Block (i : P) (s : S) : Prop := x.u i < m.a i s ∧ x.v s < m.b s i
def Stable : Prop := IR m x ∧ ∀ i s, ¬ Block m x i s

variable {m x} {i j : P} {s t : S}
theorem Pair.slot (h : Pair m x i s) (k : Pair m x i t) : s = t :=
  m.left i s t h.1 (h.2.2.1.trans k.2.2.1.symm)
theorem Pair.agent (h : Pair m x i s) (k : Pair m x j s) : i = j :=
  m.right s i j h.2.1 (h.2.2.2.trans k.2.2.2.symm)
theorem Pair.up (h : Pair m x i s) : 0 < x.u i := h.2.2.1 ▸ h.1
theorem Pair.vp (h : Pair m x i s) : 0 < x.v s := h.2.2.2 ▸ h.2.1

-- Saturation by a finite injection, phrased without a choice of partner map.
theorem cover {A B : Type} [Finite A] {D : A → Prop} {R : A → B → Prop}
    {T : B → A → Prop} (uniq : ∀ ⦃a a' b⦄, R a b → R a' b → a = a')
    (inj : ∀ ⦃b b' a⦄, T b a → T b' a → b = b')
    (go : ∀ a, D a → ∃ b, R a b ∧ ∃ c, D c ∧ T b c) {a : A} (ha : D a) :
    ∃ d b, D d ∧ R d b ∧ T b a := by
  classical
  have ex (z : Subtype D) : ∃ b, R z.val b ∧ ∃ c : Subtype D, T b c.val := by
    obtain ⟨b,r,c,h,k⟩ := go z.val z.property
    exact ⟨b,r,⟨c,h⟩,k⟩
  choose f hf using ex
  choose g hg using fun z => (hf z).2
  have gi : Function.Injective g := by
    intro u v e
    have eq : f u = f v := inj (hg u) (by rw [e]; exact hg v)
    exact Subtype.ext (uniq (hf u).1 (eq.symm ▸ (hf v).1))
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective gi ⟨a,ha⟩
  exact ⟨z.val,f z,z.property,(hf z).1,by simpa [hz] using hg z⟩

variable [Fintype S] (m)
def available (c : S → ℕ) (i : P) : Finset S :=
  univ.filter fun s => 0 < m.b s i ∧ c s ≤ m.b s i

def state (c : S → ℕ) : Pay P S :=
  ⟨fun i => (available m c i).sup (m.a i), c⟩

variable {m} {c d : S → ℕ}
theorem eligible (h : 0 < m.b s i) (k : c s ≤ m.b s i) :
    m.a i s ≤ (state m c).u i :=
  le_sup (f := m.a i) (show s ∈ available m c i from mem_filter.mpr ⟨mem_univ _,h,k⟩)

theorem bestDown (le : ∀ s, c s ≤ d s) (i : P) : (state m d).u i ≤ (state m c).u i := by
  apply Finset.sup_le
  intro t ht
  obtain ⟨_,h,k⟩ := mem_filter.mp ht
  exact eligible h ((le t).trans k)

structure Step (m : Market P S) [Fintype S] (c d : S → ℕ) (i : P) (s : S) : Prop where
  pos : 0 < m.a i s
  top : m.a i s = (state m c).u i
  raise : c s < m.b s i
  atSlot : d s = m.b s i
  away : ∀ t, t ≠ s → d t = c t

-- Each move batches the skips over receivers already holding a better offer.
inductive Run (m : Market P S) [Fintype S] : ℕ → (S → ℕ) → Prop
  | start : Run m 0 (fun _ => 0)
  | next {n c d i s} : Run m n c → Step m c d i s → Run m (n+1) d

variable {n : ℕ}
theorem Step.mono (h : Step m c d i s) (t : S) : c t ≤ d t := by
  by_cases e : t = s
  · rw [e,h.atSlot]; exact h.raise.le
  · exact (h.away t e).ge

theorem Step.kept (h : Step m c d i s) (p : Pair m (state m c) j t) (ne : t ≠ s) :
    Pair m (state m d) j t := by
  have e := (h.away t ne).trans p.2.2.2.symm
  exact ⟨p.1,p.2.1,le_antisymm (eligible p.2.1 e.le)
    ((bestDown h.mono j).trans p.2.2.1.ge),e.symm⟩

theorem Step.newPair (h : Step m c d i s) : Pair m (state m d) i s :=
  ⟨h.pos,Nat.zero_lt_of_lt h.raise,
    le_antisymm (eligible (Nat.zero_lt_of_lt h.raise) h.atSlot.le)
      ((bestDown h.mono i).trans h.top.ge), h.atSlot.symm⟩

theorem Run.held (r : Run m n c) : ∀ t, 0 < c t → ∃ j, Pair m (state m c) j t := by
  induction r with
  | start => simp
  | @next n c d i s _ h ih =>
    intro t ht
    by_cases e : t = s
    · subst t; exact ⟨_, h.newPair⟩
    rw [h.away t e] at ht
    obtain ⟨j,p⟩ := ih t ht
    exact ⟨j,h.kept p e⟩

theorem Run.stable (r : Run m n c) (stop : ¬ ∃ d i s, Step m c d i s) :
    Stable m (state m c) := by
  classical
  refine ⟨⟨?_, r.held⟩, ?_⟩
  · intro i hi
    have ne : (available m c i).Nonempty := by
      by_contra hn
      simp [state,not_nonempty_iff_eq_empty.mp hn] at hi
    obtain ⟨s,hs,e⟩ := exists_mem_eq_sup _ ne (m.a i)
    obtain ⟨_,hb,hc⟩ := mem_filter.mp hs
    have top : m.a i s = (state m c).u i := e.symm
    have pos := top.symm ▸ hi
    rcases hc.eq_or_lt with eq|lt
    · exact ⟨s,pos,hb,top,eq.symm⟩
    exact (stop ⟨Function.update c s (m.b s i),i,s,pos,top,lt,
      Function.update_self ..,fun _ ne => Function.update_of_ne ne ..⟩).elim
  · rintro i s ⟨a,b⟩
    exact a.not_ge (eligible (Nat.zero_lt_of_lt b) b.le)

variable [Fintype P]
def passed (m : Market P S) (c : S → ℕ) :=
  (univ : Finset (P × S)).filter fun z => 0 < m.b z.2 z.1 ∧ m.b z.2 z.1 ≤ c z.2

theorem Step.growth (h : Step m c d i s) : (passed m c).card < (passed m d).card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨u,a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨u,a,b.trans (h.mono _)⟩
  · intro sub
    have hd : (i,s) ∈ passed m d :=
      mem_filter.mpr ⟨mem_univ _,Nat.zero_lt_of_lt h.raise,h.atSlot.ge⟩
    exact h.raise.not_ge (mem_filter.mp (sub hd)).2.2

theorem Run.bound (r : Run m n c) : n ≤ Fintype.card P * Fintype.card S := by
  have h : n ≤ (passed m c).card := by
    induction r with
    | start => exact Nat.zero_le _
    | next _ st ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih st.growth)
  simpa [Fintype.card_prod] using h.trans (card_le_univ _)

def DA (m : Market P S) (x : Pay P S) : Prop :=
  ∃ n c, Run m n c ∧ (¬ ∃ d i s, Step m c d i s) ∧ x = state m c

inductive Continues (m : Market P S) [Fintype S] : (S → ℕ) → ℕ → (S → ℕ) → Prop
  | done {c : S → ℕ} : Continues m c 0 c
  | more {c d e : S → ℕ} {i : P} {s : S} {k : ℕ} : Step m c d i s → Continues m d k e → Continues m c (k+1) e

theorem finish {n : ℕ} {c : S → ℕ} (r : Run m n c) :
    ∃ k d, Run m k d ∧ Continues m c (k-n) d ∧ n ≤ k ∧ (∀ s, c s ≤ d s) ∧ k ≤ Fintype.card P * Fintype.card S ∧ ¬ ∃ e i s, Step m d e i s := by
  by_cases h : ∃ d i s, Step m c d i s
  · obtain ⟨d,i,s,st⟩ := h
    obtain ⟨k,e,run,cont,le,up,bd,stop⟩ := finish (r.next st)
    refine ⟨k,e,run, ?_,Nat.le_of_succ_le le,fun t => (st.mono t).trans (up t),bd,stop⟩
    rw [show k-n = k-(n+1)+1 by omega]
    exact .more st cont
  exact ⟨n,c,r,by rw [Nat.sub_self]; exact .done,le_rfl,fun _ => le_rfl,r.bound,h⟩
termination_by Fintype.card P * Fintype.card S - n
decreasing_by have := (r.next st).bound; omega

theorem existsDA (m : Market P S) : ∃ x, DA m x := by
  obtain ⟨k,d,r,_,_,_,_,h⟩ := finish (Run.start (m := m))
  exact ⟨_,k,d,r,h,rfl⟩

omit [Fintype P] in
theorem DA.stable (h : DA m x) : Stable m x := by
  obtain ⟨_,_,r,stop,rfl⟩ := h
  exact r.stable stop
end FE
