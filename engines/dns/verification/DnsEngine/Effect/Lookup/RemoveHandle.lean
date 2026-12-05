import FictionetEngineDns
import DnsEngine.Effect.Slots.Slot
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Slots.FindFrom
import DnsEngine.Effect.Slots.Find

/-! # `lookup::remove_handle`, the one place proofs read it

Every lookup with handle `handle` leaves the list, the others keeping their
order, and the call answers the credits they held (`pendingCredits`: two per
unit of work left, plus one). The search finds the first such lookup; while
the position found is below the count, its credits are added (`Gain`), the
entry is removed (`Slots::remove_at`) and the search goes on from that
position (`Slots::find_from`). `RemoveHandleFrom` states that loop as a
relation over its rounds; `remove_handle_effect` is the only proof that reads
the loop `lookup.remove_handle_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Lookup

variable {L S A : Usize}

/-- The credits a round adds: the row at slot `sl` gives two per unit of work
left plus one; a slot past the table gives none. -/
inductive Gain (s : slots.Slots (Pending S A) L) (sl : Usize) (credits : U64) : U64 → Prop
  | outside (h : L.val ≤ sl.val) : Gain s sl credits credits
  | row {q : Pending S A} {w w1 c : U64} (h : sl.val < L.val)
      (read : Array.index_usize s.rows sl = ok q)
      (twice : 2#u64 * UScalar.cast .U64 q.remaining = ok w) (one : w + 1#u64 = ok w1)
      (add : credits + w1 = ok c) : Gain s sl credits c

/-- The rounds of `remove_handle` from position `at_`, with the credits so far. -/
inductive RemoveHandleFrom (handle : U64) :
    slots.Slots (Pending S A) L → U64 → Usize → U64 → slots.Slots (Pending S A) L → Prop
  | done {s : slots.Slots (Pending S A) L} {credits : U64} {at_ : Usize}
      (h : s.count.val ≤ at_.val) : RemoveHandleFrom handle s credits at_ credits s
  | step {s s1 s' : slots.Slots (Pending S A) L} {credits c1 credits' : U64} {at_ at1 sl : Usize}
      (h : at_.val < s.count.val)
      (slot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s at_ = ok sl)
      (gain : Gain s sl credits c1)
      (rm : slots.Slots.remove_at (Pending.Insts.CoreMarkerCopy S A) s at_ = ok s1)
      (find : slots.Slots.find_from (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s1 handle at_ = ok at1)
      (rest : RemoveHandleFrom handle s1 c1 at1 credits' s') :
      RemoveHandleFrom handle s credits at_ credits' s'

section
unseal Result

private theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

private def Rets {γ : Type} (call : Result γ) (P : γ → Prop) : Prop := ∀ r, call = ok r → P r

private theorem rets_admissible {γ : Type} (P : γ → Prop) :
    Lean.Order.admissible (fun call : Result γ => Rets call P) := by
  apply Lean.Order.admissible_pi
  intro r
  exact returns_admissible r (P r)

private theorem rets_admissible3 {α β δ : Sort _} {γ : Type} (P : α → β → δ → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → δ → Result γ => ∀ a b d, Rets (f a b d) (P a b d)) := by
  apply Lean.Order.admissible_pi
  intro a
  apply Lean.Order.admissible_apply (fun a (g : β → δ → Result γ) => ∀ b d, Rets (g b d) (P a b d)) a
  apply Lean.Order.admissible_pi
  intro b
  apply Lean.Order.admissible_apply (fun b (g : δ → Result γ) => ∀ d, Rets (g d) (P a b d)) b
  apply Lean.Order.admissible_pi
  intro d
  exact Lean.Order.admissible_apply (fun d (g : Result γ) => Rets g (P a b d)) d
    (rets_admissible (P a b d))

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem gain_sound (s : slots.Slots (Pending S A) L) (sl : Usize) (credits c : U64)
    (h : (if sl < L then do
        let p ← Array.index_usize s.rows sl
        let i ← lift (UScalar.cast .U64 p.remaining)
        let i1 ← 2#u64 * i
        let i2 ← i1 + 1#u64
        credits + i2
      else ok credits : Result U64) = ok c) : Gain s sl credits c := by
  split at h
  · rename_i hs
    obtain ⟨q, hq, h⟩ := bind_ok_inv h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    simp only [lift, ok.injEq] at hi
    subst hi
    obtain ⟨w, hw, h⟩ := bind_ok_inv h
    obtain ⟨w1, hw1, h⟩ := bind_ok_inv h
    exact .row hs hq hw hw1 h
  · rename_i hs
    rw [ok.injEq] at h
    subst h
    exact .outside (by scalar_tac)

private theorem gain_complete (s : slots.Slots (Pending S A) L) (sl : Usize) (credits c : U64)
    (h : Gain s sl credits c) :
    (if sl < L then do
        let p ← Array.index_usize s.rows sl
        let i ← lift (UScalar.cast .U64 p.remaining)
        let i1 ← 2#u64 * i
        let i2 ← i1 + 1#u64
        credits + i2
      else ok credits : Result U64) = ok c := by
  cases h with
  | outside h => simp only [show ¬ (sl < L) from Nat.not_lt.mpr h, ↓reduceIte]
  | row h read twice one add =>
    simp only [show sl < L from h, ↓reduceIte, read, lift, bind_ok, twice, one, add]

/-- A finished loop is a run of rounds. -/
private theorem loop_sound (handle : U64) :
    ∀ (s : slots.Slots (Pending S A) L) (credits : U64) (at_ : Usize),
      Rets (lookup.remove_handle_loop s handle credits at_) (fun r =>
        RemoveHandleFrom handle s credits at_ r.2.2.2
          { s with rows := r.1, order := r.2.1, count := r.2.2.1 }) := by
  apply lookup.remove_handle_loop.fixpoint_induct
    (motive := fun f => ∀ (s : slots.Slots (Pending S A) L) (credits : U64) (at_ : Usize),
      Rets (f s credits at_) (fun r =>
        RemoveHandleFrom handle s credits at_ r.2.2.2
          { s with rows := r.1, order := r.2.1, count := r.2.2.1 }))
  · exact rets_admissible3 (fun (s : slots.Slots (Pending S A) L) (credits : U64)
      (at_ : Usize) (r : Array (Pending S A) L × Array U16 L × Usize × U64) =>
      RemoveHandleFrom handle s credits at_ r.2.2.2
        { s with rows := r.1, order := r.2.1, count := r.2.2.1 })
  · intro f ih s credits at_ r h
    dsimp only at h
    split at h
    · rename_i hlt
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      obtain ⟨s1, hrm, h⟩ := bind_ok_inv h
      obtain ⟨at1, hfind, h⟩ := bind_ok_inv h
      exact .step hlt hsl (gain_sound s sl credits c1 hc1) hrm hfind (ih s1 c1 at1 r h)
    · rename_i hge
      rw [ok.injEq] at h
      subst h
      exact .done (by scalar_tac)

/-- A run of rounds is what the loop answers. -/
private theorem loop_complete (handle : U64) {s s' : slots.Slots (Pending S A) L}
    {credits credits' : U64} {at_ : Usize}
    (h : RemoveHandleFrom handle s credits at_ credits' s') :
    lookup.remove_handle_loop s handle credits at_ = ok (s'.rows, s'.order, s'.count, credits') := by
  induction h with
  | @done s credits at_ h =>
    unfold lookup.remove_handle_loop
    simp only [show ¬ (at_ < s.count) from Nat.not_lt.mpr h, ↓reduceIte]
  | @step s s1 s' credits c1 credits' at_ at1 sl h slot gain rm find _ ih =>
    unfold lookup.remove_handle_loop
    simp only [show at_ < s.count from h, ↓reduceIte, slot, bind_ok]
    rw [gain_complete s sl credits c1 gain, bind_ok, rm, bind_ok, find, bind_ok, ih]

/-- The effect of `lookup::remove_handle`: the first search, then the rounds
from no credits. -/
theorem remove_handle_effect (s s' : slots.Slots (Pending S A) L) (handle credits : U64) :
    lookup.remove_handle s handle = ok (credits, s') ↔
      ∃ at_, slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
          (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) s handle = ok at_ ∧
        RemoveHandleFrom handle s 0#u64 at_ credits s' := by
  unfold lookup.remove_handle
  constructor
  · intro h
    obtain ⟨at_, hfind, h⟩ := bind_ok_inv h
    obtain ⟨⟨a, a1, i, c⟩, hloop, h⟩ := bind_ok_inv h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨at_, hfind, loop_sound handle s 0#u64 at_ _ hloop⟩
  · rintro ⟨at_, hfind, hrun⟩
    rw [hfind, bind_ok, loop_complete handle hrun, bind_ok]
    try simp only [Aeneas.Std.uncurry_apply_pair]

/-- `remove_handle` keeps the rows. -/
theorem RemoveHandleFrom.rows {handle : U64} {s s' : slots.Slots (Pending S A) L}
    {credits credits' : U64} {at_ : Usize} (h : RemoveHandleFrom handle s credits at_ credits' s') :
    s'.rows = s.rows := by
  induction h with
  | done _ => rfl
  | step _ _ _ rm _ _ ih =>
    rw [ih, ((DnsEffect.Slots.remove_at_effect _ _ _ _).mp rm).rows]

end DnsEffect.Lookup
