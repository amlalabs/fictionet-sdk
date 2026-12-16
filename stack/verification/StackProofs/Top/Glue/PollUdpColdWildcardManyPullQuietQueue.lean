import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietOutcome

/-! # A row's queue after its first entry is dropped and the rest is checked again

- `ColdWildcardManyTxQueue.drop_head`: the wildcards behind the dropped entry are
  tracked one place earlier, and the ordinary entries left stand for the packets
  left.
- `coldWildcardAt_map`: a change that keeps rows and positions keeps every index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- A change that keeps each wildcard's row and position keeps which indexes are tracked. -/
theorem coldWildcardAt_map {f : ColdWildcardTracked → ColdWildcardTracked}
    (keeps : ∀ t, (f t).occ = t.occ ∧ (f t).pos = t.pos) (tracked : List ColdWildcardTracked)
    (i : Usize) (k : Nat) : coldWildcardAt (tracked.map f) i k = coldWildcardAt tracked i k := by
  unfold coldWildcardAt
  rw [List.any_map]
  congr 1; funext t
  simp [(keeps t).1, (keeps t).2]

theorem ColdWildcardTracked.settled_same (t : ColdWildcardTracked) :
    t.settled.occ = t.occ ∧ t.settled.pos = t.pos := ⟨rfl, rfl⟩

theorem ColdWildcardTracked.settled_check (t : ColdWildcardTracked) :
    t.settled.phase.queuedCheck = t.phase.queuedCheck := by
  unfold settled; cases t.phase <;> rfl

theorem ColdWildcardTracked.afterHead_occ (c : Cfg) (i : Usize) (t : ColdWildcardTracked) :
    (t.afterHead c i).occ = t.occ := by
  unfold afterHead; split <;> rfl

/-- The check a recheck gives is the one its phase says. -/
theorem ColdWildcardOccurrence.recheckedPhase_check (occ : ColdWildcardOccurrence) (c : Cfg) :
    (occ.recheckedPhase c).queuedCheck =
      some (if coldWildcardFallbackOk occ.family c.s4 c.s6 then .Held else .Unchecked) := by
  unfold recheckedPhase; split <;> rfl

/-- A queued wildcard's native check is `.Unchecked` or `.Held`. -/
theorem ColdWildcardPhase.queuedCheck_cases {phase : ColdWildcardPhase} {check : SourceCheck}
    (h : phase.queuedCheck = some check) : check = .Unchecked ∨ check = .Held := by
  cases phase <;> simp_all [queuedCheck]

/-- What the wildcards `left` are to `tracked` when row `i`'s first entry goes:
the same list without the one that entry was. -/
structure ColdWildcardLeft (tracked left : List ColdWildcardTracked) (i : Usize) : Prop where
  sub : left.Sublist tracked
  cover : ∀ t ∈ tracked, t ∈ left ∨ (t.occ.slot = i ∧ t.pos = 0)
  behind : ∀ t ∈ left, t.occ.slot = i → 0 < t.pos

theorem ColdWildcardLeft.at {tracked left : List ColdWildcardTracked} {i : Usize}
    (w : ColdWildcardLeft tracked left i) (c : Cfg) (k : Nat) :
    coldWildcardAt (left.map (·.afterHead c i)) i k = coldWildcardAt tracked i (k + 1) := by
  rw [Bool.eq_iff_iff, coldWildcardAt_iff, coldWildcardAt_iff]
  constructor
  · rintro ⟨_, hMem, hSlot, hPos⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hMem
    rw [t.afterHead_occ] at hSlot
    have := w.behind t ht hSlot
    simp only [ColdWildcardTracked.afterHead, hSlot, ↓reduceIte] at hPos
    exact ⟨t, w.sub.subset ht, hSlot, by omega⟩
  · rintro ⟨t, ht, hSlot, hPos⟩
    rcases w.cover t ht with old | ⟨_, h0⟩
    · exact ⟨_, List.mem_map_of_mem old, by rw [t.afterHead_occ]; exact hSlot,
        by simp [ColdWildcardTracked.afterHead, hSlot, hPos]⟩
    · omega

theorem ColdWildcardLeft.at_other {tracked left : List ColdWildcardTracked} {i j : Usize}
    (w : ColdWildcardLeft tracked left i) (c : Cfg) (hj : j ≠ i) (k : Nat) :
    coldWildcardAt (left.map (·.afterHead c i)) j k = coldWildcardAt tracked j k := by
  refine coldWildcardAt_congr (fun t ht => ?_) k
  have ne : t.occ.slot ≠ i := ht ▸ hj
  constructor
  · intro hMem
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hMem
    rw [t'.afterHead_occ] at ne
    rw [ColdWildcardTracked.afterHead, ite_eq_right ne]
    exact w.sub.subset ht'
  · intro hMem
    refine List.mem_map.mpr ⟨t, (w.cover t hMem).resolve_right fun h => ne h.1, ?_⟩
    rw [ColdWildcardTracked.afterHead, ite_eq_right ne]

theorem coldWildcardOrdinaryFrom_first (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat)
    (m : Meta) (rest : List Meta) :
    coldWildcardOrdinaryFrom tracked i k (m :: rest) =
      (if coldWildcardAt tracked i k then [] else [m]) ++ coldWildcardOrdinaryFrom tracked i (k + 1) rest := by
  unfold coldWildcardOrdinaryFrom
  rw [List.zipIdx_cons, List.filter_cons]
  cases coldWildcardAt tracked i k <;> simp

/-- Moving the tracked indexes down by one reads the same entries one place earlier. -/
theorem coldWildcardOrdinaryFrom_shift {tracked tracked' : List ColdWildcardTracked} {i : Usize}
    (keeps : ∀ k, coldWildcardAt tracked' i k = coldWildcardAt tracked i (k + 1)) (es : List Meta) :
    ∀ k, coldWildcardOrdinaryFrom tracked' i k es = coldWildcardOrdinaryFrom tracked i (k + 1) es := by
  induction es with
  | nil => intro k; rfl
  | cons m rest ih =>
    intro k
    rw [coldWildcardOrdinaryFrom_first, coldWildcardOrdinaryFrom_first, keeps, ih]

theorem coldWildcardOrdinaryFrom_related {r : Meta → Meta → Prop} {tracked : List ColdWildcardTracked}
    {i : Usize} {es es' : List Meta} (h : List.Forall₂ r es es') :
    ∀ k, List.Forall₂ r (coldWildcardOrdinaryFrom tracked i k es) (coldWildcardOrdinaryFrom tracked i k es') := by
  induction h with
  | nil => intro k; exact .nil
  | cons one _ ih =>
    intro k
    rw [coldWildcardOrdinaryFrom_first, coldWildcardOrdinaryFrom_first]
    cases coldWildcardAt tracked i k
    · exact .cons one (ih _)
    · exact ih _

theorem forall₂_sends_recheck {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay : List U8}
    (valid : CfgOk c) {es es' : List Meta} {pending : List Udp.Host.PendingSend}
    (h : List.Forall₂ (StrictRechecked c.s4 c.s6 c.addrs) es es')
    (sends : List.Forall₂ (RetainedSendOf c ports boots pay) es pending) :
    List.Forall₂ (RetainedSendOf c ports boots pay) es' pending := by
  induction h generalizing pending with
  | nil => exact sends
  | cons one _ ih =>
    cases sends with
    | cons send rest => exact .cons (send.recheck valid rfl one) (ih rest)

/-- A source check keeps every entry's octets. -/
theorem strictRechecked_octets {s4 : U32} {s6 : U128} {addrs : UdpEffect.AddressLists} (pay : List U8)
    {es es' : List Meta} (h : List.Forall₂ (StrictRechecked s4 s6 addrs) es es') :
    es'.map (octetsOf pay) = es.map (octetsOf pay) := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    congr 1
    unfold octetsOf; rw [one.1]

/-- Row `i`'s queue without its first entry `m`, every later source checked again. -/
theorem ColdWildcardManyTxQueue.drop_head {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked left : List ColdWildcardTracked} {i : Usize}
    {tx tx' : Queue U P} {pending : List Udp.Host.PendingSend} {m : Meta} {rest rest' : List Meta}
    {met met' : Slice Meta} {pay : Slice U8} (valid : CfgOk c)
    (queue : ColdWildcardManyTxQueue mem c ports boots tracked i tx pending (m :: rest) met pay)
    (w : ColdWildcardLeft tracked left i)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' rest' met' pay)
    (checked : List.Forall₂ (StrictRechecked c.s4 c.s6 c.addrs) rest rest') :
    ColdWildcardManyTxQueue mem c ports boots (left.map (·.afterHead c i)) i tx'
      (pending.drop (if coldWildcardAt tracked i 0 then 0 else 1)) rest' met' pay := by
  refine ⟨view, queue.cap, fun t' ht' hSlot => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    rw [t.afterHead_occ] at hSlot ⊢
    have pos := w.behind t ht hSlot
    obtain ⟨e, check, hGet, hCheck, entry⟩ := queue.wildcards t (w.sub.subset ht) hSlot
    obtain ⟨k, hk⟩ : ∃ k, t.pos = k + 1 := ⟨t.pos - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hGet
    obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hGet
    obtain ⟨hLen, hAll⟩ := List.forall₂_iff_get.mp checked
    have one := hAll k hLt (hLen ▸ hLt)
    simp only [List.get_eq_getElem, hEq] at one
    refine ⟨rest'[k]'(hLen ▸ hLt), _, ?_, ?_,
      (entry.recheck (ColdWildcardPhase.queuedCheck_cases hCheck) one).1⟩
    · simp only [ColdWildcardTracked.afterHead, hSlot, ↓reduceIte, hk, Nat.add_sub_cancel]
      exact List.getElem?_eq_getElem _
    · simp only [ColdWildcardTracked.afterHead, hSlot, ↓reduceIte]
      exact t.occ.recheckedPhase_check c
  · rw [coldWildcardOrdinaryFrom_shift (w.at c)]
    refine forall₂_sends_recheck valid (coldWildcardOrdinaryFrom_related checked _) ?_
    have sends := queue.ordinary
    rw [coldWildcardOrdinaryFrom_first] at sends
    cases h : coldWildcardAt tracked i 0 with
    | true => simpa [h] using sends
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at sends ⊢
      cases sends with
      | cons _ rest => exact rest

#print axioms ColdWildcardManyTxQueue.drop_head

end StackGlue.Poll
