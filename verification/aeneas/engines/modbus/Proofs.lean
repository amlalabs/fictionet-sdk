import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result
open fictionet_engines.modbus

namespace Proofs

deriving instance DecidableEq for modbus.SlotPhase

def phase : modbus.Phase → Spec.Phase
  | .Idle => .idle
  | .Sending => .sending
  | .Waiting => .waiting
  | .Reply => .reply
  | .Closed => .closed

def event : modbus.Event → Spec.Event
  | .Submit => .submit
  | .Sent => .sent
  | .Accept => .accept
  | .Deliver => .deliver
  | .Close => .close

theorem phase_refines (s : modbus.Phase) (e : modbus.Event) (next : modbus.Phase)
    (h : modbus.advance s e = ok (some next)) :
    Spec.Allowed (phase s) (event e) (phase next) := by
  cases s <;> cases e <;> cases next <;> simp_all [modbus.advance, phase, event] <;>
    constructor

theorem phase_total (s : modbus.Phase) (e : modbus.Event) :
    ∃ next, modbus.advance s e = ok next := by
  cases s <;> cases e <;> simp [modbus.advance]

theorem closed_absorbing (e : modbus.Event) (next : modbus.Phase)
    (h : modbus.advance .Closed e = ok (some next)) : next = .Closed := by
  cases e <;> simp_all [modbus.advance]

theorem header_matches (p : modbus.Pending) (transaction : U16) (unit function : U8) :
    modbus.matches_header p transaction unit function =
      ok (decide (p.transaction = transaction ∧ p.unit = unit ∧
        (function = p.function ∨ function = p.function ||| 128#u8))) := by
  unfold modbus.matches_header
  split_ifs <;> simp_all [lift]

theorem write_matches (p : modbus.Pending) (address value : U16) :
    modbus.matches_write p address value =
      ok (decide (p.address = address ∧ p.value = value)) := by
  unfold modbus.matches_write
  split_ifs <;> simp_all

def requestView (p : modbus.Pending) : Spec.Request :=
  ⟨p.transaction.val, p.unit.val, p.function.val, p.address.val, p.quantity.val, [p.value.val]⟩

theorem header_refines (p : modbus.Pending) (transaction : U16) (unit function : U8)
    (accepted : modbus.matches_header p transaction unit function = ok true) :
    Spec.headerMatches (requestView p)
      ⟨transaction.val, unit.val, function.val, .exception 0⟩ := by
  have h : p.transaction = transaction ∧ p.unit = unit ∧
      (function = p.function ∨ function = p.function ||| 128#u8) := by
    simpa [header_matches] using accepted
  rcases h with ⟨ht, hu, hf⟩
  simp only [Spec.headerMatches, requestView, Spec.exceptionFunction]
  refine ⟨congrArg UScalar.val ht.symm, congrArg UScalar.val hu.symm, ?_⟩
  rcases hf with normal | exception
  · exact Or.inl (congrArg UScalar.val normal)
  · right
    simpa using congrArg UScalar.val exception

theorem wrong_unit_rejected (p : modbus.Pending) (unit function : U8)
    (different : p.unit ≠ unit) :
    modbus.matches_header p p.transaction unit function = ok false := by
  simp [header_matches, different]

theorem wrong_address_rejected (p : modbus.Pending) (address : U16)
    (different : p.address ≠ address) :
    modbus.matches_write p address p.value = ok false := by
  simp [write_matches, different]

theorem id_only_control (p : modbus.Pending) (unit : U8) (different : p.unit ≠ unit) :
    (p.transaction == p.transaction) = true ∧
    modbus.matches_header p p.transaction unit p.function = ok false := by
  exact ⟨by simp, wrong_unit_rejected p unit p.function different⟩

theorem rejected_request_preserves_image (capacity : Nat) (image : Spec.Image)
    (q : Spec.Request) (code : Nat) (h : Spec.requestError capacity q = some code) :
    (Spec.execute capacity image q).1 = image := by
  simp [Spec.execute, h]

theorem server_preserves_transaction_and_unit (capacity : Nat) (image : Spec.Image)
    (q : Spec.Request) :
    (Spec.execute capacity image q).2.transaction = q.transaction ∧
    (Spec.execute capacity image q).2.unit = q.unit := by
  unfold Spec.execute
  split <;> simp

theorem write_preserves_other_addresses (cells : Nat → α) (q : Spec.Request)
    (value : Nat → α) (address : Nat)
    (outside : address < q.address ∨ q.address + q.quantity ≤ address) :
    Spec.updateCells cells q value address = cells address := by
  have outside' : ¬(q.address ≤ address ∧ address < q.address + q.quantity) := by omega
  simp [Spec.updateCells, outside']

theorem framed_size_bound {input packet rest : List Nat}
    (h : Spec.Framing input packet rest) : 8 ≤ packet.length ∧ packet.length ≤ 260 := by
  cases h with
  | complete header headerWire pdu suffix valid headerSize payloadSize payloadBytes headerBytes =>
    rcases valid with ⟨_, _, lower, upper, _⟩
    simp only [List.length_append]
    omega

theorem framing_preserves_suffix {input packet rest : List Nat}
    (h : Spec.Framing input packet rest) : input = packet ++ rest := by
  cases h
  rfl

theorem answerable_exact (s : modbus.SlotPhase) (key id deadline now : U64) :
    modbus.answerable s key id deadline now =
      ok (decide (s = .Waiting ∧ key = id ∧ now < deadline)) := by
  cases s <;> simp [modbus.answerable,
    modbus.SlotPhase.Insts.CoreCmpPartialEqSlotPhase.eq, modbus.SlotPhase.read_discriminant];
    split_ifs <;> simp_all

theorem expired_exact (s : modbus.SlotPhase) (deadline now : U64) :
    modbus.expired s deadline now =
      ok (decide ((s = .Offered ∨ s = .Waiting) ∧ deadline ≤ now)) := by
  cases s <;> simp [modbus.expired]

theorem late_answer_rejected (s : modbus.SlotPhase) (key id deadline now : U64)
    (late : deadline ≤ now) : modbus.answerable s key id deadline now = ok false := by
  simp [answerable_exact, not_lt_of_ge late]

theorem duplicate_answer_rejected (key id deadline now : U64) :
    modbus.answerable .Answer key id deadline now = ok false := by
  simp [answerable_exact]

theorem dead_name_rejected (s : modbus.SlotPhase) (key id deadline now : U64)
    (dead : key ≠ id) : modbus.answerable s key id deadline now = ok false := by
  simp [answerable_exact, dead]

theorem answer_guards_total (s : modbus.SlotPhase) (key id deadline now : U64) :
    (∃ b, modbus.answerable s key id deadline now = ok b) ∧
    (∃ b, modbus.expired s deadline now = ok b) ∧
    (∃ next, modbus.fresh key = ok next) := by
  simp [answerable_exact, expired_exact, modbus.fresh]

theorem fresh_strict (key next : U64) (h : modbus.fresh key = ok (some next)) :
    key.val < next.val := by
  have spec := U64.checked_add_bv_spec key 1#u64
  have eq : U64.checked_add key 1#u64 = some next := by simpa [modbus.fresh] using h
  rw [eq] at spec
  have sum := spec.2.1
  simp at sum
  omega

theorem fresh_exhausted (key : U64) (last : key.val = U64.max) :
    modbus.fresh key = ok none := by
  have spec := U64.checked_add_bv_spec key 1#u64
  cases eq : U64.checked_add key 1#u64 with
  | none => simp [modbus.fresh, eq]
  | some next =>
      rw [eq] at spec
      have bound := spec.1
      simp at bound
      omega

theorem spec_duplicate_answer_rejected (slot : Spec.Slot) (first second : Spec.Response)
    (key now later : Nat)
    (accepted : Spec.answerable slot key now ∧ Spec.responseMatches slot.question first) :
    Spec.answer key later second (Spec.answer key now first slot) =
      Spec.answer key now first slot := by
  classical
  have firstAnswer : Spec.answer key now first slot =
      { slot with phase := .answered first } := by simp [Spec.answer, accepted]
  rw [firstAnswer]
  simp [Spec.answer, Spec.answerable]

theorem spec_late_answer_rejected (slot : Spec.Slot) (r : Spec.Response) (key now : Nat)
    (late : slot.deadline ≤ now) : Spec.answer key now r slot = slot := by
  classical
  have noTime : ¬now < slot.deadline := by omega
  simp [Spec.answer, Spec.answerable, noTime]

theorem spec_dead_name_rejected (slot : Spec.Slot) (r : Spec.Response) (key now : Nat)
    (dead : slot.key ≠ key) : Spec.answer key now r slot = slot := by
  classical
  simp [Spec.answer, Spec.answerable, dead]

theorem spec_timeout_retires (slot : Spec.Slot) (now : Nat)
    (late : slot.deadline ≤ now) :
    ∃ r, (Spec.expire now slot).phase = .answered r := by
  cases h : slot.phase <;> simp [Spec.expire, h, late]

theorem server_table_bound (before after : Spec.ServerState) (e : Spec.ServerEvent)
    (bound : before.slots.length ≤ before.limit)
    (step : Spec.ServerTransition before e after) : after.slots.length ≤ after.limit := by
  cases step with
  | receive => simp_all
  | invalidPdu => simp_all
  | offer => simpa using bound
  | answer => simpa using bound
  | transmit => exact (List.length_filter_le _ _).trans bound
  | tick => simpa using bound
  | invalidHeader => simp
  | close => simp
  | blocked => exact bound

theorem server_name_monotone (before after : Spec.ServerState) (e : Spec.ServerEvent)
    (step : Spec.ServerTransition before e after) : before.nextName ≤ after.nextName := by
  cases step <;> simp

theorem spec_answer_preserves_name (slot : Spec.Slot) (r : Spec.Response) (key now : Nat) :
    (Spec.answer key now r slot).key = slot.key := by
  classical
  unfold Spec.answer
  split <;> rfl

theorem spec_timeout_preserves_name (slot : Spec.Slot) (now : Nat) :
    (Spec.expire now slot).key = slot.key := by
  cases h : slot.phase <;> simp [Spec.expire, h] <;> split <;> rfl

end Proofs
