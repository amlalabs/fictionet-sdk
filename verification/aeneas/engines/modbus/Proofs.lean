import ModbusEngine
import Spec

open Aeneas Aeneas.Std Result
open modbus_engine

namespace Proofs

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

end Proofs
