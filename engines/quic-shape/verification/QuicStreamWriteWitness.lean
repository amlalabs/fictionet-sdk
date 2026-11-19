import QuicStreamWrite
import QuicStreamSendWitness
import Table

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape.stream.send
open QuicStreamControl (sendLimits Enabled)
open QuicStreamAdmission (owned)
open QuicStreamSpec QuicStreamSend QuicStreamWrite
open QuicStreamSendWitness (sourceBytes buffer payload settings fresh)

namespace QuicStreamWriteWitness

def parameters : Parameters :=
  { maxData := 0, bidiLocal := 0, bidiRemote := 0, uni := 0, streamsBidi := 1, streamsUni := 0 }
def start : Machine := init false parameters parameters 10 4 8 (sendLimits settings)
def row : Stream := initial start 0
def opened : Machine :=
  { openThrough start 0 with openDemand := Function.update start.openDemand .bidi false }
def span := owned (backingBytes (fun _ : Unit => sourceBytes)) payload
def after : Machine := replace opened row.id (written row span)

private theorem opening : MachineStep start (.open .bidi) [.deliver (.opened 0 true)] opened :=
  .open rfl (show (0 : Nat) = _ from rfl) (show 0 < 1 ∧ 0 < streamBound from ⟨by decide, by decide⟩) rfl

private theorem lookup (id : Nat) : opened.streams id = if id = 0 then some row else none := by
  have kind : id % 4 = 0 ∧ id < 4 ↔ id = 0 := by omega
  simp [opened, openThrough, start, init, Admission.Unused, kind, row]
  split <;> simp_all

private theorem start_valid : Initial start := by
  have valid : parameters.Valid := by constructor <;> decide
  refine ⟨false, parameters, parameters, 10, 4, 8, sendLimits settings, valid, valid, by decide, ?_, rfl⟩
  unfold Configured ByteStream.Ownership.Limits.Valid
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp [sendLimits, settings]

private theorem start_rep : WriteView (fun _ => sourceBytes) fresh row := by
  have empty : sendOwners row = [] := by
    rw [sendOwners_live]
    · rfl
    · simp [SendReset, row, initial]
  have footprints : sendFootprints row = [] := by simp [sendFootprints, empty]
  refine ⟨QuicStreamSendWitness.usable, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [owners, entries, fresh, empty]
  · simp [fresh, footprints]
  · simp [fresh, footprints, ByteStream.Ownership.visible]
  · simp [fresh, row, initial]
  · simp [entries, fresh]

private theorem after_lookup (id : Nat) :
    after.streams id = if id = 0 then some (written row span) else none := by
  by_cases h : id = 0 <;>
    simp [after, replace, lookup, show row.id = 0 from rfl, Function.update_of_ne, h]

private theorem flow_of_row (m : Machine) (s : Stream)
    (lookup : ∀ id, m.streams id = if id = 0 then some s else none)
    (safe : StreamSafe s) (empty : s.emitted = 0 ∧ charge s = 0 ∧ s.high = 0)
    (unretired : m.retiredTotal = fun _ => 0) :
    FlowControl m := by
  have sum (f : Stream → Nat) (zero : f s = 0) : total m f = 0 := by
    unfold total
    rw [unretired, Nat.add_zero]
    apply Finset.sum_eq_zero
    intro id _
    rw [lookup]
    split <;> simp [zero]
  refine ⟨?_, ?_, ?_, ?_, [], ⟨fun _ member => absurd member List.not_mem_nil, fun f => by simp [unretired]⟩⟩
  · unfold emitted
    rw [sum _ empty.1]
    exact Nat.zero_le _
  · unfold claimed
    rw [sum _ empty.2.1]
    exact Nat.zero_le _
  · unfold received
    rw [sum _ empty.2.2]
    exact Nat.zero_le _
  · intro id s1 member
    rw [lookup] at member
    split at member
    · simpa [← Option.some.inj member] using safe
    · contradiction

private theorem row_safe : StreamSafe row := by
  constructor <;> simp [row, initial, SendReset, initialSendLimit, initialReceiveLimit,
    Local, start, init, parameters, bound]

private theorem written_safe : StreamSafe (written row span) := by
  constructor <;> simp [written, row, initial, SendReset, initialSendLimit, initialReceiveLimit,
    Local, start, init, parameters, bound, span, owned, backingBytes, payload, sourceBytes]

/-- The translated constructor and two owned writes. The first takes a
reference write with zero peer credit. The second preserves the exact
owner and state, and the reference admits no result at slot exhaustion. -/
theorem write_slot_run :
    SendBuffer.new buffer settings = ok (some fresh) ∧
    ∃ full, SendBuffer.write buffer fresh payload = ok (.Ok (), full) ∧
      MachineStep opened (.write row.id span) [] after ∧
      WriteView (fun _ => sourceBytes) full (written row span) ∧
      SendBuffer.write buffer full payload = ok (.Err payload, full) ∧
      ¬ Enabled after (.write row.id span) := by
  obtain ⟨constructed, full, gave, _, refused, _⟩ := QuicStreamSendWitness.one_slot_run
  have member : opened.streams row.id = some row := by
    simp [show row.id = 0 from rfl, lookup]
  have safe : FlowControl opened :=
    flow_of_row opened row lookup row_safe ⟨rfl, by simp [charge, row, initial, SendReset], rfl⟩ rfl
  have reached : Reachable opened := .step (.start start_valid) opening
  have took := write_step buffer QuicStreamSendWitness.buffer_law start_rep
    reached member rfl safe payload QuicStreamSendWitness.piece_valid
  rw [gave, WP.spec_ok] at took
  obtain ⟨transition, related⟩ := took
  have memberAfter : after.streams (written row span).id = some (written row span) := by
    simp [show (written row span).id = 0 from rfl, after_lookup]
  have safeAfter : FlowControl after :=
    flow_of_row after (written row span) after_lookup written_safe
      ⟨rfl, by simp [charge, written, row, initial, SendReset], rfl⟩ rfl
  have denied := write_step buffer QuicStreamSendWitness.buffer_law related
    (reached.step transition) memberAfter rfl safeAfter payload QuicStreamSendWitness.piece_valid
  rw [refused, WP.spec_ok] at denied
  exact ⟨constructed, full, gave, transition, related, refused, denied.2.2⟩

#print axioms write_slot_run

private theorem finished_safe : StreamSafe (finished (written row span)) := by
  constructor <;> simp [finished, written, row, initial, SendReset, initialSendLimit,
    initialReceiveLimit, Local, start, init, parameters, bound, span, owned, backingBytes,
    payload, sourceBytes]

/-- Finishing a row with an outstanding owner fixes the four-byte final
size. A repeated finish produces no step and preserves the sealed row. -/
theorem finish_after_write_run :
    let ending := finished (written row span)
    let finalMachine := replace after row.id ending
    ∃ full sealed,
      SendBuffer.write buffer fresh payload = ok (.Ok (), full) ∧
      SendBuffer.finish buffer full = ok (true, sealed) ∧
      MachineStep after (.finish row.id) [] finalMachine ∧
      ending.sendFinal = some 4 ∧ entries sealed = entries full ∧
      SendBuffer.finish buffer sealed = ok (false, sealed) ∧
      ¬ Enabled finalMachine (.finish row.id) := by
  dsimp only
  obtain ⟨_, full, wrote, _, related, _, _⟩ := write_slot_run
  let writtenRow := written row span
  let ending := finished writtenRow
  let sealed := { full with sealed := true }
  let finalMachine := replace after row.id ending
  have flags := related.writable.mpr ⟨.inl rfl, rfl⟩
  have executed : SendBuffer.finish buffer full = ok (true, sealed) := by
    simp [SendBuffer.finish, flags.1, flags.2, sealed]
  have member : after.streams writtenRow.id = some writtenRow := by
    simp [show writtenRow.id = 0 from rfl, after_lookup, writtenRow]
  have safe : FlowControl after :=
    flow_of_row after writtenRow after_lookup written_safe
      ⟨rfl, by simp [charge, writtenRow, written, row, initial, SendReset], rfl⟩ rfl
  have transition := finish_step buffer related member rfl safe
  rw [executed, WP.spec_ok] at transition
  have refused : SendBuffer.finish buffer sealed = ok (false, sealed) := by
    simp [SendBuffer.finish, sealed]
  have lookup : ∀ id, finalMachine.streams id = if id = 0 then some ending else none := by
    intro id
    by_cases h : id = 0 <;>
      simp [finalMachine, replace, after_lookup, show row.id = 0 from rfl, Function.update_of_ne, h]
  have finalMember : finalMachine.streams ending.id = some ending := by
    simp [show ending.id = 0 from rfl, lookup]
  have finalSafe : FlowControl finalMachine :=
    flow_of_row finalMachine ending lookup finished_safe
      ⟨rfl, by simp [charge, ending, writtenRow, finished, written, row, initial, SendReset], rfl⟩ rfl
  have disabled := finish_step buffer transition.2.1 finalMember rfl finalSafe
  rw [refused, WP.spec_ok] at disabled
  refine ⟨full, sealed, wrote, executed, transition.1, ?_, transition.2.2, refused, disabled.2⟩
  simp [finished, written, row, initial, span, owned, backingBytes, payload, sourceBytes]

#print axioms finish_after_write_run

end QuicStreamWriteWitness
