import QuicPacketNumber
import QuicPacketTransitions

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicConnSpec

namespace QuicPacketSealFailure

/-- A failed cipher returns its buffer without spending a key use or
applying header protection. Only the header-index addition needs a bound. -/
theorem seal_packet_failed {A : Type} (crypto : Aead A) (keys : Keys A)
    (packet packet' : Slice U8) (pnOffset octets payload header : Usize) (number : U64)
    (n : Array U8 12#usize)
    (fresh : keys.packets.val < keys.limit.val)
    (indexFits : pnOffset.val + octets.val ≤ Usize.max)
    (headerIndex : header.val = pnOffset.val + octets.val)
    (nonceRun : nonce keys.iv number = ok n)
    (failed : crypto.seal keys.aead n packet header payload = ok (false, packet')) :
    seal_packet crypto keys packet pnOffset octets payload number =
      ok (.Failed, keys, packet') := by
  have under : ¬ keys.limit ≤ keys.packets := by scalar_tac
  obtain ⟨index, added, value⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := pnOffset) (y := octets) indexFits)
  have same : index = header := UScalar.eq_of_val_eq (value.trans headerIndex.symm)
  simp [seal_packet, under, nonceRun, added, same, failed]

/-- Exhausted keys refuse before consulting the cipher or buffer. -/
theorem seal_packet_spent {A : Type} (crypto : Aead A) (keys : Keys A)
    (packet : Slice U8) (pnOffset octets payload : Usize) (number : U64)
    (spent : keys.limit.val ≤ keys.packets.val) :
    seal_packet crypto keys packet pnOffset octets payload number =
      ok (.KeysSpent, keys, packet) := by
  have spentKeys : keys.limit ≤ keys.packets := by scalar_tac
  simp [seal_packet, spentKeys]

/-- The failed packet spends its number and closes with an internal error.
The record equality frames every other connection and packet-space field. -/
theorem seal_failed_spec {A : Type} (crypto : Aead A) (conn : Connection A)
    (fits : conn.application.next.val + 1 ≤ U64.max) :
    Connection.seal_failed crypto conn ⦃ conn' =>
      conn' = { conn with
        application := { conn.application with next := conn'.application.next }
        phase := .Closing
        close_error := some .Internal } ∧
      conn'.application.next.val = conn.application.next.val + 1 ⦄ := by
  unfold Connection.seal_failed
  step*

/-- Spending the failed number preserves the cursor view of the abstract
closing transition, independently of its selected closing period. -/
theorem seal_failed_refines {A : Type} (crypto : Aead A) (conn : Connection A)
    (s : Machine) (fits : conn.application.next.val + 1 ≤ U64.max)
    (view : QuicPacketNumber.CursorView conn.application s .application) (period : Nat) :
    Connection.seal_failed crypto conn ⦃ conn' =>
      QuicPacketNumber.CursorView conn'.application
        (closing { s with next := setAt s.next .application (s.next .application + 1) }
          .internal [] period) .application ⦄ := by
  apply WP.spec_mono (seal_failed_spec crypto conn fits)
  intro conn' ⟨state, incremented⟩
  rw [state]
  refine ⟨?_, view.noneSeen, view.seen, view.greatest, ?_⟩
  · simpa only [closing, setAt, ↓reduceIte, view.next] using incremented
  · intro n acked
    have := view.sent n acked
    simp only [closing, setAt, ↓reduceIte]
    omega

/-- Closing prevents any subsequent row from reaching sealing. -/
theorem seal_failed_once {A : Type} (crypto : Aead A) (conn : Connection A)
    (fits : conn.application.next.val + 1 ≤ U64.max) :
    Connection.seal_failed crypto conn ⦃ conn' =>
      ∀ row, Connection.send_check crypto conn' row = ok (some .Closed) ⦄ := by
  apply WP.spec_mono (seal_failed_spec crypto conn fits)
  intro conn' ⟨state, _⟩ row
  rw [state]
  simp [Connection.send_check, Connection.live]

/-- The translated confirmed constructor reaches exactly the failed-seal
post-state, spending number zero and refusing every later send. -/
theorem seal_failed_run :
    ∃ initial failed,
      Connection.new QuicPacketTransitions.crypto QuicPacketTransitions.config
        QuicPacketTransitions.key QuicPacketTransitions.iv
        QuicPacketTransitions.key QuicPacketTransitions.iv = ok (some initial) ∧
      initial.phase = .Confirmed ∧ initial.application.next = 0#u64 ∧
      Connection.seal_failed QuicPacketTransitions.crypto initial = ok failed ∧
      failed = { initial with
        application := { initial.application with next := 1#u64 }
        phase := .Closing
        close_error := some .Internal } ∧
      failed.application.next = 1#u64 ∧ failed.phase = .Closing ∧
      failed.close_error = some .Internal ∧
      ∀ row, Connection.send_check QuicPacketTransitions.crypto failed row =
        ok (some .Closed) := by
  obtain ⟨initial, created, _, phase, _, space, _⟩ :=
    QuicPacketTransitions.confirmed_constructor_run
  have next : initial.application.next = 0#u64 := by
    simp only [PacketSpace.new, ok.injEq] at space
    rw [← space]
  let failed := { initial with
    application := { initial.application with next := 1#u64 }
    phase := State.Closing
    close_error := some fictionet_engine_quic_shape.Error.Internal }
  have add : (0#u64 : U64) + 1#u64 = ok 1#u64 := by rfl
  have run : Connection.seal_failed QuicPacketTransitions.crypto initial = ok failed := by
    simp only [Connection.seal_failed, next, add, bind_ok, failed]
  refine ⟨initial, failed, created, phase, next, run, rfl, rfl, rfl, rfl, ?_⟩
  intro row
  simp [Connection.send_check, Connection.live, failed]

end QuicPacketSealFailure

#print axioms QuicPacketSealFailure.seal_packet_failed
#print axioms QuicPacketSealFailure.seal_packet_spent
#print axioms QuicPacketSealFailure.seal_failed_spec
#print axioms QuicPacketSealFailure.seal_failed_refines
#print axioms QuicPacketSealFailure.seal_failed_once
#print axioms QuicPacketSealFailure.seal_failed_run
