import TcpLayer.Effect.Arrive.AcceptAckTail

/-! # What every step of `Conn::accept_ack` keeps

A relation that holds across each step of `accept_ack` holds across the run. A proof about one
part of the row gives the relation and its steps, and reads the run here. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `accept_ack` ends in TIME-WAIT with `K` kept, or runs `after_ack` on a row `last` up to which `K` is kept. -/
theorem accept_ack_keeps {K : conn.Conn B E → conn.Conn B E → Prop} {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ack : U64} {out : arrive.Step}
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (out, next))
    (trans : ∀ {a b c}, K a b → K b c → K a c)
    (start : ∀ offered, K row (acceptAckStart row offered))
    (ingest : ∀ {a b inspect new}, 0#u8 < len →
      arrive.Conn.ingest_sack_blocks iR iM eR eM a sack len inspect ack = ok (new, b) → K a b)
    (ece : ∀ {a b}, arrive.Conn.handle_ece iR iM eR eM a = ok b → K a b)
    (advance : ∀ {a b echo}, K row a →
      arrive.Conn.advance_una_inner iR iM eR eM a ack seg.stamps echo = ok b → K a b)
    (hold : ∀ before echo a, K a (startEceHold before echo a))
    (duplicate : ∀ {a b echo new}, arrive.Conn.duplicate iR iM eR eM a seg echo new = ok b → K a b)
    (enter : ∀ {a b echo advanced new}, 0#u8 < len →
      arrive.Conn.enter_sack_recovery iR iM eR eM a echo advanced new = ok b → K a b)
    (tail : ∀ {a b}, TailStep a b → K a b) :
    (row.incarnation.state = .TimeWait ∧ out = .Go ∧ K row next) ∨
      ∃ last, K row last ∧ arrive.Conn.after_ack iR iM eR eM last = ok (out, next) := by
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait _ waits => exact .inl ⟨waits, rfl, trans (start _) (tail ⟨rfl, rfl⟩)⟩
  | @active _ _ _ sacked echoed acked entered _ _ last _ _ _ sackStep eceStep ackStep recoveryStep windowStep
      zwpStep idleStep after =>
    have sackKept : K row sacked := by
      cases sackStep with
      | ingest some _ run => exact trans (start _) (ingest some run)
      | skip => exact start _
    have eceKept : K row echoed := by
      cases eceStep with
      | ece _ _ run => exact trans sackKept (ece run)
      | plain => exact sackKept
    have ackKept : K row acked := by
      cases ackStep with
      | advance _ _ run => exact trans (trans eceKept (advance eceKept run)) (hold _ _ _)
      | duplicate _ _ _ _ run => exact trans eceKept (duplicate run)
      | keep => exact eceKept
    have entryKept : K row entered := by
      cases recoveryStep with
      | enter some _ _ _ run => exact trans ackKept (enter some run)
      | keep => exact ackKept
    exact .inr ⟨last, trans entryKept (tail (.of_steps windowStep zwpStep idleStep)), after⟩

end TcpEffect
