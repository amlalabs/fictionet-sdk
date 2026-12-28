import TcpLayer.Lemmas.Emit.Sent.SentClocks

/-! # `Conn::sent` on the wire clock `una_since`

Fact of the translated `output.Conn.sent` alone, with no row invariant and no log.

* `sent_wire_cases`: the wire clock is kept when data was outstanding before the send, and set to
  `now` when nothing was outstanding and the send grows SND.MAX (`output.rs`, `sent`: `una_since`
  is written only under `rearm`, `idle_before && end > prev_max`), with or without a deferred first
  handoff. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopEmitSentClocks

set_option autoImplicit false

namespace TcpLayerTopEmitSentClocksNative

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`Conn::sent` on the wire clock `una_since`.** A send with data outstanding before it keeps
the clock; a send with nothing outstanding before it that grows SND.MAX starts it at `now`. -/
theorem sent_wire_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (hseq : built.plan.seq.val ≤ old.incarnation.send.max.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    (old.incarnation.send.una.val < old.incarnation.send.max.val →
      sent.incarnation.retrans.una_since = old.incarnation.retrans.una_since) ∧
    (old.incarnation.send.max = old.incarnation.send.una →
      old.incarnation.send.una.val < sent.incarnation.send.max.val →
      sent.incarnation.retrans.una_since = now) := by
  obtain ⟨end1, mid, clocks⟩ := sent_clocks run
  have wire := clocks.starts_kept.2.trans clocks.una_since
  refine ⟨fun flight => wire.trans (ite_eq_right fun fresh => ?_), fun idle grows => wire.trans (ite_eq_left ?_)⟩
  · rw [fresh.2.1] at flight
    exact Nat.lt_irrefl _ flight
  · rw [clocks.send, clocks.max_val, ← idle] at grows
    have past : old.incarnation.send.max.val < end1.val := by omega
    refine ⟨⟨fun same => ?_, .inr idle⟩, idle, past⟩
    rw [same] at past
    exact absurd past (Nat.not_lt.mpr hseq)

end TcpLayerTopEmitSentClocksNative
