import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.Outgoing

/-! # The header of a built segment carries the Timestamps option

`built_header_ge`: the header `Conn::build` puts in front of a segment is at
least the fixed 20 octets, and with Timestamps agreed at least 32: the short
header is 32 octets with Timestamps on (`needs_full_header` false), and a
full header holds the options `Conn::options` gives, which carry the
Timestamps option whenever Timestamps are on (RFC 7323 section 3.2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (ColdTxSound build_header_and_len)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The option octets hold the Timestamps option's ten when it is present. -/
theorem optBytesR_ge_ts (s : fictionet_proto_tcp.segment.Summary) (present : s.timestamps.isSome) :
    10 ≤ (TcpSegmentRfc.optBytesR s).length := by
  have ts : (TcpSegmentRfc.tsR s).length = 10 := by
    cases h : s.timestamps with
    | none => rw [h] at present; cases present
    | some _ => simp [TcpSegmentRfc.tsR, h, Wire.beBytes]
  unfold TcpSegmentRfc.optBytesR
  simp only [List.length_append]
  omega

/-- **The header of a built segment**: 20 octets, and 12 more with
Timestamps on. -/
theorem built_header_ge {c : conn.Conn B E} {b : output.Built}
    (cold : ColdTxSound c) (tx : TxChecksumAndMtuOk c)
    (built : output.Conn.build bR bM eR eM c b.plan = ok (some b)) :
    20 + (match c.incarnation.agreed.stamps with | .On => 12 | .Off => 0) ≤ b.header.val := by
  obtain ⟨_, _, _, short, full⟩ := build_header_and_len bR bM eR eM c b.plan b cold tx built
  cases needs : ((b.plan.flags &&& arrive.SYN != 0#u8) ||
      (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8))
  · have header := short (by rw [TcpEffect.needs_full_header_val, needs])
    rw [header]
    cases c.incarnation.agreed.stamps <;> simp
  · obtain ⟨o, outgoing, length⟩ := full (by rw [TcpEffect.needs_full_header_val, needs])
    simp only [TcpSegmentRfc.HlOut] at length
    obtain ⟨_, _, headerLen, _⟩ := length
    match (TcpEffect.outgoing_effect bR bM eR eM c b.plan b.window o).mp outgoing with
    | .mk (options_ok := options) .. =>
      obtain ⟨-, -, -, stamped, -⟩ :=
        TcpLayerTopTimersRowEmitActive.options_wire_facts bR bM eR eM c _ _ _ options
      dsimp only at headerLen
      cases on : c.incarnation.agreed.stamps with
      | Off =>
        dsimp only
        omega
      | On =>
        rw [on] at stamped
        have present := optBytesR_ge_ts _ (by rw [stamped]; rfl)
        dsimp only
        omega

end TcpLayerPathRetry
