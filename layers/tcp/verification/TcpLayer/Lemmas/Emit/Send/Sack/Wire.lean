import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Emit.Send.H.TsFill.TsValsOfCtx
import TcpLayer.Lemmas.Emit.Send.WireLen
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections

/-! # Row emit: the SACK option `write` puts on the wire

`write_sack`: a segment `output.Conn.write` builds carries a SACK option only on the full header
of an ACK without SYN, with SACK agreed and out-of-order runs held, and that option is the one
`fill_sack` writes (`write_opts`, `options_sack`): its blocks are the summary's first `sack_len`,
each the wire encoding of a held run (`SackRuns`), the first the run at `early_last` when that
index is in range (`TcpLayerSackEcn.fill_sack_rfc`, RFC 2018 section 4). The fast established
header carries no SACK option. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpProtoSpec.HostCalls (tcpOcts)
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopEmitSendSackWire

/-- The SACK options of a segment whose options are those of a summary. -/
theorem sackValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.sackValues = if 0 < s.sack_len.val
      then [(s.sack.val.take s.sack_len.val).map TcpSegmentRfc.blk] else [] := by
  unfold Segment.sackValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

section wire
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `sack_blocks_cap` allows blocks only with SACK agreed and runs held. -/
theorem sack_blocks_cap_on (c : conn.Conn B E) (ht : Bool) (k : Usize)
    (h : output.Conn.sack_blocks_cap iR iM eR eM c ht = ok k) (hk : 0 < k.val) :
    c.incarnation.agreed.sack = .On ∧ 0 < c.early.len.val := by
  unfold output.Conn.sack_blocks_cap at h
  obtain ⟨b0, hon, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := ok_inj h; simp at hk
  · rename_i hcond
    cases hs : c.incarnation.agreed.sack with
    | Off => rw [hs] at hon; obtain rfl := ok_inj hon; simp at hcond
    | On =>
      rw [hs] at hon; obtain rfl := ok_inj hon
      have hne : c.early.len ≠ 0#usize := fun h0 => by simp [h0] at hcond
      exact ⟨rfl, by scalar_tac⟩

/-- **The SACK option of the segment `write` builds**: on an ACK without SYN, with SACK agreed
and runs held, the first `sack_len` blocks `fill_sack` writes, each a held run on the wire, the
first the run at `early_last` (or the first run when `early_last` is out of range). -/
theorem write_sack (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    ∀ bs ∈ seg.sackValues,
      b.plan.flags.val.testBit 1 = false ∧ b.plan.flags.val.testBit 4 = true ∧
      c.incarnation.agreed.sack = .On ∧ 0 < c.early.len.val ∧
      ∃ s : fictionet_proto_tcp.segment.Summary,
        bs = (s.sack.val.take s.sack_len.val).map TcpSegmentRfc.blk ∧
        1 ≤ s.sack_len.val ∧
        TcpLayerSackEcn.SackRuns (lw.view c.early.rows).val c.early.len.val s.sack.val
          s.sack_len.val ∧
        ∃ blk, s.sack.val[0]? = some blk ∧
          blk.left.val =
            ((lw.view c.early.rows).val[if c.incarnation.recv_cold.early_last.val < c.early.len.val
              then c.incarnation.recv_cold.early_last.val else 0]?.getD
              { start := 0#u64, «end» := 0#u64 }).start.val % 4294967296 ∧
          blk.right.val =
            ((lw.view c.early.rows).val[if c.incarnation.recv_cold.early_last.val < c.early.len.val
              then c.incarnation.recv_cold.early_last.val else 0]?.getD
              { start := 0#u64, «end» := 0#u64 }).«end».val % 4294967296 := by
  intro bs hbs
  obtain ⟨s, hopt, hs | ⟨-, ts, rfl, -⟩⟩ :=
    TcpLayerTopEmitSendHTsFill.write_opts iR iM eR eM c b len out out' seg ready hspan hwr hencs
  · rw [sackValues_of_opts seg s hopt] at hbs
    split at hbs
    · rename_i hpos
      rw [List.mem_singleton] at hbs
      subst hbs
      obtain ⟨hsyn0, hsl⟩ := TcpLayerTopEmitSendWireLen.options_sack iR iM eR eM lw c b.plan.flags _ s hs
      have hsyn : b.plan.flags.val.testBit 1 = false := by
        cases h1 : b.plan.flags.val.testBit 1 with
        | false => rfl
        | true => have := hsyn0 h1; omega
      rcases hsl with h0 | ⟨k, hk, hk0, hk4, -, hack, s0, hfill⟩
      · omega
      · obtain ⟨hon, hlen⟩ := sack_blocks_cap_on iR iM eR eM c _ k hk hk0
        obtain ⟨-, -, hfirst, hruns⟩ :=
          TcpLayerSackEcn.fill_sack_rfc iR iM eR eM lw c s0 s k hk0 hk4 hfill
        obtain ⟨h1, blk, hb0, hl, hr⟩ := hfirst hlen
        exact ⟨hsyn, hack, hon, hlen, s, rfl, h1, hruns, blk, hb0, hl, hr⟩
    · cases hbs
  · rw [sackValues_of_opts seg _ hopt] at hbs
    simp [TcpLayerSegmentOut.estSummary] at hbs

end wire

end TcpLayerTopEmitSendSackWire
