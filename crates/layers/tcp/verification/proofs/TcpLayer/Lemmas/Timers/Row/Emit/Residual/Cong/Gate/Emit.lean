import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Spec
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersRowEmitResidualCongGateEmit: the budget gate (`hgate`) at the emit

`hgate_at_emit`: `hgate` of `cong_sync_after_emit_of_gate` for the segment the row emits, from
the row's invariants alone (`RowsInv`, `RowMatchesInc`, `FinPastIss`, `PreparedRowReady`) and
the budget gate's row clauses (`FastGate`, `RowRecovery.fast_gate`). It discharges the site
premises of `hgate_of_fast_plan`: the cold mask (`cold_mask_sound`), the scoreboard's
separation (`slot_wf`'s `SackBoardInv`), ISS <= SND.UNA <= SND.MAX within the span
(`slot_wf`), SND.UNA = ISS in SYN-SENT and SYN-RECEIVED (`syn_una_iss_sync`), an occupying plan
outside TIME-WAIT and its planning row (`PreparedRowReady`), and a sent FIN below SND.MAX
(`FinPastIss`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem hgate_at_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} {len : Usize}
    {tx : Tx} {more : SendMore}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : TcpLayerTopTimersBurstHost.PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built len)
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hfin_past : TcpLayerTopRowReads.FinPastIss row)
    (hgateRow : TcpLayerTopRowRecovery.FastGate row inc)
    (hseqw : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0) :
    established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        episodeDataSend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = true →
        partialAckResend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = false →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val := by
  have hft : HasFourTuple row.state := ready.live
  have w_sack := (hRows.slot_wf at_ row hslot).sack_board
  have w_ft0 := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨_, f_iss_una, f_una_nxt, f_nxt_max, _, f_max_span, _⟩ := w_ft0 hft
  obtain ⟨_, hsack, _, hfa⟩ := hgateRow hft
  exact hgate_of_fast_plan hft hrm0 (hRows.cold_mask_sound at_ row hslot) w_sack.apart
    (by dsimp only [conn.Conn.send] at f_iss_una ⊢; omega)
    (by dsimp only [conn.Conn.send] at f_una_nxt f_nxt_max ⊢; omega)
    (by dsimp only [conn.Conn.send] at f_max_span ⊢; omega)
    ((hRows.syn_una_iss_sync at_ row hslot hft).1)
    ready.occupied_not_time_wait
    (fun at0 h => (hfin_past hft at0 h).2)
    (fun hocc => by
      obtain ⟨source, eq, -, plan⟩ := ready.plan_source hocc
      exact ⟨source, eq, plan⟩)
    hseqw hdlen hsyn_bit hfin_bit
    (fun h => (hfa h).1) (fun h => (hfa h).2.1) (fun h => (hfa h).2.2.2.1)
    (fun h => (hfa h).2.2.2.2.1) hsack (fun h => (hfa h).2.2.2.2.2)

#print axioms hgate_at_emit

end TcpLayerTopTimersRowEmitResidual
