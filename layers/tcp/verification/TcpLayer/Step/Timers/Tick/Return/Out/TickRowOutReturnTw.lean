import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Out.TickRowOutReturnTwWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopHandshakeSynRecvSettle
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnOut

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

variable {config : memory.Config} {key : Std.Array U8 32#usize}

theorem tick_row_out_return_listen_of_run_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_listen_of_run_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

theorem tick_row_out_return_listen_of_run {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnListen row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_listen_of_run_with_reads hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_listen_of_run_with_reads

theorem tick_row_out_return_tw_of_run_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        (es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∨
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _, timing⟩ :=
    tick_row_out_return_tw_of_run_with_timing_records hRel hR hRows hnb hdueBefore hnow hslot hmut
      hrun hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, timing⟩

theorem tick_row_out_return_tw_of_run_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        (es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∨
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_tw_of_run_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

#print axioms tick_row_out_return_tw_of_run_with_timing

theorem tick_row_out_return_tw_of_run {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_tw_of_run_with_reads hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_tw_of_run_with_reads

theorem tick_row_out_return_listen_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_listen_with_timing hRel hR hRows hnb hdueBefore hnow hslot hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

theorem tick_row_out_return_listen {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnListen row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_listen_with_reads hRel hR hRows hnb hdueBefore hnow hslot hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_listen_with_reads

theorem tick_row_out_return_tw_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnTimeWait row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        (es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∨
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_tw_with_timing hRel hR hRows hnb hdueBefore hnow hslot hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

theorem tick_row_out_return_tw {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnTimeWait row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_tw_with_reads hRel hR hRows hnb hdueBefore hnow hslot hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_tw_with_reads

end TcpLayerTopTimersTickReturnOut

#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen
#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw
#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_of_run
#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_of_run
