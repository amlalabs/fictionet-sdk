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
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusTimers

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing`. -/
theorem tick_row_r2_rel_with_timing_plus
    {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es now.val now.val)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es now.val now.val := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple_and (fun cs' off _ => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section

variable {cookieKey : Option TcpCookieKey}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_reads`. -/
theorem tick_row_r2_rel_with_reads_plus
    {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple (fun cs' off => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section

variable {cookieKey : Option TcpCookieKey}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_of_run_with_timing`. -/
theorem tick_row_out_return_listen_of_run_with_timing_plus
    {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key cookieKey s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retListenEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
          RowsInv mem laws config key cookieKey s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state)
    [noCookie : NoCookieKey cookieKey] :
    TickRowOut mem laws config key cookieKey s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retListenEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
          RowsInvPlus mem laws config key cookieKey s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es now.val now.val := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨out, es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, a3, lift_tuple_and (fun cs' off _ => recordsInv_out_gone hrec hslot out hgone off) rest⟩

end

section

variable {cookieKey : Option TcpCookieKey}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_reads`. -/
theorem tick_row_out_return_listen_with_reads_plus
    {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key cookieKey s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retListenEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
          RowsInv mem laws config key cookieKey s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state)
    [noCookie : NoCookieKey cookieKey] :
    TickRowOut mem laws config key cookieKey s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retListenEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
          RowsInvPlus mem laws config key cookieKey s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨out, es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, a3, lift_tuple (fun cs' off => recordsInv_out_gone hrec hslot out hgone off) rest⟩

end

#print axioms tick_row_r2_rel_with_timing_plus
#print axioms tick_row_r2_rel_with_reads_plus
#print axioms tick_row_out_return_listen_of_run_with_timing_plus
#print axioms tick_row_out_return_listen_with_reads_plus

end TcpLayerTopRowsInvPlusTimers
