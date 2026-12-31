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
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Timers.Tick.Close.Records
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopTimersTickCloseRecords
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusTimers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! # `RowsInvPlus` over the timer steps that leave the slot without a four-tuple

The tick closes (user timeout, R2, TIME-WAIT expiry, the generic close), the
R2 returns that close the row or put it back in LISTEN, and the `TickRowOut`
forms of these. Each plain theorem ends with some record witness `cs'`
agreeing with `cs` off the slot's record; the slot's new row is CLOSED or
LISTEN, so its records hold against any log (`recordsInv_gone`), and every
other row keeps its records. The carried form takes the plain conclusion and
the old records. The `TickRowOut` forms take that the slot's row after the
tick has no four-tuple (`hgone`): `TickRowOut` alone also allows a row in its
old state.
-/

/-- One write at slot `at_` of a row without a four-tuple, flags raised. -/
theorem recordsInv_write_gone {s : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hold : RecordsInv deviceMtu laws s cs) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (gone : ¬ HasFourTuple row1.state)
    (kept : ClosedRecords laws
      (TcpLayerTickRowForTake.raiseFlags row1 { s with rows := back (some row1) }) at_ row cs cs') :
    RecordsInv deviceMtu laws (TcpLayerTickRowForTake.raiseFlags row1 { s with rows := back (some row1) })
      cs' := by
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s
      (TcpLayerTickRowForTake.raiseFlags row1 { s with rows := back (some row1) }) at_ row1 :=
    TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) hmut
  exact recordsInv_gone hold hup.count hup.other hslot hup.at_row gone kept.off
    (fun _ => kept.ends row1 (TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate hup hslot))

/-- A `TickRowOut` step whose slot is left without a four-tuple. -/
theorem recordsInv_out_gone {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool}
    (hold : RecordsInv deviceMtu laws s cs) (hslot : SlotSome mem s at_ row)
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s')
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state)
    (kept : ClosedRecords laws s' at_ row cs cs') :
    RecordsInv deviceMtu laws s' cs' := by
  obtain ⟨_, _, _, _, frame, _, row', slot', _⟩ := out
  have gone := hgone row' slot'
  have ends := kept.ends row' slot'
  obtain ⟨_, _, _, at_row⟩ := slot'
  exact recordsInv_gone hold frame.count frame.other hslot at_row gone kept.off
    (fun _ => ends)

/-- `close_row` leaves a CLOSED row. -/
theorem closed_of_close_row {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {c row1 : conn.Conn B E}
    (hcl : arrive.Conn.close_row iR iM eR eM c = ok row1) : ¬ HasFourTuple row1.state := by
  rw [TcpLayerTopCloseSpec.close_row_spec] at hcl
  obtain rfl := TcpLayerScoreboard.ok_inj hcl
  exact fun h => h

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing`. -/
theorem tick_row_out_close_with_timing_plus
    {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (slot : SlotSome mem s at_ row)
    (H :
      closed = true ∧ TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
        ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        ClosedRecords laws s' at_ row cs cs' ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val)
    (hrec : RecordsInv deviceMtu laws s cs) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
        ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
  obtain ⟨closedEq, out, es, a0, a1, a2, cs', reads, rows, notBefore, due, kept, timed⟩ := H
  have hgone : ∀ row', SlotSome mem s' at_ row' → ¬ HasFourTuple row'.state := by
    obtain ⟨_, _, _, _, _, _, current, currentSlot, currentClosed, _⟩ := out
    intro row' present
    obtain ⟨_, _, _, read⟩ := currentSlot
    obtain ⟨_, _, _, read'⟩ := present
    obtain rfl := Option.some.inj (ok_inj (read.symm.trans read'))
    rw [currentClosed.mp closedEq]
    exact id
  exact ⟨out, es, a0, a1, a2, cs', reads,
    ⟨rows, recordsInv_out_gone hrec slot out hgone kept⟩, notBefore, due, kept.off, timed⟩

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing`. -/
theorem tick_row_out_r2_with_timing_plus
    {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (slot : SlotSome mem s at_ row)
    (H :
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
        ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        ClosedRecords laws s' at_ row cs cs' ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val)
    (hrec : RecordsInv deviceMtu laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
        ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
  obtain ⟨out, es, a0, a1, a2, cs', reads, rows, notBefore, due, kept, timed⟩ := H
  exact ⟨out, es, a0, a1, a2, cs', reads,
    ⟨rows, recordsInv_out_gone hrec slot out hgone kept⟩, notBefore, due, kept.off, timed⟩

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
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
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing`. -/
theorem tick_row_out_return_listen_with_timing_plus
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
      TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retListenEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
          RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
          NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
          ClosedRecords laws s' at_ row cs cs' ∧
          OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val)
    (hrec : RecordsInv deviceMtu laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retListenEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
          RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
          NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
  obtain ⟨out, es, a0, a1, a2, a3, cs', reads, rows, notBefore, due, kept, timed⟩ := H
  exact ⟨out, es, a0, a1, a2, a3, cs', reads,
    ⟨rows, recordsInv_out_gone hrec hslot out hgone kept⟩, notBefore, due, kept.off, timed⟩

end

#print axioms recordsInv_write_gone
#print axioms recordsInv_out_gone
#print axioms closed_of_close_row
#print axioms tick_row_out_close_with_timing_plus
#print axioms tick_row_out_r2_with_timing_plus
#print axioms tick_row_out_return_listen_with_timing_plus
end TcpLayerTopRowsInvPlusTimers
