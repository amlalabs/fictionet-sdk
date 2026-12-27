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
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Receipts
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: the tick receipts: TickRowRecordsPlus and TickDeferredReceiptPlus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowsInvPlus` upgrade of `TickRowRecordsAfter`. -/
def TickRowRecordsAfterPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) (es : List (CallsEv Msg)) : Prop :=
  TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val es ∧
    (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ changed → cs' n = cs n) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es clock.val clock.val

/-- `RowsInvPlus` upgrade of `TickRowRecords`. -/
def TickRowRecordsPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) : Prop :=
  ∃ es, TickRowRecordsAfterPlus laws config key cookieKey deviceMtu s' cs l h changed clock es

/-- `RowsInvPlus` upgrade of `SelectedTickReceipt`. -/
def SelectedTickReceiptPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (guard : conn.Conn Bf Rn → U64 → Prop)
    (events : Option (List (CallsEv Msg) → Prop) := none) : Prop :=
  ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s i r → guard r s.clock →
    Tcp.tick_row_for_take mem s i s.clock = ok (closed, s') →
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i r s.clock closed s' ∧
      match events with
      | none => TickRowRecordsPlus laws config key cookieKey deviceMtu s' cs l h (slotRecordId i r) s.clock
      | some allowed => ∃ es, allowed es ∧ TickRowRecordsAfterPlus laws config key cookieKey deviceMtu s' cs l h
          (slotRecordId i r) s.clock es

/-- A deferred expiry keeps the selected records and exposes its native close outcome. -/
def SelectedDeferredTickReceiptPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (guard : conn.Conn Bf Rn → U64 → Prop) : Prop :=
  ∀ (s after : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (slot : Usize) (row : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s slot row → guard row s.clock →
    Tcp.tick_row_for_take mem s slot s.clock = ok (closed, after) →
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h slot row s.clock closed after ∧
    TickRowRecordsPlus laws config key cookieKey deviceMtu after cs l h (slotRecordId slot row) s.clock ∧
    (TcpLayerTopTimersTickRtoShape.RtoR2Hit row s.clock →
      TcpLayerTopTimersTickDeferredReceipt.DeferredR2Installed mem after slot row s.clock closed) ∧
    row.retrans.first_handoff = .Deferred

theorem SelectedDeferredTickReceiptPlus.toSelectedTickReceiptPlus
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {guard : conn.Conn Bf Rn → U64 → Prop}
    (receipt : SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu guard) :
    SelectedTickReceiptPlus laws config key cookieKey deviceMtu guard := by
  intro s after cs l h slot row closed rel reads rows nb due selected branch tick
  obtain ⟨out, records, _, _⟩ := receipt s after cs l h slot row closed rel reads rows nb due
    selected branch tick
  exact ⟨out, records⟩

/-- Restore the selected records and keep the timer's exact event suffix. -/
theorem tickRowRecordsPlus_of_deferredKeep {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {s after : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (kept : TcpLayerTopTimersTickDeferredReceipt.TickRowRecordsKeep laws config key cookieKey deviceMtu s after cs l h slot row clock)
    (old : RecordsInv deviceMtu laws s cs) :
    TickRowRecordsPlus laws config key cookieKey deviceMtu after cs l h (slotRecordId slot row) clock := by
  obtain ⟨events, rel, atNow, own, next, reads, rows, nb, due, other, onTime, preserve⟩ := kept
  exact ⟨events, rel, atNow, own, next, reads, ⟨rows, preserve old⟩, nb, due, other, onTime⟩

/-- Both deferred expiry receipts use the same selected host records and TIME-WAIT restoration. -/
theorem selectedDeferredTickReceiptsPlus_of_native
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    (origins : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
      NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      TcpLayerTopTimersTickDeferredReceipt.DeferredHostInputs mem s cs) :
    SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu TcpLayerTopTimersTickRtoOk.TickDeferredDue ∧
    SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now) := by
  constructor
  · intro s after cs l h slot row closed rel reads rows nb due selected branch tick
    obtain ⟨out, kept, installed, marker⟩ :=
      TcpLayerTopTimersTickDeferredReceipt.tick_deferred_unheld_receipt_with_r2
        rel reads rows.1 nb due selected branch (origins rel reads rows nb due) tick
    exact ⟨out, tickRowRecordsPlus_of_deferredKeep kept rows.2, installed, marker⟩
  · intro s after cs l h slot row closed rel reads rows nb due selected branch tick
    obtain ⟨out, kept, installed⟩ :=
      TcpLayerTopTimersTickDeferredReceipt.tick_deferred_heldExpiry_receipt_with_r2
        rel reads rows.1 nb due selected branch (origins rel reads rows nb due) tick
    exact ⟨out, tickRowRecordsPlus_of_deferredKeep kept rows.2, installed, branch.1.2⟩

/-- `RowsInvPlus` upgrade of `TickDeferredReceipt`. -/
structure TickDeferredReceiptPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  unheld : SelectedTickReceiptPlus laws config key cookieKey deviceMtu TcpLayerTopTimersTickRtoOk.TickDeferredDue
  heldFuture : SelectedTickReceiptPlus laws config key cookieKey deviceMtu
    (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
    (some fun es => ∀ nm pair t,
      TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es)
  heldExpiry : SelectedTickReceiptPlus laws config key cookieKey deviceMtu
    (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
      TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)

end RowTickOfferAndPreparePlus

end TcpLayerTopRowsInvPlusPrepare
