import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Timers.Tick.Close.Records
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersTickDeferredReceipt: the records each retransmit_timeout branch keeps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersTickCloseRel (closeEntries closeEntries_close proj_closeEntries
  tick_close_rel_of_cs)
open TcpLayerTopTimersTickCloseSlot (slotInv_closed)
open TcpLayerTopTimersTickCloseRow (tick_premises bumped_le coldTx_close_row coldRx_close_row
  ringWf_cleared runsInv_cleared)
open TcpLayerTopTimersTickCloseR2Row (idle_kept_shape coldMaskSound_r2_cleared
  coldMaskSound_clearLimitedTransmit tick_tail_closed)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred
  DeferredDeadlineDue backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 3: The 4 unified `retransmit_timeout` branches (`unheld` + `heldExpiry`) -/

section UnifiedBranches

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ### The records each branch keeps -/

/-- The row installed by a deferred R2 expiry, indexed by the native tick result. -/
inductive DeferredR2Installed (mem : memory.Memory M Bf Rn Rw Ow)
    (after : Tcp M Bf Rn Rw Ow) (slot : Usize) (row : conn.Conn Bf Rn) (now : U64) :
    Bool → Prop where
  | closed {current} (selected : SlotSome mem after slot current) (state : current.state = .Closed) :
      DeferredR2Installed mem after slot row now true
  | listen {current} (selected : SlotSome mem after slot current) (state : current.state = .Listen)
      (clock : current.now = now) (wake : current.timers.wake = seq.FAR)
      (port : current.ends.local_port = row.ends.local_port) (bound : current.bound = row.bound)
      (passive : row.opened = .Passive) (ordinary : current.reopen.from_tw = false) :
      DeferredR2Installed mem after slot row now false

/-- The event suffix and the records after the tick of slot `at_` (row `row`); the new records
keep `RecordsInv`. -/
def TickRowRecordsKeep (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (at_ : Usize) (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  ∃ es, TcpLayerTopTimersTickRelOut.TickReturnLogged mem s' at_ (slotRecordId at_ row) clock es ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val es ∧
    (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
    ∃ cs',
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es clock.val clock.val ∧
      (RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws s' cs')

/-- A tick that leaves no connection in its slot keeps the records. -/
theorem keep_of_gone {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} (hslot : SlotSome mem s at_ row)
    (out : TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s')
    (rec : ∃ es, TcpLayerTopTimersTickRelOut.TickReturnLogged mem s' at_ (slotRecordId at_ row) now es ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        TcpLayerTopTimersTickCloseRecords.ClosedRecords laws s' at_ row cs cs' ∧
        Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val)
    (gone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h at_ row now := by
  obtain ⟨es, returned, rel, atNow, own, cs', reads, rows, nb, due, off, timed⟩ := rec
  exact ⟨es, returned, rel, atNow, own, cs', reads, rows, nb, due, off.off, timed,
    fun hold => TcpLayerTopRowsInvPlusTimers.recordsInv_out_gone hold hslot out gone off⟩

/-- Two rows in one slot are the same row. -/
theorem slot_eq {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {a b : conn.Conn Bf Rn}
    (ha : SlotSome mem s at_ a) (hb : SlotSome mem s at_ b) : a = b := by
  obtain ⟨_, _, _, ra⟩ := ha
  obtain ⟨_, _, _, rb⟩ := hb
  rw [ra] at rb
  exact Option.some.inj (ok_inj rb)

/-- `keep_of_gone` paired with its tick outcome. -/
theorem keep_pair_of_gone {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} (hslot : SlotSome mem s at_ row)
    (out : TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s')
    (rec : ∃ es, TcpLayerTopTimersTickRelOut.TickReturnLogged mem s' at_ (slotRecordId at_ row) now es ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        TcpLayerTopTimersTickCloseRecords.ClosedRecords laws s' at_ row cs cs' ∧
        Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val)
    (gone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h at_ row now :=
  ⟨out, keep_of_gone hslot out rec gone⟩

/-- The slot's row after a slot update is the written row. -/
theorem slot_after_update {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row' r : conn.Conn Bf Rn} (hup : SlotUpdate mem s s' at_ row')
    (hslot : SlotSome mem s' at_ r) : r = row' := by
  obtain ⟨_, _, _, hr⟩ := hslot
  exact (Option.some.inj (ok_inj (hup.at_row.symm.trans hr))).symm

theorem ite_conn_left {P : Prop} {_ : Decidable P} (a b : conn.Conn Bf Rn) (hp : P) :
    (if P then a else b) = a :=
  ite_eq_left hp

theorem resendAnswered_ready {row rowI ready : conn.Conn Bf Rn} {now : U64} (h : DeferredReady row rowI ready now) :
    TcpEffect.resendAnswered ready = TcpEffect.resendAnswered row :=
  TcpEffect.resendAnswered_frame (readyRowFields_of h).probe_answered (readyRowFields_of h).send

theorem rtoExpiryCount_ready {row rowI ready : conn.Conn Bf Rn} {now : U64} (h : DeferredReady row rowI ready now) :
    rtoExpiryCount ready = rtoExpiryCount row := by
  have rr := readyRowFields_of h
  unfold rtoExpiryCount
  rw [rr.send, rr.retrans, resendAnswered_ready h]

/-- `R1Hit` and `R2Hit` depend only on `send`, `retrans`, `probe_answered`, `settings`,
so they transfer freely across `DeferredReady`. -/
theorem r2Hit_ready_iff {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) :
    R2Hit ready now ↔ RtoR2Hit row now := by
  have rr := readyRowFields_of h
  unfold R2Hit RtoR2Hit
  rw [rtoExpiryCount_ready h, resendAnswered_ready h, rr.send, rr.retrans, rr.settings]

theorem r1Hit_ready_iff {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) :
    R1Hit ready now ↔ RtoR1Due row now := by
  have rr := readyRowFields_of h
  unfold R1Hit RtoR1Due
  rw [rtoExpiryCount_ready h, resendAnswered_ready h, rr.send, rr.retrans]

/-- `tick_premises` for `ready` directly from `SlotInv` on `row`. -/
theorem ready_retransmit_premises {config : RowPlaces}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (h : DeferredReady row rowI ready now) :
    ready.send.una.val ≤ ready.send.max.val ∧
    ready.send.max.val - ready.send.una.val ≤ 1073741826 ∧
    ready.congestion.mss.val ≤ 65535 ∧
    ready.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                         minimum := 1000#u64, maximum := some 60000#u64 } ∧
    (RttProofs.config ready.rtt_config).Valid ∧
    (RttProofs.tcp ready.rtt).Bounded ∧
    1000 ≤ ready.rtt.rto.val ∧ ready.rtt.rto.val ≤ 60000 := by
  obtain ⟨_, p2, p3, p4, p5, p6, p7, p8, p9, _⟩ := tick_premises inv hft
  have rr := readyRowFields_of h
  rw [rr.send, rr.congestion, rr.rtt, rr.rtt_config]
  exact ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩

theorem proj_retAll (t : Nat) (fresh : Bool) :
    proj (retAll t fresh) = [.closed t .toListenTimeout] := by
  cases fresh <;> rfl

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
