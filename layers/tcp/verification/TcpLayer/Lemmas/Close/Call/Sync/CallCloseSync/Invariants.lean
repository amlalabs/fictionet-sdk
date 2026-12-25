import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Frame.DeviceMssSync
import RfcFormTcpUniq
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Timers.UserTimeoutMask
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Call.Observers
import TcpLayer.Lemmas.Close.Call.RowRecords.RowReadsSnocClose
import TcpLayer.Lemmas.Close.Call.RowRecords.RowRecordsSnocClose
import TcpLayer.Lemmas.Close.Call.Sync.SlotWfCloseQueued
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Close.User.Rfc.EndpointSnocClosedAfterAbort
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseSpec

theorem queued_synReceived_on {B E : Type} {c r : conn.Conn B E}
    (hs : c.state = .SynReceived) (hi : c.idle = .On)
    (hr : r = { c with
      owes := true,
      changed := true,
      incarnation := { c.incarnation with
        cold_mask := closeIwMask c,
        timers := (queuedIdle c).timers,
        keep_alive_at := (queuedIdle c).keep_alive_at,
        user_timeout_at := (queuedIdle c).user_timeout_at,
        send := { c.send with fin := conn.Fin.Queued } } })
    (hiss : c.send.iss.val ≤ c.send.una.val) :
    r.timers.idle.val = min r.keep_alive_at.val r.user_timeout_at.val ∧
    r.keep_alive_at.val = TcpLayerTopInv.keepAliveDeadline r ∧
    r.user_timeout_at.val = TcpLayerTopInv.userTimeoutDeadline r ∧
    (r.user_timeout_at ≠ seq.FAR →
      r.user_timeout_ms ≠ seq.FAR ∧ TcpLayerTopInv.HasFourTuple r.state ∧
      (r.send.una.val < r.send.max.val ∨
        (r.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ r.probes_unanswered.val))) := by
  rw [queuedIdle_of_on c hs hi] at hr
  subst hr
  have hst : (TcpEffect.finQueued c).incarnation.state = .SynReceived := hs
  have hka : (TcpEffect.keepAliveAt (TcpEffect.finQueued c)).val =
      TcpLayerTopInv.keepAliveDeadline { c with
        owes := true, changed := true,
        incarnation := { c.incarnation with
          cold_mask := closeIwMask c,
          timers := (TcpEffect.armed (TcpEffect.finQueued c)).timers,
          keep_alive_at := (TcpEffect.armed (TcpEffect.finQueued c)).keep_alive_at,
          user_timeout_at := (TcpEffect.armed (TcpEffect.finQueued c)).user_timeout_at,
          send := { c.send with fin := conn.Fin.Queued } } } := by
    have hst' : c.incarnation.state = .SynReceived := hs
    have hka_far : TcpEffect.keepAliveAt (TcpEffect.finQueued c) = seq.FAR := by
      unfold TcpEffect.keepAliveAt TcpEffect.keepAliveDue TcpEffect.eligibleFlag
      dsimp only [TcpEffect.finQueued]
      cases c.incarnation.keep_alive_owed <;> simp [hst']
    rw [hka_far]
    unfold TcpLayerTopInv.keepAliveDeadline
    dsimp only [conn.Conn.state]
    simp [hst']
  have hut : (TcpEffect.userTimeoutAt (TcpEffect.finQueued c)).val =
      TcpLayerTopInv.userTimeoutDeadline { c with
        owes := true, changed := true,
        incarnation := { c.incarnation with
          cold_mask := closeIwMask c,
          timers := (TcpEffect.armed (TcpEffect.finQueued c)).timers,
          keep_alive_at := (TcpEffect.armed (TcpEffect.finQueued c)).keep_alive_at,
          user_timeout_at := (TcpEffect.armed (TcpEffect.finQueued c)).user_timeout_at,
          send := { c.send with fin := conn.Fin.Queued } } } := by
    have h0 := TcpLayerTopTimersTickRow.userTimeoutAt_val_eq (TcpEffect.finQueued c) (fun _ => hiss)
    exact h0.trans (TcpLayerTopInv.userTimeoutDeadline_mask (TcpEffect.armed (TcpEffect.finQueued c))
      (TcpLayerTopCloseSpec.closeIwMask_bits c _ (Or.inr (Or.inr rfl)))).symm
  have hid : (TcpEffect.idleAt (TcpEffect.finQueued c)).val =
      min (TcpEffect.keepAliveAt (TcpEffect.finQueued c)).val (TcpEffect.userTimeoutAt (TcpEffect.finQueued c)).val := by
    unfold TcpEffect.idleAt; rw [TcpEffect.lesser_val]
  refine ⟨hid, hka, hut, fun hne => ?_⟩
  have hut_ne : TcpLayerTopInv.userTimeoutDeadline { c with
        owes := true, changed := true,
        incarnation := { c.incarnation with
          cold_mask := closeIwMask c,
          timers := (TcpEffect.armed (TcpEffect.finQueued c)).timers,
          keep_alive_at := (TcpEffect.armed (TcpEffect.finQueued c)).keep_alive_at,
          user_timeout_at := (TcpEffect.armed (TcpEffect.finQueued c)).user_timeout_at,
          send := { c.send with fin := conn.Fin.Queued } } } ≠ seq.FAR.val := by
    rw [← hut]; intro h; exact hne (UScalar.eq_of_val_eq h)
  have hms : c.settings.user_timeout_ms ≠ seq.FAR := by
    intro hfar; unfold TcpLayerTopInv.userTimeoutDeadline at hut_ne; simp [conn.Conn.user_timeout_ms, hfar] at hut_ne
  refine ⟨hms, by change TcpLayerTopInv.HasFourTuple c.state; rw [hs]; trivial, ?_⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨hle, hka_no⟩ := hnone
  have hle' : c.incarnation.send.max.val ≤ c.incarnation.send.una.val := hle
  have hnlt : ¬ c.incarnation.send.una.val < c.incarnation.send.max.val := by omega
  unfold TcpLayerTopInv.userTimeoutDeadline at hut_ne
  simp only [conn.Conn.state, conn.Conn.user_timeout_ms,
    conn.Conn.send, conn.Conn.keep_alive_ms, conn.Conn.probes_unanswered, hst, hms, hnlt,
    ↓reduceIte] at hut_ne
  split_ifs at hut_ne <;> first | exact hut_ne rfl | (rename_i hka; have hlt := hka_no hka.1; change c.incarnation.probes_unanswered.val < 2 at hlt; omega)

end TcpLayerTopCloseSpec

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}


theorem close_sync_invariants
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (r r1 : conn.Conn Bf Rn) (now1 X : U64) (t_rows : Rw) (reports : Bool)
    (tm1 : conn.Timers) (ka1 ut1 : U64)
    {pre : List (Inc Msg)} {inc : Inc Msg}
    (hslI : SlotSome mem s nm.row r)
    (hlast : (cs (slotRecordId nm.row r)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId nm.row r) r inc)
    (hle : s.clock.val ≤ now1.val)
    (closed : user.Conn.close mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X } = ok (.Ok (), r1))
    (hX : r.now.val ≤ X.val ∧ (r.now.val ≤ now1.val → X.val ≤ now1.val))
    (hr1_eq' : r1 = { r with
      now := X,
      owes := true,
      changed := true,
      incarnation := { r.incarnation with
        cold_mask := TcpLayerTopCloseSpec.closeIwMask r,
        state := TcpLayerTopCloseSpec.finQueuedState r.state,
        send := { r.send with fin := conn.Fin.Queued },
        timers := tm1,
        keep_alive_at := ka1,
        user_timeout_at := ut1 } })
    (htm_rto : tm1.retransmit = r.timers.retransmit)
    (htm_ack : tm1.ack = r.timers.ack)
    (htm_tw : tm1.time_wait = r.timers.time_wait)
    (htm_per : tm1.persist = r.timers.persist)
    (htm_wake : tm1.wake.val = min tm1.retransmit.val
      (min tm1.ack.val (min tm1.time_wait.val (min tm1.persist.val tm1.idle.val))))
    (htm_idle : tm1.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive r1 ∧
      ∃ t_arm, t_arm ≤ X.val ∧ t_arm < tm1.idle.val)
    (hb_eq : reports = s.reports_owed)
    (hfin_none : r.send.fin = conn.Fin.None)
    (hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
      r.state = conn.State.CloseWait)
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close])
      inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (hslotBack : ∀ j r', SlotSome mem ({ s with clock := now1, rows := t_rows, reports_owed := reports } : Tcp M Bf Rn Rw Ow) j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r'))
    (hslotI' : SlotSome mem ({ s with clock := now1, rows := t_rows, reports_owed := reports } : Tcp M Bf Rn Rw Ow) nm.row r1)
    (hR1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })]))
      (TcpLayerTopRecoverable.csSnoc cs (slotRecordId nm.row r) pre inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)))
      (tcpCookieTags cookieKey))
    (hrmi_r1 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })])
      (slotRecordId nm.row r1) r1
      (TcpLayerTopRecoverable.extendLast inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close))))
    (hwf_r1 : SlotWf laws config deviceMtu
      (TcpLayerTopRecoverable.csSnoc cs (slotRecordId nm.row r) pre inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)))
      (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })])
      nm.row r1)
    (hall_syns' : ∀ n ∈ names (toHostLog (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })])),
      ∀ c ∈ TcpLayerTopRecoverable.csSnoc cs (slotRecordId nm.row r) pre inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)) n,
      TcpProtoSpec.crossingSyns c.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws ({ s with clock := now1, rows := t_rows, reports_owed := reports } : Tcp M Bf Rn Rw Ow)
      (TcpLayerTopRecoverable.csSnoc cs (slotRecordId nm.row r) pre inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)))
      (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })]) j r' c →
      (j = nm.row ∧ r' = r1 ∧ c = TcpLayerTopRecoverable.extendLast inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)) ∧ ActiveRowInc deviceMtu mem laws s cs l nm.row r inc) ∨
      (j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c))
    (hreop' : ∀ n ∈ names (toHostLog (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })])),
      ∀ c ∈ TcpLayerTopRecoverable.csSnoc cs (slotRecordId nm.row r) pre inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)) n,
      ∀ y m, (c.start = .reopened ∧ c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    (hls' : ∀ n ∈ names (toHostLog (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })])),
      ∀ c ∈ TcpLayerTopRecoverable.csSnoc cs (slotRecordId nm.row r) pre inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)) n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [])
    (hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu ({ s with clock := now1, rows := t_rows, reports_owed := reports } : Tcp M Bf Rn Rw Ow)
      (l ++ [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })]))
    (hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s ({ s with clock := now1, rows := t_rows, reports_owed := reports } : Tcp M Bf Rn Rw Ow) cs
      (TcpLayerTopRecoverable.csSnoc cs (slotRecordId nm.row r) pre inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close))) l
      [.host (.conn (slotRecordId nm.row r) { pair := none, opens := none, ev := .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close) })]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      nm.row r r1 pre inc (TcpLayerTopRecoverable.extendLast inc (.entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .close)))) :
    let nmId := slotRecordId nm.row r
    let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := reports }
    let t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let e1 : Ev Msg := .entry (.user t .close)
    let x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
    let cs' := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
    let es : List (CallsEv Msg) := [.host (.conn nmId x1)]
    RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
    NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧
    DueInv deviceMtu mem laws s' cs' (l ++ es) := by
  intro nmId s' t e1 x1 cs' es
  let inc1 := TcpLayerTopRecoverable.extendLast inc e1
  have hne_cl : r.state ≠ conn.State.Closed := by rcases hsync_st with hst | hst | hst <;> simp [hst]
  have hft_r : HasFourTuple r.state := by rcases hsync_st with hst | hst | hst <;> simp [HasFourTuple, hst]
  have hwfI := hrows.slot_wf nm.row r hslI
  have b2_iss_le := (hwfI.connected hft_r).iss_le_una
  obtain ⟨res', r1', hc_cl', -, -, -, -, -, hsr_cw_sp, hest_sp⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
  rw [closed] at hc_cl'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_cl')
  have hst1_cases : r1.state = .SynReceived ∨ r1.state = .FinWait1 ∨ r1.state = .CloseWait := by
    rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
  have hst1_ne_cl : r1.state ≠ .Closed := by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0]
  have hrep_eq : r1.reports = r.reports := by rw [hr1_eq']
  have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .close] :=
    entries_extendLast_entry inc (.user t .close)
  have hinc1_proto : inc1.proto = inc.proto ++ [.closeRequested t] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [hinc1_ent, proj_snoc_close_user]
  have hcs'_nm : cs' nmId = pre ++ [inc1] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc1]
  have hnm_after : nmId ∈ names (toHostLog (l ++ es)) := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
  have hinc1_mem : inc1 ∈ cs' nmId := by rw [hcs'_nm]; simp
  have hchanged : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ es)
      nm.row r1 inc1 :=
    { toRowClauses :=
          (hrows.rows nm.row r hslI).frame [.coldMask, .coldTx, .coldRx, .state, .sendFin,
              .closeReport, .reset]
              (by row_same <;> rw [hr1_eq'])
              (by
                row_rest
                case coldMaskSound =>
                  have htx : coldTx r1 = coldTx r := by
                    rcases hsync_st with hst | hst | hst <;> simp [coldTx, hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst]
                  have hrx : coldRx r1 = coldRx r := by unfold coldRx; rw [hr1_eq']
                  have h0 := hrows.cold_mask_sound nm.row r hslI
                  exact ⟨(fun h => by
                      rw [hr1_eq']; dsimp only
                      rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inl rfl)]
                      exact h0.1 (by rwa [htx] at h)),
                    (fun h => by
                      rw [hr1_eq']; dsimp only
                      rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inl rfl))]
                      exact h0.2 (by rwa [hrx] at h))⟩
                case liveNoReset =>
                  exact fun hst => by
                    rw [hr1_eq']; exact hlive_nr
                case liveNoCloseReport =>
                  exact fun hst => by
                    rw [hrep_eq]; exact hrows.live_no_close_report nm.row r hslI hne_cl
                case estFinNone =>
                  exact fun established => by
                    rcases hst1_cases with state | state | state <;> rw [state] at established <;> cases established
                case closedFinNone =>
                  exact fun closed => absurd closed hst1_ne_cl
                case estRecvFin =>
                  exact fun established => by
                    rcases hst1_cases with state | state | state <;> rw [state] at established <;> cases established
                case synUnaIssSync =>
                  exact fun hft => by
                    refine ⟨fun h0 => by
                        rw [hr1_eq'] at h0 ⊢
                        have hsr0 : r.state = .SynReceived := by
                          rcases h0 with h0 | h0 <;> rcases hsync_st with hst | hst | hst <;>
                            simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 ⊢
                        exact (hrows.syn_una_iss_sync nm.row r hslI hft_r).1 (Or.inr hsr0),
                      fun huna => by
                        rw [hr1_eq'] at huna ⊢
                        have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
                        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 ⊢⟩
                case tsOffsetSync =>
                  exact (hrows.ts_offset_sync nm.row r hslI).of_stamps (fun _ => hft_r)
                    (by rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;>
                      simp [TcpLayerTopCloseSpec.finQueuedState, hst])
                    (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
                case receiveShiftSync =>
                  exact fun hft => by
                    have h0 := hrows.receive_shift_sync nm.row r hslI hft_r
                    rw [hr1_eq']
                    rcases hsync_st with hst | hst | hst <;>
                      (rw [hst] at h0; cases hsc : r.agreed.scaling <;>
                        simpa [TcpLayerTopCloseSpec.finQueuedState, hst, hsc] using h0)
                case preSyncClean =>
                  exact ⟨(fun h0 => absurd h0 hst1_ne_cl),
                    (fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0)),
                    (fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0))⟩
                case sendMaxLeBuf =>
                  exact fun hft => by
                    have h0 := hrows.send_max_le_buf nm.row r hslI hft_r
                    rw [hfin_none] at h0
                    have h1 : r1.send.max = r.send.max ∧ textStart r1 = textStart r ∧
                        r1.send_buffer = r.send_buffer ∧ r1.send.fin = conn.Fin.Queued := by
                      rw [hr1_eq']; exact ⟨rfl, by unfold textStart; rfl, rfl, rfl⟩
                    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; exact h0)
      reopen_no_syn_data := hreop' nmId hnm_after inc1 hinc1_mem
      listen_start_clean := hls' nmId hnm_after inc1 hinc1_mem
      all_syns_ws := hall_syns' nmId hnm_after inc1 hinc1_mem
      slot_wf := hwf_r1
      closed_inc_ended := fun hnot =>
        absurd ⟨nm.row, r1, hslotI', hst1_ne_cl, rfl, hrmi_r1⟩ hnot
      reopen_saved_sync := fun _ hftw => by
        rw [hr1_eq'] at hftw
        obtain ⟨state, opened, seat⟩ :=
          hrows.reopen_saved_sync nm.row r inc ⟨hslI, hne_cl, hlast, hm⟩ hftw
        rw [hr1_eq']
        exact ⟨by simp [TcpLayerTopCloseSpec.finQueuedState, state], opened, by reopen_seat seat⟩ }
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) :=
    TcpLayerTopFrameHostRows.rowsInv_after hstep hreads hrows hR1 hclk' hchanged
      { unique_tcb := fun j2 r2' hj12 hs2 _ hf2 => by
          rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · exact absurd rfl hj12
          · rw [hr1_eq']; exact hrows.unique_tcb nm.row j2 r r2' hj12 hslI hs20 hft_r hf2 }
      hne_cl (fun _ => by rw [hr1_eq'])
      (fun n x u member => by
        have hes : toHostLog es = [HostEv.conn nmId x1] := rfl
        rw [hes, List.mem_singleton] at member
        obtain rfl := (HostEv.conn.inj member).2
        intro same
        change (Ev.entry (.user t .close) : Ev Msg) = _ at same
        cases same)
  have hnbdue : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) := by
    constructor
    · exact {
        rto_floor := fun j r' c hact hne0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hr1_eq', htm_rto] at hne0 ⊢
            obtain ⟨ta, hta, hle0⟩ := hnb.rto_floor nm.row r inc ha0 hne0
            exact ⟨ta, Nat.le_trans hta hX.1, hle0⟩
          · exact hnb.rto_floor j r' c ha0 hne0
        persist_floor := fun j r' c hact hne0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hr1_eq', htm_per] at hne0 ⊢
            obtain ⟨ta, hta, hle0⟩ := hnb.persist_floor nm.row r inc ha0 hne0
            exact ⟨ta, Nat.le_trans hta hX.1, hle0⟩
          · exact hnb.persist_floor j r' c ha0 hne0
        persist_at_una := fun j r' c hact => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · have wake := (hnb.persist_at_una nm.row r inc ha0).clock_mono (after := now1) hle
            simpa only [PersistWake, hr1_eq', conn.Conn.timers, conn.Conn.send, conn.Conn.agreed, htm_per] using wake
          · exact (hnb.persist_at_una j r' c ha0).clock_mono hle
        time_wait_exact := fun j r' c hact htw => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0] at htw; cases htw)
          · exact hnb.time_wait_exact j r' c ha0 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have inactive : ClosingTimerInactive r := by
              rcases hsync_st with h0 | h0 | h0 <;> simp [ClosingTimerInactive, h0]
            obtain ⟨htw_far, htw_fl⟩ := hnb.time_wait_only nm.row r hslI inactive
            exact ⟨by rw [hr1_eq', htm_tw]; exact htw_far, by rw [hr1_eq']; exact htw_fl⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have hft1 : HasFourTuple r'.state := by
              rcases hst1_cases with h0 | h0 | h0 <;> simp [HasFourTuple, h0]
            rcases hsync_st with hst | hst | hst
            · cases hi : r.idle with
              | Off =>
                have h0 := (hsr_cw_sp hfin_none (Or.inl hst)).2
                rw [TcpLayerTopCloseSpec.queuedIdle_of_off { r with now := X } hi] at h0
                have hut_eq : r'.user_timeout_at = r.user_timeout_at := by rw [h0]
                rw [hut_eq] at hut_ne
                obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
                exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
              | On =>
                have h0 := (hsr_cw_sp hfin_none (Or.inl hst)).2
                exact (TcpLayerTopCloseSpec.queued_synReceived_on (c := { r with now := X }) hst hi h0 b2_iss_le).2.2.2 hut_ne
            · cases hi : r.idle with
              | Off =>
                have hut_eq : r'.user_timeout_at = r.user_timeout_at := by
                  have h0 := (hest_sp hfin_none hst).2.1 hi; rw [h0]
                rw [hut_eq] at hut_ne
                obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
                exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
              | On =>
                obtain ⟨_, _, hr1_on⟩ := (hest_sp hfin_none hst).2.2 hi
                have hut_eq : r'.user_timeout_at = TcpLayerTopCloseSpec.finWait1UserTimeout r := by
                  rw [hr1_on]; rfl
                have hne_fut : TcpLayerTopCloseSpec.finWait1UserTimeout r ≠ seq.FAR := by rwa [← hut_eq]
                have clocks := (hrows.connected hslI hft_r)
                have hnb_fw := arm_idle_finWait1_notBefore hi hwfI.user_timeout_ms_ok
                  (Nat.le_trans clocks.outstanding_since hX.1)
                  (Nat.le_trans clocks.last_heard hX.1) b2_iss_le hne_fut
                rcases hnb_fw.1.2 with ⟨hka_ne, _⟩ | ⟨_, hms_ne, _, _, hdisj⟩
                · exact absurd rfl hka_ne
                · exact ⟨by rw [hr1_eq']; exact hms_ne, hft1, by rw [hr1_eq']; exact hdisj⟩
            · have h0 := (hsr_cw_sp hfin_none (Or.inr hst)).2
              rw [TcpLayerTopCloseSpec.queuedIdle_of_ne { r with now := X }
                (by change r.state ≠ _; rw [hst]; nofun)] at h0
              have hut_eq : r'.user_timeout_at = r.user_timeout_at := by rw [h0]
              rw [hut_eq] at hut_ne
              obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
              exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq'] at hne0
            obtain ⟨hel, ta, hta, hlt0⟩ := htm_idle hne0
            exact ⟨hel, ta, by rw [hr1_eq']; exact hta, by rw [hr1_eq']; exact hlt0⟩
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · obtain ⟨hmin0, hka_far0, hoff0, hon0, hdue0⟩ := hnb.idle_deadlines_exact nm.row r hslI
            rcases hsync_st with hst | hst | hst
            · have hr1_s := (hsr_cw_sp hfin_none (Or.inl hst)).2
              cases hi : r.idle with
              | Off =>
                rw [TcpLayerTopCloseSpec.queuedIdle_of_off { r with now := X } hi] at hr1_s
                rw [hr1_s]
                exact ⟨hmin0, hka_far0, fun _ => hoff0 hi, (fun h => by rw [hi] at h; cases h),
                  KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1
                  (ready := fun _ _ => .inl rfl)⟩
              | On =>
                obtain ⟨hmin1, hka1, hut1, _⟩ := TcpLayerTopCloseSpec.queued_synReceived_on
                  (c := { r with now := X }) hst hi hr1_s b2_iss_le
                rw [TcpLayerTopCloseSpec.queuedIdle_of_on { r with now := X } hst hi] at hr1_s
                refine ⟨hmin1, (by rw [hr1_s]; exact hka_far0),
                  (fun h => by rw [hr1_s] at h; change r.idle = .Off at h; rw [hi] at h; cases h),
                  fun _ => ⟨hka1, hut1⟩,
                  (by
                    rw [hr1_s]
                    exact KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1
                      (ready := fun _ _ => .inl rfl))⟩
            · cases hi : r.idle with
              | Off =>
                have hr1_s := (hest_sp hfin_none hst).2.1 hi
                rw [hr1_s]
                exact ⟨hmin0, hka_far0, fun _ => hoff0 hi, (fun h => by rw [hi] at h; cases h),
                  KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1
                  (ready := fun _ _ => .inl rfl)⟩
              | On =>
                obtain ⟨w, _, hr1_s⟩ := (hest_sp hfin_none hst).2.2 hi
                have hfut_eq : TcpLayerTopCloseSpec.finWait1UserTimeout { r with now := X } =
                    TcpLayerTopCloseSpec.finWait1UserTimeout r := rfl
                rw [hfut_eq] at hr1_s
                rw [hr1_s]
                have hfar : seq.FAR.val = 18446744073709551615 := by
                  simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
                have hfut_le : (TcpLayerTopCloseSpec.finWait1UserTimeout r).val ≤ seq.FAR.val := by
                  have hb := (TcpLayerTopCloseSpec.finWait1UserTimeout r).hBounds
                  change _ < 2 ^ 64 at hb; omega
                refine ⟨by dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at]; omega,
                  hka_far0, (fun h => by rw [hi] at h; cases h), (fun _ => ⟨?_, ?_⟩),
                  KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1
                  (ready := fun _ _ => .inl rfl)⟩
                · unfold keepAliveDeadline; simp
                · exact finWait1UserTimeout_val_eq_userTimeoutDeadline r _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_iss_le
            · have hr1_s := (hsr_cw_sp hfin_none (Or.inr hst)).2
              rw [TcpLayerTopCloseSpec.queuedIdle_of_ne { r with now := X }
                (by change r.state ≠ _; rw [hst]; nofun)] at hr1_s
              rw [hr1_s]
              have hho_cw : ∀ y : conn.Conn Bf Rn, y.incarnation.state = .CloseWait →
                  TcpEffect.halfOpenPassive y = false := fun y hy => by
                unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
                simp [hy]
              have hho_r : TcpEffect.halfOpenPassive r = false := hho_cw r hst
              exact ⟨hmin0, hka_far0, hoff0, (fun hi => by
                obtain ⟨hka0, hut0⟩ := hon0 hi
                refine ⟨by rw [hka0]; rfl, ?_⟩
                rw [hut0]; unfold userTimeoutDeadline; dsimp only
                simp only [conn.Conn.state, conn.Conn.user_timeout_ms, conn.Conn.send,
                  conn.Conn.probe_answered, conn.Conn.outstanding_since, conn.Conn.keep_alive_ms,
                  conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
                  conn.Conn.rtt, conn.Conn.timers, hst, hho_r, hho_cw _ hst, Bool.false_eq_true, ↓reduceIte]; rfl),
                KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1
                  (ready := fun _ _ => .inl rfl)⟩
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq']; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq']; exact htm_wake
          · exact hnb.timers_wake_eq j r' hsl0 }
    · exact {
        owed_conn_replies := fun j r' c hact ho => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · exact owedHeld_mono (hdue.owed_conn_replies j r' c ha0 ho) hle
        active_open_syn_due := fun j r' c hact hst hni => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · exact (hdue.active_open_syn_due j r' c ha0 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hinc1_proto] at hrx hna hno
            have hidx_lt : idx < inc.proto.length := by
              by_contra hge
              rw [List.getElem?_append_right (by omega)] at hrx
              have := List.mem_of_getElem? hrx; simp at this
            rw [List.getElem?_append_left hidx_lt] at hrx
            rw [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at hna
            have hno0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
                TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
              intro k tx hik hk
              have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
              have h0 := hno k tx hik (by rw [List.getElem?_append_left hklt]; exact hk)
              rwa [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at h0
            obtain ⟨_, _, _, hdisj⟩ := hdue.ack_deadline_armed nm.row r inc idx rx ha0 hrx hna hno0
            refine ⟨hst1_ne_cl, by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0],
              by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0], ?_⟩
            rcases hdisj with ⟨ha_o, _⟩ | ⟨ha_o, hcd, hd⟩ | ⟨ht_ne, ht_lt⟩
            · exact Or.inl ⟨by rw [hr1_eq']; exact ha_o, by rw [hr1_eq']⟩
            · exact Or.inl ⟨by rw [hr1_eq']; exact ha_o, by rw [hr1_eq']⟩
            · exact Or.inr (Or.inr ⟨by rw [hr1_eq', htm_ack]; exact ht_ne, by rw [hr1_eq', htm_ack]; exact ht_lt⟩)
          · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx ha0 hrx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with h | ⟨a, b0, hd⟩ | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
            · exact Or.inr (Or.inr h)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hinc1_proto, earliestOutstanding_snoc_closeRequested] at heo
            obtain ⟨h1, _⟩ := hdue.unacked_rto_armed nm.row r inc t0 ha0 heo
            exact ⟨by rw [hr1_eq']; exact h1, Or.inl (Or.inl (by rw [hr1_eq']))⟩
          · obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 ha0 heo
            refine ⟨h1, ?_⟩
            rcases hdisj with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h.clock_mono hle))
        unacked_retransmit_armed := fun j r' c hact hlt => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · -- CLOSE keeps SND.UNA, SND.MAX, the timer, the estimator and the hold.
            have hlt0 : r.send.una.val < r.send.max.val := by rw [hr1_eq'] at hlt; exact hlt
            rcases hdue.unacked_retransmit_armed nm.row r inc ha0 hlt0 with h | h | h
            · exact Or.inl (by rw [hr1_eq']; show tm1.retransmit ≠ seq.FAR; rw [htm_rto]; exact h)
            · exact Or.inr (Or.inl (by rw [hr1_eq']; exact h.clock_mono hle))
            · exfalso; rcases hsync_st with hst | hst | hst <;> rw [hst] at h <;> cases h
          · rcases hdue.unacked_retransmit_armed j r' c ha0 hlt with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (h.clock_mono hle))
            · exact Or.inr (Or.inr h)
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact ⟨fun _ => Or.inl (Or.inl (by rw [hr1_eq'])), fun _ => Or.inl (Or.inl (by rw [hr1_eq']))⟩
          · obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 ha0 hpw hlen0
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases h1 h with h0 | h0 | hrt_zwp | h0
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (h0.clock_mono hle)))
            · rcases h2 h with h0 | h0 | h0
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr (h0.clock_mono hle))
        window_waits := fun j r' c hact => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · have called : now1.val ≤ t := by
              have read := hclk'.clock_eq
              rw [TcpLayerTopTimersReset.latest_append, TcpLayerTopTimersReset.latest_singleton _ _ t rfl] at read
              exact read.le.trans (max_le (Nat.le_max_right _ _) le_rfl)
            have clocked : X.val ≤ now1.val := by have := hclk'.row_now_le nm.row r1 hslotI'; rwa [hr1_eq'] at this
            rw [hinc1_ent, hr1_eq']
            exact (hdue.window_waits nm.row r inc ha0).owing (.inl rfl) (by simp)
              (fun e added => by
                rw [List.mem_singleton.mp added]
                exact ((((hwfI.connected hft_r).una_since.trans hX.1).trans clocked).trans called))
              (now := hX.1) (persist := (congrArg UScalar.val htm_per).le)
          · exact (hdue.window_waits j r' c ha0).of_frame id
        fin_queued_ready := fun j r' c hact h1 h2 h3 hfree => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact .inl (Or.inl (by rw [hr1_eq']))
          · exact hdue.fin_queued_ready j r' c ha0 h1 h2 h3 hfree
        text_kept := fun j r' c hact => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact .of_ready (Or.inl (by rw [hr1_eq']))
          · exact (hdue.text_kept j r' c ha0).of_frame id
        resend_kept := fun j r' c hact => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact .of_ready (Or.inl (by rw [hr1_eq']))
          · exact (hdue.resend_kept j r' c ha0).of_frame id hle
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · rcases hdue.fin_queued_progress j r' c ha0 hfq with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · rcases hdue.unsent_progress j r' c ha0 hft hne hbuf huna with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq', hlive_nr] at hrst'; exact absurd rfl hrst'
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact absurd (by rw [hinc1_ent]; exact (by exact_flag hno1)) hnp
          · obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c ha0 hnp
            exact ⟨h1, by rw [show s'.reports_owed = reports from rfl, hb_eq]; exact h2⟩ }
  exact ⟨hrows', hnbdue.1, hnbdue.2⟩

end main

end TcpLayerTopCloseCall
