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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads SynSentFresh OurSynIss)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # `SYN-SENT` due-tick arrival over the carried relation (`TcpLayerTopHandshakeSynSentDuePlus`)

Carries `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`: `RowRecovery`,
`RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`) across a due
`SYN-SENT` timer tick (`Tcp.tick_row_for_take` during `arrive`) and wires the
resulting post-tick `TcpTopInvPlus` state directly into the `SYN-SENT` process
and remainder continuations:

1. **`recordsInv_of_rowsEquiv` & `rowsInvPlus_of_rowsEquiv`**: transfer
   `RecordsInv` and `RowsInvPlus` across `TcpRowsEquiv`.
2. **`lastRecords_synSent_calm_tick`**: carries `LastRecords` (`RowRecords` +
   `SavedEst`) across the calm-tick branch of `Conn::tick` on a due sent
   `SYN-SENT` row unconditionally (using `SynSentFresh.ack_far` to show the
   delayed-ACK timer does not fire, so `rowRecords_of_same` applies with zero
   extra hypotheses).
3. **`rowRecords_synSent_rto_backoff` & `lastRecords_synSent_rto_backoff`**:
   carries `RowRecovery` (`RowRecovery.backoff`), `RowReads` (`RowReads.frame` +
   `synSent_of_same`), `RowPathCong` (`RowPathCong.of_same`), `RowSackCong`
   (`RowSackCong.of_empty`), and `SavedEst` (`SavedEst.of_not_synReceived`)
   across an RTO backoff on a due sent `SYN-SENT` row.
4. **`synSent_due_tick_plus`**: upgrades `synSent_arrival_due_tick` to preserve
   `RowsInvPlus` and `TcpTopInvPlus` across all four reachable branches of
   `Tcp.tick_row_for_take` on a due sent `SYN-SENT` row (idle close, R2 active
   abort, RTO backoff, and calm tick).
5. **`SynSentDuePlusInputs`, `arrive_synSent_due_sent_plus`,
   `synSent_due_arrive_plus`, and `synSentRemainder_of_plus`**: mirror
   `SynSentDueInputs` with `H : TcpTopInvPlus mem laws config key after l' h`
   handed to `processOwedPos` and `processTakenEmptyQueue`, and discharge the
   full `SYN-SENT` due-tick arrival arm and `SynSentRemainder`.
-/

/-! ## Section 1: `TcpRowsEquiv` transfer for `RecordsInv` and `RowsInvPlus` -/

variable {M Bf Rn Rw Ow : Type}

theorem recordsInv_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hrec : RecordsInv deviceMtu laws s cs) :
    RecordsInv deviceMtu laws s0 cs :=
  recordsInv_of_rows hrec heq.2.2.2.2.2.2.2.2.2.2.2.2.1 heq.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rowsInvPlus_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hrows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) :
    RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs l :=
  ⟨rowsInv_of_rowsEquiv heq hrows.1, recordsInv_of_rowsEquiv heq hrows.2⟩

/-! ## Section 2: `LastRecords` across a `SYN-SENT` calm tick -/

/-- Across the calm-tick branch of `Conn::tick` on a `SYN-SENT` row, the delayed-ACK
timer is `seq.FAR` (`SynSentFresh.ack_far`), so the tail leaves `timers.ack` and
`ack_owed` unchanged and `rowRecords_of_same` carries `RowRecords` unconditionally. -/
theorem rowRecords_synSent_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords deviceMtu lwE row inc)
    (hss : row.state = .SynSent)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    RowRecords deviceMtu lwE row1 inc := by
  have hack_far : row.timers.ack = seq.FAR := (old.2.1.syn_sent hss).ack_far
  -- SYN-SENT runs no persist timer (`RowReads.syn_timers_quiet`): the tail keeps it FAR
  have hptR : pt' = row.timers.persist := by
    have hper0 := (old.2.1.syn_timers_quiet (Or.inl hss)).2.1
    rcases hpt with h | h
    · rw [h, hper0]
    · rw [h]
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hackI_far : rowI.timers.ack = seq.FAR := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact hack_far
    · rcases rearmed.row_change with rfl | ⟨_, _, run⟩
      · exact hack_far
      · match run with
        | .owed .. => exact hack_far
        | .owedAck (delayed_ack := hne) .. => exact absurd hack_far hne
        | .restart .. => exact hack_far
  have hnot_due_ack : ¬ (rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val) := by
    rw [hackI_far]; exact fun h => Nat.lt_irrefl _ h.2
  rw [ite_eq_right hnot_due_ack] at hack_s
  obtain ⟨ha', hat'⟩ := hack_s
  subst hrow1; subst ha'; subst hat'
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  · exact rowRecords_of_append (es := []) (persist := fun _ => hptR) old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
      rfl rfl rfl rfl rfl hle_now rfl
      (fun st => TcpLayerTopRowReads.synSent_of_same old.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
        rfl rfl hle_now rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl)
        rfl rfl id id id (fun _ => id) st)
      rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
      rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, run⟩
    · exact rowRecords_of_append (es := []) (persist := fun _ => hptR) old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
        rfl rfl rfl rfl rfl hle_now rfl
        (fun st => TcpLayerTopRowReads.synSent_of_same old.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
          rfl rfl hle_now rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl)
          rfl rfl id id id (fun _ => id) st)
        rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
        rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl
    · match run with
      | .owedAck (delayed_ack := hne) .. => exact absurd hack_far hne
      | .owed .. | .restart .. =>
        exact rowRecords_of_append (es := []) (persist := fun _ => hptR) old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
          rfl rfl rfl rfl rfl hle_now rfl
          (fun st => TcpLayerTopRowReads.synSent_of_same old.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
            rfl rfl hle_now rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl)
            rfl rfl id id id (fun _ => id) st)
          rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
          rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

/-- `LastRecords` across the calm-tick branch of `Conn::tick` on a `SYN-SENT` row. -/
theorem lastRecords_synSent_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : LastRecords deviceMtu lwE row L)
    (hss : row.state = .SynSent)
    (hst1 : row1.state = .SynSent)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    LastRecords deviceMtu lwE row1 L :=
  { last := fun inc hlast =>
      rowRecords_synSent_calm_tick (old.last inc hlast) hss hle_now hk hack_s hrow1 hpt
    orphan_deadline := .of_noClosingTimer (Or.inl (by rw [hst1]; exact conn.State.noConfusion))
    retry := by
      have fields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      exact old.retry.of_send (by rw [hrow1]; exact fields.flight) (by rw [hrow1]; exact fields.send)
        (by rw [hrow1]; exact fields.agreed) (by rw [hst1, hss])
    expiry := old.expiry.frame (hst1.trans hss.symm)
      (by rw [hrow1]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).timers_retransmit) }

/-- On a `SYN-SENT` row (`row.state = .SynSent`, `row.send.iss < row.send.max`),
`established inc.agreed inc.proto = false` and `ectEver inc.proto = false`, so
an RTO backoff preserves `inc.proto` unchanged (`afterInc.proto = inc.proto`). -/
theorem synSent_backoff_proto_eq {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (reads : RowReads deviceMtu row inc)
    (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (c' : congestion.Congestion) (clk : U64) :
    established inc.agreed inc.proto = false ∧
      ectEver inc.proto = false ∧
      (Inc.appendOwn inc ((rtoEntries inc row c' clk).map Ev.entry)).proto = inc.proto := by
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hest : established inc.agreed inc.proto = false := by
    have hph := matched.phase_eq
    have hne := matched.not_ended
    unfold phase rowPhase at hph
    simp only [hne, hss, hsent, ↓reduceIte, Bool.false_eq_true] at hph
    cases he : established inc.agreed inc.proto
    · rfl
    · rw [he] at hph; simp at hph
  have hect : ectEver inc.proto = false := by
    have hecn_off : row.agreed.ecn = .Off := (reads.syn_sent hss).ecn_off
    cases he : ectEver inc.proto
    · rfl
    · have hon := (matched.ecn_sync hft).1 he
      rw [hecn_off] at hon; cases hon
  refine ⟨hest, hect, ?_⟩
  change proj (entries (Inc.appendOwn inc ((rtoEntries inc row c' clk).map Ev.entry)).log) = inc.proto
  rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff, hect, Bool.and_false]
  rfl

#print axioms recordsInv_of_rowsEquiv
#print axioms rowsInvPlus_of_rowsEquiv
#print axioms rowRecords_synSent_calm_tick
#print axioms lastRecords_synSent_calm_tick
end TcpLayerTopHandshakeSynSentDuePlus
