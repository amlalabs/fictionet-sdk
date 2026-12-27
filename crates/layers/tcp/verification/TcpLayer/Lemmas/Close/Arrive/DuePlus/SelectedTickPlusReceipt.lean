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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Rto
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.PathRetry.EcnRelease
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Due Phase-3 close and peer-`<FIN>` arrivals over `TcpTopInvPlus` (`TcpLayerTopCloseArriveDuePlus`)

Carries `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`: `RowRecovery`,
`RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`) across every reachable
branch of a due timer tick (`Tcp.tick_row_for_take`) on open-data and closing
rows (`Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`),
and wires the resulting post-tick `TcpTopInvPlus` state directly into the Phase-3
due `CLOSING`, `LAST-ACK`, and peer-`<FIN>` arrival handlers:

1. **Section 1 — Shared state class & `RowRecords` preservation (`IsCloseOrOpenState`):**
   * `rowRecords_close_open_calm_tick` / `lastRecords_close_open_calm_tick`: calm due ticks.
   * `rowRecords_close_open_ecn_release` / `lastRecords_close_open_ecn_release`: legacy ECN
     timer-hold release (`first_handoff = .None`) logging `.timerExpired now`.
   * `rowRecovery_backoff_not_synSent`, `rowRecords_close_open_rto_backoff` /
     `lastRecords_close_open_rto_backoff`: ordinary RTO backoff (both open-window timeout
     and zero-window-probe timeout, with no `recovery ≠ .Fast` guard).

2. **Section 2 — Unified 7-branch due-tick `TcpTopInvPlus` producers:**
   * `TickDeferredPlusReceipt` (narrowed to `unheld` and `heldExpiry`, since `heldFuture` is
     discharged directly via `TcpLayerTopTimersTickHeldFuture.tick_deferred_heldFuture_with_records`).
   * `close_open_due_tick_plus` & `close_open_arrival_due_tick_plus`: preserves `RowsInvPlus`
     and `TcpTopInvPlus` across all seven branches of `Tcp.tick_row_for_take` on any
     `IsCloseOrOpenState` row.

3. **Section 3 — Due `CLOSING` and `LAST-ACK` arrival producers over `TcpTopInvPlus`:**
   * `closing_due_tick_plus` & `lastAck_due_tick_plus` (`lastAck_una_lt_max` rules out all
     deferred-RTO and ECN-hold branches on `LAST-ACK`).
   * `phase3_public_take_general_plus`: the public run of a Phase-3 arrival over `RowsInvPlus`.
     The `CLOSING` / `LAST-ACK` arrivals built on these ticks (`closing_due_kept_plus`,
     `closing_due_arrive_plus`, `lastAck_due_arrive_plus`) are in
     `TcpLayerTopRowsInvPlusArriveClosing`, after the state-generic records steps.

4. **Section 4 — Due peer-`<FIN>` arrival producers over `TcpTopInvPlus`:**
   * `peerFin_due_tick_plus`, `PeerFinKeptPlusArm`, `peerFinKeptPlus_of_inputsResidual`,
     `peerFin_due_arrive_plus`, and `peerFin_arrival_plus_of_residuals`: drop-in composition
     with `TcpLayerTopCloseArrivePeerFinInputs.peerFin_arrival_plus` eliminating `peerFinDue`,
     `challengeCountOk`, and `unaIssCrossingOffers`.
-/

/-! ## Section 1: Shared state class & `RowRecords` preservation across due ticks -/

/-- The six synchronized non-TIME-WAIT states handled by Phase-3 close and peer-`<FIN>`
arrivals: the four open-data states plus `CLOSING` and `LAST-ACK`. -/
def IsCloseOrOpenState (st : conn.State) : Prop :=
  IsOpenDataState st ∨ st = .Closing ∨ st = .LastAck

theorem IsCloseOrOpenState.of_open {st : conn.State} (h : IsOpenDataState st) :
    IsCloseOrOpenState st := Or.inl h

theorem IsCloseOrOpenState.of_closing {st : conn.State} (h : st = .Closing ∨ st = .LastAck) :
    IsCloseOrOpenState st := Or.inr h

theorem IsCloseOrOpenState.four {st : conn.State} (h : IsCloseOrOpenState st) :
    HasFourTuple st := by
  rcases h with ho | hcl | hla
  · exact open_data_has_four_tuple ho
  · rw [hcl]; trivial
  · rw [hla]; trivial

theorem IsCloseOrOpenState.ne_closed {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Closed := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_listen {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Listen := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_synSent {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .SynSent := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.2.2
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_synReceived {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .SynReceived := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_timeWait {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .TimeWait := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

/-- The five states a closing or open-data row is not, in the order `open_data_state_ne` gives them. -/
theorem IsCloseOrOpenState.ne_all {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .Listen ∧ st ≠ .SynReceived ∧ st ≠ .SynSent :=
  ⟨h.ne_closed, h.ne_timeWait, h.ne_listen, h.ne_synReceived, h.ne_synSent⟩

theorem IsCloseOrOpenState.not_twDue {Bf Rn : Type} {r : conn.Conn Bf Rn} {now : U64}
    (h : IsCloseOrOpenState r.state) : ¬ TcpLayerTopTimersTickReturnRun.TwDue r now :=
  fun htw => h.ne_timeWait htw.1

variable {M Bf Rn Rw Ow : Type}

theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

theorem finAckOwed_of_tick_ack {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    {now at' : U64} {a' : Bool} {origAck : U64} {origOwed : Bool}
    (old : TcpLayerTopRowReads.FinAckOwed row)
    (hstate : row1.state = row.state)
    (hfin : row1.recv.fin = row.recv.fin)
    (horigAck : origAck = row.timers.ack)
    (horigOwed : origOwed = row.ack_owed)
    (hack_s : if origAck.val ≤ now.val ∧ origAck.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = origOwed ∧ at' = origAck)
    (hrow1_ack : row1.timers.ack = at')
    (hrow1_owed : row1.ack_owed = a') :
    TcpLayerTopRowReads.FinAckOwed row1 := by
  by_cases hdue : origAck.val ≤ now.val ∧ origAck.val < seq.FAR.val
  · rw [ite_eq_left hdue] at hack_s
    exact TcpLayerTopRowReads.finAckOwed_of_far (hrow1_ack.trans hack_s.2)
  · rw [ite_eq_right hdue] at hack_s
    exact TcpLayerTopRowReads.finAckOwed_of_same old hstate hfin
      (hrow1_ack.trans (hack_s.2.trans horigAck))
      (fun h => hrow1_owed.trans (hack_s.1.trans (horigOwed.trans h)))

theorem quiet_of_restKind {t : Nat} {e : Entry Msg}
    (h : RestKind t e) : TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

theorem synAckHeadLog_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (cwOpt cr t p) := by
  cases cr with
  | false => exact old
  | true =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog a (p ++ [Event.cwndReduced t])
    exact TcpLayerTopRowSynUnacked.head_snoc_quiet rfl rfl (fun _ _ => nofun) old

theorem synAck_mem_cw {cr : Bool} {t : Nat} {a : Agreed} {p : List Event}
    (h : Reply.synAck ∈ owedReplies a (cwOpt cr t p)) : Reply.synAck ∈ owedReplies a p := by
  cases cr with
  | false => exact h
  | true => exact TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.cwndReduced t) rfl h

theorem effProbeAny_cw (a : Agreed) (cr : Bool) (t : Nat) (p : List Event) :
    TcpLayerTopRowReads.effProbeAny a (cwOpt cr t p) = TcpLayerTopRowReads.effProbeAny a p := by
  cases cr with
  | false => rfl
  | true =>
    unfold TcpLayerTopRowReads.effProbeAny cwOpt
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append]
    simp

theorem pathLimit_cw (cfg : LocalConfig) (cr : Bool) (t : Nat) (p : List Event) :
    pathLimit cfg (cwOpt cr t p) = pathLimit cfg p := by
  cases cr with
  | false => rfl
  | true =>
    unfold cwOpt
    exact TcpLayerTopRowPath.pathLimit_append_quiet cfg p [.cwndReduced t] (by simp)

theorem lastTextSendAt_of_txs_eq {tr1 tr2 : List (Entry Msg)}
    (h : txs (proj tr1) = txs (proj tr2)) :
    TcpLayerTopRowRecovery.lastTextSendAt tr1 = TcpLayerTopRowRecovery.lastTextSendAt tr2 := by
  unfold TcpLayerTopRowRecovery.lastTextSendAt
  rw [h]

private theorem sacked_len_zero_of_una_eq_max {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn}
    (hruns : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (huna : row.send.una = row.send.max) :
    row.sacked.len.val = 0 := by
  by_contra hne
  have hpos : 0 < row.sacked.len.val := Nat.pos_of_ne_zero hne
  have hlen : (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len).length =
      row.sacked.len.val := by
    simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take]
    exact Nat.min_eq_left hruns.len_le
  cases hbd : TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len with
  | nil => rw [hbd] at hlen; simp at hlen; omega
  | cons hd tl =>
    have hw := hruns.within hd (by rw [hbd]; exact List.mem_cons_self)
    have hap := hruns.apart
    rw [hbd] at hap
    have hlt : hd.1 < hd.2 := by
      cases tl with
      | nil => exact hap
      | cons _ _ => exact hap.1
    have heq : row.send.una.val = row.send.max.val := congrArg UScalar.val huna
    omega

/-- **`RowRecords` across the calm-tick branch of `Conn::tick` on any `IsCloseOrOpenState` row.** -/
theorem rowRecords_close_open_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords deviceMtu lwE row inc)
    (hco : IsCloseOrOpenState row.state)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    RowRecords deviceMtu lwE row1 inc := by
  have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hfinAck : TcpLayerTopRowReads.FinAckOwed row → TcpLayerTopRowReads.FinAckOwed row1 := by
    intro hfa
    match keptIdleFields.delayed_ack with
    | .kept (ack_owed := ha) (timer := ht) =>
      exact finAckOwed_of_tick_ack hfa (by rw [hrow1]; exact keptIdleFields.state)
        (by rw [hrow1]; exact congrArg (·.fin) keptIdleFields.recv) ht ha hack_s
        (by rw [hrow1]) (by rw [hrow1])
    | .owedNow (ack_owed := ha) .. =>
      apply TcpLayerTopRowReads.finAckOwed_of_owed
      rw [hrow1]
      split at hack_s
      · exact hack_s.1
      · exact hack_s.1.trans ha
  have hackm : row.ack_owed = true → row1.ack_owed = true := by
    intro ho
    rw [hrow1]
    split at hack_s
    · exact hack_s.1
    · exact hack_s.1.trans (keptIdleFields.delayed_ack.owed_mono ho)
  subst hrow1
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  · exact rowRecords_of_append_finAckOwed (inc' := inc) (es := [])
        (synTimers := fun _ => TcpLayerTopRowReads.synTimersQuiet_of_state ⟨hco.ne_synSent, hco.ne_synReceived⟩)
        old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
      rfl rfl rfl rfl rfl hle_now rfl
      (fun hss => absurd hss hco.ne_synSent)
      rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id
      rfl rfl rfl rfl hfinAck rfl rfl rfl rfl id
      (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl)
      (fun o => TcpLayerTopRowReads.synAckAck_of_step o rfl id rfl rfl hackm rfl rfl
          (fun received => absurd received hco.ne_synReceived))
      (fun o => TcpLayerTopRowReads.seatReads_of_same o rfl rfl rfl rfl rfl rfl id (fun _ _ _ h l => ⟨h, l⟩))
      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle_now) id rfl rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
      exact rowRecords_of_append_finAckOwed (inc' := inc) (es := [])
        (synTimers := fun _ => TcpLayerTopRowReads.synTimersQuiet_of_state ⟨hco.ne_synSent, hco.ne_synReceived⟩)
        old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
        rfl rfl rfl rfl rfl hle_now rfl
        (fun hss => absurd hss hco.ne_synSent)
        rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id
        rfl rfl rfl rfl hfinAck rfl rfl rfl rfl id
        (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl)
        (fun o => TcpLayerTopRowReads.synAckAck_of_step o rfl id rfl rfl hackm rfl rfl
          (fun received => absurd received hco.ne_synReceived))
        (fun o => TcpLayerTopRowReads.seatReads_of_same o rfl rfl rfl rfl rfl rfl id (fun _ _ _ h l => ⟨h, l⟩))
        (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle_now) id rfl rfl

/-- **`LastRecords` across the calm-tick branch of `Conn::tick` on any `IsCloseOrOpenState` row.** -/
theorem lastRecords_close_open_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : LastRecords deviceMtu lwE row L)
    (hco : IsCloseOrOpenState row.state)
    (hst1 : row1.state = row.state)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    LastRecords deviceMtu lwE row1 L := by
  obtain ⟨_, _, _, _, _, _, idle⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
  exact old.of_kept
    (fun _ _ o => rowRecords_close_open_calm_tick o hco hle_now hk hack_s hrow1)
    (fun read => read.of_frame hst1 (by rw [hrow1, idle]) (by rw [hrow1, idle])
      (by rw [hrow1, idle]))
    (fun r => TcpLayerPathRetry.RowRetry.of_kept r (by rw [hrow1, idle]) (by rw [hrow1, idle])
      (by rw [hrow1, idle]) (by rw [hrow1, idle]) (by rw [hrow1, idle])
      (fun four => by rwa [hrow1, idle] at four))
    (expiry := fun expiry => expiry.frame hst1 (by rw [hrow1, idle]))

/-- **`RowRecords` across a legacy ECN timer-hold release (`first_handoff = .None`,
`SND.UNA = SND.MAX`, logging `.timerExpired now`) on any `IsCloseOrOpenState` row.** -/
theorem rowRecords_close_open_ecn_release {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row rowI r2 row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64} {mask : U8}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (old : RowRecords deviceMtu lwE row inc)
    (hco : IsCloseOrOpenState row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una = row.send.max)
    (hsynSent : row.send.iss.val < row.send.max.val)
    (hnoHandoff : row.retrans.first_handoff = .None)
    (hsackInv : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hr2 : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI })
    (hack_s : if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = r2.ack_owed ∧ at' = r2.timers.ack)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } })
    (hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (rowI.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hmaskIw : (mask.val &&& conn.COLD_IW.val) = (rowI.cold_mask.val &&& conn.COLD_IW.val)) :
    RowRecords deviceMtu lwE row1 (extendLast inc (.entry (.timerExpired now.val))) := by
  let afterInc := extendLast inc (.entry (.timerExpired now.val))
  have hentries : entries afterInc.log = entries inc.log ++ [.timerExpired now.val] :=
    TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)
  have hproto : afterInc.proto = inc.proto :=
    TcpLayerTopTimersTickEcnRfc.proto_extendLast_timer inc now.val
  have hagreed : afterInc.agreed = inc.agreed := rfl
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none matched hco.four hiss huna
  have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hI_extra :
      rowI.agreed = row.agreed ∧ rowI.keep_alive_ms = row.keep_alive_ms ∧
      rowI.probes_unanswered = row.probes_unanswered ∧ rowI.challenge = row.challenge ∧
      rowI.probe_answered = row.probe_answered ∧ rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send ∧ rowI.sacked = row.sacked ∧
      rowI.now = now := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hstate : row1.state = row.state := by rw [hrow1, hr2]; exact keptIdleFields.state
  have hsend : row1.send = row.send := by rw [hrow1, hr2]; exact keptIdleFields.send
  have hcong : row1.congestion = row.congestion := by rw [hrow1, hr2]; exact keptIdleFields.congestion
  have hretrans : row1.retrans = row.retrans := by rw [hrow1, hr2]; exact keptIdleFields.retrans
  have hrtt : row1.rtt = row.rtt := by rw [hrow1, hr2]; exact keptIdleFields.rtt
  have hrecv : row1.recv = row.recv := by rw [hrow1, hr2]; exact keptIdleFields.recv
  have hends : row1.ends = row.ends := by rw [hrow1, hr2]; exact keptIdleFields.ends
  have hag : row1.agreed = row.agreed := by rw [hrow1, hr2]; exact hI_extra.1
  have hka : row1.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hr2]; exact hI_extra.2.1
  have hprobes : row1.probes_unanswered = row.probes_unanswered := by
    rw [hrow1, hr2]; exact hI_extra.2.2.1
  have hchal : row1.challenge = row.challenge := by rw [hrow1, hr2]; exact hI_extra.2.2.2.1
  have hpa : row1.probe_answered = row.probe_answered := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.1
  have hsc : row1.send_cold = row.send_cold := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.1
  have hls : row1.incarnation.last_send = row.incarnation.last_send := by
    rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.2.1
  have hsacked : row1.sacked = row.sacked := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.2.2.1
  have hnow1 : row1.now = now := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.2.2.2
  have hnow_le : row.now.val ≤ row1.now.val := by rw [hnow1]; exact hle_now
  have hece : row1.ecn.ece_owed = row.ecn.ece_owed := by
    rw [hrow1, hr2]; exact congrArg (·.ece_owed) keptIdleFields.ecn
  have hdro : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
    (old.1.handoff_sync hco.four huna).2 hnoHandoff
  have hRec1 : RowRecovery row1 afterInc := by
    refine TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [hsend, huna]))
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      old.1.resent_sync.timer_idle (fun f => hstate ▸ f) (congrArg (·.iss) hsend)
        (congrArg (·.una) hsend) (congrArg (·.max) hsend) (by rw [hsc]) (by rw [hcong])
        (Nat.le_of_eq (by rw [huna])) heo hagreed hentries (fun _ h => by cases h),
      TcpLayerTopRowRecovery.dupIdle_of_noDups (by
        rw [hagreed, hentries]; exact TcpLayerTopRowRecovery.noDups_snoc_timer _),
      TcpLayerTopRowRecovery.FastGate.of_kept_not_fast old.1.fast_gate (fun _ => hco.four)
        (by rw [hstate]) (by rw [hsend]) (by rw [hsend]) (by rw [hcong]) (by rw [hcong])
        (by rw [hag])
        (fun hl => hl.of_bit (by rw [hsc]) (by
          obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
          rw [hrow1, hr2]
          refine hmaskLim.trans ?_
          rw [hrI]))
        (by
          rw [hcong]
          exact TcpLayerTopRowRecovery.not_fast_of_idle_row old.1 old.2.1.fast_una_le hco.four
            hsynSent (congrArg UScalar.val huna)),
      TcpLayerTopRowRecovery.specRound_of_rto (t := now.val) (es := []) hagreed hentries
        (fun _ impossible => nomatch impossible),
      (by
        obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
        have hiwRow : (row1.cold_mask.val &&& conn.COLD_IW.val) =
            (row.cold_mask.val &&& conn.COLD_IW.val) := by
          rw [hrow1, hr2]
          refine hmaskIw.trans ?_
          rw [hrI]
        iw_same old.1.iw_count [hiwRow, hrow1, hr2, hrI]
          (TcpLayerTopRowRecovery.iwLogKept_append_silent hagreed hentries
            (TcpLayerTopRowIwFrames.silent_singleton (TcpLayerTopRowIwFrames.silent_timer _)))),
      TcpLayerTopRowIwFrames.ltCredit_of_idle old.1.lt_credit old.1.dup_idle (fun _ => hco.four) huna
        (by rw [hsc])
        (TcpLayerTopRowIwFrames.est_of_append_silent hagreed hentries
          (TcpLayerTopRowIwFrames.silent_singleton (TcpLayerTopRowIwFrames.silent_timer _)))
        (fun t e => t (hstate.trans e)),
      fun _ => TcpLayerTopRowRecovery.R1Row.of_idle (Nat.le_of_eq (by rw [hsend, huna]))
        (by rw [hretrans]; exact hnoHandoff)
        (by change earliestOutstanding afterInc.agreed afterInc.proto = none
            rw [hagreed, hproto]; exact heo)
        (by rw [hagreed, hentries, deferredRtoOrigin_snoc_timer]; exact hdro),
      .of_idle (Nat.le_of_eq (by rw [hsend, huna])) (by rw [hretrans]; exact hnoHandoff),
      .of_free (fun timed => by
          rw [hagreed, hentries]
          exact (old.1.hold_start.counted ⟨hco.four, hstate ▸ timed.2⟩).quiet (by simp))
        (by rw [hrow1, hr2]; rfl) fun put => by rw [hretrans, hnoHandoff] at put; cases put⟩
    · intro hf hsyn
      rw [hagreed, hentries, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_timer, heo]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdro]
      rw [hsend, hcong]
      rw [hsend] at hsyn
      exact old.1.newreno_sync (hstate ▸ hf) hsyn
    · intro _ _ _ _
      rw [hagreed, hentries, TcpLayerTopRowRecovery.limitedSent_snoc_timer]
      exact Nat.zero_le _
    · intro hf hsyn rp hrp
      rw [hagreed, hentries, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer, heo] at hrp
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
      rw [hsend, hcong]
      rw [hsend] at hsyn
      exact old.1.rto_sync (hstate ▸ hf) hsyn rp hrp
    · intro hf hidle
      rw [hagreed, hentries, deferredRtoOrigin_snoc_timer, hretrans]
      exact ⟨fun hdef => (by rw [hnoHandoff] at hdef; cases hdef),
        fun hnone => (old.1.handoff_sync (hstate ▸ hf) (hsend ▸ hidle)).2 hnone⟩
    · intro hss
      exact absurd (hstate.symm.trans hss) hco.ne_synSent
    · exact TcpLayerTopRowRecovery.karnUnsampled_of_timeout (inc := inc) (es := []) (t := now.val) (by rw [hentries, List.append_nil])
        (fun _ h => by cases h)
    · intro hf
      rw [hagreed, hentries, hrtt, TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc _ _ _ _
        (fun _ _ h => by cases h) (fun _ h => by cases h)]
      exact old.1.rto_est_sync (hstate ▸ hf)
    · intro hf t0 ht0
      rw [hls]
      have ht0' : TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) = some t0 := by
        rwa [lastTextSendAt_of_txs_eq (tr1 := entries afterInc.log) (tr2 := entries inc.log)
          (by change txs afterInc.proto = txs inc.proto; rw [hproto])] at ht0
      exact old.1.last_send_sync (hstate ▸ hf) t0 ht0'
    · exact fun _ => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_none
        (by rw [hretrans]; exact hnoHandoff)
        (by rw [hrow1, hr2])
        (by
          rw [hagreed, hentries]
          exact TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed _ now.val
            (old.1.deferred_origin hco.four).syn_prefix_sync)
        ((old.1.deferred_origin hco.four).idle_probe_far.of_send (fun _ => hco.four) hsend
          (by rw [hretrans]) (by rw [hretrans]))
    · exact TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed (by rw [hrow1, hr2])
  have hReads1 : RowReads deviceMtu row1 afterInc := by
    -- The row stays in its synchronized state: only the clauses those states leave to prove.
    refine TcpLayerTopRowReads.RowReads.of_states TcpLayerTopRowReads.syncedStates (by
      rw [hstate]
      exact TcpLayerTopRowReads.mem_syncedStates hco.ne_closed hco.ne_timeWait hco.ne_listen
        hco.ne_synReceived hco.ne_synSent) ?_
    states_rest
    case first_syn_ack =>
      -- the release keeps the state, the send sequence, `send_cold` and the protocol log
      exact TcpLayerTopRowReads.firstSynAck_of_step old.2.1.first_syn_ack hstate (by rw [hsend])
        (by rw [hsend]) (by rw [hsend]) (by rw [hsc]) (by rw [hproto])
    case closing_tw_early =>
      -- the release keeps the out-of-order runs
      have hearly : row1.early = row.early := by
        rw [hrow1, hr2]
        rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
        · rfl
        · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
      exact fun h => by
        rw [hearly]
        exact old.2.1.closing_tw_early (by rw [hstate] at h; exact h)
    case timer_resend_cursor =>
      exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout (by
        rw [hcong]; exact old.1.resent_sync.not_timeout hco.four (Nat.le_of_eq (by rw [huna])))
    case fin_past_iss =>
      exact TcpLayerTopRowReads.finPastIss_of_send old.2.1.fin_past_iss (fun f => hstate ▸ f) hsend
    case fast_una_le =>
      exact TcpLayerTopRowReads.fastUnaLe_of_same old.2.1.fast_una_le hstate hcong
        (congrArg (·.una) hsend)
    case fast_recover_lt_ru =>
      -- SND.UNA = SND.MAX: fast recovery would have SND.UNA <= recover (`fast_una_le`) and
      -- recover + 1 <= SND.MAX (`newreno_sync`), so the row is not in fast recovery
      refine TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast ?_
      intro fast
      rw [hcong] at fast
      have hft : HasFourTuple row.state := hco.four
      have hle := old.2.1.fast_una_le hft fast
      have hnr := old.1.newreno_sync hft hsynSent
      cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
      | none => have := hnr.2 he; omega
      | some e =>
        have hu := congrArg UScalar.val huna
        rcases (hnr.1 e he).2.2 with h | ⟨_, _, hnf⟩
        · omega
        · exact hnf fast
    case cwnd_le_largest =>
      exact TcpLayerTopRowReads.cwndLeLargest_of_same old.2.1.cwnd_le_largest hstate hcong
    case cwnd_floor =>
      exact TcpLayerTopRowReads.cwndFloor_of_same old.2.1.cwnd_floor hstate hcong
        (congrArg (·.una) hsend) (congrArg (·.iss) hsend) (by rw [hretrans])
    case mss_pos =>
      exact TcpLayerTopRowReads.mssPos_of_same old.2.1.mss_pos hstate hcong
    case iss_guard =>
      -- the release clears the hold and puts the reduction marker at the data end
      refine TcpLayerTopRowReads.issGuard_of_marker (by rw [hrow1, hr2]; rfl) ?_
        (fun _ _ hm _ => by have h' := congrArg UScalar.val hm; rw [hsend] at h'; omega)
      have hred : row1.ecn.reduced_until = TcpLayerTier1.eceDataEnd rowI.send := by
        rw [hrow1, hr2]; rfl
      rw [hred, hsend, keptIdleFields.send]
    case ka_off_probes =>
      exact TcpLayerTopRowReads.kaOffProbes_of_same old.2.1.ka_off_probes
        hstate hka hprobes
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_same old.2.1.ecn_off_quiet
        hstate (congrArg (·.ecn) hag) hece
    case ecn_may_mark =>
      exact TcpLayerTopRowReads.ecnMayMark_of_mono old.2.1.ecn_may_mark
        hstate (congrArg (·.ecn) hag)
        (TcpLayerTopRowReads.ecnMayMarkReady_of_same hstate (congrArg (·.iss) hsend) (congrArg (·.max) hsend))
        (fun hm => by rw [hproto]; exact hm)
    case challenge_sync =>
        rw [hagreed, hentries]
        exact TcpLayerTopRowReads.challengeSync_of_append old.2.1.challenge_sync
          hstate hnow_le hchal
    case probe_sync =>
      exact TcpLayerTopRowReads.probeSync_of_same old.2.1.probe_sync hstate
        (congrArg (·.probe_seen) hretrans) hpa
        (by unfold TcpLayerTopRowReads.effProbeAny; rw [hagreed, hproto])
    case fin_ack_owed =>
      match keptIdleFields.delayed_ack with
      | .kept (ack_owed := ha) (timer := ht) =>
        exact finAckOwed_of_tick_ack old.2.1.fin_ack_owed hstate
          (congrArg (·.fin) hrecv) (by rw [hr2]; exact ht) (by rw [hr2]; exact ha)
          hack_s (by rw [hrow1]) (by rw [hrow1])
      | .owedNow (ack_owed := ha) .. =>
        apply TcpLayerTopRowReads.finAckOwed_of_owed
        rw [hrow1]
        split at hack_s
        · exact hack_s.1
        · exact hack_s.1.trans (by rw [hr2]; exact ha)
    case syn_unseen =>
      exact TcpLayerTopRowReads.synUnseen_of_same old.2.1.syn_unseen hstate
        (congrArg (·.iss) hsend) (congrArg (·.una) hsend) (congrArg (·.probe_seen) hretrans)
    case synack_head =>
      exact TcpLayerTopRowReads.synackHead_of_log old.2.1.synack_head hstate hagreed
        hproto
    case shift_off =>
      exact TcpLayerTopRowReads.shiftOff_of_agreed old.2.1.shift_off hstate hag
    case closing_no_text =>
      exact TcpLayerTopRowReads.closingNoText_of_same old.2.1.closing_no_text
        hstate (by rw [hsend]) (by rw [hsend]) (by
          rw [hrow1, hr2]
          rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
          · rfl
          · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl)
    case synack_ack =>
      exact TcpLayerTopRowReads.synAckAck_of_step old.2.1.synack_ack hstate
        (fun h => by rw [hagreed, hproto] at h; exact h)
        (congrArg (·.max) hsend) (congrArg (·.iss) hsend)
        (fun ho => by
          rw [hrow1]
          split at hack_s
          · exact hack_s.1
          · exact hack_s.1.trans (by rw [hr2]; exact keptIdleFields.delayed_ack.owed_mono ho))
        (congrArg (·.una) hsend) (congrArg (·.first_syn_ack) hsc)
        (fun received => absurd received hco.ne_synReceived)
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hsend]; exact huna)
    case fw1_syn_cong =>
      exact TcpLayerTopRowReads.fw1SynCong_of_kept old.2.1.fw1_syn_cong hstate hcong
        (congrArg (·.send_mss) hag) (congrArg (·.prev_loss_end) hsc) (congrArg (·.una) hsend)
        (congrArg (·.iss) hsend) (by rw [hproto]) (by rw [hproto])
    case recv_fin_state =>
      exact TcpLayerTopRowReads.recvFinState_of_same old.2.1.recv_fin_state hstate
        (congrArg (·.fin) hrecv)
  have hPath1 : RowPathCong deviceMtu row1 afterInc :=
    old.2.2.1.of_same (RowPathCong.same_state hstate)
      (congrArg (·.network) hends) (congrArg (·.path_mss) hsc) (congrArg (·.mss) hcong)
      (congrArg (·.stamps) hag) (fun _ => by rw [hproto]) (sm := congrArg (·.send_mss) hag)
      (ss := fun h => by rwa [hstate] at h)
  have hSack1 : RowSackCong lwE row1 afterInc :=
    RowSackCong.of_empty (by rw [hsacked]; exact sacked_len_zero_of_una_eq_max hsackInv huna)
      (fun _ => by
        rw [hagreed, hentries]
        exact TcpLayerTopRowSack.sackedBlocks_timeout _ _ _)
      (TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [hsend]; have := congrArg UScalar.val huna; omega))
      (fun h4 => by
        rw [hsc]
        exact old.2.2.2.sack_dups_idle (by rwa [← hstate]) (by have := congrArg UScalar.val huna; omega))
      (fun _ apart => absurd (by rw [hsend]; exact huna) apart)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

/-- **`LastRecords` across a legacy ECN timer-hold release on any `IsCloseOrOpenState` row.** -/
theorem lastRecords_close_open_ecn_release {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row rowI r2 row1 : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64} {mask : U8}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (old : LastRecords deviceMtu lwE row (pre ++ [inc]))
    (hco : IsCloseOrOpenState row.state)
    (hst1 : row1.state = row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una = row.send.max)
    (hsynSent : row.send.iss.val < row.send.max.val)
    (hnoHandoff : row.retrans.first_handoff = .None)
    (hsackInv : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hr2 : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI })
    (hack_s : if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = r2.ack_owed ∧ at' = r2.timers.ack)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } })
    (hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (rowI.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hmaskIw : (mask.val &&& conn.COLD_IW.val) = (rowI.cold_mask.val &&& conn.COLD_IW.val)) :
    LastRecords deviceMtu lwE row1 (pre ++ [extendLast inc (.entry (.timerExpired now.val))]) := by
  have last : (pre ++ [inc]).getLast? = some inc := by simp
  refine LastRecords.snoc
    (rowRecords_close_open_ecn_release matched (old.last inc last) hco hiss huna hsynSent hnoHandoff
      hsackInv hle_now hk hr2 hack_s hrow1 hmaskLim hmaskIw) ?_
    (TcpLayerPathRetry.retry_ecn_release_of_rows old.retry hk hr2 hrow1)
    (expiry := .of_not_silent (fun silent => by
      have log := TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)
      have prior := silent.of_extension log rfl (TcpLayerSynExpiry.activeOpen_frame log rfl)
      have acked := (matched.snd_sync hco.four hsynSent).2.2.2.1
      have advanced : row.send.iss.val < row.send.una.val := by rwa [huna]
      have unacked : (sndState inc.agreed inc.proto).synAcked = false := prior.2.2
      simp [acked, advanced] at unacked))
  have interval := old.orphan_deadline inc last
  obtain ⟨_, _, _, _, _, _, idle⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
  exact TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_quiet
    (TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)) rfl rfl rfl hst1
    (by rw [hrow1, hr2, idle]) (by rw [hrow1, hr2, idle]) (by rw [hrow1, hr2, idle]) interval

/-- **`RowRecovery` across an RTO backoff on any non-`SYN-SENT` row** (covers both
open-window timeout where `recovery = .Timeout` and zero-window-probe timeout where
`recovery = .None`; the timer-resent record is the caller's, `resentSync_backoff`). -/
theorem rowRecovery_backoff_not_synSent {Bf Rn : Type} {row0 row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {t : Nat} {now : U64} {es : List (Entry Msg)}
    (h : RowRecovery row inc)
    (fields : TcpLayerTopTimersTickRtoShape.BackoffHostFields row0 row' now)
    (hne_ss : row'.state ≠ .SynSent)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hout : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val))
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (flightLe : row.send.max.val - row.send.una.val ≤ 1073741826)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e)
    (flight : row.send.una.val < row.send.max.val)
    (rewind : row'.send.next.val = row'.send.una.val)
    (rtoEst : TcpLayerTopRowRecovery.RtoEst row inc → TcpLayerTopRowRecovery.RtoEst row' inc')
    (lastSend : TcpLayerTopRowRecovery.LastSendLe row inc →
      TcpLayerTopRowRecovery.LastSendLe row' inc')
    (origin : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc →
      TcpLayerTopRowRecovery.DeferredOriginRowInv row' inc')
    (sinceFar : TcpLayerTopRowRecovery.UnaSinceFar row → TcpLayerTopRowRecovery.UnaSinceFar row')
    (timerStart : TcpLayerTopRowRecovery.TimerStart row inc → TcpLayerTopRowRecovery.TimerStart row' inc')
    (holdStart : TcpLayerTopRowRecovery.HoldStart row inc → TcpLayerTopRowRecovery.HoldStart row' inc')
    (flightCover : TcpLayerTopRowRecovery.FlightCover row inc →
      TcpLayerTopRowRecovery.FlightCover row' inc')
    (resent : TcpLayerTopRowRecovery.ResentSync row inc →
      TcpLayerTopRowRecovery.ResentSync row' inc')
    (fastGate : TcpLayerTopRowRecovery.FastGate row inc → TcpLayerTopRowRecovery.FastGate row' inc')
    (r1 : TcpLayerTopRowRecovery.R1Row row' inc')
    (iwCount : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc')
    (ltCredit : TcpLayerTopRowIwCount.LtCredit row inc → TcpLayerTopRowIwCount.LtCredit row' inc') :
    RowRecovery row' inc' :=
  h.of_rto fields four' hout hnxt iss una smax flightLe recover since count
    agreed log quiet flight rewind (fun hss => absurd hss hne_ss)
    rtoEst lastSend origin sinceFar timerStart holdStart flightCover resent fastGate r1 iwCount ltCredit

section UnifiedDueTick

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-! ## Section 2: Unified 7-branch due-tick `TcpTopInvPlus` producers -/

/-- A selected native deferred-RTO timer branch that updates its slot and carries `RowsInvPlus`. -/
def SelectedTickPlusReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (guard : conn.Conn Bf Rn → U64 → Prop) : Prop :=
  ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s i r → guard r s.clock →
    Tcp.tick_row_for_take mem s i s.clock = ok (closed, s') →
    TickRowOut mem laws config key cookieKey deviceMtu s l h i r s.clock closed s' ∧
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId i r → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es s.clock.val s.clock.val

end UnifiedDueTick

/-! ## Axiom checks -/

#print axioms rowRecords_close_open_calm_tick
#print axioms lastRecords_close_open_calm_tick
#print axioms rowRecords_close_open_ecn_release
#print axioms lastRecords_close_open_ecn_release
#print axioms rowRecovery_backoff_not_synSent
end TcpLayerTopCloseArriveDuePlus
