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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.RestoreRowOf
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.RowMatchesIncNoRoom
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Close.ArriveResetRecordsStep
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.EstablishedOfTimeWaitRow
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.ReopenFromTimeWaitSynWindow
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rel.Out

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusTimers
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseTwStay
open TcpLayerTopCloseArriveTwNoRoom TcpLayerTopCloseArriveReopen
open TcpLayerTopCloseArriveLastAckBurst (LastAckCloseRel)
open TcpLayerTopHandshakeConnRstStep (rstInc)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

section TwStay
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The `time_wait_stay` field of `CloseArrivalInputs` from `TcpTopInvPlus`. -/
theorem time_wait_stay_of_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∀ i row hasFin, TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      ∀ cs0 inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
        ActiveRowInc mem laws s cs0 l i row inc → TwStayRel row after clock inc rx →
          TcpLayerTopCloseArriveTimeWait.TwStayOpen row after inc rx := by
  obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
  exact time_wait_stay_of_recordsInv hRowsPlus.1 hRowsPlus.2

/-- The `time_wait_challenge` bound directly from `RecordsInv` (`RowReads.challenge_sync`). -/
theorem time_wait_challenge_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc : Inc Msg}
    (hRec : RecordsInv laws s cs) (hslot : SlotSome mem s i row)
    (htw : row.state = .TimeWait)
    (hcs : cs (slotRecordId i row) = pre ++ [inc]) :
    row.challenge.window_ms.val ≤ row.now.val ∧
    row.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key)
        inc.agreed (entries inc.log) row.challenge.window_ms.val := by
  have hlast : (cs (slotRecordId i row)).getLast? = some inc := by rw [hcs]; simp
  have hcsync := ((hRec i row hslot).last inc hlast).2.1.challenge_sync (four_of_timeWait htw)
  exact ⟨hcsync.1, hcsync.2 config.receive_bytes key⟩

/-- The `time_wait_challenge` bound directly from `TcpTopInvPlus`. -/
theorem time_wait_challenge_of_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hslot : SlotSome mem s i row) (htw : row.state = .TimeWait) :
    ∃ cs pre inc,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInvPlus mem laws config key s cs l ∧
      cs (slotRecordId i row) = pre ++ [inc] ∧
      row.challenge.window_ms.val ≤ row.now.val ∧
      row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key)
          inc.agreed (entries inc.log) row.challenge.window_ms.val := by
  obtain ⟨cs, hR, hRowsPlus, _, _⟩ := H.witness
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have connWf := (hRowsPlus.1.slot_wf i row hslot).connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, _, _⟩ := connWf h4t
  have hne : cs (slotRecordId i row) ≠ [] := fun he => by rw [he] at hlast; simp at hlast
  have hcs : cs (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++ [inc] := by
    have h1 := (List.dropLast_append_getLast hne).symm
    rw [List.getLast?_eq_some_getLast hne] at hlast
    obtain rfl := Option.some.inj hlast
    exact h1
  obtain ⟨hw, hc⟩ := time_wait_challenge_of_recordsInv (config := config) (key := key)
    hRowsPlus.2 hslot htw hcs
  exact ⟨cs, _, inc, hR, hRowsPlus, hcs, hw, hc⟩

end TwStay

section TwLeaves
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 2. TIME-WAIT leave / reset & due expiry (`TcpLayerTopCloseArriveTwLeaves`, `TwResetRel`, `Due`) -/

/-- `RecordsInv` preserved when a second-lookup listener stays in `Listen`. -/
theorem recordsInv_listener_stay {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {index : Usize} {row listener : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ index → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s index row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows index = ok (some listener))
    (hlisten : listener.state = .Listen)
    (cs'_other : ∀ n, n ≠ slotRecordId index row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hlisten]; exact id) cs'_other

/-- `TcpLayerTopCloseArrivalRoute.arrive_close_transport` at a named witness: the group
discard keeps the row table at `cs` (`arrive_transport_group_records`), and the unicast
branch is given at the witness. -/
theorem arrive_close_transport_records
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (phase : IsPhase3Arrival mem s b)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (unicast : DestinationUnicast b → ArriveOblRecords mem laws config key s cs l h now b) :
    ArriveOblRecords mem laws config key s cs l h now b :=
  TcpLayerTopCloseArrivalRoute.arrive_close_transport_cases now b rel phase unicast
    fun eff proto dg src dst net bytes input seg routed effVal hostTime arrived group inputBytes
      inputLocal pairNet below received => by
      subst routed
      exact TcpLayerTopRowsInvPlusArrive.arrive_transport_group_records now eff proto dg src dst
        net bytes input seg rel effVal hostTime arrived group inputBytes inputLocal pairNet below
        received hR hRows hNB hDue

end TwLeaves

section ClosingLastAck
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 5. CLOSING / LAST-ACK removal (`LastAck -> Closed`, reset -> `Closed`, `Closing -> TimeWait`) -/

/-! ### 5a. `LAST-ACK -> CLOSED` on the ACK of our FIN -/

/-- `LastAckCloseRel` leaves the row `Closed`, so `LastRecords` holds vacuously against any log. -/
theorem lastRecords_lastAck_closed
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64} (L : List (Inc Msg))
    (hclose : LastAckCloseRel laws config i row c' now1) :
    LastRecords lwE c' L :=
  LastRecords.of_not_four (by rw [hclose.state]; exact id)

/-- `RecordsInv` preserved when `tick_row_for_take` closes a due `CLOSING` / `LAST-ACK` row
before the second lookup (`TickRowOut ... true s'`). -/
theorem recordsInv_closing_due_closed {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hold : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now true s')
    (hclosed : ∀ r, SlotSome mem s' at_ r → r.state = .Closed)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_out_gone hold hslot out
    (fun r hr => by rw [hclosed r hr]; exact id) cs'_other

/-! ### 5c. `CLOSING -> TIME-WAIT` on the ACK of our FIN (`TwEntered` / `close_go_procOut`) -/

/-- `ReopenKept` holds automatically for `CLOSING -> TIME-WAIT` (`c'.state = .TimeWait`). -/
theorem reopenKept_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    (htw : c'.state = .TimeWait) :
    ReopenKept row c' :=
  ReopenKept.of_not_synReceived (by rw [htw]; exact conn.State.noConfusion)

/-- `RowPathCong` holds automatically for `CLOSING -> TIME-WAIT` (`RowPathCong.of_idle`). -/
theorem rowPathCong_closing_to_timeWait {c' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (htw : c'.state = .TimeWait) :
    RowPathCong c' inc' :=
  RowPathCong.of_idle (fun _ => htw)

/-- `RowSackCong` for `CLOSING -> TIME-WAIT` once our FIN is acknowledged
(`c'.send.una = c'.send.max` forces `c'.sacked.len.val = 0` via `RunsInv`; the ACK
to SND.MAX empties the SACK history, `sackedBlocks_ack_to_max`, and the reactions
after it are no arrival). -/
theorem rowSackCong_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)}
    (oldSack : RowSackCong lwE row inc) (four : HasFourTuple row.state)
    (hsacked : TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val)
    (huna_max : c'.send.una = c'.send.max)
    (hadv : row.send.una.val < row.send.max.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hreact : ∀ e ∈ es, Reaction e) :
    RowSackCong lwE c' inc' := by
  rw [huna_max] at hsacked
  refine RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (congrArg UScalar.val huna_max).symm))
    (runs_len_zero_of_eq (TcpLayerSackInv.runsInv_mono hsacked (Nat.le_succ _) (Nat.le_refl _))) (fun _ => ?_)
  have hq : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := fun e he t h => by
    rcases hreact e he with q | ⟨_, _, rfl⟩
    · exact q.2.1 t h
    · cases h
  have hr : ∀ e ∈ es, ∀ x' m', e = .received x' m' → x'.d.action ≠ .process :=
    fun e he x' m' h => by
      rcases hreact e he with q | ⟨_, _, rfl⟩
      · subst h
        rcases q.1 with h0 | ⟨_, h0⟩ <;> simp [Entry.event?] at h0
      · cases h
  rw [hag, hlog,
    show entries inc.log ++ Entry.received x m :: es = (entries inc.log ++ [Entry.received x m]) ++ es
      by simp,
    TcpLayerTopRowSack.sackedBlocks_append _ _ es hq hr]
  exact TcpLayerTopRowSackMerge.sackedBlocks_ack_to_max inc.agreed (entries inc.log) x m hadv
    (by omega) (fun blk hb => (oldSack.sack_right four blk hb).2) hu hu'
    ((TcpLayerTopRowSackMerge.sndState_nxt_snoc_rx _ _ _).symm.trans hnxt')

/-- `RowReads` across `CLOSING -> TIME-WAIT` (`TwEntered`). Note `c'.probes_unanswered = 0#u8`
follows from `heard` clearing `probes_unanswered` when `row.idle = .On`, and from
`old.ka_off_probes` when `row.idle = .Off` (`row.keep_alive_ms = seq.FAR`). -/
theorem rowReads_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : RowReads row inc)
    (hcl : row.state = .Closing)
    (htw : c'.state = .TimeWait)
    (hprobes_on_or_off : c'.probes_unanswered = 0#u8 ∨
      (row.keep_alive_ms = seq.FAR ∧ c'.probes_unanswered = row.probes_unanswered))
    (hagreed_ecn : c'.agreed.ecn = row.agreed.ecn)
    (hshift : ShiftOff row → ShiftOff c')
    (hece_off : row.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = row.ecn.ece_owed)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hnow_le : row.now.val ≤ c'.now.val)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc'.agreed
            (entries inc'.log) c'.challenge.window_ms.val))
    (hprobe_seen : c'.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c'.probe_answered = row.probe_answered ∨
      (c'.probe_answered = .Yes → c'.retrans.probe_seen = true))
    (heff_probes : effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (huna_max : c'.send.una = c'.send.max)
    (hiss : c'.send.iss = row.send.iss) (hfin : c'.send.fin = row.send.fin)
    (hsmax : c'.send.max = row.send.max)
    (hfast : FastUnaLe c') (hcwnd : CwndLeLargest c') (hfloor : CwndFloor c') (hmss : MssPos c')
    (hfrl : FastRecoverLtRu c') (hrecovery : c'.congestion.recovery ≠ .Timeout)
    (hearly : c'.early = row.early) :
    RowReads c' inc' := by
  have h4t : HasFourTuple row.state := by rw [hcl]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hcl]; exact conn.State.noConfusion
  have hprobes0 : c'.probes_unanswered = 0#u8 := by
    rcases hprobes_on_or_off with hz | ⟨hka_far, hsame⟩
    · exact hz
    · rw [hsame]; exact old.ka_off_probes h4t hka_far
  -- The row is in TIME-WAIT: only the clauses TIME-WAIT leaves to prove.
  refine RowReads.of_states [.TimeWait] (state_mem_single htw) ?_
  states_rest
  case closing_tw_early =>
    -- the ACK of our FIN keeps the runs CLOSING holds: none
    exact fun _ => by rw [hearly]; exact old.closing_tw_early (Or.inl hcl)
  case fin_past_iss =>
    exact finPastIss_of_same old.fin_past_iss (fun _ => h4t) hfin hiss hsmax
  case fast_una_le =>
    exact hfast
  case cwnd_le_largest =>
    exact hcwnd
  case cwnd_floor =>
    exact hfloor
  case mss_pos =>
    exact hmss
  case fast_recover_lt_ru =>
    exact hfrl
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprobes0
  case tw_probes_zero =>
    exact twProbesZero_of_zero hprobes0
  case ecn_off_quiet =>
    exact fun _ hoff => by
      rw [hagreed_ecn] at hoff
      rw [hece_off hoff]
      exact old.ecn_off_quiet h4t hoff
  case ecn_may_mark =>
    exact fun _ _ _ hon => by
      rw [hagreed_ecn] at hon
      exact hmay (old.ecn_may_mark h4t hnss
        (ecnMayMarkReady_of_not_synRecv (by rw [hcl]; exact conn.State.noConfusion)) hon)
  case tw_no_handoff =>
    exact twNoHandoff_of_none hhandoff
  case challenge_sync =>
      rcases hchal with hsame | hexact
      · intro _
        have hbase := challengeSync_of_append (row := row)
          (row' := { c' with incarnation.state := row.state })
          (es := .received x m :: es)
          old.challenge_sync rfl hnow_le hsame h4t
        rw [hag, hlog]
        exact hbase
      · intro _; exact hexact
  case probe_sync =>
    exact fun _ => by
      obtain ⟨hiff, hans0⟩ := old.probe_sync h4t
      refine ⟨?_, ?_⟩
      · show (c'.retrans.probe_seen = true ↔ effProbeAny inc'.agreed inc'.proto = true)
        rw [hprobe_seen, heff_probes]
        exact hiff
      · rcases hprobe_ans with hans_eq | hans_imp
        · rw [hans_eq, hprobe_seen]; exact hans0
        · exact hans_imp
  case shift_off =>
    exact hshift old.shift_off
  case rto_armed =>
    exact rtoArmed_of_una_eq_max huna_max
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout hrecovery

/-- `LastRecords` across `CLOSING -> TIME-WAIT` onto `init ++ [inc']`. -/
theorem lastRecords_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (old : LastRecords lwE row (init ++ [inc]))
    (htw : c'.state = .TimeWait)
    (hrecords : RowRecords lwE row inc → RowRecords lwE c' inc') :
    LastRecords lwE c' (init ++ [inc']) :=
  old.of_snoc (reopenKept_closing_to_timeWait htw) hrecords
    (OrphanDeadlineStep.of_state (by rw [htw]; exact conn.State.noConfusion))

/-- `RecordsInv` preserved across a single-slot `CLOSING -> TIME-WAIT` step. -/
theorem recordsInv_closing_to_timeWait {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    (hgen : c'.generation = row.generation)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : c'.state = .TimeWait)
    (hrecords : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) c' inc') :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row := recordId_of_generation hgen
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_closing_to_timeWait last htw hrecords

end ClosingLastAck

end TcpLayerTopRowsInvPlusClose

#print axioms TcpLayerTopRowsInvPlusClose.established_of_timeWait_row
#print axioms TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc
#print axioms TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_append
#print axioms TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_stay_of_plus
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_challenge_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_challenge_of_plus
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_reset
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_reset
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_listener_stay
#print axioms TcpLayerTopRowsInvPlusClose.arrive_close_transport_records
#print axioms TcpLayerTopRowsInvPlusClose.restoredRow_reads_fields
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_first_handoff
#print axioms TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_syn_window
#print axioms TcpLayerTopRowsInvPlusClose.savedEst_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowSackCong_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowPathCong_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_lastAck_closed
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_closing_due_closed
#print axioms TcpLayerTopRowsInvPlusClose.reopenKept_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowPathCong_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowSackCong_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_closing_to_timeWait
