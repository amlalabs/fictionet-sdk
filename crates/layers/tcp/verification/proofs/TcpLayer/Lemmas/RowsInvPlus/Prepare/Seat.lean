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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopRowsInvPlusPrepare: RowRecords after seating the SYN's ISS -/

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
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-! ### `offerTail`, `Tcp.offer`, & `Layer.prepare` over `TcpTopInvPlus` -/

private theorem foldl_max_ge_of_mem_local {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat) (x : α), x ∈ xs → f x ≤ xs.foldl (fun n t => max n (f t)) init
  | [], _, _, hx => (List.not_mem_nil hx).elim
  | y :: ys, init, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine Nat.le_trans (Nat.le_max_right init (f x)) ?_
      clear hx
      have hmono : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun n t => max n (f t)) a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left a (f z)) (ih _)
      exact hmono ys (max init (f x))
    · exact foldl_max_ge_of_mem_local f ys (max init (f y)) x hmem

/-- A log whose phase is `start` has no SYN of the peer. -/
theorem peerSyn_none_of_phase_start {a : Agreed} {p : List Event}
    (h : phase a p = .start) : (peerSyn p).isSome = false := by
  unfold phase at h
  by_cases hc : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    by_cases hp : (peerSyn p).isSome = true
    · rw [ite_eq_left hp] at h; cases h
    · cases hx : (peerSyn p).isSome with
      | false => rfl
      | true => exact absurd hx hp

/-- A log whose phase is SYN-RECEIVED has no FIN of ours: with the peer's SYN, our FIN
would make it synchronized (`phase`). -/
theorem ourFinSeq_none_of_phase_synReceived {a : Agreed} {p : List Event}
    (h : phase a p = .synReceived) : ourFinSeq p = none := by
  unfold phase at h
  by_cases hc : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    by_cases hp : (peerSyn p).isSome = true
    · simp only [hp, Bool.true_and, Bool.or_eq_true, not_or] at hc
      cases hf : ourFinSeq p with
      | none => rfl
      | some n => rw [hf] at hc; exact absurd rfl hc.2
    · rw [ite_eq_right hp] at h
      split at h <;> cases h

/-- A SYN-SENT or SYN-RECEIVED row with nothing sent (SND.MAX = ISS, `seat_syn_iss`'s guard)
carries no sent FIN: SYN-RECEIVED's log is in phase SYN-RECEIVED, which has no FIN of ours
(`ourFinSeq_none_of_phase_synReceived`); SYN-SENT with SND.MAX = ISS reads phase `start`
(`rowPhase`), whose log has no peer SYN and so no FIN of ours (`ourFinSeq_none_of_peerSyn_none`). -/
theorem fin_unsent_of_seat {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe) :
    ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
  have four : HasFourTuple row.state := by rcases hState with h | h <;> rw [h] <;> trivial
  intro at' sent
  have recorded := (matched.fin_sent_iff four).1 at' sent
  have hph := matched.phase_eq
  rcases hState with h | h
  · have hnlt : ¬ row.send.iss.val < row.send.max.val := by
      rw [hMaxIss]; exact Nat.lt_irrefl _
    have hstart : rowPhase row = .start := by
      simp [rowPhase, h, hnlt]
    rw [hstart] at hph
    have fin := TcpProtoSpec.SendStream.ourFinSeq_none_of_peerSyn_none events
      (peerSyn_none_of_phase_start hph)
    rw [fin] at recorded
    cases recorded
  · have hsr : rowPhase row = .synReceived := by
      simp [rowPhase, h]
    rw [hsr] at hph
    rw [ourFinSeq_none_of_phase_synReceived hph] at recorded
    cases recorded

/-- `RowReads.iss_guard` across seating the ISS. An unseated row holds no ECN
timer hold and has a window above one SMSS (`SeatReads`: the initial window of
`Congestion::new` at OPEN / `accept_syn`, lowered only by `lowered_before_data`
or an SMSS-only PMTU drop); seating keeps both, so the guard is vacuous. -/
theorem issGuard_of_seat_syn_iss {row seatedNow : conn.Conn Bf Rn} {inc : Inc Msg} {eff start chosenAt : U64}
    (seat : TcpLayerTopRowReads.SeatReads row inc) (hDue : row.isn = .Due)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (hSeatNowEq : seatedNow = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := chosenAt,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold }) :
    TcpLayerTopRowReads.IssGuard seatedNow := by
  obtain ⟨-, -, hold, -, cw⟩ := seat hState hMaxIss hDue
  subst hSeatNowEq
  exact TcpLayerTopRowReads.issGuard_of_wide hold cw

/-- A row whose SYN has not gone has nothing outstanding in its log. -/
theorem earliestOutstanding_none_of_unsent {lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (unsent : row.send.max = row.send.iss) :
    earliestOutstanding inc.agreed inc.proto = none := by
  obtain ⟨hnil, _⟩ := hrm.unsent_syn_no_syns four (congrArg UScalar.val unsent)
  simp [earliestOutstanding, TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ hnil]

/-- `RowRecords` preservation across `seat_syn_iss` (`isn = .Due ∧ (SynSent ∨ SynReceived) ∧ max = iss`). -/
theorem seat_syn_iss_rowRecords {row seatedNow : conn.Conn Bf Rn} {inc : Inc Msg}
    {eff start micros : U64}
    (hr0 : RowRecords deviceMtu (runsLaw laws) row inc)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (hUnaIss : row.send.una = row.send.iss) (board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (hNoHandoff : row.retrans.first_handoff = .None) (hDue : row.isn = .Due)
    (hNowLe : row.now.val ≤ eff.val)
    (hSeatNowEq : seatedNow = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := TcpEffect.isnTime eff micros,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold })
    (hFin : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at')
    (hFlight : earliestOutstanding inc.agreed inc.proto = none) :
    RowRecords deviceMtu (runsLaw laws) seatedNow inc := by
  obtain ⟨hrec0, hrd0, hpath0, hsack0⟩ := hr0
  have four0 : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have huna_max0 : row.send.una = row.send.max := hUnaIss.trans hMaxIss.symm
  have hsc_lim : seatedNow.send_cold.limited_sent = row.send_cold.limited_sent := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_pm : seatedNow.send_cold.path_mss = row.send_cold.path_mss := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_rx : seatedNow.send_cold.rxt = row.send_cold.rxt := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_cr : seatedNow.send_cold.crossing = row.send_cold.crossing := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_tb : seatedNow.send_cold.ts_bytes = row.send_cold.ts_bytes := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_ta : seatedNow.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_pl : seatedNow.send_cold.prev_loss_end = row.send_cold.prev_loss_end := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [hSeatNowEq]))
      { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle (Nat.le_of_eq (by rw [hSeatNowEq]))
          (by rw [hSeatNowEq]; exact hNoHandoff) hFlight
          ((hrec0.handoff_sync four0 huna_max0).2 hNoHandoff)
        iw_count := fun _ _ e d r _ => by
          have ntw0 : row.state ≠ .TimeWait := by rcases hState with h | h <;> rw [h] <;> nofun
          have u := (hrec0.iw_count four0 ntw0 e d r
            (Or.inr (by unfold textStart; rw [hMaxIss, hUnaIss]; omega))).2.1
          rw [hUnaIss] at u; omega
        lt_credit := TcpLayerTopRowIwCount.LtCredit.of_same hrec0.lt_credit (fun _ => four0)
          (by rw [hSeatNowEq]; dsimp only; split <;> rfl) (TcpLayerTopRowIwCount.LtLogKept.rfl inc)
          (by rw [hSeatNowEq]; exact id)
        newreno_sync := fun _ hlt => by
          rw [hSeatNowEq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
        limited_sync := fun _ he hl hd => by
          rw [hsc_lim]; exact hrec0.limited_sync four0 he hl hd
        rto_sync := fun _ hlt => by
          rw [hSeatNowEq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
        handoff_sync := fun _ _ => by
          rw [hSeatNowEq]; dsimp only
          rw [hNoHandoff]
          exact ⟨(fun hd => nomatch hd), fun _ => (hrec0.handoff_sync four0 huna_max0).2 hNoHandoff⟩
        syn_resent_timeout := fun hss => by
          rw [hSeatNowEq] at hss ⊢; exact hrec0.syn_resent_timeout hss
        karn_unsampled := fun _ off i s n his hck hss hso hlen hne => by
          rw [hSeatNowEq] at off
          obtain ⟨act, -⟩ := hrec0.karn_unsampled four0 off i s n his hck hss hso hlen hne
          refine ⟨by rw [hSeatNowEq]; exact act, fun y hy1 hy2 => ?_⟩
          rw [hSeatNowEq] at hy1 hy2
          dsimp only at hy1 hy2
          omega
        rto_est_sync := fun _ => by
          rw [hSeatNowEq]; exact hrec0.rto_est_sync four0
        last_send_sync := fun _ => by
          rw [hSeatNowEq]; exact hrec0.last_send_sync four0
        deferred_origin := fun _ => by
          have old := hrec0.deferred_origin four0
          subst hSeatNowEq
          exact
            { unheld_deferred := fun h1 h2 h3 _ h5 h6 =>
                old.unheld_deferred h1 h2 h3 huna_max0 h5 h6
              flight_no_handoff := fun _ => hNoHandoff
              non_live_no_handoff := fun _ => hNoHandoff
              fin_acked_no_handoff := fun _ => hNoHandoff
              syn_prefix_sync := old.syn_prefix_sync
              idle_probe_sync := fun _ _ held => nomatch held.symm.trans hNoHandoff
              idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_far
                (old.idle_probe_far four0 huna_max0 hUnaIss) }
        timer_start := .of_idle (by rw [hSeatNowEq]) (by rw [hSeatNowEq]; exact hNoHandoff)
        hold_start := .of_free (fun _ => hrec0.hold_start.counted
            ⟨four0, by rcases hState with h | h <;> rw [h] <;> nofun⟩)
          (by rw [hSeatNowEq]; exact (hrd0.seat_reads hState hMaxIss hDue).2.2.1)
          (by rw [hSeatNowEq]; exact fun put => nomatch hNoHandoff.symm.trans put)
        una_since_far := fun _ hcase _ => by
          rcases hcase with hlt | hd
          · rw [hSeatNowEq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
          · rw [hSeatNowEq] at hd; dsimp only at hd; rw [hNoHandoff] at hd; cases hd
        fast_gate := TcpLayerTopRowRecovery.FastGate.of_not_fast
          (fun _ hne => (hne (by rw [hSeatNowEq])).elim)
          (fun _ hs ho => by
            have hst' : seatedNow.state = row.state := by rw [hSeatNowEq]
            have hag' : seatedNow.agreed = row.agreed := by rw [hSeatNowEq]
            have hrep' : seatedNow.congestion.repair = row.congestion.repair := by rw [hSeatNowEq]
            rw [hrep']
            exact (hrec0.fast_gate four0).2.1 (by rw [← hst']; exact hs) (by rw [← hag']; exact ho))
          (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_kept (hrec0.fast_gate four0).2.2.1
            (by rw [hSeatNowEq]; dsimp only; split <;> rfl) (by rw [hSeatNowEq]))
          (by
            have hrv : seatedNow.congestion.recovery = row.congestion.recovery := by rw [hSeatNowEq]
            rw [hrv]
            rcases hState with hs | hs
            · exact fun f => (hrd0.syn_sent hs).not_fast f
            · exact fun f => (hrd0.syn_recv_fresh hs).not_fast f)
        dup_idle := fun _ _ => hrec0.dup_idle four0 huna_max0
        spec_round := by
          intro _ _ _ fast
          have kept : seatedNow.congestion.recovery = row.congestion.recovery := by rw [hSeatNowEq]
          rw [kept] at fast
          rcases hState with state | state
          · exact ((hrd0.syn_sent state).not_fast fast).elim
          · exact ((hrd0.syn_recv_fresh state).not_fast fast).elim
        resent_sync := hrec0.resent_sync.seat four0 hMaxIss huna_max0 (by rw [hSeatNowEq])
          (by rw [hSeatNowEq]; dsimp only; split <;> rfl) (by rw [hSeatNowEq]) }
  · -- `RowReads seatedNow inc`
    -- seating moves ISS, SND.UNA/NXT/MAX/WL2, `recover` and the ISN state; the row stays in SYN-SENT or SYN-RECEIVED
    refine TcpLayerTopRowReads.RowReads.frame hrd0
      ([.sendIss, .sendUna, .sendNext, .sendMax, .congestion] ++ TcpLayerTopRowReads.unreadParts)
      (by
        subst hSeatNowEq
        intro p hp
        cases p <;> first
          | exact False.elim (hp (by decide))
          | exact hNowLe
          | exact rfl
          | exact ⟨rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl⟩
          | (cases row.incarnation.send_cold.urgent_active <;>
              simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]))
      [.isn, .isnChosenAt]
      (by
        subst hSeatNowEq
        intro p hp
        cases p <;> first
          | exact False.elim (hp (by decide))
          | exact rfl
          | (simp only [TcpLayerTopRowReads.XPart.Same]; split <;> first | rfl | exact ⟨rfl, rfl⟩))
      TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
      [.SynSent, .SynReceived] (by rw [hSeatNowEq]; rcases hState with h | h <;> simp [h]) ?_
    reads_rest
    case first_syn_ack =>
      -- seating leaves SND.MAX at the new ISS (nothing has gone), and keeps the state,
      -- `first_syn_ack` and the log
      intro four
      have hmax : seatedNow.send.max = seatedNow.send.iss := by rw [hSeatNowEq]
      have hst : seatedNow.state = row.state := by rw [hSeatNowEq]
      have hfsa : seatedNow.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by
        rw [hSeatNowEq]; dsimp only; split <;> rfl
      refine ⟨fun _ _ hlt => absurd hlt (by rw [hmax]; exact Nat.lt_irrefl _), fun ho => ?_⟩
      obtain ⟨h1, h2⟩ := (hrd0.first_syn_ack (by rw [← hst]; exact four)).2
        (by rw [← hfsa]; exact ho)
      exact ⟨by rw [hst]; exact h1, fun sus _ => h2 (by rw [← hst]; exact sus) hUnaIss⟩
    case iss_guard =>
      exact issGuard_of_seat_syn_iss hrd0.seat_reads hDue hState hMaxIss hSeatNowEq
    case ecn_may_mark =>
      exact fun _ notSynSent ready _ => by
        have state : seatedNow.state = .SynSent ∨ seatedNow.state = .SynReceived := by
          rw [hSeatNowEq]
          exact hState
        rcases state with synSent | synRecv
        · exact (notSynSent synSent).elim
        · have sent := ready synRecv
          rw [hSeatNowEq] at sent
          exact (Nat.lt_irrefl _ sent).elim
    case syn_sent =>
      exact fun hss => by
        have hss0 : row.state = .SynSent := by rw [hSeatNowEq] at hss; exact hss
        have sf0 := hrd0.syn_sent hss0
        exact
          { ack_far := by rw [hSeatNowEq]; exact sf0.ack_far
            unacked_zero := by rw [hSeatNowEq]; exact sf0.unacked_zero
            urgent_clear := by rw [hSeatNowEq]; exact sf0.urgent_clear
            no_kept_fin := by rw [hSeatNowEq]; exact sf0.no_kept_fin
            no_owed := sf0.no_owed
            ts_bytes_zero := by rw [hsc_tb]; exact sf0.ts_bytes_zero
            ts_bytes_at_le := by rw [hsc_ta, hSeatNowEq]; exact le_trans sf0.ts_bytes_at_le hNowLe
            prev_loss_zero := by rw [hsc_pl]; exact sf0.prev_loss_zero
            ece_clear := by rw [hSeatNowEq]; exact sf0.ece_clear
            hold_clear := by rw [hSeatNowEq]; exact sf0.hold_clear
            early_far := by rw [hSeatNowEq]; exact sf0.early_far
            bytes_zero := sf0.bytes_zero
            stamps_off := by rw [hSeatNowEq]; exact sf0.stamps_off
            probe_far := by rw [hSeatNowEq]; exact sf0.probe_far
            our_syn := fun ours hfind => by
              exfalso
              have hfold := (sf0.our_syn ours hfind).2
              rw [hMaxIss, Nat.sub_self] at hfold
              have hmem : ours ∈ txs inc.proto := List.mem_of_find?_eq_some hfind
              have hisInit : ours.seg.isInitialSyn = true :=
                List.find?_some (p := fun x : Tx => x.seg.isInitialSyn) hfind
              have hsyn : ours.seg.isSyn = true := by
                unfold Segment.isInitialSyn at hisInit
                unfold Segment.isSyn
                simp only [Bool.and_eq_true] at hisInit
                exact hisInit.1
              have hfmem : ours ∈ (txs inc.proto).filter
                  (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq) :=
                List.mem_filter.mpr ⟨hmem, by simp [hsyn]⟩
              have hge := foldl_max_ge_of_mem_local (fun t : Tx => t.seg.segLen) _ 0 ours hfmem
              have hpos : 1 ≤ ours.seg.segLen := by
                have hs : ours.seg.header.flags.syn = true := by
                  unfold Segment.isSyn at hsyn; simpa using hsyn
                unfold Segment.segLen
                simp only [hs, ↓reduceIte]
                omega
              omega
            ecn_off := by rw [hSeatNowEq]; exact sf0.ecn_off
            active := by rw [hSeatNowEq]; exact sf0.active
            recover_iss := by rw [hSeatNowEq]
            handoff_sent := fun flight => by
              rw [hSeatNowEq] at flight
              exact (Nat.lt_irrefl _ flight).elim
            not_fast := by rw [hSeatNowEq]; exact sf0.not_fast
            unsent_ts_offer := fun _ => by
              have hsc_offer : seatedNow.send_cold.active_ts_offer = row.send_cold.active_ts_offer := by
                rw [hSeatNowEq]; dsimp only; split <;> rfl
              exact hsc_offer.trans (sf0.unsent_ts_offer hMaxIss)
            limited_credit_zero := by rw [hSeatNowEq]; dsimp only; split <;> exact sf0.limited_credit_zero
            rewound_timeout := fun flight => by
              rw [hSeatNowEq] at flight
              exact (Nat.lt_irrefl _ flight).elim }
    case unsent_wnd =>
      exact fun hsr _ => by
        rw [hSeatNowEq] at hsr ⊢; exact hrd0.unsent_wnd hsr hMaxIss
    case unsent_crossing =>
      exact fun hsr _ => by
        rw [hSeatNowEq] at hsr; change seatedNow.send_cold.crossing ≠ .Awaited
        rw [hsc_cr]; exact hrd0.unsent_crossing hsr hMaxIss
    case awaited_syns =>
      exact fun hsr _ hc => by
        rw [hSeatNowEq] at hsr
        change seatedNow.send_cold.crossing = .Awaited at hc
        rw [hsc_cr] at hc
        exact absurd hc (hrd0.unsent_crossing hsr hMaxIss)
    case synrecv_max =>
      exact TcpLayerTopRowReads.synRecvMaxLe_of_le
        (by rw [hSeatNowEq]; dsimp only; omega)
    case syn_unseen =>
      exact fun notTw four _ => by
        rw [hSeatNowEq] at notTw four ⊢
        exact hrd0.syn_unseen notTw four hUnaIss
    case synack_ack =>
      exact TcpLayerTopRowReads.synAckAck_of_max (by rw [hSeatNowEq])
    case isn_chosen =>
      exact hrd0.isn_chosen.of_seat hState hMaxIss (by rw [hSeatNowEq]) hNowLe (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
    case seat_reads =>
      exact fun _ _ due => by rw [hSeatNowEq] at due; cases due
    case isn_due_passive =>
      exact fun _ _ due => by rw [hSeatNowEq] at due; cases due
    case syn_recv_fresh =>
      exact TcpLayerTopRowReads.synRecvFresh_of_same hrd0.syn_recv_fresh
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        hsc_pl (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (fun _ _ => by rw [hSeatNowEq])
    case timer_resend_cursor =>
      have nt := hrec0.resent_sync.not_timeout four0 (Nat.le_of_eq (by rw [huna_max0]))
      exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout (by rw [hSeatNowEq]; exact nt)
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hSeatNowEq])
      -- a row whose SYN has not gone (SND.MAX = ISS) has sent no SYN,ACK
    case syn_recv_lost =>
      exact fun hsr => by
        have hsr0 : row.state = .SynReceived := by rw [hSeatNowEq] at hsr; exact hsr
        have h0 := hrd0.syn_recv_lost hsr0
        have noSynAck : (ourSyns inc.proto).any (·.isSynAck) = false := by
          cases ha : (ourSyns inc.proto).any (·.isSynAck)
          · rfl
          · have hlt := h0.1 ha
            rw [hMaxIss] at hlt
            exact absurd hlt (Nat.lt_irrefl _)
        refine ⟨fun ha => (by rw [noSynAck] at ha; cases ha), fun hl => ?_⟩
        rw [hSeatNowEq]
        exact h0.2 hl
    case fast_recover_lt_ru =>
        rw [hSeatNowEq]
        refine TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast ?_
        show row.congestion.recovery ≠ .Fast
        rcases hState with h | h
        · exact (hrd0.syn_sent h).not_fast
        · exact (hrd0.syn_recv_fresh h).not_fast
    case fast_una_le =>
        rw [hSeatNowEq]
        exact TcpLayerTopRowReads.fastUnaLe_of_le (Nat.le_of_eq rfl)
    case cwnd_le_largest =>
        rw [hSeatNowEq]
        exact TcpLayerTopRowReads.cwndLeLargest_of_kept hrd0.cwnd_le_largest rfl rfl rfl
    case cwnd_floor =>
      -- seating keeps the congestion window, ssthresh and SMSS, and the row is not in fast recovery
      intro _
      obtain ⟨ss0, cw0⟩ := hrd0.cwnd_floor four0
      rw [hSeatNowEq]
      have nf : row.congestion.recovery ≠ .Fast := by
        rcases hState with h | h
        · exact (hrd0.syn_sent h).not_fast
        · exact (hrd0.syn_recv_fresh h).not_fast
      exact ⟨ss0, fun _ => cw0 nf⟩
    case mss_pos =>
        -- seating keeps SMSS
        intro _
        have four0 : HasFourTuple row.state := by rcases hState with h | h <;> rw [h] <;> trivial
        rw [hSeatNowEq]
        exact hrd0.mss_pos four0
    case syn_sent_timeout =>
        -- seating keeps cwnd, SMSS and the recovery; the old row was at SND.UNA = ISS
        intro st hr _
        have st0 : row.state = .SynSent := by rw [hSeatNowEq] at st; exact st
        have hr0 : row.congestion.recovery = .Timeout := by rw [hSeatNowEq] at hr; exact hr
        rw [hSeatNowEq]
        exact hrd0.syn_sent_timeout st0 hr0 hUnaIss
    case fin_past_iss =>
        exact TcpLayerTopRowReads.finPastIss_of_not_sent (fun at' h => hFin at' (by rw [hSeatNowEq] at h; exact h))
  · exact hpath0.of_same (fun _ t => ⟨four0, by rw [hSeatNowEq] at t; exact t⟩) (by rw [hSeatNowEq])
      hsc_pm (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (fun _ => rfl) (sm := by rw [hSeatNowEq]) (ss := fun h => by rw [hSeatNowEq] at h; exact h)
  · have empty := TcpLayerSackInv.sacked_len_zero_of_una_eq_max board huna_max0
    have live : row.state ≠ .TimeWait := by rcases hState with h | h <;> rw [h] <;> nofun
    exact
      .of_empty (by subst hSeatNowEq; exact empty)
        (fun _ => by subst hSeatNowEq; exact hsack0.report_nil four0 live (by rw [huna_max0]) empty)
        (TcpLayerTopRowSack.FirstOwed.of_none_out (by subst hSeatNowEq; exact Nat.le_refl _))
        (fun _ => by
          subst hSeatNowEq
          show (if row.incarnation.send_cold.urgent_active = true then _ else row.incarnation.send_cold).sack_dups = 0#u8
          split <;> exact hsack0.sack_dups_idle four0 (Nat.le_of_eq (congrArg UScalar.val huna_max0.symm)))
        (fun _ => .of_zero (hsc_rx.trans ((hsack0.cursor four0).unsent hState hMaxIss)))

end RowTickOfferAndPreparePlus

#print axioms seat_syn_iss_rowRecords

end TcpLayerTopRowsInvPlusPrepare
