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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.PendingFin
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.KeptFinOff
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopDataGeneralGo: the ACK deadline armed on the slice and at the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section SliceArm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec

open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)

open TcpLayerSackInv (boardOf RunsInv)

open TcpLayerTopDataRunsMem (inBoard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The delayed ACK on the slice's run (RFC 9293 section 3.8.6.3, RFC 5681
section 4.2): for the row `c'` it leaves from `c`, an ACK `c` owed is owed
and flagged in `owes`; the delayed-ACK timer is `c`'s or, when `c`'s was not
running, newly armed at `now + ack_delay_ms`; a running timer still has an
unacknowledged segment; and when RCV.NXT moved, an ACK is owed and flagged,
or the timer was newly armed. `arrive_ack_with` leaves the delayed-ACK timer
as it was (`arrive_ack_with_sync_total_persist_spec`). -/
theorem go_slice_arm (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.state = c2.state ∧
    (c'.ack_owed = true → c'.owes = true) ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  have hA : isAcc = rxInWin c arv.segment := hAcc L W isAcc hL hW hacc
  obtain ⟨hkeep, -, -, -, -, -, h52⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, -, hackk, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hack_timer : c2.timers.ack = c.timers.ack :=
    hackk (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh) (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have h2recv := inRangeFacts.recv_kept
  have h2delay := inRangeFacts.ack_delay_kept
  have hfa := inRangeFacts.fin_transition
  have h2ack : c2.ack_owed = c.ack_owed :=
    (TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack) hest hfa).ack_owed
  -- `heard`, `note_timestamp` and the ECN steps keep the delayed-ACK bookkeeping.
  obtain ⟨c3', hc3', hc3eq, -, h3ack, -, -⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.ack_owed = c2.ack_owed ∧ c3.ack_delay_ms = c2.ack_delay_ms := by
    rw [hc3eq]; exact ⟨rfl, rfl⟩
  have h43 : c4.ack_owed = c3.ack_owed ∧ c4.ack_delay_ms = c3.ack_delay_ms ∧
      c4.timers = c3.timers := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by
            change c3.recv.next.val < seq.LIMIT.val
            have receive : c3.recv = c.recv := by rw [hc3eq]; exact h2recv
            rw [receive]; exact env.next_lim)
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl⟩
  have h54 : c5.ack_owed = c4.ack_owed ∧ c5.ack_delay_ms = c4.ack_delay_ms ∧
      c5.timers = c4.timers := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨hoff, h54e⟩
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl⟩
    · rw [h54e]
      exact ⟨rfl, rfl, rfl⟩
  have e5ack : c5.ack_owed = c.ack_owed := by rw [h54.1, h43.1, h3.1, h2ack]
  have e5delay : c5.ack_delay_ms = c.ack_delay_ms := by rw [h54.2.1, h43.2.1, h3.2, h2delay]
  have e5timer : c5.timers.ack = c.timers.ack := by rw [h54.2.2, h43.2.2, h3ack, hack_timer]
  have e5unack : c5.recv.unacknowledged = c.recv.unacknowledged := by rw [h5recv]
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hU5 : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val := by
    rw [e5timer, e5unack]; exact hm.ack_timer_unacked hft hnss
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hrunsMin := hruns
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  obtain ⟨h6st, a3, a4, a5, a6⟩ : c6.state = c5.state ∧
      (c5.ack_owed = true → c6.ack_owed = true) ∧
      (c6.timers.ack = c5.timers.ack ∨
        (c5.timers.ack = seq.FAR ∧ c6.timers.ack ≠ seq.FAR ∧
          c6.timers.ack.val = min (c5.now.val + c5.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
      (c6.timers.ack ≠ seq.FAR → 0 < c6.recv.unacknowledged.val) ∧
      (c6.recv.next ≠ c5.recv.next → c6.ack_owed = true ∨ c6.timers.ack ≠ c5.timers.ack) := by
    by_cases hkf : TcpLayerArrive.KeptFin c ∧ (Flags.ofNat sg.flags.val).fin = true
    · -- a FIN the run leaves untaken on a row keeping one: the row is the FIN-free run's
      -- (`arrive_text_kept_untaken_twin`)
      obtain ⟨kept, hff⟩ := hkf
      have hu : c6.recv.fin = false := by
        rcases hfin with h | h
        · rw [hfl, hff] at h; cases h
        · rw [← go_tail_recv htail htailZ]; exact h.1
      have hoffS : sg.text.val = 0 ∨ c5.recv.next.val < TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≤ c5.recv.next.val := by
        rw [h5recv]
        rcases hfin with h | ⟨-, h | h⟩
        · rw [hfl, hff] at h; cases h
        · exact absurd kept h
        · rw [← hseg.seq_toNat, hseg.text]; exact h
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      obtain ⟨c0, h0, post0, -, -, -, hao, st0, tm0, rc0, -⟩ :=
        TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_untaken_twin lwB lwE c5 c6 sg bytes
          (h5st.takesText hest) (by rw [h5recv]; exact hrfin)
          hff hsyn' ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes
          (Nat.lt_of_le_of_lt hseg.text_le (by omega)) keptC5 hoffS hc6 hu
      have post := post0
      dsimp only [ArriveTextOpenPost] at post
      obtain ⟨heq, -⟩ := post
      have h0st : c0.state = c5.state := by rw [heq]
      obtain ⟨-, -, b3, b4, b5, b6⟩ := arrive_text_arm iR iM eR eM (h5st.takesText hest)
        (Or.inr ⟨by rw [h5recv]; exact hrfin, by rw [h5recv]; exact Nat.le_of_lt hedge⟩)
        (TcpLayerTopCloseArriveFinTake.finFree_fin sg) hU5 h0 h0st
      refine ⟨st0.trans h0st, fun h => hao (b3 h), ?_, ?_, ?_⟩
      · rw [tm0]; exact b4
      · rw [tm0, rc0]; exact b5
      · intro hn
        rcases b6 (by rw [← rc0]; exact hn) with e | e
        · exact Or.inl (hao e)
        · exact Or.inr (by rw [tm0]; exact e)
    have hfinK : TcpLayerArrive.KeptFin c → (Flags.ofNat sg.flags.val).fin = false :=
      fun k => Bool.eq_false_iff.mpr (fun h => hkf ⟨k, h⟩)
    have hfinK0 : TcpLayerArrive.KeptFin c → (sg.flags &&& arrive.FIN) = 0#u8 :=
      fun k => and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (hfinK k)
    rcases hgeometry with hnoKept | ⟨kept, position, textPosition, liftedStart, textStart,
      inOrder, hasText, cap⟩ | third | fourth
    · have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
        change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val)
        rw [h5recv, stageFin]
        exact hnoKept
      by_cases hff : (Flags.ofNat sg.flags.val).fin = true
      · -- a FIN the run leaves untaken: the row is the FIN-free run's (`arrive_text_untaken_twin`)
        have hu : c6.recv.fin = false := by
          rcases hfin with h | h
          · rw [hfl, hff] at h; cases h
          · rw [← go_tail_recv htail htailZ]; exact h.1
        obtain ⟨c0, h0, post0, -, -, hao, st0, tm0, rc0, -⟩ := arrive_text_untaken_twin lwB lwE
          (h5st.takesText hest) (by rw [h5recv]; exact hrfin)
          ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hsyn0 hbytes
          (Nat.lt_of_le_of_lt hseg.text_le (by omega)) noKept hff hc6 hu
        have post := post0
        dsimp only [ArriveTextOpenPost] at post
        obtain ⟨heq, -⟩ := post
        have h0st : c0.state = c5.state := by rw [heq]
        obtain ⟨-, -, b3, b4, b5, b6⟩ := arrive_text_arm iR iM eR eM (h5st.takesText hest)
          (Or.inl noKept) (TcpLayerTopCloseArriveFinTake.finFree_fin sg) hU5 h0 h0st
        refine ⟨st0.trans h0st, fun h => hao (b3 h), ?_, ?_, ?_⟩
        · rw [tm0]; exact b4
        · rw [tm0, rc0]; exact b5
        · intro hn
          rcases b6 (by rw [← rc0]; exact hn) with e | e
          · exact Or.inl (hao e)
          · exact Or.inr (by rw [tm0]; exact e)
      have hff' : (Flags.ofNat sg.flags.val).fin = false := by simpa using hff
      have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
        and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hff'
      obtain ⟨c6', hc6', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
        (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom)
        (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
        (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
      rw [hc6] at hc6'
      obtain rfl := TcpLayerArrive.ok_inj hc6'
      dsimp only [ArriveTextOpenPost] at hpost
      obtain ⟨heq, -⟩ := hpost
      have h6st : c6.state = c5.state := by rw [heq]
      obtain ⟨-, -, a3, a4, a5, a6⟩ := arrive_text_arm iR iM eR eM (h5st.takesText hest) (Or.inl noKept) hff' hU5 hc6 h6st
      exact ⟨h6st, a3, a4, a5, a6⟩
    · -- A retained FIN and in-order text that stops before the FIN's run: the row stays
      -- ESTABLISHED (`arrive_text_inorder_keeps_pending_fin`), so the held runs do not join the FIN.
      have hfin' := hfinK kept
      have hfin0 := hfinK0 kept
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      have stops : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE
          c5 sg textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
        rw [h5recv, stageRing, stageRuns, stageFin]
        exact cap
      have mask := (go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1
      obtain ⟨-, -, -, -, -, -, h6st, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
          (h5st.takesText hest) mask (by rw [stageRing]; exact hwf)
          (by rw [stageRuns, h5recv, stageRing]; exact hrunsMin)
          (by rw [h5recv]; exact hrfin) keptC5 (by rw [h5recv]; exact hedge)
          (by rw [h5recv]; exact liftedStart) textStart (by rw [h5recv]; exact inOrder)
          (by rw [h5recv]; exact hasText) hfin0 hbytes hc6 (Or.inr stops)
      obtain ⟨-, -, a3, a4, a5, a6⟩ := arrive_text_arm iR iM eR eM (h5st.takesText hest)
        (Or.inr ⟨by rw [h5recv]; exact hrfin, by rw [h5recv]; exact Nat.le_of_lt hedge⟩)
        hfin' hU5 hc6 h6st
      exact ⟨h6st, a3, a4, a5, a6⟩
    · obtain ⟨-, shape, -, -⟩ := kept_fin_empty_text lwB h5recv (h5st.takesText hest) hle hedge
        hsyn0 (hfinK0 third.1) (by rw [stageRing]; exact hwf) hrfin third hc6
      have st6 : c6.state = c5.state := by rw [shape]
      have ack6 : c6.ack_owed = c5.ack_owed := by rw [shape]
      have tack6 : c6.timers.ack = c5.timers.ack := by rw [shape]
      have unack6 : c6.recv.unacknowledged = c5.recv.unacknowledged := by rw [shape]
      have next6 : c6.recv.next = c5.recv.next := by rw [shape]
      exact ⟨st6, fun h => by rw [ack6]; exact h, Or.inl tack6,
        fun h => by rw [unack6]; exact hU5 (by rw [← tack6]; exact h), fun h => absurd next6 h⟩
    · -- A retained FIN and text off RCV.NXT: the row stays in its state.
      obtain ⟨kept, -, off⟩ := fourth
      have hfin' := hfinK kept
      have hfin0 := hfinK0 kept
      obtain ⟨c6', hc6', hpost, -, -⟩ := TcpLayerTopDataProcText.arrive_text_open_bytes_marker lwB lwE
        c5 sg bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom)
        (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
        (by rw [stageRuns, h5recv]; exact hnot) hbytes (Or.inr (by rw [h5recv]; exact off))
      rw [hc6] at hc6'
      obtain rfl := TcpLayerArrive.ok_inj hc6'
      dsimp only [ArriveTextOpenPost] at hpost
      obtain ⟨heq, -⟩ := hpost
      have h6st : c6.state = c5.state := by rw [heq]
      obtain ⟨-, -, a3, a4, a5, a6⟩ := arrive_text_arm iR iM eR eM (h5st.takesText hest)
        (Or.inr ⟨by rw [h5recv]; exact hrfin, by rw [h5recv]; exact Nat.le_of_lt hedge⟩)
        hfin' hU5 hc6 h6st
      exact ⟨h6st, a3, a4, a5, a6⟩
  obtain ⟨ao, at_, ow, rfl, howes, hao⟩ : ∃ ao at_ ow, c' = { c6 with
      incarnation.ack_owed := ao, incarnation.recv_cold.invalid_ack_at := at_, owes := ow } ∧
      (ao = true → ow = true) ∧ (c6.ack_owed = true → ao = true) := by
    have hcl6 : c6.state ≠ .Closed := by rcases (h5st.trans_eq h6st).takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · obtain ⟨row, kept, -, owes⟩ := (htailZ (hA.trans hin)).2.1 hcl6
      exact ⟨_, _, _, row, owes, fun h => (kept h).1⟩
    · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
      exact ⟨c6.ack_owed, _, c6.owes || tailOwes c6 u, hc', fun ha => by simp [tailOwes, ha], id⟩
  refine ⟨h6st.trans h52, howes, fun hh => hao (a3 (by rw [e5ack]; exact hh)), ?_, a5, ?_⟩
  · rcases a4 with e | ⟨e1, e2, e3⟩
    · exact Or.inl (e.trans e5timer)
    · exact Or.inr ⟨by rw [← e5timer]; exact e1, e2, by rw [e3, h5now, e5delay]⟩
  · intro hn
    rcases a6 (by rw [h5recv]; exact hn) with e | e
    · exact Or.inl (hao e)
    · exact Or.inr (by rw [← e5timer]; exact e)

/-- Outside the window (the zero-window allowance) the run leaves an ACK owed and `owes`
raised, unless the pacing withholds the reply (`go_reply_open`; the text stage keeps the
state, `go_text_stage`). -/
theorem go_slice_untaken_owed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hout : rxInWin c arv.segment = false)
    (unpaced : TcpLayerGoReply.goReplyPaced c arv.segment = false) :
    c'.ack_owed = true ∧ c'.owes = true := by
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  have hA : isAcc = false := (hAcc L W isAcc hL hW hacc).trans hout
  obtain ⟨hkeep, -, -, -, -, mask, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  obtain ⟨heq, -⟩ := go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing
    stageRuns stageFin mask hwf hruns hroom hle hedge hrfin
    (and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn')
    (fin0_any hseg hfin (go_tail_recv htail htailZ)) hbytes hgeometry hc6
  have hcl6 : c6.state ≠ .Closed := by
    have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
    exact (h6st.takesText hest).ne_closed
  have hls6 : c6.state ≠ .Listen := by
    have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
    rcases h6st.takesText hest with e | e | e <;> rw [e] <;> nofun
  obtain ⟨_, _, _, row⟩ := go_tail_any_row htail htailZ hcl6
  have state : c'.state = c6.state := by rw [row]
  exact (TcpLayerGoReplyOpen.go_reply_open lwB lwE env hseg hverd hrst hsyn hack hgo hrun
    (by rw [state]; exact hcl6) (by rw [state]; exact hls6)).2.1 hout unpaced

#print axioms go_slice_untaken_owed

end SliceArm

section SliceArmHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerTopDataGeneralProcEvs

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

variable {M Bf Rn Rw Ow : Type}

/-- The ACK clauses of `ProcRowOk` for the processed row of the slice: the
delayed-ACK deadline of every received segment that needs an ACK
(`ack_deadline_armed`, RFC 9293 section 3.8.6.3: within 500 ms, or owed now)
and the delayed-ACK timer's unacknowledged segment (`ack_timer_unacked`),
for the row `c'` the run leaves and the record's new last log with the
arrival. The arrival's own entry: when it moves RCV.NXT (`needsAck`),
`arrive_text` owes the ACK or arms the timer at `now + ack_delay_ms`
(`go_slice_arm`), and `ack_delay_ms ≤ 200` (`RowsInv.slot_wf`). The older
entries keep the deadline `DueInv` gave them. -/
theorem goStep_slice_ack_armed {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (m : RecvMore) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp
    let inc' := procInc inc [Entry.received x m]
    let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m]
    (∀ idx rx, inc'.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc'.agreed (inc'.proto.take idx) rx = true →
      (∀ k tx, idx < k → inc'.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc'.agreed (inc'.proto.take idx) rx tx = false) →
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent ∧
      ((c'.ack_owed = true ∧ c'.owes = true) ∨
       (c'.ack_owed = true ∧ (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
         (AckDeferredBelow l' (slotRecordId at_ c') rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s'.clock.val)) ∨
       (c'.timers.ack ≠ seq.FAR ∧ c'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))) ∧
    (HasFourTuple c'.state → c'.state ≠ .SynSent → c'.timers.ack ≠ seq.FAR →
      0 < c'.recv.unacknowledged.val) := by
  intro x inc' l'
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hdelay : c.ack_delay_ms.val ≤ 200 := hwf.ack_delay_le
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ :=
    go_slice_arm (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle
      (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd
      hbytes
  -- RCV.NXT after the text stage, against the log with the arrival.
  obtain ⟨c5, c6, -, -, -, hx, hcl, hncl⟩ := goStep_slice_recv_tail hRows hslot hmatch0 env hrecv
    hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp hsamp
  obtain ⟨-, hrcv6, -, -, -, -, -, -⟩ := hx
  have hc' := tail_any_frame hcl hncl
  have early : c'.early = c6.early := by rw [hc']
  have keptEq : keptPeerFin c' = keptPeerFin c6 := by rw [hc']; rfl
  have hrecv' : c'.recv = c6.recv := by rw [hc']
  have hx6 : openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList) samp = x := by
    show _ = openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) samp
    rw [early, keptEq]
  rw [hx6] at hrcv6
  obtain ⟨rs', hrs', hrs'n, -⟩ := hrcv6
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show (procInc inc [Entry.received x m]).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : inc'.agreed = inc.agreed := rfl
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hmove := TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest hgo
  have hst' : c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent := by
    rw [a0]
    exact ⟨(hmove.takesText hest).ne_closed, (hmove.takesText hest).ne_listen,
      (hmove.takesText hest).ne_synSent⟩
  refine ⟨?_, fun _ _ => a4⟩
  intro idx rx hidx hneed hnoack
  rw [hproto] at hidx hneed hnoack
  rw [hagr] at hneed hnoack
  refine ⟨hst'.1, hst'.2.1, hst'.2.2, ?_⟩
  by_cases hlt : idx < inc.proto.length
  · -- An older entry keeps its deadline.
    rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneed hnoack
    have hnoack' : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
      intro k tx hk hkt
      have hk' : k < inc.proto.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hkt
        cases hkt
      apply hnoack k tx hk
      rw [List.getElem?_append_left hk']; exact hkt
    obtain ⟨-, -, -, hd⟩ := hDue.ack_deadline_armed at_ c inc idx rx hact hidx hneed hnoack'
    rcases hd with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ht, hlt'⟩
    · exact Or.inl ⟨a2 ha, a1 (a2 ha)⟩
    · exact Or.inl ⟨a2 ha, a1 (a2 ha)⟩
    · rcases a3 with e | ⟨e1, -⟩
      · exact Or.inr (Or.inr ⟨by rw [e]; exact ht, by rw [e]; exact hlt'⟩)
      · exact absurd e1 ht
  · -- The arrival itself.
    have hidx' : idx = inc.proto.length := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hidx
      cases hidx
    subst hidx'
    rw [List.getElem?_append_right (Nat.le_refl _)] at hidx
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq]
      at hidx
    subst hidx
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hneed
    -- `needsAck`: RCV.NXT moved.
    have hmoved : c'.recv.next ≠ c.recv.next := by
      intro heq
      have hrs := env.rcv
      have hrsn := env.rcv_next
      have hstep : receiveState inc.agreed (inc.proto ++ [.received x]) =
          receiveStep inc.agreed (receiveState inc.agreed inc.proto) (inc.proto, .received x) := by
        unfold receiveState
        rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append]
        rfl
      unfold needsAck at hneed
      rw [hrs] at hneed hstep
      rw [hstep] at hrs'
      simp only [receiveStep] at hrs'
      cases hq : receiveArrival inc.agreed inc.proto (some rs) x with
      | none => rw [hq] at hneed; simp at hneed
      | some q =>
        rw [hq] at hneed hrs'
        simp only [Option.map_some, Option.some.injEq] at hrs'
        subst hrs'
        simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at hneed
        have h1 := hneed.2
        rw [hrsn] at h1
        have h2 : q.next = UInt32.ofNat c'.recv.next.val := by
          rw [hrecv']; exact hrs'n
        rw [h2, heq] at h1
        simp [rxRcvNxt, TcpProtoSpec.SendStream.lt32_self] at h1
    rcases a5 hmoved with e | e
    · exact Or.inl ⟨e, a1 e⟩
    · rcases a3 with e' | ⟨-, e2, e3⟩
      · exact absurd e' e
      · refine Or.inr (Or.inr ⟨e2, ?_⟩)
        rw [e3]
        show _ < c.now.val + ackDelayMs
        unfold ackDelayMs
        omega

end SliceArmHost

end TcpLayerTopDataGeneralGo
