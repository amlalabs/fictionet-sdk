import TcpLayerTopDataGeneralProcHost
import TcpLayerTopDataGeneralGoTakesText
import TcpLayerTopDataGeneralClassifyRun
import TcpLayerTopDataGeneralOpenBranch
import TcpLayerTopDataGeneralGoTextOpen
import TcpLayerTopDataGeneralGoTextRecv
import TcpLayerTopDataGeneralGoTextUrg
import TcpLayerTopDataEarlyAbove
import TcpLayerTopDataArriveAck
import TcpLayerTopDataProcBurst
import TcpLayerTopDataGeneralGoReads
import TcpLayerTopDataUserHelpers
import TcpLayerTopDataGeneralGoAckSeq
import TcpLayerTopHandshakeReclaim
import TcpLayerTopDataGeneralGoSyns
import TcpLayerTopDataArrivePrep
import TcpLayerTopFrameEvents
import TcpLayerTopDataGeneralGoAckObs
import TcpLayerTopHandshakeSynRecvSpecs
import TcpLayerTopDataGeneralGoAckSndRow
import TcpLayerTopDataGeneralEnvTrace

import TcpLayerCalls
import TcpLayerTopCloseArriveUntaken
import TcpLayerTopDataGeneralGoTextZero
import TcpLayerTopDataGeneralGoTextBounds
import TcpLayerTopDataGeneralGoStage
import TcpLayerTopDataEarlyAbove

/-! # TcpLayerTopDataGeneralGo: the text stage of the slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section Slice
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

section TextStage

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

/-- The text stage of the receive tail (`arrive_text` on the row `c5` the
ECN steps left) for either `TailGeometry`: the row keeps everything but the
ACK owed, the cold mask, the timers, the reports, the cold receive state,
RCV.NXT, the urgent pointer, the unacknowledged count, the ring and the run
table; RCV.NXT moves up to the window's right edge, which stays; a segment
without text leaves RCV.NXT; the ACK owed is kept (and is set when a segment
with text meets a retained FIN); the retransmission, persist, TIME-WAIT and idle timers and the
deferred bit stay. -/
theorem go_text_stage (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (h5recv : c5.recv = c.recv) (h5st : TcpLayerTopDataGeneralGoTakesText.TakesText c5.state)
    (stageRing : c5.recv_buffer = c.recv_buffer) (stageRuns : c5.early = c.early)
    (stageFin : c5.recv_cold.early_fin = c.recv_cold.early_fin) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hfin0 : (sg.flags &&& arrive.FIN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    c6 = { c5 with
      incarnation.ack_owed := c6.ack_owed
      changed := c6.changed
      incarnation.cold_mask := c6.cold_mask
      incarnation.timers := c6.timers
      reports := c6.reports
      incarnation.recv_cold := c6.recv_cold
      incarnation.recv := { c5.recv with
        next := c6.recv.next
        urgent := c6.recv.urgent
        unacknowledged := c6.recv.unacknowledged }
      recv_buffer := c6.recv_buffer
      early := c6.early } ∧
    c.recv.next.val ≤ c6.recv.next.val ∧ c6.recv.next.val ≤ c.recv.edge.val ∧
    c6.recv.edge = c.recv.edge ∧
    (sg.text = 0#usize → c6.recv.next = c.recv.next) ∧
    (TcpLayerArrive.KeptFin c → sg.text > 0#usize → c6.ack_owed = true) ∧
    (c5.ack_owed = true → c6.ack_owed = true) ∧
    c6.timers.retransmit = c5.timers.retransmit ∧
    c6.timers.time_wait = c5.timers.time_wait ∧
    c6.timers.persist = c5.timers.persist ∧
    c6.timers.idle = c5.timers.idle ∧
    (c6.timers.wake.val = min c6.timers.retransmit.val
      (min c6.timers.ack.val (min c6.timers.time_wait.val
        (min c6.timers.persist.val c6.timers.idle.val))) ∨ c6.timers = c5.timers) ∧
    (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 ∧
    ((TcpLayerTopInv.keptPeerFin c6).isSome = true →
      ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len, held.2 = c6.recv_cold.early_fin.val) ∧
    (TcpLayerArrive.KeptFin c → c6.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1) ∧
    TcpLayerTopDataProcText.MarkerKept c5 c6 := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
      (lwB.view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
    rw [h5recv, stageRing]; exact hroom
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  rcases hgeometry with hnoKept | ⟨kept, position, textPosition, lifted, textLifted,
    inOrder, hasText, cap⟩ | third | fourth
  · have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, stageFin]
      exact hnoKept
    obtain ⟨c6', hc6', hpost, stayed, staymark⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg bytes
      h5st (by rw [h5recv]; exact hrfin) hsyn0 hfin0
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
      (by rw [stageRing, h5recv]; exact hroom)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
      (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
    rw [hc6] at hc6'
    obtain rfl := TcpLayerArrive.ok_inj hc6'
    obtain ⟨b_wf, b_slen, b_elen, b_runs, b_nge, b_nle, b_edge, b_irs, -, -, -, b_room,
      b_next_clear, -, -⟩ := TcpLayerTopDataGeneralGoTextBounds.text_open_bounds lwB lwE hpost hroom5
    have geometry : TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 :=
      ⟨b_nge, b_nle, b_edge, b_irs, b_wf, b_slen, b_elen, b_room, b_runs,
        TcpLayerTopDataEarlyAbove.above_of_runs b_runs b_next_clear⟩
    dsimp only [ArriveTextOpenPost] at hpost
    obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
    dsimp only [TakeTextBytesPost] at htake
    obtain ⟨-, -, -, -, hge, hcap, -, -, -, deferred, ackMono, rt, tw, per, idle, wake, hq, -⟩ :=
      htake
    have e6 : c6.recv.edge = c.recv.edge := by rw [heq]; dsimp only; rw [h5recv]
    rw [h5recv] at hge hcap hq
    rw [stageRuns] at hq
    refine ⟨heq, hge, hcap, e6, ?_, fun k _ => absurd k hnoKept, ackMono, rt, tw, per, idle, wake,
      deferred, geometry, fun filled => absurd (keptFin_of_isSome filled) stayed,
      fun k => absurd k hnoKept, staymark⟩
    intro h0
    have h0v : sg.text.val = 0 := by rw [h0]; rfl
    apply UScalar.eq_of_val_eq
    by_contra hne
    have hlt : c.recv.next.val < c6.recv.next.val := by
      have : c.recv.next.val ≠ c6.recv.next.val := fun e => hne e.symm
      omega
    rcases hq c.recv.next.val le_rfl hlt with hb | ⟨hlo, hhi⟩
    · exact hnot hb
    · rw [h0v, Nat.add_zero] at hhi
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _))
        (Nat.le_trans (Nat.le_max_left _ _) hlo))
  · have keptC5 : TcpLayerArrive.KeptFin c5 := by
      change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val
      rw [h5recv, stageFin]
      exact kept
    have stops : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE
        c5 sg textPosition := by
      unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
      rw [h5recv, stageRing, stageRuns, stageFin]
      exact cap
    obtain ⟨u, -, ushape, -, ufin, udef, -, -, cold, urgent, reports, host, timers, backing, -⟩ :=
      TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
        h5st mask (by rw [stageRing]; exact hwf)
        (by rw [stageRuns, h5recv, stageRing, hmin]; exact hruns)
        (by rw [h5recv]; exact hrfin) keptC5 (by rw [h5recv]; exact hedge)
        (by rw [h5recv]; exact lifted) textLifted (by rw [h5recv]; exact inOrder)
        (by rw [h5recv]; exact hasText) hfin0 hbytes hc6 (Or.inr stops)
    obtain ⟨cm, up, reps, rc, rfl⟩ : ∃ cm up reps rc, u = { c5 with
        incarnation.cold_mask := cm, incarnation.recv := { c5.recv with urgent := up },
        reports := reps, incarnation.recv_cold := rc } := ⟨_, _, _, _, ushape⟩
    obtain ⟨held, heldIn, heldFin, -⟩ := stops
    obtain ⟨short, kept6, pending, ackOwed, counted⟩ := backing ⟨held, heldIn, heldFin⟩
    have geometry := TcpLayerTopDataGeneralGoTextOpen.pending_fin_receive_geometry lwB lwE keptC5
      short hroom5 pending
    obtain ⟨ge, edgeSame, -⟩ := pending
    have below : c5.recv_cold.early_fin.val < c.recv.edge.val := by
      have e : c5.recv_cold.early_fin.val < c5.recv.edge.val := keptC5.2
      rw [h5recv] at e
      exact e
    refine ⟨?_, by rw [← h5recv]; exact ge, by omega, by rw [edgeSame, h5recv], fun h0 => ?_,
      fun _ _ => ackOwed, fun _ => ackOwed, timers.retransmit, timers.time_wait, timers.persist,
      timers.idle, timers.wake, host.deferred.trans udef, geometry,
      fun _ => by rw [cold, ufin]; exact kept6,
      fun _ => by rw [counted, sat_add_u8_val]; exact Nat.min_le_left _ _,
      Or.inl (by show c6.recv_cold.early_fin = _; rw [cold]; exact ufin)⟩
    · refine timers.shape.trans ?_
      rw [cold, urgent, reports]
    · exfalso
      have h0v : sg.text.val = 0 := by rw [h0]; rfl
      omega
  · -- No text: only the urgent step runs (`kept_fin_empty_text`), URG set or clear.
    obtain ⟨-, shape, efin, udef⟩ := kept_fin_empty_text lwB h5recv h5st hle hedge hsyn0 hfin0
      (by rw [stageRing]; exact hwf) hrfin third hc6
    have n6 : c6.recv.next = c5.recv.next := by rw [shape]
    have e6 : c6.recv.edge = c5.recv.edge := by rw [shape]
    have irs6 : c6.recv.irs = c5.recv.irs := by rw [shape]
    have ring6 : c6.recv_buffer = c5.recv_buffer := by rw [shape]
    have early6 : c6.early = c5.early := by rw [shape]
    have ack6 : c6.ack_owed = c5.ack_owed := by rw [shape]
    have timers6 : c6.timers = c5.timers := by rw [shape]
    have unackEq : c6.recv.unacknowledged = c5.recv.unacknowledged := by rw [shape]
    have geometry : TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 :=
      ⟨Nat.le_of_eq (by rw [n6]), by rw [n6, e6, h5recv]; exact hle, e6, irs6,
        by rw [ring6, stageRing]; exact hwf, by rw [ring6], by rw [early6],
        by rw [e6, n6, ring6]; exact hroom5,
        by rw [early6, n6, e6, ring6, stageRuns, h5recv, stageRing, hmin]; exact hruns,
        by rw [early6, n6, stageRuns, h5recv]; exact hm.early_above_next hft⟩
    have backed6 : (TcpLayerTopInv.keptPeerFin c6).isSome = true →
        ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len,
          held.2 = c6.recv_cold.early_fin.val := by
      intro _
      rw [early6, efin, stageRuns, stageFin]
      exact hm.kept_fin_backed hft (isSome_of_keptFin hrfin third.1)
    have unack6 : TcpLayerArrive.KeptFin c →
        c6.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1 :=
      fun _ => by rw [unackEq]; exact Nat.le_succ _
    refine ⟨?_, Nat.le_of_eq (by rw [n6, h5recv]), by rw [n6, h5recv]; exact hle, by rw [e6, h5recv],
      fun _ => by rw [n6, h5recv], fun _ h => absurd h third.2, fun h => by rw [ack6]; exact h,
      by rw [timers6], by rw [timers6], by rw [timers6], by rw [timers6], Or.inr timers6,
      udef, geometry, backed6, unack6, Or.inl efin⟩
    obtain ⟨cm, up, reps, rc, rfl⟩ : ∃ cm up reps rc, c6 = { c5 with
        incarnation.recv := { c5.recv with urgent := up }
        reports := reps
        incarnation.recv_cold := rc
        incarnation.cold_mask := cm } := ⟨_, _, _, _, shape⟩
    rfl
  · -- Text off RCV.NXT on a row with a retained FIN: RCV.NXT stays, the text is held below
    -- the FIN or not at all, an ACK is owed, and the FIN stays with its run or is forgotten.
    obtain ⟨kept, hasText, off⟩ := fourth
    have keptC5 : TcpLayerArrive.KeptFin c5 := by
      change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val
      rw [h5recv, stageFin]
      exact kept
    obtain ⟨c6', hc6', hpost, -, offPost⟩ :=
      TcpLayerTopDataProcText.arrive_text_open_bytes_marker lwB lwE c5 sg bytes
        h5st (by rw [h5recv]; exact hrfin) hsyn0 hfin0
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom)
        (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
        (by rw [stageRuns, h5recv]; exact hnot) hbytes (Or.inr (by rw [h5recv]; exact off))
    rw [hc6] at hc6'
    obtain rfl := TcpLayerArrive.ok_inj hc6'
    obtain ⟨n6, ack6, unack6, marker6, newBelow, backing6⟩ := offPost keptC5
    obtain ⟨b_wf, b_slen, b_elen, b_runs, b_nge, b_nle, b_edge, b_irs, -, -, -, b_room,
      b_next_clear, -, -⟩ := TcpLayerTopDataGeneralGoTextBounds.text_open_bounds lwB lwE hpost hroom5
    have geometry : TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 :=
      ⟨b_nge, b_nle, b_edge, b_irs, b_wf, b_slen, b_elen, b_room, b_runs,
        TcpLayerTopDataEarlyAbove.above_of_runs b_runs b_next_clear⟩
    dsimp only [ArriveTextOpenPost] at hpost
    obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
    dsimp only [TakeTextBytesPost] at htake
    obtain ⟨-, -, -, -, -, -, -, -, -, deferred, ackMono, rt, tw, per, idle, wake, -⟩ := htake
    have e6 : c6.recv.edge = c.recv.edge := by rw [heq]; dsimp only; rw [h5recv]
    have backed6 : (TcpLayerTopInv.keptPeerFin c6).isSome = true →
        ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len,
          held.2 = c6.recv_cold.early_fin.val := by
      intro filled
      have k6 := keptFin_of_isSome filled
      have same6 : c6.recv_cold.early_fin = c5.recv_cold.early_fin := by
        rcases marker6 with e | e
        · exact e
        · exfalso
          have hk := k6.2
          rw [e, e6] at hk
          have : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
          omega
      obtain ⟨held, member, finish⟩ := hm.kept_fin_backed hft (isSome_of_keptFin hrfin kept)
      have member5 : held ∈ boardOf (lwE.view c5.early.rows) c5.early.len := by
        rw [stageRuns]; exact member
      have finish5 : held.2 = c5.recv_cold.early_fin.val := by rw [stageFin]; exact finish
      have nonempty := TcpLayerTopDataEarlyAbove.apart_lt _ hruns.apart held member
      have stays : c6.recv_cold.early_fin ≠ seq.FAR := by
        intro e
        have hk := k6.2
        rw [e, e6] at hk
        have : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
        omega
      obtain ⟨r, hr, r1, r2⟩ := backing6 held member5 finish5 stays (held.2 - 1) (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [same6, ← finish5]
      by_contra hne
      have past : held.2 < r.2 := by omega
      rcases Classical.em (inBoard (boardOf (lwE.view c5.early.rows) c5.early.len) held.2)
        with h0 | h0
      · exact TcpLayerTopDataRunsMem.run_end_not_inBoard (by rw [stageRuns]; exact hruns.apart)
          member5 h0
      · have := newBelow held.2 ⟨r, hr, by omega, past⟩ h0
        omega
    refine ⟨heq, by rw [n6, h5recv], by rw [n6, h5recv]; exact hle, e6,
      fun _ => by rw [n6, h5recv], fun _ h => ack6 h, ackMono, rt, tw, per, idle, wake,
      deferred, geometry, backed6, fun _ => by rw [unack6]; exact Nat.le_succ _, marker6⟩

end TextStage

/-- The frame of the receive tail's text stage (`go_text_stage`): `c6` is `c5`
but for the ACK owed, the cold mask, the timers, the reports, the cold
receive state, RCV.NXT, RCV.UP, the unacknowledged count, the ring and the
run table; the deferred bit stays. -/
abbrev TextStageFrame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c5 c6 : conn.Conn B E) : Prop :=
  c6 = { c5 with
    incarnation.ack_owed := c6.ack_owed
    changed := c6.changed
    incarnation.cold_mask := c6.cold_mask
    incarnation.timers := c6.timers
    reports := c6.reports
    incarnation.recv_cold := c6.recv_cold
    incarnation.recv := { c5.recv with
      next := c6.recv.next
      urgent := c6.recv.urgent
      unacknowledged := c6.recv.unacknowledged }
    recv_buffer := c6.recv_buffer
    early := c6.early } ∧
  (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 ∧
  ((TcpLayerTopInv.keptPeerFin c6).isSome = true →
    ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len, held.2 = c6.recv_cold.early_fin.val) ∧
  TcpLayerTopDataProcText.MarkerKept c5 c6

end Slice

end TcpLayerTopDataGeneralGo
