import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Data.General.OpenBranch
import TcpLayer.Lemmas.Data.General.Go.Text.Open
import TcpLayer.Lemmas.Data.General.Go.Text.Recv
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Close.Arrive.Untaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Close.Arrive.Fin.Take
import TcpLayer.Lemmas.Data.General.Go.Text.KeptFinOff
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
    obtain ⟨c6', hc6', hpost, -, offPost, mk6⟩ :=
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
      deferred, geometry, backed6, fun _ => by rw [unack6]; exact Nat.le_succ _, mk6⟩

theorem apart_take' : ∀ (b : Board) (n : Nat), Apart b → Apart (b.take n)
  | [], _, _ => by simp [Apart]
  | _ :: _, 0, _ => by simp [Apart]
  | [r], n+1, h => by simpa [Apart] using h
  | r :: q :: rest, n+1, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have ih := apart_take' (q :: rest) n h3
    cases n with
    | zero => simpa [Apart] using h1
    | succ n =>
      simp only [List.take_succ_cons] at ih ⊢
      exact ⟨h1, h2, ih⟩

theorem apart_shorten_last : ∀ (b : Board) (s e f : Nat), Apart (b ++ [(s, e)]) → s < f →
    Apart (b ++ [(s, f)])
  | [], s, e, f, _, hf => by simpa [Apart] using hf
  | [r], s, e, f, h, hf => by
    simp only [List.cons_append, List.nil_append] at h ⊢
    exact ⟨h.1, h.2.1, hf⟩
  | r :: q :: rest, s, e, f, h, hf => by
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, apart_shorten_last (q :: rest) s e f h3 hf⟩

/-- A run table cut to its first `n` entries keeps the runs invariant. -/
theorem runsInv_prefix (lwE : PoolProofs.Lawful eR eM) {r : assemble.Runs E} {lo hi : Nat}
    (n : Usize) (hn : n.val ≤ r.len.val) (h : RunsInv lwE r lo hi) :
    RunsInv lwE { r with len := n } lo hi := by
  have hsub : boardOf (lwE.view r.rows) n = (boardOf (lwE.view r.rows) r.len).take n.val := by
    simp only [boardOf, List.map_take, List.take_take, Nat.min_eq_left hn]
  refine ⟨Nat.le_trans hn h.len_le, ?_, ?_⟩
  · show Apart (boardOf (lwE.view r.rows) n)
    rw [hsub]; exact apart_take' _ _ h.apart
  · intro x hx
    change x ∈ boardOf (lwE.view r.rows) n at hx
    rw [hsub] at hx
    exact h.within x (List.mem_of_mem_take hx)

/-- A run table whose run at `index` is cut at `fin` (inside it, past its start) and whose
later runs are dropped keeps the runs invariant. -/
theorem runsInv_cut (lwE : PoolProofs.Lawful eR eM) {r : assemble.Runs E} {lo hi index : Nat}
    {run : assemble.Run} {fin : U64} {tbl : E} {n : Usize}
    (hidx : index < r.len.val) (hget : (lwE.view r.rows).val[index]? = some run)
    (hstart : run.start.val < fin.val) (hend : fin.val ≤ run.«end».val)
    (hn : n.val = index + 1)
    (hview : (lwE.view tbl).val = (lwE.view r.rows).val.set index { run with «end» := fin })
    (h : RunsInv lwE r lo hi) :
    RunsInv lwE { r with rows := tbl, len := n } lo hi ∧
      (run.start.val, fin.val) ∈ boardOf (lwE.view tbl) n ∧
      (∀ x ∈ boardOf (lwE.view tbl) n, ∃ y ∈ boardOf (lwE.view r.rows) r.len, y.1 = x.1) := by
  have hlen : r.len.val ≤ (lwE.view r.rows).val.length := h.len_le
  have hil : index < (lwE.view r.rows).val.length := by omega
  have hget' : (lwE.view r.rows).val[index]'hil = run := by
    rw [List.getElem?_eq_getElem hil] at hget; exact Option.some.inj hget
  let f := fun r : assemble.Run => (r.start.val, r.«end».val)
  have newBoard : boardOf (lwE.view tbl) n =
      List.map f (List.take index (lwE.view r.rows).val) ++ [(run.start.val, fin.val)] := by
    show List.map f (List.take n.val (lwE.view tbl).val) = _
    rw [hview, hn, Library.take_set_succ _ _ _ hil, List.map_append]
    rfl
  have oldPrefix : (boardOf (lwE.view r.rows) r.len).take (index + 1) =
      List.map f (List.take index (lwE.view r.rows).val) ++ [(run.start.val, run.«end».val)] := by
    show (List.map f (List.take r.len.val (lwE.view r.rows).val)).take (index + 1) = _
    rw [← List.map_take, List.take_take, Nat.min_eq_left (by omega), List.take_add_one,
      List.getElem?_eq_getElem hil, hget', List.map_append]
    rfl
  have apartOld := apart_take' _ (index + 1) h.apart
  rw [oldPrefix] at apartOld
  have inOldB : ∀ y ∈ List.map f (List.take index (lwE.view r.rows).val) ++
      [(run.start.val, run.«end».val)], y ∈ boardOf (lwE.view r.rows) r.len := by
    intro y hy
    rw [← oldPrefix] at hy
    exact List.mem_of_mem_take hy
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show n.val ≤ (lwE.view tbl).val.length
    rw [hview, List.length_set]; omega
  · show Apart (boardOf (lwE.view tbl) n)
    rw [newBoard]; exact apart_shorten_last _ _ _ _ apartOld hstart
  · intro x hx
    change x ∈ boardOf (lwE.view tbl) n at hx
    rw [newBoard, List.mem_append] at hx
    have inOld : ∀ y ∈ List.map f (List.take index (lwE.view r.rows).val) ++
        [(run.start.val, run.«end».val)], lo ≤ y.1 ∧ y.2 ≤ hi := by
      intro y hy
      rw [← oldPrefix] at hy
      exact h.within y (List.mem_of_mem_take hy)
    rcases hx with hx | hx
    · exact inOld x (List.mem_append_left _ hx)
    · rw [List.mem_singleton] at hx
      subst hx
      have := inOld _ (List.mem_append_right _ (List.mem_singleton_self _))
      exact ⟨this.1, Nat.le_trans hend this.2⟩
  · rw [newBoard]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · intro x hx
    rw [newBoard, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨x, inOldB x (List.mem_append_left _ hx), rfl⟩
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨_, inOldB _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩

theorem flag_false_of_and_zero {f b : U8} {v : Bool} (hh : arrive.has f b = ok v)
    (h0 : (f &&& b) = 0#u8) : v = false := by
  obtain ⟨r, hr, hp⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec f b)
  rw [hh] at hr
  obtain rfl := TcpLayerArrive.ok_inj hr
  have : f.val &&& b.val = 0 := by
    have := congrArg UScalar.val h0; simpa [UScalar.val_and] using this
  simpa [this] using hp

/-- **The text stage of a segment whose FIN the run leaves untaken** (`arrive_text` on the row
`c5` the ECN steps left, on a row keeping no peer FIN): `arrive_text_fin_board`'s arms (B), the
FIN at the receive edge with only an ACK owed, and (C), the FIN held at the run reaching it or
dropped, against the run `c0` of the same segment without its FIN; `go_text_stage` holds of `c0`,
and the arms change only the ACK owed, the cold mask, the kept FIN and the run table. -/
theorem go_text_stage_fin_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (htext : sg.text.val < 2 ^ 62)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6)
    (huntaken : c6.recv.fin = false) :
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
    (TcpLayerTopDataProcText.MarkerKept c5 c6 ∨ c6.recv_cold.early_fin.val < c6.recv.edge.val) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hnoKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  have hsynF : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false :=
    flag_false_of_and_zero (TcpLayerArrive.has_syn sg.flags) hsyn0
  by_cases hff : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ :=
      go_text_stage lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin mask hwf hruns
        hroom hle hedge hrfin hsyn0 (and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hff) hbytes
        (Or.inl hnoKept) hc6
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, Or.inl a17⟩
  have hfinT : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true := by simpa using hff
  obtain ⟨c0, c'', h0, -, nk0, h'', arms⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c5 sg bytes h5st
      (by rw [h5recv]; exact hrfin) hfinT hsynF mask (by rw [stageRing]; exact hwf)
      (by rw [stageRuns, h5recv]; exact hruns) (by rw [h5recv, stageRing]; exact hroom)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
      (by rw [stageRuns, h5recv]; exact hnot) hbytes htext hnoKept5
  rw [hc6] at h''
  obtain rfl := TcpLayerArrive.ok_inj h''
  -- the FIN-free run `c0`
  have hsyn0' : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn _)
      (by rw [TcpLayerTopCloseArriveFinTake.finFree_syn]; exact hsynF)
  have hfin0' : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg)
  obtain ⟨heq0, ge0, le0, edge0, text0, -, ack0, rt0, tw0, per0, idl0, wake0, def0, geo0, -, -, mk0⟩ :=
    go_text_stage lwB lwE (sg := TcpLayerTopCloseArriveFinTake.finFree sg) hm hest h5recv h5st
      stageRing stageRuns stageFin mask hwf hruns hroom hle hedge hrfin hsyn0' hfin0' hbytes
      (Or.inl hnoKept) h0
  have hlim : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
  rcases arms with ⟨x, -, -, -, -, -, -, hct, -⟩ | ⟨-, -, hB⟩ | ⟨-, -, hC⟩
  · rw [huntaken] at hct; cases hct
  · -- (B): the FIN at the receive edge, an ACK owed
    subst hB
    refine ⟨?_, ge0, le0, edge0, text0, fun k => absurd k hnoKept, fun _ => rfl, rt0, tw0, per0,
      idl0, wake0, def0, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs, geo0.ring,
        geo0.receive_capacity, geo0.early_capacity, geo0.room, geo0.runs, geo0.early_above_next⟩,
      fun h => absurd (keptFin_of_isSome h) nk0.1, fun k => absurd k hnoKept, Or.inl mk0⟩
    conv_lhs => rw [heq0]
  · obtain ⟨ao, hao, harm⟩ := hC
    rcases harm with ⟨hc1, -⟩ | ⟨-, hlt, index, run, hidx, hget, hend, -, harm2⟩
    · -- (C) the FIN not kept, only the ACK bit
      subst hc1
      refine ⟨?_, ge0, le0, edge0, text0, fun k => absurd k hnoKept, fun h => hao (ack0 h), rt0,
        tw0, per0, idl0, wake0, def0, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
          geo0.ring, geo0.receive_capacity, geo0.early_capacity, geo0.room, geo0.runs,
          geo0.early_above_next⟩,
        fun h => absurd (keptFin_of_isSome h) nk0.1, fun k => absurd k hnoKept, Or.inl mk0⟩
      conv_lhs => rw [heq0]
    rcases harm2 with ⟨hst, fin, tbl, n, hfv, hn, hview, hc2⟩ | ⟨-, cm, href, hc3⟩
    · -- (C) the FIN kept at the run reaching it, the run cut there
      subst hc2
      obtain ⟨runs', member, origin⟩ := runsInv_cut lwE hidx hget (by rw [hfv]; exact hst)
        (by rw [hfv]; exact hend) hn hview geo0.runs
      refine ⟨?_, ge0, le0, edge0, text0, fun k => absurd k hnoKept, fun h => hao (ack0 h), rt0,
        tw0, per0, idl0, wake0, def0, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
          geo0.ring, geo0.receive_capacity, ?_, geo0.room, runs', ?_⟩,
        fun _ => ⟨_, member, rfl⟩, fun k => absurd k hnoKept, Or.inr ?_⟩
      · conv_lhs => rw [heq0]
      · show (lwE.view tbl).val.length = (lwE.view c5.early.rows).val.length
        rw [hview, List.length_set]; exact geo0.early_capacity
      · intro held hheld
        obtain ⟨y, hy, hy1⟩ := origin held hheld
        rw [← hy1]; exact geo0.early_above_next y hy
      · show fin.val < c0.recv.edge.val
        rw [hfv, edge0, ← h5recv]; exact hlt
    · -- (C) the FIN before a held run: it and the runs from it dropped
      obtain ⟨cm', href', hdef', -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c0 with incarnation.ack_owed := ao, incarnation.recv_cold.early_fin := seq.FAR, early.len := index }
      rw [href'] at href
      have hcm : cm' = cm := by
        have := congrArg (fun r : conn.Conn B E => r.cold_mask) (TcpLayerArrive.ok_inj href)
        rw [hc3] at this; exact this
      subst hc3
      have hlen0 : index.val ≤ c0.early.len.val := Nat.le_of_lt hidx
      refine ⟨?_, ge0, le0, edge0, text0, fun k => absurd k hnoKept, fun h => hao (ack0 h), rt0,
        tw0, per0, idl0, wake0, ?_, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
          geo0.ring, geo0.receive_capacity, geo0.early_capacity, geo0.room,
          runsInv_prefix lwE index hlen0 geo0.runs, ?_⟩, ?_, fun k => absurd k hnoKept,
          Or.inl (Or.inr rfl)⟩
      · conv_lhs => rw [heq0]
      · rw [← hcm]; exact hdef'.trans def0
      · intro held hheld
        have hsub : boardOf (lwE.view c0.early.rows) index =
            (boardOf (lwE.view c0.early.rows) c0.early.len).take index.val := by
          simp only [boardOf, List.map_take, List.take_take, Nat.min_eq_left hlen0]
        change held ∈ boardOf (lwE.view c0.early.rows) index at hheld
        rw [hsub] at hheld
        exact geo0.early_above_next held (List.mem_of_mem_take hheld)
      · intro h
        have k := (keptFin_of_isSome h).2
        change seq.FAR.val < c0.recv.edge.val at k
        have e0 : c0.recv.edge.val < seq.LIMIT.val := by
          rw [edge0]; exact hedge
        omega


/-- **The FIN-free twin of a run that leaves the segment's FIN untaken** (on a row keeping no
peer FIN): `arrive_text` of the same segment without its FIN (`finFree`) gives a row `c0`, and the
run's row is `c0` but for the ACK owed (raised, never cleared), the cold mask, the cold receive
state (the kept FIN) and the run table (`arrive_text_fin_board`, arms (B) and (C)). -/
theorem arrive_text_untaken_twin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c5 c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h5st : TcpLayerTopDataGeneralGoTakesText.TakesText c5.state)
    (hrfin : c5.recv.fin = false) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c5.recv_buffer)
    (hruns : RunsInv lwE c5.early c5.recv.next.val c5.recv.edge.val)
    (hroom : c5.recv.edge.val - c5.recv.next.val ≤
      (lwB.view c5.recv_buffer.storage).length - c5.recv_buffer.len.val)
    (hle : c5.recv.next.val ≤ c5.recv.edge.val) (hedge : c5.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c5.early.rows) c5.early.len) c5.recv.next.val)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (htext : sg.text.val < 2 ^ 62)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c5)
    (hfinT : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6)
    (huntaken : c6.recv.fin = false) :
    ∃ c0, arrive.Conn.arrive_text iR iM eR eM c5 (TcpLayerTopCloseArriveFinTake.finFree sg) bytes =
        ok c0 ∧
      ArriveTextOpenPost lwB lwE c5 c0 (TcpLayerTopCloseArriveFinTake.finFree sg) bytes ∧
      ¬ TcpLayerArrive.KeptFin c0 ∧
      c6 = { c0 with
        incarnation.ack_owed := c6.ack_owed
        incarnation.cold_mask := c6.cold_mask
        incarnation.recv_cold.early_fin := c6.recv_cold.early_fin
        early := c6.early } ∧
      (c0.ack_owed = true → c6.ack_owed = true) ∧
      c6.state = c0.state ∧ c6.timers = c0.timers ∧ c6.recv = c0.recv ∧
      c6.recv_buffer = c0.recv_buffer ∧ c6.owes = c0.owes ∧ c6.reports = c0.reports ∧
      c6.recv_cold.urgent_signaled = c0.recv_cold.urgent_signaled := by
  suffices key : ∃ c0, arrive.Conn.arrive_text iR iM eR eM c5
      (TcpLayerTopCloseArriveFinTake.finFree sg) bytes = ok c0 ∧
      ArriveTextOpenPost lwB lwE c5 c0 (TcpLayerTopCloseArriveFinTake.finFree sg) bytes ∧
      ¬ TcpLayerArrive.KeptFin c0 ∧
      c6 = { c0 with
        incarnation.ack_owed := c6.ack_owed
        incarnation.cold_mask := c6.cold_mask
        incarnation.recv_cold.early_fin := c6.recv_cold.early_fin
        early := c6.early } ∧
      (c0.ack_owed = true → c6.ack_owed = true) by
    obtain ⟨c0, h0, post0, nk0, frame, hao⟩ := key
    refine ⟨c0, h0, post0, nk0, frame, hao, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [frame]
  have hsynF : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false :=
    flag_false_of_and_zero (TcpLayerArrive.has_syn sg.flags) hsyn0
  obtain ⟨c0, c'', h0, post0, nk0, h'', arms⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c5 sg bytes h5st
      hrfin hfinT hsynF mask hwf hruns hroom hle hedge hnot hbytes htext hnoKept
  rw [hc6] at h''
  obtain rfl := TcpLayerArrive.ok_inj h''
  refine ⟨c0, h0, post0, nk0.1, ?_⟩
  rcases arms with ⟨x, -, -, -, -, -, -, hct, -⟩ | ⟨-, -, hB⟩ | ⟨-, -, hC⟩
  · rw [huntaken] at hct; cases hct
  · subst hB
    exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨ao, hao, harm⟩ := hC
    rcases harm with ⟨hc1, -⟩ | ⟨-, -, index, run, hidx, hget, hend, -, harm2⟩
    · subst hc1
      exact ⟨rfl, hao⟩
    rcases harm2 with ⟨-, fin, tbl, n, -, -, -, hc2⟩ | ⟨-, cm, -, hc3⟩
    · subst hc2
      exact ⟨rfl, hao⟩
    · subst hc3
      exact ⟨rfl, hao⟩

/-- **`go_text_stage` for a FIN the run leaves untaken on a row keeping one** (`KeptFin`, no
text at RCV.NXT): the FIN-free run's stage (`go_text_stage`), then `hold_fin` at the FIN's place
(`TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off`). -/
theorem go_text_stage_kept_fin_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hkept : TcpLayerArrive.KeptFin c) (htext : sg.text.val < 2 ^ 62)
    (hoff : sg.text.val = 0 ∨ c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6)
    (huntaken : c6.recv.fin = false) :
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
    (TcpLayerTopDataProcText.MarkerKept c5 c6 ∨ c6.recv_cold.early_fin.val < c6.recv.edge.val) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have kept5 : TcpLayerArrive.KeptFin c5 := by
    change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val
    rw [h5recv, stageFin]
    exact hkept
  have hsynF : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false :=
    flag_false_of_and_zero (TcpLayerArrive.has_syn sg.flags) hsyn0
  by_cases hff : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ :=
      go_text_stage lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin mask hwf hruns
        hroom hle hedge hrfin hsyn0 (and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hff) hbytes
        (by
          rcases Nat.eq_zero_or_pos sg.text.val with h0 | h0
          · exact Or.inr (Or.inr (Or.inl ⟨hkept, fun h => by
              change 0 < sg.text.val at h; omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hkept, h0, by
              rcases hoff with h1 | h1
              · omega
              · exact h1⟩))) hc6
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, Or.inl a17⟩
  have hfinT : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true := by simpa using hff
  obtain ⟨c0, h0, -, -, -, -, ao, fin, hao, -, hhold⟩ :=
    TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off lwB lwE c5 c6 sg bytes h5st
      (by rw [h5recv]; exact hrfin) hfinT hsynF mask (by rw [stageRing]; exact hwf)
      (by rw [stageRuns, h5recv]; exact hruns) (by rw [h5recv, stageRing]; exact hroom)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
      (by rw [stageRuns, h5recv]; exact hnot) hbytes htext kept5 (by rw [h5recv]; exact hoff) hc6
      huntaken
  -- the FIN-free run `c0`
  have hsyn0' : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn _)
      (by rw [TcpLayerTopCloseArriveFinTake.finFree_syn]; exact hsynF)
  have hfin0' : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg)
  have geomFree : TailGeometry lwB lwE c (TcpLayerTopCloseArriveFinTake.finFree sg) := by
    rcases Nat.eq_zero_or_pos sg.text.val with h0 | h0
    · exact Or.inr (Or.inr (Or.inl ⟨hkept, fun h => by
        change 0 < sg.text.val at h; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hkept, h0, by
        rcases hoff with h1 | h1
        · omega
        · exact h1⟩))
  obtain ⟨heq0, ge0, le0, edge0, text0, kt0, ack0, rt0, tw0, per0, idl0, wake0, def0, geo0, backed0,
      unack0, mk0⟩ :=
    go_text_stage lwB lwE (sg := TcpLayerTopCloseArriveFinTake.finFree sg) hm hest h5recv h5st
      stageRing stageRuns stageFin mask hwf hruns hroom hle hedge hrfin hsyn0' hfin0' hbytes
      geomFree h0
  have hlen0 : c0.early.len.val ≤ (lwE.view c0.early.rows).length := geo0.runs.len_le
  obtain ⟨final, hhold', hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE
    { c0 with incarnation.ack_owed := ao } fin hlen0
  rw [hhold] at hhold'
  obtain rfl := TcpLayerArrive.ok_inj hhold'
  rcases hcases with ⟨hc1, -⟩ | ⟨-, hlt, -, index, run, hidx, hget, hend, -, harm2⟩
  · -- the FIN ignored: only the ACK bit
    subst hc1
    refine ⟨?_, ge0, le0, edge0, text0, fun k t => hao (kt0 k t), fun h => hao (ack0 h), rt0,
      tw0, per0, idl0, wake0, def0, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
        geo0.ring, geo0.receive_capacity, geo0.early_capacity, geo0.room, geo0.runs,
        geo0.early_above_next⟩,
      fun h => backed0 h, fun k => unack0 k, Or.inl mk0⟩
    conv_lhs => rw [heq0]
  rcases harm2 with ⟨hst, tbl, n, hn, hview, hc2⟩ | ⟨-, cm, href, hc3⟩
  · -- the FIN kept at the run reaching it, the run cut there
    subst hc2
    obtain ⟨runs', member, origin⟩ := runsInv_cut lwE hidx hget hst hend hn hview geo0.runs
    refine ⟨?_, ge0, le0, edge0, text0, fun k t => hao (kt0 k t), fun h => hao (ack0 h), rt0,
      tw0, per0, idl0, wake0, def0, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
        geo0.ring, geo0.receive_capacity, ?_, geo0.room, runs', ?_⟩,
      fun _ => ⟨_, member, rfl⟩, fun k => unack0 k, Or.inr ?_⟩
    · conv_lhs => rw [heq0]
    · show (lwE.view tbl).val.length = (lwE.view c5.early.rows).val.length
      rw [hview, List.length_set]; exact geo0.early_capacity
    · intro held hheld
      obtain ⟨y, hy, hy1⟩ := origin held hheld
      rw [← hy1]; exact geo0.early_above_next y hy
    · exact hlt
  · -- the FIN before a held run: it and the runs from it dropped
    obtain ⟨cm', href', hdef', -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { c0 with incarnation.ack_owed := ao, incarnation.recv_cold.early_fin := seq.FAR, early.len := index }
    rw [href'] at href
    have hcm : cm' = cm := by
      have := congrArg (fun r : conn.Conn B E => r.cold_mask) (TcpLayerArrive.ok_inj href)
      rw [hc3] at this; exact this
    subst hc3
    have hlen0' : index.val ≤ c0.early.len.val := Nat.le_of_lt hidx
    refine ⟨?_, ge0, le0, edge0, text0, fun k t => hao (kt0 k t), fun h => hao (ack0 h), rt0,
      tw0, per0, idl0, wake0, ?_, ⟨geo0.progresses, geo0.next_le_edge, geo0.edge, geo0.irs,
        geo0.ring, geo0.receive_capacity, geo0.early_capacity, geo0.room,
        runsInv_prefix lwE index hlen0' geo0.runs, ?_⟩, ?_, fun k => unack0 k,
        Or.inl (Or.inr rfl)⟩
    · conv_lhs => rw [heq0]
    · rw [← hcm]; exact hdef'.trans def0
    · intro held hheld
      have hsub : boardOf (lwE.view c0.early.rows) index =
          (boardOf (lwE.view c0.early.rows) c0.early.len).take index.val := by
        simp only [boardOf, List.map_take, List.take_take, Nat.min_eq_left hlen0']
      change held ∈ boardOf (lwE.view c0.early.rows) index at hheld
      rw [hsub] at hheld
      exact geo0.early_above_next held (List.mem_of_mem_take hheld)
    · intro h
      have k := (keptFin_of_isSome h).2
      change seq.FAR.val < c0.recv.edge.val at k
      have e0 : c0.recv.edge.val < seq.LIMIT.val := by
        rw [edge0]; exact hedge
      have hfar : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
      omega

/-- `go_text_stage` for a segment without FIN or one whose FIN the run leaves untaken on a row
keeping none (`go_text_stage_fin_untaken`). -/
theorem go_text_stage_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 ∨
      (c6.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62) ∨
      (c6.recv.fin = false ∧ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62 ∧
        (sg.text.val = 0 ∨ c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)))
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
    (TcpLayerTopDataProcText.MarkerKept c5 c6 ∨ c6.recv_cold.early_fin.val < c6.recv.edge.val) := by
  rcases hfin0 with h | ⟨hu, hk, ht⟩ | ⟨hu, hk, ht, hoff⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ :=
      go_text_stage lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin mask hwf hruns
        hroom hle hedge hrfin hsyn0 h hbytes hgeometry hc6
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, Or.inl a17⟩
  · exact go_text_stage_fin_untaken lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin mask
      hwf hruns hroom hle hedge hrfin hsyn0 hbytes hk ht hc6 hu
  · exact go_text_stage_kept_fin_untaken lwB lwE hm hest h5recv h5st stageRing stageRuns stageFin
      mask hwf hruns hroom hle hedge hrfin hsyn0 hbytes hk ht hoff hc6 hu

/-- The receive tail after the text stage leaves the receive variables: the processed row `c'` is
the text stage's `c6` up to `owes` and the ACK owed (`aogw_go_tail_any`). -/
theorem go_tail_recv {c6 c' : conn.Conn B E} {isAcc : Bool} {reply : arrive.Reply}
    (htail : isAcc = true → reply = .None ∧ (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }))
    (htailZ : isAcc = false → reply = .None ∧
      (c6.state ≠ .Closed → c' = { c6 with incarnation.ack_owed := true, owes := true }) ∧
      (c6.state = .Closed → c' = c6)) :
    c'.recv = c6.recv := by
  cases isAcc
  · obtain ⟨-, h1, h2⟩ := htailZ rfl
    by_cases hc : c6.state = .Closed
    · rw [h2 hc]
    · rw [h1 hc]
  · obtain ⟨-, h1, h2⟩ := htail rfl
    by_cases hc : c6.state = .Closed
    · rw [h1 hc]
    · obtain ⟨u, -, h⟩ := h2 hc
      rw [h]

/-- A control bit's test in the flag octet is the bit `arrive.has` reads. -/
theorem and_ne_zero_eq {f b : U8} {v : Bool} (hh : arrive.has f b = ok v) :
    ((f &&& b) != 0#u8) = v := by
  cases v
  · rw [and_zero_of_flag hh rfl]; rfl
  · exact TcpLayerTopDataGeneralGoTextSpec.ne_zero_of_flag hh rfl

/-- The urgent part of the text stage carries over from the FIN-free twin
(`arrive_text_untaken_twin`): `finFree` keeps URG, SEG.SEQ and SEG.UP. -/
theorem urgentPost_of_twin {c5 c0 c6 : conn.Conn B E} {sg : arrive.Seg}
    (h0 : TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c0
      (TcpLayerTopCloseArriveFinTake.finFree sg))
    (st : c6.state = c0.state) (rc : c6.recv = c0.recv)
    (us : c6.recv_cold.urgent_signaled = c0.recv_cold.urgent_signaled)
    (rp : c6.reports = c0.reports) :
    TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg := by
  have hu : (((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.URG) != 0#u8) =
      ((sg.flags &&& arrive.URG) != 0#u8) := by
    rw [and_ne_zero_eq (TcpLayerArrive.has_urg _), and_ne_zero_eq (TcpLayerArrive.has_urg _),
      TcpLayerTopCloseArriveFinTake.finFree_urg]
  unfold TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost at h0 ⊢
  rw [hu] at h0
  rw [st, rc, us, rp]
  exact h0

/-- What `go_text_stage_any` reads of the segment's FIN, from `FinUntaken` and the receive
variables the tail keeps (`go_tail_recv`). -/
theorem fin0_any {c c6 c' : conn.Conn B E} {sg : arrive.Seg} {s : Segment}
    (hseg : SegRel sg s) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' s)
    (hrecv : c'.recv = c6.recv) :
    (sg.flags &&& arrive.FIN) = 0#u8 ∨
      (c6.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62) ∨
      (c6.recv.fin = false ∧ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62 ∧
        (sg.text.val = 0 ∨ c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)) := by
  have hlt : sg.text.val < 2 ^ 62 := Nat.lt_of_le_of_lt hseg.text_le (by omega)
  rcases hfin with h | ⟨h1, h2⟩
  · exact Or.inl (and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact h))
  · by_cases hk : TcpLayerArrive.KeptFin c
    · refine Or.inr (Or.inr ⟨hrecv ▸ h1, hk, hlt, ?_⟩)
      rcases h2 with h2 | h2
      · exact absurd hk h2
      · rw [← hseg.seq_toNat, hseg.text]
        exact h2
    · exact Or.inr (Or.inl ⟨hrecv ▸ h1, hk, hlt⟩)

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
  (TcpLayerTopDataProcText.MarkerKept c5 c6 ∨ c6.recv_cold.early_fin.val < c6.recv.edge.val)

end Slice

end TcpLayerTopDataGeneralGo
