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
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Fields.FSndSync
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.UserTimeoutMask
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Cookie.Tag

/-! # The SYN-RECEIVED crossing SYN,ACK: the per-slot clauses of the final row

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: the SYN-RECEIVED
row of a simultaneous open, awaiting the first SYN,ACK crossing its SYN,
answers it with an ACK (owed, `owes`) and takes the options it completes.

`finalRow_procRowOk`: `ProcRowOk` of the row it leaves
(`TcpLayerTopHandshakeSynRecvCrossingRowFields.finalRow`) for the record's last
log read under `a'` (`crossingInc inc a' x m`), from the relation before the
arrival at its slot and that row's match. The row owes its ACK, which
discharges the `DueInv` clauses; the send side, the timers and the idle
state stay; the receive window shift turns on with window scaling (RFC 7323
section 2.2: Rcv.Wind.Shift is the one our SYN offered).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvCrossingRowFields

set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCrossingRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `ProcRowOk` of the row the crossing SYN,ACK leaves on the SYN-RECEIVED row
`row` of slot `at_`, given that row's match against the record after it. -/
theorem finalRow_procRowOk {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {eff : U64} {k : Took}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hHoldClock : EcnHoldClock row s.clock)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (F : RowFacts (bufLaw laws) row x eff k)
    (hcold : ColdMaskSound (finalRow row eff k))
    (hch : k.ch.count.val ≤ row.settings.challenge_limit.val)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hpass : passiveOpen inc.proto = false)
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ row) inc.pair x m]) (slotRecordId at_ row)
      (finalRow row eff k) (crossingInc inc a' x m)) :
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ [procEv (slotRecordId at_ row) inc.pair x m]) at_
      (finalRow row eff k) (crossingInc inc a' x m) := by
  have hst := F.state
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hcl : row.state ≠ .Closed := by rw [hst]; intro h; cases h
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := ⟨hslot, hcl, (by rw [hcs]; simp), hm⟩
  have hnow := F.now
  have hsent := F.sent
  have huna := F.una
  have hunaV : row.send.una.val = row.send.iss.val := by rw [huna]
  have o_four := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨o_cyc, o_iu, o_un, o_nm, o_lim, o_mu, o_wnd, o_mw, o_ss, o_rs, o_irs, o_in, o_ne, o_rw,
    o_rw2, o_el, o_valid, o_bnd, o_rlo, o_rhi, o_kaf, o_us, o_os, o_lh, o_tx, o_cwf, o_fin, o_room,
    o_ps, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  have hfromtw : row.reopen.from_tw = false := by
    cases h : row.reopen.from_tw
    · rfl
    · obtain ⟨_, passive, _⟩ := hRows.reopen_saved_sync at_ row inc hact h
      have hp := (hm.syn_recv_passive hst).mpr passive
      rw [hpass] at hp
      cases hp
  -- The receive window shift.
  have hrshift : k.rsh.val = (match k.sc with
      | .On => tcpShiftFor config.receive_bytes.val
      | .Off => 0) := by
    obtain ⟨hsc, -, hrs⟩ := F.ws_keep
    have old := hRows.receive_shift_sync at_ row hslot hft
    rw [hst] at old
    rw [hsc, hrs]
    revert old
    cases row.agreed.scaling <;> exact id
  have hss14 : k.ss.val ≤ 14 := by
    rw [F.ws_keep.2.1]; exact o_ss
  have hrs14 : k.rsh.val ≤ 14 := by
    rw [F.ws_keep.2.2]; exact o_rs
  have hrw2 : row.recv.edge.val - row.recv.next.val ≤ 65535 * 2 ^ k.rsh.val := by
    have h1 : 1 ≤ 2 ^ k.rsh.val := Nat.one_le_two_pow
    have h2 : 65535 * 2 ^ row.agreed.receive_shift.val ≤ 65535 * 2 ^ k.rsh.val ∨
        row.recv.edge.val - row.recv.next.val ≤ 65535 := by
      left
      rw [F.ws_keep.2.2]
    rcases h2 with h2 | h2
    · omega
    · have : 65535 ≤ 65535 * 2 ^ k.rsh.val := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hcwf : CongestionWf (finalRow row eff k).congestion (finalRow row eff k).cc.cubic := by
    obtain ⟨c1, c2, c3⟩ := o_cwf
    refine ⟨?_, c2, c3⟩
    show k.cmss.val ≤ 65535
    rw [F.ts_keep.2.2.2.2.2]; exact c1
  exact {
    toRowClauses := (hRows.rows at_ row hslot).frame [.coldMask, .coldTx, .coldRx, .stamps,
        .receiveShift, .scaling, .recvFin, .recvNext, .recvEdge, .recvLen, .earlyLen,
        .offerTimestamps, .activeTsOffer]
      (by row_same <;> first | (rfl))
      (by
        row_rest
        case coldMaskSound =>
          exact hcold
        case estRecvFin =>
          exact fun h => absurd (show row.state = .Established from h) (by rw [hst]; intro h; cases h)
        case tsOffsetSync =>
          exact (hRows.ts_offset_sync at_ row hslot).of_stamps (fun _ => hft)
            (show row.state ≠ .SynSent by rw [hst]; nofun) rfl rfl F.ts_keep.1
        case receiveShiftSync =>
          exact fun _ => by
            show k.rsh.val = (match row.state, k.sc with
              | .SynSent, _ => tcpShiftFor config.receive_bytes.val
              | _, .On => tcpShiftFor config.receive_bytes.val
              | _, .Off => 0)
            rw [hst, hrshift]
            cases k.sc <;> rfl
        case preSyncClean =>
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
            exact absurd (show row.state = _ from h) (by rw [hst]; intro h; cases h))
    slot_wf := by
      refine { (hRows.slot_wf at_ row hslot) with
          challenge_le := hch
          closed := fun h => absurd (show row.state = .Closed from h) hcl
          listener := fun h => absurd (show row.state = .Listen from h) (by rw [hst]; intro h; cases h)
          connected := fun _ => ?_ }
      exact ⟨o_cyc, o_iu, o_un, o_nm, o_lim, o_mu, o_wnd, o_mw, hss14, hrs14, o_irs, o_in, o_ne, o_rw,
        hrw2, o_el, o_valid, o_bnd, o_rlo, o_rhi,
        (show row.keep_alive_from.val ≤ eff.val by omega),
        (show row.retrans.una_since.val ≤ eff.val by omega),
        (show row.outstanding_since.val ≤ eff.val by omega),
        (show row.last_heard.val ≤ eff.val by omega), o_tx, hcwf, o_fin, o_room,
        (by
          rcases o_ps with h | h
          · exact Or.inl h
          · exact Or.inr (show row.retrans.probe_since.val ≤ eff.val by omega)),
        hmatch', o_gen⟩
    rto_floor := fun hne => by
      obtain ⟨t, h1, h2⟩ := hNB.rto_floor at_ row inc hact hne
      exact ⟨t, show t ≤ eff.val by omega, h2⟩
    persist_floor := fun hne => by
      obtain ⟨t, h1, h2⟩ := hNB.persist_floor at_ row inc hact hne
      exact ⟨t, show t ≤ eff.val by omega, h2⟩
    persist_at_una := fun hne => by
      rcases hNB.persist_at_una at_ row inc hact hne with h | ⟨hs, hb⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, show row.timers.persist.val ≤ s'.clock.val + 1 by omega⟩
        show k.st = .On
        rw [F.ts_keep.1]; exact hs
    time_wait_exact := fun h => absurd (show row.state = .TimeWait from h) (by rw [hst]; intro h; cases h)
    time_wait_only := fun _ => hNB.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hst])
    user_timeout_valid := hNB.user_timeout_valid at_ row hslot
    idle_positive_and_eligible := fun hne => by
      obtain ⟨h1, t, h2, h3⟩ := hNB.idle_positive_and_eligible at_ row hslot hne
      exact ⟨h1, t, show t ≤ eff.val by omega, h3⟩
    idle_deadlines_exact := by
      obtain ⟨e1, e2, e3, e4, e5⟩ := hNB.idle_deadlines_exact at_ row hslot
      exact ⟨e1, e2, e3, fun on => ⟨(e4 on).1, (e4 on).2.trans (userTimeoutDeadline_mask row F.deferred).symm⟩,
        KaOwedDue.frame e5 rfl rfl rfl rfl rfl rfl rfl
          (by show row.now.val ≤ eff.val; omega) (ready := fun _ _ => .inl rfl)⟩
    rtt_min_floor := hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := hNB.timers_wake_eq at_ row hslot
    owed_conn_replies := fun _ => Or.inl (Or.inl rfl)
    active_open_syn_due := fun h => absurd (show row.state = .SynSent from h) (by rw [hst]; intro h; cases h)
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨hcl, (show row.state ≠ .Listen by rw [hst]; intro h; cases h),
        (show row.state ≠ .SynSent by rw [hst]; intro h; cases h), Or.inl ⟨rfl, rfl⟩⟩
    unacked_rto_armed := fun _ _ => ⟨show row.send.una.val < row.send.max.val by omega, Or.inl (Or.inl rfl)⟩
    unacked_retransmit_armed := fun hlt => by
      rcases hDue.unacked_retransmit_armed at_ row inc hact hlt with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (h2.of_frame (Nat.le_refl _) id hclk))
      · exact absurd h3 (by rw [hst]; intro h; cases h)
    zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl (Or.inl rfl), fun _ => Or.inl (Or.inl rfl)⟩
    window_waits := .of_opening hmatch' (.inr (.inr hst))
    fin_queued_progress := fun _ => Or.inl (Or.inl rfl)
    fin_queued_ready := fun _ _ _ _ => .inl (Or.inl rfl)
    text_kept := .of_ready (Or.inl rfl)
    resend_kept := .of_ready (Or.inl rfl)
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl rfl)
    pending_reset_tracked := fun _ => rfl
    pending_report_pullable := fun h => absurd hmatch'.no_pending_obl h
    from_tw_clear := hfromtw
    ecn_hold_clock := hHoldClock.of_frame rfl id rfl hclk (fun _ => rfl)
      (by show row.now.val ≤ eff.val; omega)
    fresh_isn := FreshIsnClock.of_sent fun h => by
      have hv := congrArg UScalar.val h
      change row.send.max.val = row.send.iss.val at hv
      have := F.sent
      omega }

#print axioms finalRow_procRowOk

end TcpLayerTopHandshakeSynRecvCrossingRow
