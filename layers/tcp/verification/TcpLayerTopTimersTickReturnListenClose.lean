import TcpLayerTopTimersTickReturnListenStep
import TcpLayerTopTimersTickFrameLog
import TcpLayerTopTimersTickCloseSlot
import TcpLayerTopTimersTickCloseRow
import TcpLayerTopHandshakeSynRecvCloseBlocked
import TcpLayerTopHandshakeSynRecvCloseStep

/-! # Phase 4 (`TcpLayerTopTimersTickReturnListenClose`): an R2 return to LISTEN that closes

RFC 9293 section 3.10.7.4 with the host's listener rule (`ToListenOk`, v2.2): a passively
opened SYN-RECEIVED connection whose R2 timer runs out returns to LISTEN, but when another
record already listens on an overlapping bound of its port the record closes instead. The
Rust does the same: `Conn::tick` puts the row back in LISTEN (`listen_again`) and
`settle_listen` finds the conflicting LISTEN row (`ListenConflict`) and closes the returned
row in place (`close_row`).

`return_listen_close_step`: the record's log ends with the R1 negative advice, the R1 report
when fresh, the expiry and the deletion `toListenTimeout`, with no log after it
(`TcpLayerTopTimersTickReads.hostReads_append_tick`, `ToListenOk`'s closing case); the slot
keeps the CLOSED row; `TcpTopRel` holds of the host `settle_listen` leaves with the flags
raised (Frame B, `TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEntry_time closeEntry_quiet)
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs listen_record SynRetryMatches)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnListenClose

section

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The row `close_row` makes (`TcpLayerTopTimersTickRow.close_row_spec`), with the reopen
state `rs2` it resets to. -/
abbrev closedOf (R : conn.Conn Bf Rn) (rs2 : conn.ReopenState) : conn.Conn Bf Rn :=
  { TcpLayerTopCloseSpec.closedRow R with reopen := rs2 }

/-- **An R2 return to LISTEN that `settle_listen` closes.** -/
theorem return_listen_close_step_with_timing {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back back2 : Option (conn.Conn Bf Rn) → Rw} {rs rs2 : conn.ReopenState} {cm : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hrs2 : rs2.from_tw = false ∧ rs2.saved = none)
    (hcold : ColdMaskSound (listenOf rowI rs cm))
    (hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port
      row.bound)
    (hmut2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some (listenOf rowI rs cm)))
      at_ = ok (some (listenOf rowI rs cm), back2))
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm)
          { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l
        (retEvs at_ row now (r1Fresh rowI)) now.val now.val := by
  obtain ⟨kao, kaf, ka, ut, it, wt, rfl⟩ := idleKept_eq hk
  set nm := slotRecordId at_ row with hnm_def
  set p := endsToPair row.ends with hp_def
  set t := now.val with ht_def
  set rI : conn.Conn Bf Rn := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) with
    incarnation.keep_alive_owed := kao, incarnation.keep_alive_from := kaf,
    incarnation.timers := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn).timers with idle := it, wake := wt },
    incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } with hrI_def
  set fresh := r1Fresh rI with hfresh_def
  set R := listenOf rI rs cm with hR_def
  set row2 := closedOf R rs2 with hrow2_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = t := by rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    rw [ht_def, ← hnow]; exact hci.host_time_le
  -- the slot after `settle_listen` closed the LISTEN row
  have hup0 := slotUpdate_raise (laws := laws) (row1 := R) hmut
  obtain ⟨hcnt2, hread2⟩ := laws.rows.2.1 _ at_ R back2 hmut2 row2
  have hup : SlotUpdate mem s (raiseFlags R { s with rows := back2 (some row2) }) at_ row2 :=
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl
      count := hcnt2.trans hup0.count
      other := fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) j = _
        rw [hread2 j]
        simp only [hj, ↓reduceIte]
        exact hup0.other j hj
      at_row := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) at_ = _
        rw [hread2 at_]
        simp }
  have hE := retAll_close t fresh
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := nm) (p := p) hE
  -- the queued reports
  obtain ⟨prs0, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
  have hrpr := TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 (A := rI) (B := row2) rfl
  have hpend := TcpLayerTopTimersTickReturnEvents.pending_r1 (A := rI) (B := row2) rfl
    (hp2 at_ row hslot)
  refine (fun framed => by
    obtain ⟨postRel, postCs, postReads, postRows, postNb, postDue, sameOther, timing⟩ := framed
    exact ⟨postRel, TcpLayerTopTimersTickShared.at_of_time_list _ htime,
      (fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩),
      postCs, postReads, postRows, postNb, postDue, sameOther,
      timing postRel.clock_inv postRel.host_queue postRows⟩)
    (TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (hdtw := fun _ _ hne _ => absurd (show row2.state = .Closed from rfl) hne)
      (recordsFit := fun postCs =>
      ClockInv mem laws config.receive_bytes key
        (raiseFlags R { s with rows := back2 (some row2) }) (l ++ retEvs at_ row now fresh) →
      HostQueueInv mem laws (raiseFlags R { s with rows := back2 (some row2) })
        (l ++ retEvs at_ row now fresh) →
      RowsInv mem laws config key (raiseFlags R { s with rows := back2 (some row2) })
        postCs (l ++ retEvs at_ row now fresh) →
      OnTime (tcpHostForm config.receive_bytes key) l (retEvs at_ row now fresh) t t) hRel hslot hup raiseFlags_ro
    raiseFlags_ao rfl rfl rfl rfl (by rw [hst]; exact fun h0 => by cases h0) (Or.inr rfl)
    (fun h0 => absurd rfl h0) hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close
      (TcpLayerTopTimersTickReturnEnded.retAll_close now.val fresh)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared_of_close
      (TcpLayerTopTimersTickReturnEnded.retAll_close now.val fresh))
    hxopen (by rw [hnow]; exact hxtime) hsilent
    (by rw [hnow]; exact htime) howed (TcpLayerTopTimersTickReturnEvents.retEvs_prs hrpr) hpend hR hRows hnb hdueBefore ?_)
  intro hold
  obtain ⟨pre, inc, net, hcs, hm, hnet, htr0, htw, hnreop, _, _, haw_l, _, hend⟩ :=
    listen_record hR hRows hold hnow hlat hhost_t
      hst hop hnotw hmax retry hr2 hno hrt hsyn_pa
  obtain ⟨hokE, hclE, hfE⟩ := hend fresh
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have := hold.slot_wf.early_rows
  have := hold.slot_wf.recv_storage
  have := hold.slot_wf.sacked_rows
  have := hold.slot_wf.send_storage
  have a1 := hold.slot_wf.recv_ring
  have a2 := hold.slot_wf.send_ring
  have a7 := hold.slot_wf.sack_board
  -- another record listens on an overlapping bound: the record closes
  have notBlocked := TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict hR hRows hconf haw_l
  have hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc]) := by
    have h0 := (hR.1 nm hnm).2.2.2.1
    rw [hcs] at h0; exact h0
  have hre := TcpLayerTopHandshakeSynRecvCloseStep.incReopens_snoc_end inc
    (endInc inc (retEntries t fresh) t) pre hre0 (hm.syn_recv_not_resumed hst) rfl hnreop
  have hR' := TcpLayerTopTimersTickReads.hostReads_append_tick hR hnm hcs (hm.pair_eq hft)
    (retAll t fresh) hhost_t (fun e he => closeEntry_time (hE e he))
    (fun e he => by
      rw [retAll, List.mem_append, List.mem_singleton] at he
      rcases he with earlier | rfl
      · exact TcpLayerTopTimersTickReturnEnded.retEntries_quiet t fresh e earlier
      · trivial)
    (fun _ => Or.inr ⟨by
        show nextStart (endInc inc (retEntries t fresh) t).toConn = .listen
        rw [endInc_eq]
        exact TcpLayerTopTimersTickShared.nextStart_toListenTimeout_listen
          (c := extendMany inc ((retEntries t fresh).map Ev.entry)) hnreop,
      by simp [retAll], notBlocked⟩)
    hokE hre
  -- the CLOSED row's slot facts
  have hcmR : ColdMaskSound R :=
    hcold
  have hcold2 : ColdMaskSound row2 :=
    TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := R) (row1 := row2) rfl
      (fun hc => hcmR.1 (TcpLayerTopTimersTickCloseRow.coldTx_close_row (row := R) (row1 := row2)
        hc rfl rfl rfl rfl rfl rfl rfl (le_refl _) rfl))
      (fun hc => hcmR.2 (TcpLayerTopTimersTickCloseRow.coldRx_close_row (row := R) (row1 := row2)
        hc rfl rfl (le_refl _) hrs2.1 rfl rfl rfl rfl rfl))
  refine ⟨csAppend cs nm pre inc ((retAll t fresh).map Ev.entry),
    endInc inc (retEntries t fresh) t, ?_, fun n hn => by simp only [csAppend]; exact ite_eq_right hn, ?_, hfE.1, hfE.2.1,
    hfE.2.2, ?_, fun _ => hclE, (fun h0 => absurd rfl h0), ?_⟩
  · rw [toHostLog_append, hhost]; exact hR'
  · intro c hc
    have hc' : c ∈ pre ++ [extendMany inc ((retAll t fresh).map Ev.entry)] := by
      simpa [csAppend, hnm_def] using hc
    simp only [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc | rfl
    · left; rw [hcs, List.dropLast_concat]; exact hc
    · right; rfl
  · exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count (row0 := row) (row1 := row2)
      hold hft rfl (by show now.val ≤ s.clock.val; rw [hnow])
      (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
      (fun h0 => by simp [raiseFlags, hR_def, listenOf, listenRow] at h0)
      hcold2 rfl rfl rfl rfl (TcpLayerTopTimersTickCloseRow.ringWf_cleared a1)
      (TcpLayerTopTimersTickCloseRow.ringWf_cleared a2) a7
      (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _) rfl rfl rfl (Nat.zero_le _)
      rfl rfl rfl rfl rfl rfl rfl
      (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw R.cold_mask).1 rfl rfl rfl rfl

  · intro postClock postQueue postRows
    have activeBefore : ActiveRowInc mem laws s cs l at_ row inc := by
      refine ⟨hslot, ?_, ?_, hm⟩
      · rw [hst]; intro impossible; cases impossible
      · rw [hcs]; simp
    have namesKept : ∀ n, n ∈ names (toHostLog (l ++ retEvs at_ row now fresh)) →
        n ∈ names (toHostLog l) := by
      intro n named
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
      rcases named with old | added
      · exact old
      · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added
        exact hm.in_names
    have activeBack : ∀ j actual current, ActiveRowInc mem laws
        (raiseFlags R { s with rows := back2 (some row2) })
        (csAppend cs nm pre inc ((retAll t fresh).map Ev.entry))
        (l ++ retEvs at_ row now fresh) j actual current →
        j ≠ at_ ∧ slotRecordId j actual ≠ slotRecordId at_ row ∧
          ActiveRowInc mem laws s cs l j actual current := by
      intro j actual current active
      rcases (slot_cases hup hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨different, oldSlot⟩
      · exact False.elim (active.2.1 rfl)
      · have otherId : slotRecordId j actual ≠ nm :=
          fun same => different (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
        have lastBefore : (cs (slotRecordId j actual)).getLast? = some current := by
          simpa only [csAppend, ite_eq_right otherId] using active.2.2.1
        exact ⟨different, otherId, oldSlot, active.2.1, lastBefore,
          TcpLayerTopTimersTickNow.rmi_last_of_slot
            (slotInv_of_invs hci hRel.host_queue hRows hnb hdueBefore oldSlot)
            active.2.1 lastBefore⟩
    refine TcpLayerTopCloseHelpers.onTime_of_close_abort_step
      (inc' := endInc inc (retEntries t fresh) t) hci hR hRows postClock postQueue
      (by rw [toHostLog_append, hhost]; exact hR') postRows
      (by rw [hnow]) (by show s.clock.val ≤ t; rw [hnow]) activeBefore hcs
      (by simp only [csAppend, ← hnm_def, ↓reduceIte]; rfl)
      (fun n different => by simp only [hnm_def, csAppend, ite_eq_right different]) namesKept rfl
      (fun j actual current active => Or.inr (activeBack j actual current active)) ?_ ?_
    · right
      refine ⟨[.closed t .toListenTimeout], ?_, ?_, ?_, by simp, hclE.1⟩
      · exact TcpLayerTopTimersTickReturnEnded.proto_endInc inc t
          (TcpLayerTopTimersTickReturnEnded.proj_retEntries t fresh)
      · intro e member rx eq
        obtain rfl := List.mem_singleton.mp member
        cases eq
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        rfl
    · intro event member time err same
      subst event
      cases (hsilent _ member).1

theorem return_listen_close_step {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back back2 : Option (conn.Conn Bf Rn) → Rw} {rs rs2 : conn.ReopenState} {cm : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hrs2 : rs2.from_tw = false ∧ rs2.saved = none)
    (hcold : ColdMaskSound (listenOf rowI rs cm))
    (hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port
      row.bound)
    (hmut2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some (listenOf rowI rs cm)))
      at_ = ok (some (listenOf rowI rs cm), back2))
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm)
          { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨postRel, atNow, owned, postCs, postReads, postRows, postNb, postDue, sameOther, _⟩ :=
    return_listen_close_step_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hst hop
      hnotw hmax retry hr2 hno hk hrs2 hcold hconf hmut2 hrt hsyn_pa
  exact ⟨postRel, atNow, owned, postCs, postReads, postRows, postNb, postDue, sameOther⟩

#print axioms return_listen_close_step_with_timing

#print axioms return_listen_close_step

end

end TcpLayerTopTimersTickReturnListenClose
