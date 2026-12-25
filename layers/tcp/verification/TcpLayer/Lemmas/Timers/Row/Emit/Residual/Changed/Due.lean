import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.WindowWaits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Late.Unsent
import TcpLayer.Lemmas.Stream.HeldNotPrepared
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersRowEmitResidual: ChangedDue after the emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emit_open_local_addr emit_open_source_sel_of_no_wildcard
  emit_locAddr_of_consistent emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs sentCore_four_not_tw
  rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PostSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **Discharge of `ChangedDue`** across `Layer.emit`:
* `owed_conn_replies`, `active_open_syn_due`, `fin_queued_progress`, `fin_queued_ready`,
  `unsent_progress`, `pending_reset_tracked`, all `ACK`-clear `ack_deadline_armed`,
  all occupying-send `unacked_rto_armed` / `zwp_armed`, and all `una = next` `zwp_armed`
  are **100% unconditional**;
* one side condition remains: `h_unacked_rx_le` (unacked `rx` stays within
  `le32` of `row.recv.next` when `ACK` is set); a non-occupying segment keeps the
  pre-emit `DueInv.unacked_retransmit_armed` clause. -/
theorem changedDue_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hDue : DueInv deviceMtu mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hclk : s''.clock = s'.clock)
    (holdClock : EcnHoldClock row s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hno_rst : tx.seg.header.flags.rst = false)
    (hack_bit : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 → tx.seg.header.flags.ack = true)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (h_unacked_rx_le :
      (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      ∀ idx rx q, idx < inc.proto.length →
        inc.proto[idx]? = some (.received rx) →
        TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
        TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
          (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q →
        (∀ k t, idx < k → k < inc.proto.length → inc.proto[k]? = some (.sent t) →
          TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx t = false) →
        le32 q.next (UInt32.ofNat row.incarnation.recv.next.val) = true)
    (gate : TcpLayerTopStreamResendGate.ResendGate row s'.clock s'.built.plan) (owes : row.owes = true)
    (answered : RetransmittedOnExpiry (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) ∨ Rewound row')
    (stamps : StampsBehind row')
    (buffered : row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    {matched : Prop} (wf' : ConnectedRowWfWith laws matched row') (clock : row.now = s'.clock) (dated : row.retrans.una_since.val ≤ s'.clock.val)
    (time : tx.t = s'.clock.val)
    (start : (0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send.una.val ≤ s'.built.plan.seq.val) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedDue deviceMtu mem laws s'' cs' (l ++ evs) at_ row' inc2 := by
  intro nm evs sfx inc2 cs'
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have hnc : row.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have ⟨hnc', hnl'⟩ := hcore.ne_closed_listen hft
  have hact0 : ActiveRowInc deviceMtu mem laws s' cs l at_ row inc :=
    ⟨hslot, hnc, by rw [hcs_nm]; simp, hrm0⟩
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag' : inc2.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hfar_val : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hready_of_owes : row'.owes = row.owes → RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    intro how hr
    rcases hr with ho | hd
    · exact Or.inl (how.trans ho)
    · exact Or.inr (by dsimp only [conn.Conn.cold_mask] at hd ⊢; rw [hcore.deferred_bit_eq]; exact hd)
  have persistServes :
      TcpLayerTopTimersWaits.Waits row' → row'.send.max = row'.send.una →
      row'.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ s''.clock.val + max 1000 row'.rtt.rto.val := by
    intro waits hmx
    dsimp only [conn.Conn.send] at hmx
    dsimp only [conn.Conn.timers, conn.Conn.rtt]
    have hp := hpost.persist_eq
    rcases hp.2 ⟨waits, hmx⟩ with ⟨hkept, hne0, _⟩ | harm
    · exact Or.inl (by rwa [hkept])
    · by_cases hne_p : row'.incarnation.timers.persist ≠ seq.FAR
      · exact Or.inl hne_p
      · right
        have hpf : row'.incarnation.timers.persist = seq.FAR := Classical.not_not.mp hne_p
        rw [hpf] at harm
        have hpd_le : TcpLayerTopTimersEmitRow.persistDelay row' ≤ max 1000 row'.incarnation.rtt.rto.val := by
          unfold TcpLayerTopTimersEmitRow.persistDelay
          exact le_trans (Nat.min_le_left _ _) (Nat.le_max_right _ _)
        rw [hclk]; omega
  have hpersist_or_sat :
      0 < row'.send_buffer.len.val → row'.send.max = row'.send.una →
      row'.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ s''.clock.val + max 1000 row'.rtt.rto.val := by
    intro hlen hmx
    refine persistServes (.of_text ?_) hmx
    dsimp only [conn.Conn.send] at hmx
    have hbnd' : row'.incarnation.send.una.val ≤ row'.incarnation.send.next.val ∧
        row'.incarnation.send.next.val ≤ row'.incarnation.send.max.val := by
      refine ⟨?_, ?_⟩
      · rw [hcore.send_una_eq, hcur.next_val]
        have h1 : row.send.una.val ≤ row.send.next.val :=
          ((hRows.slot_wf at_ row hslot).connected hft).una_le_next
        split; exact h1; exact le_trans h1 (Nat.le_max_right _ _)
      · rw [hcur.next_val, hcur.max_val]
        have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
        split <;> omega
    have := congrArg UScalar.val hmx
    omega
  have hrto_armed_of_occ :
      (0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s''.clock := by
    intro hocc
    obtain ⟨_, _, _, armed⟩ := sent_retransmit_armed _ _ _ _ s'.clock row row' s'.built
      ready.rto_ge (Or.inl hocc) hsent
    rw [hclk]
    rcases armed with finite | allocated | ⟨held, oldFar⟩
    · exact .inl finite
    · exact .inr (.inl allocated)
    · exact .inr (.inr ⟨hpost.ecn_hold_kept.trans held,
        (holdClock hft (ready.occupied_not_time_wait hocc) held).1 oldFar⟩)
  have hprog' : RtoProgressClock row s'.clock → RtoProgressClock row' s''.clock := fun hp =>
    hp.of_frame (by dsimp only [conn.Conn.rtt]; rw [hcore.rtt_eq])
      (fun h => hpost.ecn_hold_kept.trans h) (le_of_eq (by rw [hclk]))
  have hfin_kept : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
      row'.incarnation.send.fin = row.incarnation.send.fin := by
    intro hsf0
    have hfin_cond : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) =
        false := by
      rw [hsf0]; rewrite [arrive.FIN_eq]; decide
    have hf := hpost.fin_eq
    rw [hfin_cond] at hf
    simpa using hf
  -- A non-occupying segment: the pre-emit timer clause carries over (`DueInv.unacked_retransmit_armed`).
  have h_pure_retransmit :
      s'.built.plan.text = 0#u64 →
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
      row.send.una.val < row.send.max.val →
      row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s''.clock := by
    intro _ hsf0 hlt0
    rcases hDue.unacked_retransmit_armed at_ row inc hact0 hlt0 with hret0 | hsat0 | hL
    · obtain ⟨_, _, _, harm⟩ := sent_retransmit_armed_of_finite_hold _ _ _ _ s'.clock row row' s'.built
        ready.rto_ge (fun _ => hret0) (Or.inr (Or.inl hret0)) hsent
      rw [hclk]
      rcases harm with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (hprog' hsat0)
    · exfalso; rw [hL] at hft; cases hft
  have h_pure_ack_rto :
      s'.built.plan.text = 0#u64 →
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
      row.send.una.val < row.send.max.val →
      row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s''.clock ∨
        RowReadyOrDeferred row' := fun h1 h2 h3 =>
    (h_pure_retransmit h1 h2 h3).imp_right Or.inl
  refine
    { owed_conn_replies := fun _ hne => ?_
      active_open_syn_due := fun _ hss' hni' => ?_
      ack_deadline_armed := fun idx rx _ hidx hneeds hno_ack => ?_
      unacked_rto_armed := fun t0 _ heo => ?_
      unacked_retransmit_armed := fun _ hlt' => ?_
      zwp_armed := fun b _ hpw hbuf => ?_
      window_waits := fun _ => windowWaits_after_emit (hDue.window_waits at_ row inc hact0) hact0.2.2.2 hrm' hft' wf' ready hsent hcore hcur
        hpost clock dated time owes start
      fin_queued_progress := fun _ hfq' => ?_
      fin_queued_ready := fun _ hfq' hum' hbuf0' hfree' => ?_
      text_kept := fun _ => ?_
      resend_kept := fun _ => ?_
      unsent_progress := fun _ _ _ hbuf' hum' => ?_
      pending_reset_tracked := fun hres => by
        exfalso; exact hres (hcore.reset_eq.trans (hRows.live_no_reset at_ row hslot hnc)) }
  · -- `owed_conn_replies`
    have hne0 : owedReplies inc.agreed inc.proto ≠ [] := by
      rw [hag', hproto'] at hne
      exact owedReplies_ne_nil_of_snoc_sent inc.agreed inc.proto tx hne
    obtain ⟨r, hr⟩ : ∃ r, r ∈ owedReplies inc2.agreed inc2.proto :=
      match h : owedReplies inc2.agreed inc2.proto with
      | [] => absurd h hne
      | r :: _ => ⟨r, List.mem_cons_self ..⟩
    have how : row'.owes = row.owes := by
      rcases hrm'.owed_sync hft' r hr with ⟨_, _, hao, _⟩ | ⟨_, hao, -⟩ | ⟨_, hni⟩
      · exact hpost.owes_kept (Or.inl hao)
      · exact hpost.owes_kept (Or.inl hao)
      · exact hpost.owes_kept (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hni))))))
    rcases hDue.owed_conn_replies at_ row inc hact0 hne0 with rowReady | held
    · exact Or.inl (hready_of_owes how rowReady)
    · exact absurd held (TcpLayerTopStreamHeld.not_prepared ready gate)
  · -- `active_open_syn_due`
    have how : row'.owes = row.owes :=
      hpost.owes_kept (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hni'))))))
    have hss : row.state = .SynSent := by
      rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
      · exact e.symm.trans hss'
      · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
      · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
      · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
    have hni : row.send.next = row.send.iss := by
      apply UScalar.eq_of_val_eq
      dsimp only [conn.Conn.send]
      have h1 : row'.incarnation.send.next.val = row'.incarnation.send.iss.val := congrArg UScalar.val hni'
      rw [hcore.send_iss_eq, hcur.next_val] at h1
      have h2 : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := ready.iss_next
      split at h1 <;> omega
    rcases hDue.active_open_syn_due at_ row inc hact0 hss hni with hready | ⟨hlt_um, hret | hsat⟩
    · exact Or.inl (hready_of_owes how hready)
    · have hlt_um' : row'.send.una.val < row'.send.max.val := by
        dsimp only [conn.Conn.send] at hlt_um ⊢
        rw [hcore.send_una_eq, hcur.max_val]
        exact lt_of_lt_of_le hlt_um (Nat.le_max_right _ _)
      obtain ⟨_, _, _, harm⟩ := sent_retransmit_armed_of_finite_hold _ _ _ _ s'.clock row row' s'.built ready.rto_ge
        (fun _ => hret) (Or.inr (Or.inl hret)) hsent
      rw [hclk]
      exact Or.inr ⟨hlt_um', harm⟩
    · have hlt_um' : row'.send.una.val < row'.send.max.val := by
        dsimp only [conn.Conn.send] at hlt_um ⊢
        rw [hcore.send_una_eq, hcur.max_val]
        exact lt_of_lt_of_le hlt_um (Nat.le_max_right _ _)
      exact Or.inr ⟨hlt_um', Or.inr (by dsimp only [conn.Conn.rtt]; rw [hclk, hcore.rtt_eq]; exact hsat)⟩
  · -- `ack_deadline_armed`
    rw [hproto'] at hidx
    rw [hproto', hag'] at hneeds hno_ack
    have hlt : idx < inc.proto.length := by
      have hlen : idx < inc.proto.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hidx).1; simpa using this
      by_contra hge
      have heq : idx = inc.proto.length := by omega
      subst heq
      rw [List.getElem?_append_right (le_refl _)] at hidx
      simp at hidx
    rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneeds hno_ack
    have hno_ack0 : ∀ k t, idx < k → inc.proto[k]? = some (.sent t) →
        acksRx inc.agreed (inc.proto.take idx) rx t = false := by
      intro k t hik hk
      have hkl : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
      exact hno_ack k t hik (by rw [List.getElem?_append_left hkl]; exact hk)
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · -- `ACK` bit is set on `tx` → `acksRx ... rx tx = true`, contradicting `hno_ack inc.proto.length tx`!
      exfalso
      have htx_at : (inc.proto ++ [Event.sent tx])[inc.proto.length]? = some (.sent tx) := by
        rw [List.getElem?_append_right (le_refl _)]; simp
      have hfalse := hno_ack inc.proto.length tx hlt htx_at
      unfold needsAck at hneeds
      cases hra : receiveArrival inc.agreed (inc.proto.take idx)
          (receiveState inc.agreed (inc.proto.take idx)) rx with
      | none => rw [hra] at hneeds; simp at hneeds
      | some q =>
        have hle := h_unacked_rx_le ha idx rx q hlt hidx hneeds hra (fun k t hik _ hk => hno_ack0 k t hik hk)
        have hack_t := hack_bit ha
        have hack_v := hack_val hack_t
        unfold acksRx at hfalse
        rw [hack_t, hno_rst, hra, hack_v] at hfalse
        simp [hle] at hfalse
    · -- `ACK` bit is clear → `ack_owed` and `timers.ack` unchanged!
      have ha0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp ha
      obtain ⟨hao_eq, _, hta_eq, _, _⟩ := hpost.ack_clear ha0
      obtain ⟨_, _, hnss, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0 hidx hneeds hno_ack0
      have hnss' : row'.state ≠ .SynSent := by
        intro hss'
        apply hnss
        rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
        · exact e.symm.trans hss'
        · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
        · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
        · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
      refine ⟨hnc', hnl', hnss', ?_⟩
      dsimp only [conn.Conn.ack_owed, conn.Conn.cold_mask, conn.Conn.timers] at hdisj ⊢
      rcases hdisj with ⟨hao, how⟩ | ⟨hao, hdef, hdb⟩ | ⟨hta, hlt_t⟩
      · left
        have hao' : row'.incarnation.ack_owed = true := hao_eq.trans hao
        exact ⟨hao', (hpost.owes_kept (Or.inl hao')).trans how⟩
      · right; left
        have hid : slotRecordId at_ row' = nm := by dsimp only [nm]; unfold slotRecordId; rw [hcore.generation_eq]
        refine ⟨hao_eq.trans hao, by rw [hcore.deferred_bit_eq]; exact hdef, ?_⟩
        rw [hid, hclk]
        rcases hdb with h1 | h2
        · exact Or.inl (TcpLayerTopCloseLog.ackDeferredBelow_mono (fun _ _ hm => List.mem_append_left _ hm) h1)
        · exact Or.inr h2
      · right; right
        exact ⟨hta_eq.symm ▸ hta, by rw [hta_eq]; exact hlt_t⟩
  · -- `unacked_rto_armed`
    have hlt' : row'.send.una.val < row'.send.max.val := by
      unfold earliestOutstanding at heo
      dsimp only at heo
      split at heo
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        obtain ⟨his, hne_un⟩ := hcond
        have hle : row'.send.una.val ≤ row'.send.max.val := by
          dsimp only [conn.Conn.send]
          rw [hcore.send_una_eq, hcur.max_val]; exact le_trans ready.una_max (Nat.le_max_right _ _)
        by_cases him : row'.send.iss.val < row'.send.max.val
        · have hss := hrm'.snd_sync hft' him
          obtain ⟨_, hu_eq, hn_eq, _⟩ := hss
          have hne_val : row'.send.una.val ≠ row'.send.max.val := by
            intro heq; apply hne_un; rw [hu_eq, hn_eq, heq]
          omega
        · exfalso
          have hiu : row'.send.iss.val ≤ row'.send.una.val := by
            dsimp only [conn.Conn.send]
            rw [hcore.send_iss_eq, hcore.send_una_eq]
            exact ((hRows.slot_wf at_ row hslot).connected hft).iss_le_una
          have hmi : row'.send.max.val = row'.send.iss.val := by omega
          have hns := (hrm'.unsent_syn_no_syns hft' hmi).1
          have hnone := (sndState_iss_none_of_ourSyns_nil inc2.agreed inc2.proto hns).1
          rw [hnone] at his; cases his
      · cases heo
    refine ⟨hlt', ?_⟩
    by_cases hocc : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · rcases hrto_armed_of_occ hocc with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · have htxt0 : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by
        have : ¬ 0 < s'.built.plan.text.val := fun h => hocc (Or.inl h)
        change s'.built.plan.text.val = 0; omega)
      have hsf0 : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
        Classical.not_not.mp (fun h => hocc (Or.inr h))
      have hlt0 : row.send.una.val < row.send.max.val := by
        dsimp only [conn.Conn.send] at hlt' ⊢
        rw [hcore.send_una_eq, hcur.max_val] at hlt'
        have heq_end : end1.val = s'.built.plan.seq.val := by
          rw [hcur.end_val, htxt0, hsf0]; simp
        have hsq := ready.plan_facts.seq_le_max
        omega
      rcases h_pure_ack_rto htxt0 hsf0 hlt0 with hret' | hsat' | hready'
      · exact Or.inr (Or.inl hret')
      · exact Or.inr (Or.inr hsat')
      · exact Or.inl hready'
  · -- `unacked_retransmit_armed`
    by_cases hocc : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · exact (hrto_armed_of_occ hocc).imp_right Or.inl
    · have htxt0 : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by
        have : ¬ 0 < s'.built.plan.text.val := fun h => hocc (Or.inl h)
        change s'.built.plan.text.val = 0; omega)
      have hsf0 : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
        Classical.not_not.mp (fun h => hocc (Or.inr h))
      have hlt0 : row.send.una.val < row.send.max.val := by
        dsimp only [conn.Conn.send] at hlt' ⊢
        rw [hcore.send_una_eq, hcur.max_val] at hlt'
        have heq_end : end1.val = s'.built.plan.seq.val := by
          rw [hcur.end_val, htxt0, hsf0]; simp
        have hsq := ready.plan_facts.seq_le_max
        omega
      exact (h_pure_retransmit htxt0 hsf0 hlt0).imp_right Or.inl
  · -- `zwp_armed`
    -- Data in flight: the retransmission timer serves (with or without a probe).
    have rtoProg (hlt' : row'.send.una.val < row'.send.max.val) :
        RowReadyOrDeferred row' ∨ row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s''.clock := by
      by_cases hocc : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · rcases hrto_armed_of_occ hocc with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      · have htxt0 : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by
          have : ¬ 0 < s'.built.plan.text.val := fun h => hocc (Or.inl h)
          change s'.built.plan.text.val = 0; omega)
        have hsf0 : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
          Classical.not_not.mp (fun h => hocc (Or.inr h))
        have hlt0 : row.send.una.val < row.send.max.val := by
          dsimp only [conn.Conn.send] at hlt' ⊢
          rw [hcore.send_una_eq, hcur.max_val] at hlt'
          have heq_end : end1.val = s'.built.plan.seq.val := by
            rw [hcur.end_val, htxt0, hsf0]; simp
          have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
          omega
        rcases h_pure_ack_rto htxt0 hsf0 hlt0 with hret' | hsat' | hready'
        · exact Or.inr (Or.inl hret')
        · exact Or.inr (Or.inr hsat')
        · exact Or.inl hready'
    refine ⟨fun hun => ?_, fun hlt_un => ?_⟩
    · -- SND.NXT = SND.UNA: the persist timer runs only with nothing in flight
      -- (SND.MAX = SND.UNA); after an RTO reset (SND.UNA < SND.MAX) the retransmission timer serves.
      by_cases hmx : row'.send.max = row'.send.una
      · rcases hpersist_or_sat hbuf hmx with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · have hlt' : row'.send.una.val < row'.send.max.val := by
          have hle : row'.send.una.val ≤ row'.send.max.val := by
            dsimp only [conn.Conn.send]
            rw [hcore.send_una_eq, hcur.max_val]; exact le_trans ready.una_max (Nat.le_max_right _ _)
          have : row'.send.max.val ≠ row'.send.una.val := fun e => hmx (UScalar.eq_of_val_eq e)
          omega
        rcases rtoProg hlt' with r | r | r
        · exact Or.inl r
        · exact Or.inr (Or.inr (Or.inl ⟨hlt', r⟩))
        · exact Or.inr (Or.inr (Or.inr r))
    · have hle_nm : row'.incarnation.send.next.val ≤ row'.incarnation.send.max.val := by
        rw [hcur.next_val, hcur.max_val]
        have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
        split <;> omega
      dsimp only [conn.Conn.send] at hlt_un
      exact rtoProg (lt_of_lt_of_le hlt_un hle_nm)
  · -- `fin_queued_progress`
    have how : row'.owes = row.owes :=
      hpost.owes_kept (Or.inr (Or.inl (TcpEffect.finUnsent_queued _ hfq')))
    have hfq0 : row.send.fin = conn.Fin.Queued := by
      have hf := hpost.fin_eq
      change row'.incarnation.send.fin = conn.Fin.Queued at hfq'
      rw [hfq'] at hf
      split at hf
      · cases hf
      · exact hf.symm
    rcases hDue.fin_queued_progress at_ row inc hact0 hfq0 with hr | hlt | hp | hsat
    · exact Or.inl (hready_of_owes how hr)
    · exact Or.inr (Or.inl (by dsimp only [conn.Conn.send] at hlt ⊢; rw [hcore.send_una_eq, hcur.max_val]; omega))
    · by_cases hlt' : row'.send.una.val < row'.send.max.val
      · exact Or.inr (Or.inl hlt')
      · have hum' : row'.send.una = row'.send.max := UScalar.eq_of_val_eq (by
          dsimp only [conn.Conn.send] at hlt' ⊢
          have hle : row'.incarnation.send.una.val ≤ row'.incarnation.send.max.val := by
            rw [hcore.send_una_eq, hcur.max_val]; exact le_trans ready.una_max (Nat.le_max_right _ _)
          omega)
        rcases persistServes (.of_queued hfq') hum'.symm with h1 | h2
        · exact Or.inr (Or.inr (Or.inl (Or.inl h1)))
        · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inr (Or.inr (Or.inr (by dsimp only [conn.Conn.rtt]; rw [hclk, hcore.rtt_eq]; exact hsat)))
  · -- `fin_queued_ready`
    have how : row'.owes = row.owes :=
      hpost.owes_kept (Or.inr (Or.inl (TcpEffect.finUnsent_queued _ hfq')))
    have hfq0 : row.send.fin = conn.Fin.Queued := by
      have hf := hpost.fin_eq
      change row'.incarnation.send.fin = conn.Fin.Queued at hfq'
      rw [hfq'] at hf
      split at hf
      · cases hf
      · exact hf.symm
    have hum0 : row.send.una = row.send.max := UScalar.eq_of_val_eq (by
      dsimp only [conn.Conn.send]
      have h1 : row'.incarnation.send.una.val = row'.incarnation.send.max.val := congrArg UScalar.val hum'
      rw [hcore.send_una_eq, hcur.max_val] at h1
      have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
      omega)
    have hbuf0 : row.send_buffer.len = 0#usize := by
      rw [← hcore.send_buffer_eq]; exact hbuf0'
    exact (hDue.fin_queued_ready at_ row inc hact0 hfq0 hum0 hbuf0
      (hpost.ecn_hold_kept.symm.trans hfree')).imp (hready_of_owes how)
      (fun shut => by
        unfold WindowShut at shut ⊢
        dsimp only [conn.Conn.send] at shut ⊢
        rw [hcore.send_taken_eq, hcore.send_edge_eq, hcore.send_una_eq]; exact shut)
  · -- `text_kept`: with nothing in flight and text left, the segment sent leaves the row owing
    intro _ _ same some_ _ _ _
    refine .inl (Or.inl ((hpost.owes_kept (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))).trans owes))
    have bounds : row'.incarnation.send.next.val ≤ row'.incarnation.send.max.val := by
      rw [hcur.next_val, hcur.max_val]
      have : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
      split <;> omega
    have lower : row'.incarnation.send.una.val ≤ row'.incarnation.send.next.val := by
      rw [hcore.send_una_eq, hcur.next_val]
      have h1 : row.send.una.val ≤ row.send.next.val :=
        ((hRows.slot_wf at_ row hslot).connected hft).una_le_next
      split; exact h1; exact le_trans h1 (Nat.le_max_right _ _)
    have same' : row'.incarnation.send.una.val = row'.incarnation.send.max.val := congrArg UScalar.val same
    exact ⟨by omega, UScalar.eq_of_val_eq (by omega)⟩
  · -- `resend_kept`: a segment sent with SND.NXT still at ISS leaves the row owing the SYN,ACK
    -- and so does an acknowledgment alone sent while an expiry waits for its answer
    refine .of_owed ⟨fun _ _ back _ => .inl (Or.inl ((hpost.owes_kept
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl back))))))).trans owes)), fun back _ => .inl (Or.inl ?_)⟩
      answered stamps
    have issUna : row'.incarnation.send.iss.val ≤ row'.incarnation.send.una.val := by
      rw [hcore.send_iss_eq, hcore.send_una_eq]; exact ready.iss_una
    refine (hpost.owes_kept ?_).trans owes
    rcases TcpLayerLetGo.unsent_at_una buffered issUna back.next back.out with fin | syn | text
    · exact .inr (.inl fin)
    · exact .inr (.inr (.inr (.inr (.inr (.inl syn)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr text)))))
  · -- `unsent_progress`
    rcases hpersist_or_sat hbuf' hum'.symm with h1 | h2
    · exact Or.inr (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inr h2)

end PostSlot

#print axioms changedDue_after_emit

end TcpLayerTopTimersRowEmitResidual
