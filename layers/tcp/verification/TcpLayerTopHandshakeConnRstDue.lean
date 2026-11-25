import TcpLayerTopHandshakeConnRstSlots

/-! # Phase 1 (`Handshake`): `NotBeforeInv` and `DueInv` after a bad ACK and its queued reset

Across a `ConnRstStep` the changed row keeps its timers, clocks and send and
receive state, and `owes` only grows (`owes_mono`); its record's last log
gains the arrival (not processed) and the reset, which leave the owed replies
and the send state as they were (`owed_eq`, `snd_eq`). So:

* `notBefore_after`: every timer lower bound holds as before;
* `due_after`: every obligation is armed or ready as before. A new ACK
  obligation cannot come from the arrival: an unprocessed segment needs no ACK.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopHandshakeConnRstSlots

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeConnRstDue

theorem earliestOutstanding_congr {a b : Agreed} {p q : List Event}
    (h : sndState a p = sndState b q) : earliestOutstanding a p = earliestOutstanding b q := by
  simp only [earliestOutstanding, h]

theorem peerAckWindow_congr {a b : Agreed} {p q : List Event}
    (h : sndState a p = sndState b q) : peerAckWindow a p = peerAckWindow b q := by
  simp only [peerAckWindow, h]

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {ev : CallsEv Msg} {tq : Nat} {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64} {ow : Bool}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem notBefore_after {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : ConnRstStep mem laws s s' cs cs' l ev tq at_ row n' ow init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l) :
    NotBeforeInv mem laws s' cs' (l ++ [ev]) := by
  have hact0 := active_before H
  refine
    { rto_floor := ?_, persist_floor := ?_, persist_at_una := ?_, time_wait_exact := ?_,
      time_wait_only := ?_, user_timeout_valid := ?_, idle_positive_and_eligible := ?_,
      idle_deadlines_exact := ?_, rtt_min_floor := ?_, timers_wake_eq := ?_ }
  · intro i r0 inc0 hact_i hne0
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · obtain ⟨t0, ht0, hm0⟩ := hNB.rto_floor i row inc hact0 hne0
      exact ⟨t0, le_trans ht0 H.now_ge, hm0⟩
    · exact hNB.rto_floor i r0 inc0 hact1 hne0
  · intro i r0 inc0 hact_i hne0
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · obtain ⟨t0, ht0, hm0⟩ := hNB.persist_floor i row inc hact0 hne0
      exact ⟨t0, le_trans ht0 H.now_ge, hm0⟩
    · exact hNB.persist_floor i r0 inc0 hact1 hne0
  · intro i r0 inc0 hact_i hne0
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · exact hNB.persist_at_una i row inc hact0 hne0
    · exact hNB.persist_at_una i r0 inc0 hact1 hne0
  · intro i r0 inc0 hact_i htw
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · exact (not_tw H htw).elim
    · exact hNB.time_wait_exact i r0 inc0 hact1 htw
  · intro i r0 hs0 hne_tw
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hNB.time_wait_only i row H.slot hne_tw
    · exact hNB.time_wait_only i r0 hs hne_tw
  · intro i r0 hs0 hut
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hNB.user_timeout_valid i row H.slot hut
    · exact hNB.user_timeout_valid i r0 hs hut
  · intro i r0 hs0 hid
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · obtain ⟨he, t0, ht0, hm0⟩ := hNB.idle_positive_and_eligible i row H.slot hid
      exact ⟨he, t0, le_trans ht0 H.now_ge, hm0⟩
    · exact hNB.idle_positive_and_eligible i r0 hs hid
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hNB.idle_deadlines_exact i row H.slot
    · exact hNB.idle_deadlines_exact i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hNB.rtt_min_floor i row H.slot
    · exact hNB.rtt_min_floor i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact hNB.timers_wake_eq i row H.slot
    · exact hNB.timers_wake_eq i r0 hs

/-- The ACK obligations of the changed row's log after the step are those of
its log before the step. -/
theorem ackArmed_at
    (H : ConnRstStep mem laws s s' cs cs' l ev tq at_ row n' ow init inc inc2)
    (hDue : DueInv mem laws s cs l) (idx : Nat) (rx : Rx)
    (hidx : inc2.proto[idx]? = some (.received rx))
    (hneeds : needsAck inc2.agreed (inc2.proto.take idx) rx = true)
    (hno_ack : ∀ k tx, idx < k → inc2.proto[k]? = some (.sent tx) →
      acksRx inc2.agreed (inc2.proto.take idx) rx tx = false) :
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ ow = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow (l ++ [ev]) (slotRecordId at_ row) rx ∨
        rx.t + TcpProtoSpec.ackDelayMs ≤ s'.clock.val)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs)) := by
  obtain ⟨x, tx0, hne, hp⟩ := H.proto_ext
  rw [hp] at hidx
  rw [hp, H.agreed_eq] at hneeds hno_ack
  have hlen : idx < inc.proto.length + 2 := by
    have := (List.getElem?_eq_some_iff.mp hidx).1; simpa using this
  by_cases hlt : idx < inc.proto.length
  · rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneeds hno_ack
    have hno0 : ∀ k t, idx < k → inc.proto[k]? = some (.sent t) →
        acksRx inc.agreed (inc.proto.take idx) rx t = false := by
      intro k t hik hk
      have hkl : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
      exact hno_ack k t hik (by rw [List.getElem?_append_left hkl]; exact hk)
    obtain ⟨h1, h2, h3, hdisj⟩ :=
      hDue.ack_deadline_armed at_ row inc idx rx (active_before H) hidx hneeds hno0
    refine ⟨h1, h2, h3, ?_⟩
    rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | h3'
    · exact Or.inl ⟨ha, H.owes_mono ho⟩
    · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
      rcases hsub with hdb | hle_c
      · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
      · exact Or.inr (Nat.le_trans hle_c H.clk_le)
    · exact Or.inr (Or.inr h3')
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hidx
    have hk : idx - inc.proto.length = 0 ∨ idx - inc.proto.length = 1 := by omega
    rcases hk with hk | hk
    · rw [hk] at hidx
      simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
      subst hidx
      unfold needsAck at hneeds
      rw [TcpLayerTopDataArriveRfcCore.rx_taken_false_of_ne_process hne] at hneeds
      cases hneeds
    · rw [hk] at hidx
      simp at hidx

theorem due_after {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : ConnRstStep mem laws s s' cs cs' l ev tq at_ row n' ow init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hDue : DueInv mem laws s cs l) :
    DueInv mem laws s' cs' (l ++ [ev]) := by
  have hact0 := active_before H
  have hclk := H.clk_le
  refine
    { owed_conn_replies := ?_, active_open_syn_due := ?_, ack_deadline_armed := ?_,
      unacked_rto_armed := ?_, zwp_armed := ?_, fin_queued_progress := ?_,
      fin_queued_ready := ?_, unsent_progress := ?_, pending_reset_tracked := ?_,
      pending_report_pullable := ?_ }
  · intro i r0 inc0 hact_i how_ne
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · rw [H.owed_eq] at how_ne
      exact ready_mono H (hDue.owed_conn_replies i row inc hact0 how_ne)
    · exact hDue.owed_conn_replies i r0 inc0 hact1 how_ne
  · intro i r0 inc0 hact_i hss hnx
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · exact ready_mono H (hDue.active_open_syn_due i row inc hact0 hss hnx)
    · exact hDue.active_open_syn_due i r0 inc0 hact1 hss hnx
  · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · exact ackArmed_at H hDue idx rx hidx hneeds hno_ack
    · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx hact1 hidx hneeds hno_ack
      refine ⟨h1, h2, h3, ?_⟩
      rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
      · exact Or.inl h1'
      · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
        rcases hsub with hdb | hle_c
        · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
        · exact Or.inr (Nat.le_trans hle_c hclk)
      · exact Or.inr (Or.inr h3')
  · intro i r0 inc0 t0 hact_i heo
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · rw [earliestOutstanding_congr H.snd_eq] at heo
      obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i row inc t0 hact0 heo
      refine ⟨hlt, ?_⟩
      rcases hdisj with hrd | hrt | hsat
      · exact Or.inl (ready_mono H hrd)
      · exact Or.inr (Or.inl hrt)
      · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
    · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i r0 inc0 t0 hact1 heo
      refine ⟨hlt, ?_⟩
      rcases hdisj with hrd | hrt | hsat
      · exact Or.inl hrd
      · exact Or.inr (Or.inl hrt)
      · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
  · intro i r0 inc0 b0 hact_i hpw hbuf
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · rw [peerAckWindow_congr H.snd_eq] at hpw
      obtain ⟨hz1, hz2⟩ := hDue.zwp_armed i row inc b0 hact0 hpw hbuf
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases hz1 heq with hrd | hp | hsat
        · exact Or.inl (ready_mono H hrd)
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
      · rcases hz2 hlt with hrd | hrt | hsat
        · exact Or.inl (ready_mono H hrd)
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
    · obtain ⟨hz1, hz2⟩ := hDue.zwp_armed i r0 inc0 b0 hact1 hpw hbuf
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases hz1 heq with hrd | hp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
      · rcases hz2 hlt with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
  · intro i r0 inc0 hact_i hfin
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · rcases hDue.fin_queued_progress i row inc hact0 hfin with hrd | hlt | hp | hsat
      · exact Or.inl (ready_mono H hrd)
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _))))
    · rcases hDue.fin_queued_progress i r0 inc0 hact1 hfin with hrd | hlt | hp | hsat
      · exact Or.inl hrd
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _))))
  · intro i r0 inc0 hact_i hfin huna hbuf
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · exact ready_mono H (hDue.fin_queued_ready i row inc hact0 hfin huna hbuf)
    · exact hDue.fin_queued_ready i r0 inc0 hact1 hfin huna hbuf
  · intro i r0 inc0 hact_i hft0 hnss hbuf heq
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · rcases hDue.unsent_progress i row inc hact0 hft0 hnss hbuf heq with hrd | hp | hsat
      · exact Or.inl (ready_mono H hrd)
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
    · rcases hDue.unsent_progress i r0 inc0 hact1 hft0 hnss hbuf heq with hrd | hp | hsat
      · exact Or.inl hrd
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right hclk _)))
  · intro i r0 hs0 hrst
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact H.owes_mono (hDue.pending_reset_tracked i row H.slot hrst)
    · exact hDue.pending_reset_tracked i r0 hs hrst
  · intro i r0 inc0 hact_i hnot_np
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact1⟩
    · exact absurd H.match'.no_pending_obl hnot_np
    · obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0 hact1 hnot_np
      exact ⟨h1, by rw [H.reports_owed]; exact h2⟩

end

end TcpLayerTopHandshakeConnRstDue
