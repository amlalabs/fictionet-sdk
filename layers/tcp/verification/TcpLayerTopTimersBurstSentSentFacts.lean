import TcpLayerTopTimersBurstRows
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersBurstSentSentWalk

/-! # TcpLayerTopTimersBurstSent: the burst, the cursor, the FIN frame and the retransmit timer after sent -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

theorem sent_burst_lt {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (hnext_lt : c.incarnation.send.next.val < seq.LIMIT.val)
    (hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val)
    (_hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (hka_ms : c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val)
    (hut_ms : c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (hidle : IdleDeadlineOk c)
    (hpf : PlanFacts c built.plan)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    rowBurstLt now c c1 := by
  exact (sent_walk iR iM eR eM now c c1 built h).2 hnext_lt hmax_lt _hiss_una hiss_next hnext_max
    huna_max hrto hka_ms hut_ms hidle hpf

/-- The actual sent callback retains its initial-window counter through
text housekeeping, SYN/FIN handling, idle arming and the final row write. -/
theorem sent_initial_count {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (rto_lower : 1000 ≤ c.incarnation.rtt.rto.val)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq, SentCursor c built.plan c1 endSeq ∧
      c1.incarnation.send_cold.iw_sent = if built.plan.text > 0#u64 then
          if (c.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
            if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
            then (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max endSeq).iw_sent
            else c.incarnation.send_cold.iw_sent
          else c.incarnation.send_cold.iw_sent
        else c.incarnation.send_cold.iw_sent := by
  obtain ⟨endSeq, cursor, _, count, _⟩ := (sent_walk iR iM eR eM now c c1 built run).1
  exact ⟨endSeq, cursor, count rto_lower⟩

#print axioms sent_initial_count

/-- If the send leaves an ESTABLISHED row, it retains the state's FIN marker.
Sending a FIN in that state takes the row to FIN-WAIT-1. -/
theorem sent_established_fin_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rtoLower : 1000 ≤ c.incarnation.rtt.rto.val) (established : c1.incarnation.state = .Established) :
    c.incarnation.state = .Established ∧ c1.incarnation.send.fin = c.incarnation.send.fin := by
  obtain ⟨_, _, _, _, frame, _⟩ := (sent_walk iR iM eR eM now c c1 built run).1
  exact frame rtoLower established

#print axioms sent_established_fin_frame

/-- **A FIN sent from SYN-RECEIVED leaves SYN-RECEIVED in the same step**
(`layers/tcp/src/output.rs`, `Conn::sent` calls `after_fin_sent`, which moves
SYN-RECEIVED to FIN-WAIT-1; RFC 9293 section 3.10.4, SYN-RECEIVED STATE: "If no
SENDs have been issued and there is no pending data to send, then form a FIN
segment and send it, and enter FIN-WAIT-1 state"): the row the send leaves is in
FIN-WAIT-1. -/
theorem sent_fin_leaves_synReceived {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rtoLower : 1000 ≤ c.incarnation.rtt.rto.val) (synRecv : c.incarnation.state = .SynReceived)
    (finBit : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true) :
    c1.incarnation.state = .FinWait1 := by
  obtain ⟨_, _, _, _, _, leaves⟩ := (sent_walk iR iM eR eM now c c1 built run).1
  exact leaves rtoLower synRecv finBit

#print axioms sent_fin_leaves_synReceived

/-- **The sender cursor after `output.Conn.sent`** (`layers/tcp/src/output.rs`, `Conn::sent`):
SND.UNA, SND.NXT, SND.MAX, the window, the recovery phase, `Resend::No`, and the timer
resend end, read from the translated function. -/
theorem sent_cursor {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq : U64, SentCursor c built.plan c1 endSeq := by
  obtain ⟨endSeq, cursor, _⟩ := (sent_walk iR iM eR eM now c c1 built h).1
  exact ⟨endSeq, cursor⟩

/-- A send cannot advance the cursor beyond the end of the flight. -/
theorem sent_next_le_max {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (bound : old.send.next.val ≤ old.send.max.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.send.next.val ≤ sent.send.max.val := by
  obtain ⟨_, cursor⟩ := sent_cursor iR iM eR eM now old sent built run
  change sent.incarnation.send.next.val ≤ sent.incarnation.send.max.val
  rw [cursor.next_val, cursor.max_val]
  split
  · exact bound.trans (Nat.le_max_right _ _)
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, bound.trans (Nat.le_max_right _ _)⟩

/-- A successful send retains its retransmission timer or allocates the actual RTO
at this clock. A sequence-occupying send with a FAR timer allocates a deadline
when ECN is not holding the timer. -/
theorem sent_retransmit_timer {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq : U64, SentCursor c built.plan c1 endSeq ∧
      (c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (endSeq ≠ built.plan.seq → c.incarnation.timers.retransmit = seq.FAR →
        c.ecn.timer_hold = false →
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c1.timers.retransmit.val) ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR →
          c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val) ∧
        (endSeq ≠ built.plan.seq → built.plan.seq = c.incarnation.send.una →
          c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
          (c.ecn.timer_hold = true → c.retrans.first_handoff = .Deferred →
            built.plan.seq.val < c.incarnation.send.max.val) →
          c1.incarnation.timers.retransmit ≠ seq.FAR →
          min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
            c1.incarnation.timers.retransmit.val) := by
  obtain ⟨endSeq, cursor, timer, _⟩ := (sent_walk iR iM eR eM now c c1 built h).1
  exact ⟨endSeq, cursor, (timer hrto).2⟩

/-- A send with a retransmission obligation has a finite timer, a newly
saturated deadline, or a retained saturated pacing hold. -/
theorem sent_retransmit_armed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old row : conn.Conn B E) (built : output.Built)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (owedTimer : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∨
      old.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ now.val + max 1000 old.rtt.rto.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok row) :
    ∃ endSeq, SentCursor old built.plan row endSeq ∧ row.incarnation.rtt = old.rtt ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨endSeq, cursor, result, _⟩ := (sent_walk iR iM eR eM now old row built run).1
  obtain ⟨sameRtt, timer, allocates, _⟩ := result rto_lower
  refine ⟨endSeq, cursor, sameRtt, ?_⟩
  by_cases finite : row.incarnation.timers.retransmit ≠ seq.FAR
  · exact Or.inl finite
  · have far : row.incarnation.timers.retransmit = seq.FAR := Classical.not_not.mp finite
    have allocatedArmed (deadline : row.incarnation.timers.retransmit.val =
        min (now.val + min old.rtt.rto.val seq.FAR.val) U64.max) :
        seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val := by
      have farMax : seq.FAR.val = U64.max := by
        rw [far_val]
        simp [U64.max, UScalar.max, U64.numBits]
      have clipped : U64.max ≤ now.val + min old.rtt.rto.val seq.FAR.val := by
        have cap := Nat.min_le_left (now.val + min old.rtt.rto.val seq.FAR.val) U64.max
        rw [← deadline, far, farMax] at cap
        simpa only [farMax] using cap
      have upper : min old.rtt.rto.val seq.FAR.val ≤ max 1000 row.incarnation.rtt.rto.val := by
        rw [sameRtt]
        exact (Nat.min_le_left _ _).trans (Nat.le_max_right _ _)
      rw [farMax]
      omega

    rcases timer with retained | allocated
    · have oldFar := retained.symm.trans far
      rcases owedTimer with occupied | finiteOld | saturated
      · cases hold : old.ecn.timer_hold
        · exact Or.inr (Or.inl (allocatedArmed
            (allocates (cursor.end_ne.mpr occupied) oldFar hold)))
        · exact Or.inr (Or.inr ⟨rfl, oldFar⟩)
      · exact (finiteOld oldFar).elim
      · exact Or.inr (Or.inl (by simpa only [sameRtt] using saturated))
    · exact Or.inr (Or.inl (allocatedArmed allocated))

theorem sent_retransmit_armed_of_finite_hold {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old row : conn.Conn B E) (built : output.Built)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (heldArmed : old.ecn.timer_hold = true →
      old.timers.retransmit ≠ seq.FAR)
    (owedTimer : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∨
      old.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ now.val + max 1000 old.rtt.rto.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok row) :
    ∃ endSeq, SentCursor old built.plan row endSeq ∧ row.incarnation.rtt = old.rtt ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val) := by
  obtain ⟨endSeq, cursor, sameRtt, done⟩ :=
    sent_retransmit_armed iR iM eR eM now old row built rto_lower owedTimer run
  refine ⟨endSeq, cursor, sameRtt, ?_⟩
  rcases done with finite | saturated | ⟨hold, oldFar⟩
  · exact Or.inl finite
  · exact Or.inr saturated
  · exact (heldArmed hold oldFar).elim

/-- Read the retransmission timer of a sequence-occupying write from its selected slot. -/
theorem write_chosen_row_retransmit_armed {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (occupied : 0 < s.built.plan.text.val ∨
      (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row endSeq, SlotSome mem s' i row ∧ SentCursor old s.built.plan row endSeq ∧
      row.incarnation.rtt = old.rtt ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row.incarnation.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, clock, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨endSeq, cursor, sameRtt, deadline⟩ := sent_retransmit_armed _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) row s.built rto_lower (Or.inl occupied) sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, endSeq, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, sameRtt, ?_⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp
  · rwa [clock]

/-- A prepared control write publishes the native retry fields on the selected slot. -/
theorem write_chosen_row_retry_fields {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (noText : s.built.plan.text = 0#u64)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row, SlotSome mem s' i row ∧
      (old.incarnation.timers.retransmit = seq.FAR →
        old.incarnation.send.max = old.incarnation.send.una → old.retrans.first_handoff = .None →
        (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
        row.incarnation.retrans.retry_since = s'.clock ∧ row.incarnation.retrans.retransmissions = 0#u8) ∧
      (old.incarnation.timers.retransmit ≠ seq.FAR → old.incarnation.ecn.timer_hold = false →
        row.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∧
          row.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, clock, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩, ?_, ?_⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp
  · intro unarmed stopped fresh control
    rw [clock]
    exact sent_starts_wire_retry _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built noText control unarmed stopped fresh sent
  · intro armed unheld
    exact sent_keeps_armed_retry _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built noText armed unheld sent

/-- A successful write preserves the FIN marker of an ESTABLISHED row in its slot. -/
theorem write_chosen_established_fin_frame {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rtoLower : 1000 ≤ old.rtt.rto.val)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row, SlotSome mem s' i row ∧
      (row.incarnation.state = .Established → old.state = .Established ∧ row.incarnation.send.fin = old.send.fin) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩,
    sent_established_fin_frame _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built sent rtoLower⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms write_chosen_established_fin_frame

/-- The actual refusal keeps the send callback’s timer-resend frontier and retains or arms
the retransmission timer through the engine's loss bookkeeping. -/
theorem unsent_chosen_row_retransmit_armed {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {old : conn.Conn Bf Rn} {i : Usize} {now : U64}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (occupied : 0 < s.built.plan.text.val ∨
      (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (run : Tcp.unsent_chosen mem s now = ok s') :
    ∃ row, SlotSome mem s' i row ∧ row.incarnation.rtt = old.rtt ∧
      old.send_cold.timer_resent_end.val ≤ row.incarnation.send_cold.timer_resent_end.val ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row.incarnation.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, next, read, sent, clock, rows, _⟩ :=
    TcpLayerTopTimersBurst.unsent_chosen_row_spec mem storage s s' now i old prepared observed run
  let row := unsentAfterSent (planOccupies s.built.plan) next
  obtain ⟨_, _, sameRtt, deadline⟩ := sent_retransmit_armed _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) next s.built rto_lower (Or.inl occupied) sent
  obtain ⟨endSeq, cursor⟩ :=
    sent_cursor _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) next s.built sent
  have frontier : old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val := by
    change old.send_cold.timer_resent_end.val ≤ next.send_cold.timer_resent_end.val
    rw [cursor.before_clock.resent_end]
    split
    · unfold TcpLayerTopTimersEmitSent.timerResentEndAfter
      split_ifs
      · exact Nat.le_max_left _ _
      · exact le_rfl
    · exact le_rfl
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩, sameRtt, frontier, ?_⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp
  · rw [clock]
    exact deadline

/-- The successful prepared-row write publishes the exact native initial
count in the same selected storage slot. -/
theorem write_chosen_row_initial_count {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row endSeq, SlotSome mem s' i row ∧ SentCursor old s.built.plan row endSeq ∧
      row.incarnation.send_cold.iw_sent = if s.built.plan.text > 0#u64 then
        if (old.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
          if (old.cold_mask &&& conn.COLD_IW) != 0#u8
          then (TcpLayerTopTimersEmitSent.scIW old s.built.plan old.send.max endSeq).iw_sent
          else old.send_cold.iw_sent
        else old.send_cold.iw_sent
      else old.send_cold.iw_sent := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨endSeq, cursor, counter⟩ := sent_initial_count _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) row s.built rto_lower sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, endSeq, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, counter⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

/-- Refusal publishes the initial count from the actual send callback. -/
theorem unsent_chosen_row_initial_count {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {old : conn.Conn Bf Rn} {i : Usize} {now : U64}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (run : Tcp.unsent_chosen mem s now = ok s') :
    ∃ after row endSeq,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) old)
        s.built (effNow s now) = ok after ∧
      SlotSome mem s' i row ∧ SentCursor old s.built.plan after endSeq ∧
      row = unsentAfterSent (planOccupies s.built.plan) after ∧
      row.incarnation.send_cold.iw_sent = if s.built.plan.text > 0#u64 then
        if (old.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
          if (old.cold_mask &&& conn.COLD_IW) != 0#u8
          then (TcpLayerTopTimersEmitSent.scIW old s.built.plan old.send.max endSeq).iw_sent
          else old.send_cold.iw_sent
        else old.send_cold.iw_sent
      else old.send_cold.iw_sent := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, after, read, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.unsent_chosen_row_spec mem storage s s' now i old prepared observed run
  let row := unsentAfterSent (planOccupies s.built.plan) after
  obtain ⟨endSeq, cursor, counter⟩ := sent_initial_count _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) after s.built rto_lower sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨after, row, endSeq, sent, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, rfl, counter⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms write_chosen_row_initial_count

#print axioms unsent_chosen_row_initial_count

/-- In timeout recovery a row whose cold mask is sound has `COLD_TX` set, so `Conn::sent`
always calls `Conn::sent_cold` for a segment with text or SYN/FIN, and the timer resend end
is `timerResentEndAfter` with the timeout flag on. -/
theorem sent_cursor_timeout {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (sound : ColdMaskSound c)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq : U64, SentCursor c built.plan c1 endSeq ∧
      (c.incarnation.congestion.recovery = .Timeout → c1.incarnation.send_cold.timer_resent_end.val =
        TcpLayerTopTimersEmitSent.timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una c.incarnation.send.iss built.plan.seq
          c.incarnation.send.max endSeq c.incarnation.send.window (built.plan.flags &&& arrive.SYN) true) := by
  obtain ⟨endSeq, cur⟩ := sent_cursor iR iM eR eM now c c1 built h
  refine ⟨endSeq, cur, fun timeout => ?_⟩
  have bit : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 := sound.1 (by simp [coldTx, timeout])
  have active : (0 < built.plan.text.val ∧ textColdTail c.incarnation.cold_mask) ∨
      (¬ 0 < built.plan.text.val ∧ (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) := by
    by_cases text : 0 < built.plan.text.val
    · exact Or.inl ⟨text, textColdTail_of_tx _ bit⟩
    · exact Or.inr ⟨text, bit⟩
  rw [cur.resent_end, ite_eq_left active]
  simp only [timeout]

#print axioms sent_burst_lt

#print axioms sent_cursor

#print axioms write_chosen_row_retransmit_armed

#print axioms unsent_chosen_row_retransmit_armed

#print axioms sent_retransmit_timer

#print axioms sent_retransmit_armed

#print axioms sent_cursor_timeout

end TcpLayerTopTimersBurstSent
