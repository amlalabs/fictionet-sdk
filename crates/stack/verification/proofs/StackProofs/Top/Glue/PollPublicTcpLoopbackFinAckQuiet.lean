import StackProofs.Top.Glue.PollPublicTcpLoopbackWaitKept
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseHost
import TcpLayer.Effect.Seq.Reached

/-! # A sent FIN left by the ACK tail has no output after acknowledgment -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

structure LoopbackFinWaitTwoQuietFields (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .FinWait2
  sent : ∃ position, row.incarnation.send.fin = .Sent position ∧ position < row.incarnation.send.next
  empty : row.send_buffer.len = 0#usize
  drained : row.incarnation.send.next = row.incarnation.send.una
  past : row.incarnation.send.next ≠ row.incarnation.send.iss
  ack : row.incarnation.ack_owed = false
  resend : row.incarnation.resend = .No
  keepAlive : row.incarnation.keep_alive_owed = .No
  noPathRetry : row.flight.retry_end = 0#u64
  warm : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8
  reset : row.reset = .None
  persist : row.incarnation.timers.persist = seq.FAR
  wake : 0#u64 < row.incarnation.timers.wake
  now : row.now = 0#u64

/-- The sent FIN lies before SND.NXT: nothing of it is still to go. -/
theorem LoopbackFinWaitTwoQuietFields.finGone {row : LoopbackTcpRow} (fields : LoopbackFinWaitTwoQuietFields row) :
    TcpEffect.finUnsent row = false := by
  obtain ⟨position, sent, past⟩ := fields.sent
  unfold TcpEffect.finUnsent
  rw [sent]
  exact decide_eq_false (not_le_of_gt past)

/-- The native planner does not resend an acknowledged FIN at the following
send sequence number. -/
theorem loopback_native_fin_wait_two_plan_none (row : LoopbackTcpRow)
    (fields : LoopbackFinWaitTwoQuietFields row) :
    output.Conn.plan bRef bMut eRef eMut row = ok .Nothing := by
  have unsent : conn.Conn.unsent bRef bMut eRef eMut row = ok 0#u64 := by
    exact tcp_unsent_empty _ _ _ _ fields.empty
  obtain ⟨position, sent, past⟩ := fields.sent
  have fin : output.Conn.fin_goes bRef bMut eRef eMut row 0#u64 0#u64 = ok false := by
    rw [TcpEffect.fin_goes_eq]
    simp [TcpEffect.finGoesValue, sent, not_le_of_gt past]
  have ack : output.Conn.plan_ack bRef bMut eRef eMut row = ok none :=
    (TcpEffect.plan_ack_effect bRef bMut eRef eMut row _).2
      (.quiet (fun impossible => by rw [fields.ack] at impossible; cases impossible))
  have waits : seq.reached row.incarnation.timers.persist row.now = ok false := by
    rw [fields.persist]; exact TcpLayerTier1.reached_far _
  have noKeepAlive : planNewTextKeepAliveGuard row = false := by simp [planNewTextKeepAliveGuard, fields.keepAlive]
  have noText : output.Conn.plan_new_text bRef bMut eRef eMut row 0#u64 0#u64 = ok .Nothing := by
    have run := (TcpEffect.plan_new_text_effect bRef bMut eRef eMut row 0#u64 0#u64 _).2
      (.no_ack fin (by decide) waits (.inl rfl) noKeepAlive ack)
    rw [TcpEffect.waitsWith_eq_false.mpr ⟨rfl, fields.finGone⟩, ite_eq_right (by decide)] at run
    exact run
  have cannotAckOnly : ¬ (row.incarnation.send.fin = .None ∧ row.incarnation.keep_alive_owed = .No) := by
    intro h
    rw [sent] at h
    cases h.1
  have new : output.Conn.plan_no_resend bRef bMut eRef eMut row = ok .Nothing :=
    (TcpEffect.plan_no_resend_effect bRef bMut eRef eMut row _).2
      (.warm_zero unsent cannotAckOnly fields.warm noText)
  have opened : output.Conn.plan_open bRef bMut eRef eMut row = ok .Nothing :=
    (TcpEffect.plan_open_effect bRef bMut eRef eMut row _).2
      (.fresh fields.past fields.resend (Or.inl (by rw [flight_has_retry_eq, fields.noPathRetry]; rfl)) new)
  exact (TcpEffect.plan_effect bRef bMut eRef eMut row _).2
    (.opened (by simp [TcpEffect.Opened, fields.state]) opened)

/-- Real native slot-one planning clears the owed marker and returns no
packet. The returned table is exact in both fixture sizes. -/
theorem loopback_native_fin_wait_two_skip (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (ows : client.owes = true)
    (fields : LoopbackFinWaitTwoQuietFields client) :
    Tcp.offer vecTcpMemory host 1#usize 0#u64 =
      ok (none, { host with rows := loopbackTcpRowsOf server { client with owes := false } extra }) := by
  let tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  let quiet := { client with owes := false }
  let hostQuiet : AppVecTcpHost := { host with rows := loopbackTcpRowsOf server quiet extra, clock := 0#u64 }
  let chosen : AppVecTcpHost := { hostQuiet with prepared := .Row 1#usize }
  obtain ⟨put, get, restore⟩ := loopbackTcpRowsOf_row_mut1 server client extra
  have mutable : tcpRows.row_mut host.rows 1#usize = ok (some client, put) := by rw [rows]; exact get
  have eta : ({ client with owes := true, reset := .None } : LoopbackTcpRow) = client := by
    rw [← ows, ← fields.reset]
  have ready : user.Conn.syn_unsent bRef bMut eRef eMut client = ok false := by
    unfold user.Conn.syn_unsent
    rw [fields.state]
    cases client.incarnation.isn <;> simp
  have plan := loopback_native_fin_wait_two_plan_none client fields
  have planned : plan_row bRef bMut eRef eMut client host.key host.micros host.built 0#u64 =
      ok (0#u8, quiet, host.built) := by
    rw [TcpEffect.plan_row_eq, loopback_clock_kept fields.now, Std.bind_ok, ready, Std.bind_ok]
    have kept := loopback_wait_kept fields.empty fields.drained (loopback_tx_warm fields.warm) (.inr fields.finGone)
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, kept, plan, quiet]
  have positive : ¬ client.incarnation.timers.wake ≤ 0#u64 := not_le_of_gt fields.wake
  have notAgain : (0#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  rw [Tcp.offer_eq, mutable, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  cases TcpLayerTier1.offerWakeActive client <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ows, fields.reset, clock,
      show ¬ (0#u64 : U64) > 0#u64 by decide, positive, Std.bind_ok, Std.uncurry_apply_pair] <;>
    rw [eta, planned, Std.bind_ok, Std.uncurry_apply_pair] <;>
    simp only [notAgain, ↓reduceIte, Std.bind_ok, restore] <;>
    change
      (if ((0#u8 : U8) != 1#u8) = true then
        ok (none, hostQuiet)
      else do
        let length ← host.built.length
        ok (some length, chosen)) = _ <;>
    rw [ite_eq_left (by decide : ((0#u8 : U8) != 1#u8) = true)] <;> dsimp only [hostQuiet, quiet] <;> rw [fields.reset]

#print axioms loopback_native_fin_wait_two_plan_none
#print axioms loopback_native_fin_wait_two_skip

end StackGlue.Poll
