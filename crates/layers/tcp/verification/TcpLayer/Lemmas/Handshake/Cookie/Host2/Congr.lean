import TcpLayer.Inv.TopInv.TcpTopRel

/-!
# `NotBeforeInv` and `DueInv` read the record logs only at the names in the log

`NotBeforeInv` and `DueInv` read the record logs `cs` only through
`ActiveRowInc`, whose row matches its incarnation, and a matched record is
named in the log (`RowMatchesInc.in_names`). Two readings that agree on the
names in the log give the same clauses.

Used to move part (c)'s `seated_notBefore` and `seated_due` (stated at
`Function.update cs nm new`) to the record logs `seatedLogs` of the seated
step, which agree with them on every name of the log (`seatedLogs_agree`;
the seated step names no record the log did not name).
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieHost2

open TcpLayerTopInv

/-- The record logs after a step that changes record `nm`'s logs to `new`,
with the logs of records the host log `log` does not name read as empty (as
`TcpLayerTopHandshakeOnTime.hostReads_clean` does; the listen-accept step's
`cs'`). -/
def seatedLogs (cs : Nat → List (Inc Msg)) (log : List (HostEv Msg)) (nm : Nat)
    (new : List (Inc Msg)) : Nat → List (Inc Msg) :=
  fun n => if n = nm then new else if n ∈ names log then cs n else []

/-- `seatedLogs` agrees with the plain update on every name of the log. -/
theorem seatedLogs_agree (cs : Nat → List (Inc Msg)) (log : List (HostEv Msg)) (nm : Nat)
    (new : List (Inc Msg)) : ∀ n ∈ names log, seatedLogs cs log nm new n = Function.update cs nm new n := by
  intro n hn
  by_cases h : n = nm
  · subst h; simp [seatedLogs]
  · rw [Function.update_of_ne h]; simp only [seatedLogs, h, hn, ↓reduceIte]

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {cs₁ cs₂ : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)}

theorem activeRowInc_congr (agree : ∀ n ∈ names (toHostLog l), cs₁ n = cs₂ n)
    {i : Aeneas.Std.Usize} {row : fictionet_layer_tcp.conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s cs₁ l i row inc) : ActiveRowInc deviceMtu mem laws s cs₂ l i row inc :=
  ⟨active.slot, active.live, by rw [← agree _ active.in_names]; exact active.latest, active.matched⟩

theorem notBeforeInv_congr (agree : ∀ n ∈ names (toHostLog l), cs₁ n = cs₂ n)
    (h : NotBeforeInv deviceMtu mem laws s cs₂ l) : NotBeforeInv deviceMtu mem laws s cs₁ l where
  rto_floor i row inc a := h.rto_floor i row inc (activeRowInc_congr agree a)
  persist_floor i row inc a := h.persist_floor i row inc (activeRowInc_congr agree a)
  persist_at_una i row inc a := h.persist_at_una i row inc (activeRowInc_congr agree a)
  time_wait_exact i row inc a := h.time_wait_exact i row inc (activeRowInc_congr agree a)
  time_wait_only := h.time_wait_only
  user_timeout_valid := h.user_timeout_valid
  idle_positive_and_eligible := h.idle_positive_and_eligible
  idle_deadlines_exact := h.idle_deadlines_exact
  rtt_min_floor := h.rtt_min_floor
  timers_wake_eq := h.timers_wake_eq

theorem dueInv_congr (agree : ∀ n ∈ names (toHostLog l), cs₁ n = cs₂ n)
    (h : DueInv deviceMtu mem laws s cs₂ l) : DueInv deviceMtu mem laws s cs₁ l where
  owed_conn_replies i row inc a := h.owed_conn_replies i row inc (activeRowInc_congr agree a)
  active_open_syn_due i row inc a := h.active_open_syn_due i row inc (activeRowInc_congr agree a)
  ack_deadline_armed i row inc idx rx a := h.ack_deadline_armed i row inc idx rx (activeRowInc_congr agree a)
  unacked_rto_armed i row inc t0 a := h.unacked_rto_armed i row inc t0 (activeRowInc_congr agree a)
  unacked_retransmit_armed i row inc a := h.unacked_retransmit_armed i row inc (activeRowInc_congr agree a)
  zwp_armed i row inc b a := h.zwp_armed i row inc b (activeRowInc_congr agree a)
  window_waits i row inc a := h.window_waits i row inc (activeRowInc_congr agree a)
  fin_queued_progress i row inc a := h.fin_queued_progress i row inc (activeRowInc_congr agree a)
  fin_queued_ready i row inc a := h.fin_queued_ready i row inc (activeRowInc_congr agree a)
  text_kept i row inc a := h.text_kept i row inc (activeRowInc_congr agree a)
  resend_kept i row inc a := h.resend_kept i row inc (activeRowInc_congr agree a)
  unsent_progress i row inc a := h.unsent_progress i row inc (activeRowInc_congr agree a)
  pending_reset_tracked := h.pending_reset_tracked
  pending_report_pullable i row inc a := h.pending_report_pullable i row inc (activeRowInc_congr agree a)

#print axioms notBeforeInv_congr
#print axioms dueInv_congr

end TcpLayerCookieHost2
