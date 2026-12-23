import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncReturn

/-! # The mark a pull leaves on the sockets when it hands a report up

A pull that hands TCP a report sets both marks of the TCP table. One that hands UDP a report
sets the mark of an arrival. No later pull, sync or bootstrap check of the same poll clears
them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A mark the end of the poll reads as a socket that changed. -/
def SocketsMarked (ss : Socks) : Prop :=
  ss.arrived_changed = true ∨ (ss.tcp.touched = true ∧ ss.tcp.reported = true)

/-- A step that clears none of the three marks. -/
structure SocketMarksKept (before after : Socks) : Prop where
  arrived : before.arrived_changed = true → after.arrived_changed = true
  touched : before.tcp.touched = true → after.tcp.touched = true
  reported : before.tcp.reported = true → after.tcp.reported = true

theorem SocketMarksKept.refl (ss : Socks) : SocketMarksKept ss ss := ⟨id, id, id⟩

theorem SocketMarksKept.trans {a b c : Socks} (first : SocketMarksKept a b) (second : SocketMarksKept b c) :
    SocketMarksKept a c :=
  ⟨second.arrived ∘ first.arrived, second.touched ∘ first.touched, second.reported ∘ first.reported⟩

theorem SocketMarksKept.marked {before after : Socks} (kept : SocketMarksKept before after)
    (mark : SocketsMarked before) : SocketsMarked after :=
  mark.imp kept.arrived fun both => ⟨kept.touched both.1, kept.reported both.2⟩

/-- A pull of the transports at `tick` that hands a socket a report: TCP has one, or UDP is
asked and has one. -/
inductive TransportHandsUp (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : Socks) (tick : U64) : Prop where
  | tcp {after} (pulled : sockets.tcp.TcpSockets.pull_reports tcp before.tcp tick = ok (true, after))
  | udp {after} (asked : before.udp.udp.send_error ≠ none ∨ sockets.udp.UdpSockets.waiting udp before.udp = ok true)
      (pulled : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok (true, after))

theorem pull_reports_keeps_marks {ts out : sockets.tcp.TcpSockets TM TE B G C O} {tick : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts tick = ok (pulled, out)) :
    out.touched = ts.touched ∧ out.reported = ts.reported := by
  obtain ⟨_, reads, rest⟩ := tcp_pull_report_reads tcp run
  clear run rest
  induction reads with
  | last => exact ⟨rfl, rfl⟩
  | step _ one _ ih =>
    obtain ⟨pulled, _, _, same⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    rcases pulled with (_ | _ | _) | _ | _
    case Up.Report =>
      obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp same.2
      exact ih
    all_goals
      obtain ⟨_, rfl⟩ := same
      exact ih

theorem pull_transports_marks {before after : Socks} {tick : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after) :
    SocketMarksKept before after ∧ (TransportHandsUp tcp udp before tick → SocketsMarked after) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨found, middle⟩, pull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨touched, reported⟩ := pull_reports_keeps_marks pull
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  obtain rfl : marked = { middle with
      touched := middle.touched || found, reported := middle.reported || found } := by
    cases found with
    | true => cases Library.ok_inj mark; simp
    | false => cases Library.ok_inj mark; simp
  obtain ⟨quiet, asked, run⟩ := Library.bind_ok_inv run
  have ofTcp : ∀ {t}, sockets.tcp.TcpSockets.pull_reports tcp before.tcp tick = ok (true, t) → found = true := by
    intro t handed
    rw [pull] at handed
    exact (Library.ok_pair_inj handed).1
  have some_ : (before.udp.udp.send_error ≠ none ∨ sockets.udp.UdpSockets.waiting udp before.udp = ok true) →
      quiet = false := by
    intro due
    cases free : before.udp.udp.send_error with
    | some _ =>
      simp only [free, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at asked
      exact (Library.ok_inj asked).symm
    | none =>
      have waits := due.resolve_left fun bad => bad free
      simp only [free, core.option.Option.is_none, Option.isNone_none, ↓reduceIte, waits, Std.bind_ok] at asked
      exact (Library.ok_inj asked).symm
  cases quiet with
  | true =>
    cases Library.ok_inj run
    refine ⟨⟨id, by simp +contextual [touched], by simp +contextual [reported]⟩, fun hands => ?_⟩
    cases hands with
    | tcp handed => exact .inr (by simp [ofTcp handed])
    | udp due _ => cases some_ due
  | false =>
    obtain ⟨handed, _, drain, rfl⟩ := StackEffect.pull_transports_udp run
    refine ⟨⟨by simp +contextual, by simp +contextual [touched], by simp +contextual [reported]⟩, fun hands => ?_⟩
    cases hands with
    | tcp handed => exact .inr (by simp [ofTcp handed])
    | udp _ pulled =>
      rw [drain] at pulled
      exact .inl (by simp [(Library.ok_pair_inj pulled).1])

/-! ### The rest of a pull phase -/

theorem sync_sockets_slow_marks {s : iface.InterfaceOf R MB} {before after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s before = ok after) : SocketMarksKept before after := by
  rw [(sync_sockets_slow_return run).fields]
  exact ⟨id, fun _ => rfl, id⟩

theorem refresh_ipv4_bootstrap_marks {before after : Socks} {active : Bool}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp before = ok (active, after)) :
    SocketMarksKept before after := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  exact ⟨id, id, id⟩

theorem prepare_sockets_bootstrap_marks {s : iface.InterfaceOf R MB} {before after : Socks} {active : Bool}
    (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s before = ok (active, after)) :
    SocketMarksKept before after := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  simp only [StackEffect.config_gen_eq] at run
  rw [Std.bind_ok] at run
  obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, synced, run⟩ := Library.bind_ok_inv run
  refine SocketMarksKept.trans ?_ (refresh_ipv4_bootstrap_marks run)
  cases needs with
  | false => obtain rfl := Library.ok_inj synced; exact .refl _
  | true => exact sync_sockets_slow_marks synced

private theorem unblocked_marks {before after : Socks} (run : (socketUpper tcp udp).unblocked before = ok after) :
    SocketMarksKept before after := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact ⟨id, fun _ => rfl, id⟩

private theorem drain_link_up_marks {st out : Stack R MB} {before after : Socks}
    (run : Stack.drain_link_up (socketUpper tcp udp) st before = ok (out, after)) : SocketMarksKept before after := by
  have walk : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
      SocketMarksKept b out.2.2 := by
    intro start ip out tick b drain
    induction drain with
    | stop => exact .refl _
    | taken _ told _ ih => exact (unblocked_marks told).trans ih
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      refine SocketMarksKept.trans ?_ ((unblocked_marks told).trans ih)
      cases failure with
      | none => cases Library.ok_inj handed; exact .refl _
      | some _ =>
        obtain ⟨_, _, _, _, _, _, _, same⟩ := socket_failed_v6_eq handed
        rw [same]
        exact ⟨fun was => by simp [was], id, id⟩
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, last⟩, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact walk ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) st.link st.ip before st.last_now
    (link, ip, after)).1 loop)

/-- What a `pull_phase` takes from Link before it pulls the transports. -/
def pullPhaseNotices (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (st : Stack R MB) (before : Socks) : Result (Stack R MB × Socks) :=
  if (st.link.owed_up_len > 0#usize) || (st.last_now ≥ st.link_due) then
    Stack.drain_link_up (socketUpper tcp udp) st before
  else ok (st, before)

/-- The pull of the transports inside the `pull_phase` of `start` hands a socket a report. -/
def PullPhaseHandsUp (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start : iface.InterfaceOf R MB) (before : Socks) : Prop :=
  ∃ drained heard, pullPhaseNotices tcp udp start.stack before = ok (drained, heard) ∧
    TransportHandsUp tcp udp heard drained.last_now

theorem pull_phase_marks {s final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s before = ok (quiet, final, after)) :
    SocketMarksKept before after ∧ (PullPhaseHandsUp tcp udp s before → SocketsMarked after) := by
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨moved, copied, pulled⟩, maintenance, _⟩ := Library.bind_ok_inv native
  rw [pull_phase_eq tcp udp s before maintenance] at run
  have ends : SocketMarksKept pulled after := by
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact sync_sockets_slow_marks sync
      · cases Library.ok_inj run; exact .refl _
    · cases Library.ok_inj run; exact .refl _
  have parts := maintenance
  rw [poll_maintenance_now_eq] at parts
  obtain ⟨⟨drained, heard⟩, notices, parts⟩ := Library.bind_ok_inv parts
  obtain ⟨read, reports, parts⟩ := Library.bind_ok_inv parts
  obtain ⟨_, _, parts⟩ := Library.bind_ok_inv parts
  obtain rfl : read = pulled := congrArg (fun r => r.2.2) (Library.ok_inj parts)
  have pull := pull_transports_marks reports
  have first : SocketMarksKept before heard := by
    split at notices
    · exact drain_link_up_marks notices
    · cases (Library.ok_pair_inj notices).2; exact .refl _
  refine ⟨(first.trans pull.1).trans ends, ?_⟩
  rintro ⟨_, _, again, hands⟩
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (notices.symm.trans again)
  exact ends.marked (pull.2 hands)

#print axioms pull_transports_marks
#print axioms pull_phase_marks

end StackGlue.Poll
