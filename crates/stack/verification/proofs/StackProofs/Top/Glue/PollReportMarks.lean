import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.SocketMarks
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

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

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

/-! ### The rest of a pull phase -/

theorem sync_sockets_slow_kept {s : ifaceOn! lm R MB} {before after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem tcp udp s before = ok after) : SocketsKept before after := by
  rw [(sync_sockets_slow_return run).fields]
  exact ⟨⟨id, fun _ => rfl, id⟩, rfl, rfl⟩

theorem refresh_ipv4_bootstrap_kept {before after : Socks} {active : Bool}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp before = ok (active, after)) :
    SocketsKept before after := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  exact ⟨⟨id, id, id⟩, rfl, rfl⟩

theorem drain_link_up_marks {st out : stackOn! lm R MB} {before after : Socks}
    (run : Stack.drain_link_up lm.mem (socketUpper tcp udp) st before = ok (out, after)) : SocketMarksKept before after := by
  have walk : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (lm := lm) (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
      SocketMarksKept b out.2.2 := by
    intro start ip out tick b drain
    induction drain with
    | stop => exact .refl _
    | taken _ told _ ih => exact (unblocked_kept told).toSocketMarksKept.trans ih
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      refine SocketMarksKept.trans ?_ ((unblocked_kept told).toSocketMarksKept.trans ih)
      cases failure with
      | none => cases Library.ok_inj handed; exact .refl _
      | some _ => exact failed_v6_marks handed
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, last⟩, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact walk ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) st.link st.ip before st.last_now
    (link, ip, after)).1 loop)

end StackGlue.Poll
