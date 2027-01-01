import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPoll
import StackProofs.Top.Glue.PollTcpPullNumbers

/-! # The TCP half of the socket set through receive and pull -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {reads : U64}
variable (tcpRows : RowsLawful
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
include tcpRows

theorem deliver_frame_tcp_polled {st st' : stackOn! lm im} {ss after : Socks} {frame} (at_ : reads.val ≤ st.last_now.val)
    (run : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) st ss frame = ok (st', after)) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  have hErr : ∀ {i i' : StackDriven.IpState im} {tick} {b a : Socks},
      error_taken (socketUpper tcp udp) im.mem i b tick = ok (i', a) → TcpSocketsPolled tcp reads b.tcp a.tcp := by
    intro i i' tick b a he
    unfold error_taken at he
    obtain ⟨⟨lesson, m⟩, hread, he⟩ := Library.bind_ok_inv he
    have h1 := socket_learned_tcp_polled (reads := reads) tcpRows hread
    cases lesson with
    | none => cases (Library.ok_pair_inj he).2; exact h1
    | some => pop he; cases (Library.ok_pair_inj he).2; exact h1
  have hHeld : ∀ {i i' : StackDriven.IpState im} {tick : U64} {b a : Socks}, reads.val ≤ tick.val →
      deliver_ip_held (socketUpper tcp udp) im.mem i b tick = ok (i', a) → TcpSocketsPolled tcp reads b.tcp a.tcp := by
    intro i i' tick b a at_ hh
    unfold deliver_ip_held at hh
    obtain ⟨held, _, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨⟨mid, _⟩, hoff, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨_, _, hread⟩ := Library.bind_ok_inv hh
    have h1 : TcpSocketsPolled tcp reads b.tcp mid.tcp := by
      cases held with
      | none => cases (Library.ok_pair_inj hoff).1; exact .refl _
      | some =>
        obtain ⟨⟨_, _⟩, harr, hoff⟩ := Library.bind_ok_inv hoff
        pop hoff; cases (Library.ok_pair_inj hoff).1
        exact socket_arrive_tcp_polled at_ harr
    exact h1.trans (hErr hread)
  have hPkt : ∀ {i i' : StackDriven.IpState im} {tick : U64} {p answer} {b a : Socks}, reads.val ≤ tick.val →
      deliver_ip_packet (socketUpper tcp udp) im.mem i b tick p = ok (answer, i', a) →
      TcpSocketsPolled tcp reads b.tcp a.tcp := by
    intro i i' tick p answer b a at_ hp
    unfold deliver_ip_packet at hp
    obtain ⟨_, told, hp⟩ := StackEffect.RouteTold.of_run hp
    refine (told.keeps (P := fun next => TcpSocketsPolled tcp reads b.tcp next.tcp) (.refl _)
      (socket_unblocked_tcp_polled tcpRows)).trans ?_
    obtain ⟨⟨act, _⟩, _, hp⟩ := Library.bind_ok_inv hp
    cases act with
    | Done =>
      obtain ⟨_, hunb, hp⟩ := Library.bind_ok_inv hp
      cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
      exact socket_unblocked_tcp_polled tcpRows hunb
    | Up =>
      obtain ⟨isErr, _, hp⟩ := Library.bind_ok_inv hp
      obtain ⟨⟨_, _⟩, harr, hp⟩ := Library.bind_ok_inv hp
      pop hp
      have h1 := socket_arrive_tcp_polled (reads := reads) at_ harr
      cases isErr with
      | false => cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2; exact h1
      | true =>
        obtain ⟨⟨_, _⟩, hread, hp⟩ := Library.bind_ok_inv hp
        cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
        exact h1.trans (hErr hread)
    | Held =>
      obtain ⟨⟨_, _⟩, hdel, hp⟩ := Library.bind_ok_inv hp
      cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
      exact hHeld at_ hdel
    | Refused => cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2; exact .refl _
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
  pop run; cases (Library.ok_pair_inj run).2
  cases a with
  | Done =>
    unfold Stack.link_took at step
    pop step; obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socket_unblocked_tcp_polled tcpRows hunb
  | Up =>
    obtain ⟨⟨o, _, mid⟩, hdel, step⟩ := Library.bind_ok_inv step
    have h1 := hPkt at_ hdel
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact h1
    | some =>
      unfold Stack.ip_refused at step
      pop step; obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact h1.trans (socket_unblocked_tcp_polled tcpRows hunb)
  | Held =>
    obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socket_unblocked_tcp_polled tcpRows hunb
  | Refused => cases (Library.ok_pair_inj step).2; exact .refl _

/-- The receive loop keeps the TCP sockets as a poll does, and the stack's clock. -/
theorem receive_loop_tcp_polled {isIp acquiring : Bool} {driver : device.Device D} {tick : fictionet_core.Time}
    {s : ifaceOn! lm im} {d : D} {before : Socks} {received : Bool}
    {res : Bool × ifaceOn! lm im × D × Socks}
    (run : ReceiveLoopRun isIp acquiring driver tcp udp tick s d before received res)
    (medium : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet)) (at_ : reads.val ≤ s.stack.last_now.val) :
    TcpSocketsPolled tcp reads before.tcp res.2.2.2.tcp ∧ res.2.1.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ => exact ⟨.refl _, rfl⟩
  | @step s _ _ _ _ before _ _ frame _ _ delivered _ _ ih =>
    rw [deliver_branch_eq isIp acquiring tcp udp s.stack before frame medium] at delivered
    obtain ⟨sameClock, _, sameMedium⟩ := deliver_frame_keeps_fields (socketUpper tcp udp) delivered
    obtain ⟨tail, clock⟩ := ih (sameMedium ▸ medium) (sameClock ▸ at_)
    exact ⟨(deliver_frame_tcp_polled tcpRows at_ delivered).trans tail, clock.trans sameClock⟩

/-- Receiving keeps the TCP sockets as a poll does, and the stack's clock. -/
theorem receive_frames_tcp_polled {isIp acquiring : Bool} {driver : device.Device D}
    {s next : ifaceOn! lm im} {tick : fictionet_core.Time} {d d' : D} {before after : Socks} {received : Bool}
    (medium : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet)) (at_ : reads.val ≤ s.stack.last_now.val)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring lm.mem im.mem driver tcp udp s tick d before =
      ok (received, next, d', after)) :
    TcpSocketsPolled tcp reads before.tcp after.tcp ∧ next.stack.last_now = s.stack.last_now :=
  receive_loop_tcp_polled tcpRows ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp
    run) medium at_

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

theorem pull_tcp_tcp_polled {ss after : Socks} {now : U64} (bound : now.val ≤ U64.max / 1000)
    (run : sockets.upper.SocketSet.pull_tcp tcp udp ss now = ok after) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  obtain ⟨more, mid, pull, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp run
  obtain ⟨_, count, entries⟩ := tcpSockets_pull_reports_metaEq tcpEntries pull
  obtain ⟨_, _, _, _, _, _, clock, pending, touched, _⟩ := tcp_pull_reports_rows tcpRows (.refl _ ss.tcp.host.rows) pull
  refine TcpSocketsPolled.trans
    ⟨count, entries, (tcp_pull_reports_numbered · pull),
      fun laws counted => (tcp_pull_reports_to_run tcp pull).1.chosen laws counted, fun quiet => pending ▸ quiet, fun _ _ idle =>
      (tcp_pull_reports_to_run tcp pull).1.never_wakes tcpRows idle (stack_time_low bound), clock.trans,
      fun laws same => ⟨touched ▸ same, (tcp_pull_reports_to_run tcp pull).1.none_ends laws⟩⟩ ?_
  cases more <;> simp only [Bool.or_false, Bool.or_true]
  · exact .refl _
  · exact .of_host rfl rfl rfl (fun _ => .refl _) (fun _ _ => .refl _) id id fun _ same => nomatch same

theorem pull_transports_tcp_polled {ss after : Socks} {now : U64} (bound : now.val ≤ U64.max / 1000)
    (run : sockets.upper.SocketSet.pull_transports tcp udp ss now = ok after) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  obtain ⟨_, first, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp run
  have step := pull_tcp_tcp_polled (reads := reads) tcpRows tcpEntries bound first
  rcases rest with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact step

/-- The pull phase keeps the TCP sockets as a poll does, and the stack's clock. -/
theorem pull_phase_tcp_polled {s s' : ifaceOn! lm im} {ss after : Socks} {udpEmpty : Bool}
    (bound : s.stack.last_now.val ≤ U64.max / 1000)
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss = ok (udpEmpty, s', after)) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp ∧ s'.stack.last_now = s.stack.last_now := by
  have hDrain : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (lm := lm) (im := im) (socketUpper tcp udp) tick start ip b out →
      TcpSocketsPolled tcp reads b.tcp out.2.2.tcp := by
    intro start ip out tick b hd
    induction hd with
    | stop => exact .refl _
    | taken _ told _ ih => exact (socket_unblocked_tcp_polled tcpRows told).trans ih
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have h1 := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact TcpSocketsPolled.refl (reads := reads) _
        | some _, h => socket_failed_v6_tcp_polled (reads := reads) tcpRows h
      exact (h1.trans (socket_unblocked_tcp_polled tcpRows told)).trans ih
  have hMaint : ∀ {changed} {st : stackOn! lm im} {mid : Socks},
      Stack.poll_maintenance_now lm.mem im.mem (socketUpper tcp udp) s.stack ss = ok (changed, st, mid) →
      TcpSocketsPolled tcp reads ss.tcp mid.tcp ∧ st.last_now = s.stack.last_now := by
    intro changed st mid hm
    rw [poll_maintenance_now_eq] at hm
    obtain ⟨⟨lower, m1⟩, hbr, hm⟩ := Library.bind_ok_inv hm
    obtain ⟨m2, hpull, hm⟩ := Library.bind_ok_inv hm
    obtain ⟨⟨same, synced⟩, sync, hm⟩ := Library.bind_ok_inv hm
    have eq := Library.ok_inj hm
    simp only [Prod.mk.injEq] at eq
    obtain ⟨_, rfl, rfl⟩ := eq
    have hm1 : TcpSocketsPolled tcp reads ss.tcp m1.tcp ∧ lower.last_now = s.stack.last_now := by
      split at hbr
      · unfold Stack.drain_link_up at hbr
        obtain ⟨⟨l, i, last⟩, hd, hbr⟩ := Library.bind_ok_inv hbr
        obtain ⟨synced, due, hbr⟩ := Library.bind_ok_inv hbr
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hbr
        refine ⟨hDrain
          ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) s.stack.link s.stack.ip ss s.stack.last_now (l, i, _)).1 hd), ?_⟩
        unfold Stack.sync_link_due at due
        split at due <;> (cases Library.ok_inj due; rfl)
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hbr; exact ⟨.refl _, rfl⟩
    have clock := (sync6_related (control := ⟨.First, .Nothing, .Nothing⟩) { s with stack := lower } m2 sync rfl).2.2.2.1
    exact ⟨hm1.1.trans (pull_transports_tcp_polled tcpRows tcpEntries (by rw [hm1.2]; exact bound) hpull),
      clock.trans hm1.2⟩
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, hmaint, _⟩ := Library.bind_ok_inv native
  obtain ⟨hMidFr, hClock⟩ := hMaint hmaint
  rw [pull_phase_eq tcp udp s ss hmaint] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, rfl⟩ := run; exact ⟨hMidFr, hClock⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, rfl⟩ := run; exact ⟨hMidFr, hClock⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ss2, hsync, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, rfl⟩ := run
      exact ⟨hMidFr.trans (sync_sockets_slow_tcp_polled tcpRows hsync), hClock⟩

end

#print axioms receive_frames_tcp_polled
#print axioms pull_phase_tcp_polled

end StackGlue.Poll
