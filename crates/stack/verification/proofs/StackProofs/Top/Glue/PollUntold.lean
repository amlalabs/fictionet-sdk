import IpLayer.Top.Wrap
import IpLayer.Top.UntoldRouted
import LinkLayer.Top.LookupsKept
import LinkLayer.Top.SettledPull
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollLowerCrossed
import StackProofs.Top.Glue.PollEgressLowerReadiness
import StackProofs.Top.Glue.PollPublicReachedSettingsIpEgress
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.SocketsInStep

/-! # What the stack does without telling the transports

The transports hear of a change below them by `unblocked`. `Untold a b`: from `a` to `b` the stack called Link and IP and
did not tell them. Then Link's lookups are as they were, a lookup put off still is, and so is the next hop IP picks for
every path. And where no lookup of Link ended up to `a` since some state before it, none ended up to `b`.

A frame does this, or the transports are told on the way (`Heard`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerTop
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- IP picks the next hops it picked before. -/
abbrev HopsKept (a b : StackEffect.StackIp im) : Prop := Keeps IpHostView.Routed (ipMem im) a b

theorem HopsKept.refl (ip : StackEffect.StackIp im) : HopsKept ip ip := .of_reads (fun _ => rfl) fun _ => id

theorem HopsKept.trans {a b c : StackEffect.StackIp im} (first : HopsKept a b) (second : HopsKept b c) : HopsKept a c :=
  Keeps.trans IpHostView.Routed.trans first second

/-- What IP does for a send keeps its routing. -/
private theorem routing_sends (start : StackEffect.StackIp im) :
    IpAwayKeeper fun ip : StackEffect.StackIp im => routing ip.host = routing start.host where
  lower_progress ran := (congrArg routing (lower_progress_host ran)).trans
  emit ran := (emit_keeps_routing ran).routing.trans
  unsent {_ _ now why} ran := (unsent_keeps_routing (now := now) (why := why) ran).routing.trans
  prepare ran := (prepare_keeps_routing ran).routing.trans
  path_mtu_clock ran := (path_mtu_clock_keeps_routing ran).routing.trans
  want ran := (want_keeps_routing ran).routing.trans
  wrap ran := (wrap_keeps_routing ran).routing.trans

/-- Every call of the sending side keeps a settled link so. -/
private theorem settled_sends {start : lm.State} :
    LinkSends fun now => LinkSettled now start where
  want := LinkLayerArp.want_preserves LinkSettled.keeper
  send_to := LinkSettled.send_to
  wrap_resolved := LinkLayerArp.wrap_resolved_preserves LinkSettled.keeper
  advance kept ran := (LinkSettled.keeper.start kept ran).holds
  prepare := LinkLayerArp.prepare_preserves LinkSettled.keeper
  emit := LinkLayerArp.emit_preserves LinkSettled.keeper
  want_retry kept ran := LinkLayerArp.want_preserves LinkSettled.keeper kept (want_of_want_retry _ ran)
  header := LinkSettled.header
  wrap := LinkLayerArp.wrap_preserves LinkSettled.keeper
  pull kept ran := (kept.pull ran).1

structure Untold (a b : stackOn! lm im) : Prop where
  link : LookupsKept a.link b.link
  ip : HopsKept a.ip b.ip
  clock : b.last_now = a.last_now
  lookups : LookupsStayPutOff a b
  /-- So are the tests of the host's own addresses, and the default routers. -/
  six : b.ip.host.six = a.ip.host.six
  settled : ∀ {start}, LinkSettled a.last_now start a.link → LinkSettled b.last_now start b.link

namespace Untold

variable {a b c : stackOn! lm im}

theorem refl (a : stackOn! lm im) : Untold a a := ⟨.refl _, .refl _, rfl, id, rfl, id⟩

theorem trans (first : Untold a b) (second : Untold b c) : Untold a c :=
  ⟨first.link.trans second.link, first.ip.trans second.ip, second.clock.trans first.clock, second.lookups ∘ first.lookups,
    second.six.trans first.six, second.settled ∘ first.settled⟩

/-- Link and IP are the same. -/
theorem copy (link : b.link = a.link) (ip : b.ip = a.ip) (clock : b.last_now = a.last_now)
    (lookups : b.lookups = a.lookups) : Untold a b :=
  ⟨link ▸ .refl _, ip ▸ .refl _, clock, lookups.trans, ip ▸ rfl, by rw [link, clock]; exact id⟩

/-- IP has the routing it had. -/
theorem of_routing (link : LookupsKept a.link b.link) (ip : routing b.ip.host = routing a.ip.host) (clock : b.last_now = a.last_now)
    (lookups : LookupsStayPutOff a b)
    (settled : ∀ {start}, LinkSettled a.last_now start a.link → LinkSettled b.last_now start b.link) : Untold a b :=
  ⟨link, keeps_routed StackDriven.ipMem_laws ip, clock, lookups, congrArg (·.2.2.2.2.2.1) ip, settled⟩

theorem sync6 {changed : Bool} (ran : Stack.sync6 lm.mem im.mem a = ok (changed, b)) : Untold a b := by
  unfold Stack.sync6 at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; exact .copy rfl rfl rfl rfl
  · obtain ⟨_, copied, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    have same := copied_preserves_layers copied
    exact .copy same.1 same.2.1 same.2.2.2.1 same.2.2.2.2.2.1

theorem set_acquiring4 {active : Bool} (ran : Stack.set_acquiring4 lm.mem im.mem a active = ok b) : Untold a b := by
  unfold Stack.set_acquiring4 at ran
  cases medium : a.link.medium <;>
    (rw [medium] at ran
     obtain ⟨_, set, ran⟩ := Library.bind_ok_inv ran
     cases Library.ok_inj ran
     exact .of_routing (.refl _) (set_acquiring4_routing set) rfl id id)

section Frame

variable {V : Type} {upper : Upper V} {u u' : V}

private theorem error_taken {ip ip' : StackDriven.IpState im} {now : U64}
    (ran : fictionet_stack.error_taken upper im.mem ip u now = ok (ip', u')) : routing ip'.host = routing ip.host := by
  unfold fictionet_stack.error_taken at ran
  obtain ⟨⟨path, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  cases path with
  | none => cases (Library.ok_pair_inj ran).1; rfl
  | some =>
    obtain ⟨_, taught, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).1
    exact path_too_big_routing taught

/-- The transports were not told to go on and `Kept` holds, or they were and `mid` is what they became the last time.
From there on they only take what arrives. All of it is at the time `now`. -/
def Heard (upper : Upper V) (now : U64) (u u' : V) (Kept : Prop) : Prop :=
  ∃ mid, (mid = u ∧ Kept ∨ ∃ last, ReceiveUpperRun upper now u last ∧ upper.unblocked last = ok mid) ∧ ReceiveUpperRun upper now mid
      u'

private theorem Heard.told {Kept : Prop} {last : V} {now : U64} (before : ReceiveUpperRun upper now u last)
    (told : upper.unblocked last = ok u') :
    Heard upper now u u' Kept := ⟨u', .inr ⟨last, before, told⟩, .same⟩

/-- A packet that IP does not refuse. -/
private theorem packet {ip ip' : StackDriven.IpState im} {now : U64} {packet}
    (ran : deliver_ip_packet upper im.mem ip u now packet = ok (none, ip', u')) : Heard upper now u u'
        (routing ip'.host = routing ip.host) := by
  have whole := ran
  unfold deliver_ip_packet at ran
  obtain ⟨told, first, ran⟩ := StackEffect.RouteTold.of_run ran
  have last := deliver_ip_packet_told_run first whole
  obtain ⟨_ | _, goes, tell⟩ := first
  case true => exact ⟨told, .inr ⟨u, .same, tell⟩, last⟩
  cases Library.ok_inj tell
  obtain ⟨⟨answer, _⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  cases answer with
  | Done =>
    obtain ⟨_, told, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .told .same told
  | Refused => cases Library.ok_inj ran
  | Held =>
    refine ⟨u, .inl ⟨rfl, ?_⟩, last⟩
    obtain ⟨⟨_, _⟩, held, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    unfold deliver_ip_held at held
    obtain ⟨_, -, held⟩ := Library.bind_ok_inv held
    obtain ⟨⟨_, _⟩, -, held⟩ := Library.bind_ok_inv held
    obtain ⟨_, released, error⟩ := Library.bind_ok_inv held
    exact ((error_taken error).trans (release_routing released)).trans (arrive_routing StackDriven.ipMem_laws arrived nofun)
  | Up =>
    refine ⟨u, .inl ⟨rfl, ?_⟩, last⟩
    obtain ⟨err, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨why, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨out, answered, ran⟩ := Library.bind_ok_inv ran
    have first := arrive_routing StackDriven.ipMem_laws arrived nofun
    have second : routing out.host = routing ip.host := by
      unfold answer_ip_refusal at answered
      cases why with
      | none => cases Library.ok_inj answered; exact first
      | some => exact (refused_routing answered).trans first
    cases err with
    | false => cases Library.ok_inj ran; exact second
    | true =>
      obtain ⟨⟨_, _⟩, error, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact (error_taken error).trans second

/-- They hear it in calls of the sockets alone. -/
theorem Heard.calls {now : U64} {K : Prop} (heard : Heard upper now u u' K) : ReceiveUpperRun upper now u u' := by
  obtain ⟨_, ⟨rfl, -⟩ | ⟨_, before, told⟩, run⟩ := heard
  · exact run
  · exact .trans (.trans before (.unblock told)) run

/-- One thing after the other. -/
private theorem Heard.trans {now : U64} {K K' K'' : Prop} {last : V} (first : Heard upper now u u' K)
    (next : Heard upper now u' last K')
    (both : K → K' → K'') : Heard upper now u last K'' := by
  obtain ⟨mid, before, run⟩ := first
  obtain ⟨_, ⟨rfl, kept⟩ | ⟨_, heard, told⟩, run'⟩ := next
  · exact ⟨mid, before.imp_left (.imp_right (both · kept)), .trans run run'⟩
  · exact ⟨_, .inr ⟨_, .trans (Heard.calls ⟨mid, before, run⟩) heard, told⟩, run'⟩

private theorem Heard.imp {now : U64} {K K' : Prop} (heard : Heard upper now u u' K) (kept : K → K') : Heard upper now u u' K' :=
  let ⟨mid, before, run⟩ := heard
  ⟨mid, before.imp_left (.imp_right kept), run⟩

/-- A packet of the host's own: a Redirect in it is told. -/
private theorem own_packet {host host' : StackIpHost im} {now : U64} {packet}
    (ran : tx.deliver_local_packet upper im.mem host u now packet = ok (host', u')) :
    Heard upper now u u' (routing host' = routing host) := by
  unfold tx.deliver_local_packet at ran
  obtain ⟨⟨answer, _⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  have kept := (arrive_local_rests arrived).1.routing
  simp only [Std.uncurry_apply_pair] at ran
  cases answer with
  | Held | Refused => cases Library.ok_inj ran; exact ⟨u, .inl ⟨rfl, kept.resolve_right nofun⟩, .same⟩
  | Done =>
    obtain ⟨_, told, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .told .same told
  | Up =>
    replace kept := kept.resolve_right nofun
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨why, _⟩, passed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨out, answered, ran⟩ := Library.bind_ok_inv ran
    have second : routing out = routing host := by
      unfold tx.answer_local_refusal at answered
      cases why with
      | none => cases Library.ok_inj answered; exact kept
      | some => exact ((refused_local_rests answered).routing.resolve_right id).trans kept
    split at ran
    · unfold tx.error_taken_local at ran
      obtain ⟨⟨lesson, _⟩, learned, ran⟩ := Library.bind_ok_inv ran
      have heard : ReceiveUpperRun upper now u _ := .trans (.arrive passed) (.learn learned)
      cases lesson with
      | none => cases Library.ok_inj ran; exact ⟨u, .inl ⟨rfl, second⟩, heard⟩
      | some =>
        obtain ⟨_, learns, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        exact ⟨u, .inl ⟨rfl, ((path_too_big_local_rests learns).routing.resolve_right id).trans second⟩, heard⟩
    · cases Library.ok_inj ran; exact ⟨u, .inl ⟨rfl, second⟩, .arrive passed⟩

/-- The messages IP owes the host itself. -/
private theorem own_messages {more : Nat} {first last : StackEffect.StackIp im × V}
    (drained : StackEffect.Tx.Drained upper a more first last) :
    Heard upper a.last_now first.2 last.2 (routing last.1.host = routing first.1.host) := by
  induction drained with
  | spent | none | full => exact ⟨_, .inl ⟨rfl, rfl⟩, .same⟩
  | takes _ _ _ _ leaves _ delivered _ ih =>
    exact (own_packet delivered).trans ih fun one two =>
      two.trans (one.trans ((emit_icmp_at_rests leaves).routing.resolve_right id))

/-- What a phase of egress starts with. -/
theorem settles_inside (settles : StackEffect.Tx.SettlesInside upper a u b u') : Heard upper a.last_now u u' (Untold a b) := by
  cases settles with
  | none => exact ⟨_, .inl ⟨rfl, .copy rfl rfl rfl rfl⟩, .same⟩
  | settles clock ends inside =>
    exact (own_messages inside).imp fun kept =>
      .of_routing (.refl _) (kept.trans ((expire_keeps_routing ends).routing.trans (set_now_keeps_routing clock).routing)) rfl id id

/-- **A frame**, whatever it is. -/
theorem deliver_frame {octets} (ran : Stack.deliver_frame lm.mem im.mem upper a u octets = ok (b, u')) : Heard upper a.last_now u u'
    (Untold a b) := by
  have clock := (deliver_frame_keeps_fields upper ran).1
  have lookups : LookupsStayPutOff a b := (deliver_frame_keeps_config_gen upper ran).2.trans
  unfold Stack.deliver_frame at ran
  obtain ⟨⟨arrival, linked⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  have heard {ip' : StackDriven.IpState im} (more : arrival ≠ .Done) (link : b.link = linked) (ip : b.ip = ip')
      (kept : routing ip'.host = routing a.ip.host) : Untold a b := by
    subst link ip
    exact .of_routing (.arrive arrived more) kept clock lookups fun held =>
      clock ▸ arrive_passes_preserves LinkSettled.keeper held arrived more
  obtain ⟨⟨_, _⟩, step, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  have link := (StackEffect.sync_link_due_frame due).1
  have ip := sync_link_due_keeps_ip_state due
  cases arrival with
  | Done =>
    unfold Stack.link_took at step
    obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
    obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact .told .same told
  | Held =>
    obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact .told .same told
  | Refused =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj step
    exact ⟨_, .inl ⟨rfl, heard nofun link ip rfl⟩, .same⟩
  | Up =>
    obtain ⟨⟨refusal, _, _⟩, delivered, step⟩ := Library.bind_ok_inv step
    cases refusal with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj step
      obtain ⟨mid, first, last⟩ := packet delivered
      exact ⟨mid, first.imp_left (.imp_right (heard nofun link ip)), last⟩
    | some =>
      unfold Stack.ip_refused at step
      obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
      obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact .told (deliver_ip_packet_upper_run delivered) told

#print axioms deliver_frame

end Frame

private theorem linkKeeper (start : lm.State) : LinkSendKeeps fun _ => LookupsKept start where
  send_to kept ran := kept.trans (.send_to ran)
  want kept ran := kept.trans (.want ran)
  wrap_resolved kept ran := kept.trans (.wrap_resolved ran)

section Egress

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D} {now : fictionet_core.Time}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A step of a transport asks Link and IP to send, and starts lookups, or its segment stayed inside. -/
theorem tcp_step {s s' : ifaceOn! lm im} {dev dev' : D} {isIp : Bool}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went} (ready : LowerStackReady s.stack)
    (ran : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    Untold s.stack s'.stack ∨ went = .Sent ∧ StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' :=
  (tcp_step_ip_property (routing_sends _).toIpAskKeeper isIp driver tcp udp ran).imp_left fun kept =>
    .of_routing (tcp_step_keeps_link (linkKeeper _) ran (.refl _)) (kept.1 rfl)
      (tcp_step_keeps_ready isIp driver tcp udp ran ready).2.2 (tcp_step_lookups_left ran).put_off
      (tcp_step_keeps_link settled_sends.toLinkSendKeeps ran)

theorem udp_step {s s' : ifaceOn! lm im} {dev dev' : D} {isIp : Bool}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went} (ready : LowerStackReady s.stack)
    (ran : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    Untold s.stack s'.stack ∨ went = .Sent ∧ StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set' :=
  (udp_step_ip_property (routing_sends _).toIpAskKeeper isIp driver tcp udp ran).imp_left fun kept =>
    .of_routing (udp_step_keeps_link (linkKeeper _) ran (.refl _)) (kept.1 rfl)
      (udp_step_keeps_ready isIp driver tcp udp ran ready).2.2 (udp_step_lookups_left ran).put_off
      (udp_step_keeps_link settled_sends.toLinkSendKeeps ran)

/-- A segment that stays inside is written, and then the sockets hear what comes of it. -/
theorem tcp_stayed {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (stayed : StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set') :
    ∃ unit host room after out,
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, host) ∧
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).emit host s.stack.last_now room = ok (after, out) ∧
      Heard (socketUpper tcp udp) s.stack.last_now { set with tcp := { set.tcp with host := after } } set'
          (Untold s.stack s'.stack) := by
  obtain ⟨offered, -, -, -, back⟩ := stayed
  cases back with
  | sent _ _ emitted delivered rest =>
    cases emitted with
    | wrote _ _ emit wraps =>
      exact ⟨_, _, _, _, _, offered, emit, ((own_packet delivered).trans (own_messages rest) fun one two =>
        two.trans one).imp fun kept => .of_routing (.refl _)
          (kept.trans (host_wrap_keeps (wrap_of_inside wraps)).1.routing) rfl id id⟩

theorem udp_stayed {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (stayed : StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set') :
    ∃ unit host room after out,
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, host) ∧
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).emit host s.stack.last_now room = ok (after, out) ∧
      Heard (socketUpper tcp udp) s.stack.last_now { set with udp := { set.udp with udp := after } } set'
          (Untold s.stack s'.stack) := by
  obtain ⟨offered, -, -, -, back⟩ := stayed
  cases back with
  | sent _ _ emitted delivered rest =>
    cases emitted with
    | wrote _ _ emit wraps =>
      exact ⟨_, _, _, _, _, offered, emit, ((own_packet delivered).trans (own_messages rest) fun one two =>
        two.trans one).imp fun kept => .of_routing (.refl _)
          (kept.trans (host_wrap_keeps (wrap_of_inside wraps)).1.routing) rfl id id⟩

end Egress

/-- A step below the transports sends for Link or IP. -/
theorem lower_step {p : PublicProfile} {i : p.Iface} {m : PublicModel p} {stack : stackOn! p.link p.ip} {now : fictionet_core.Time}
    {dev dev' : p.D} {went : iface.Went} (reached : PublicLowerReached p i m)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver i.stack now dev = ok (went, stack, dev')) :
    Untold i.stack stack := by
  refine .of_routing ?_ (native_lower_step_keeps_ip_property (routing_sends _).toIpLowerKeeper
      (fun _ _ _ _ _ ran => (deferred_for_routing ran).trans) run rfl)
    (lower_step_keeps_last_now run) (lower_step_lookups_left run).put_off
    (lower_step_keeps_link settled_sends.toLinkDrains run)
  obtain ⟨_, _, _, crossed⟩ := lower_step_crossed reached run
  have prepared {mid plan link ip} (ran : ColdWildcardLowerPrepared (unlimitedStack i.stack) mid plan link ip) :
      LookupsKept i.stack.link mid.link := by
    refine LookupsKept.trans (.step (.kept rfl)) (b := (unlimitedStack i.stack).link) ?_
    cases ran with
    | idle link | link link => exact .prepare link
    | ip link _ resolved => exact (LookupsKept.prepare link).trans (.header resolved)
    | refused link _ never _ again => exact ((LookupsKept.prepare link).trans (.header never)).trans (.prepare again)
    | deferred link _ later wanted again =>
      have headed := (LookupsKept.prepare link).trans (.header later)
      exact (wanted.elim (fun wanted => headed.trans (.want (want_of_want_retry _ wanted))) (·.1 ▸ headed)).trans
        (.prepare again)
  refine LookupsKept.trans (b := (unlimitedStack stack).link) ?_ (.step (.kept rfl))
  cases crossed with
  | nothing ran | full ran => exact prepared ran
  | link ran _ _ _ emitted => exact (prepared ran).trans (.emit emitted)
  | ip ran _ _ _ _ _ wrapped => exact (prepared ran).trans (.wrap wrapped)

#print axioms tcp_step
#print axioms udp_step
#print axioms tcp_stayed
#print axioms udp_stayed
#print axioms settles_inside
#print axioms lower_step

end Untold

end StackGlue.Poll
