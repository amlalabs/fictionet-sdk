import IpLayer.Top.RoutesRest
import IpLayer.Top.UntoldRouted
import LinkLayer.Top.ArpTimer
import LinkLayer.Top.LookupsKept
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
every path.

`Unmoved a b` says also that Link's ARP timer and the ends of IP's routes are no later in `b`. A step of egress may move
them, and what is asked for after it takes that into account. The rest of the calls do not.

A frame does this, or the transports are told on the way (`Heard`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP picks the next hops it picked before. -/
abbrev HopsKept (a b : StackEffect.StackIp R MB) : Prop := Keeps IpHostView.Routed (ipMem R MB) a b

theorem HopsKept.refl (ip : StackEffect.StackIp R MB) : HopsKept ip ip := .of_reads (fun _ => rfl) fun _ => id

theorem HopsKept.trans {a b c : StackEffect.StackIp R MB} (first : HopsKept a b) (second : HopsKept b c) : HopsKept a c :=
  Keeps.trans IpHostView.Routed.trans first second

/-- What IP does for a send keeps them. -/
private theorem sendKeeper (start : StackEffect.StackIp R MB) : IpSendKeeper (HopsKept start) where
  lower_progress ran := (·.trans (lower_progress_routed StackDriven.ipMem_laws ran))
  emit ran := (·.trans (emit_routed StackDriven.ipMem_laws ran))
  unsent {_ _ now why} ran held := held.trans (unsent_routed (now := now) (why := why) StackDriven.ipMem_laws ran)
  prepare ran := (·.trans (prepare_routed StackDriven.ipMem_laws ran))
  path_mtu_clock ran := (·.trans (path_mtu_clock_routed StackDriven.ipMem_laws ran))
  want ran := (·.trans (want_routed StackDriven.ipMem_laws ran))
  wrap ran := (·.trans (wrap_routed StackDriven.ipMem_laws ran))

structure Untold (a b : Stack R MB) : Prop where
  link : LookupsKept a.link b.link
  ip : HopsKept a.ip b.ip
  clock : b.last_now = a.last_now
  lookups : LookupsStayPutOff a b

namespace Untold

variable {a b c : Stack R MB}

theorem refl (a : Stack R MB) : Untold a a := ⟨.refl _, .refl _, rfl, id⟩

theorem trans (first : Untold a b) (second : Untold b c) : Untold a c :=
  ⟨first.link.trans second.link, first.ip.trans second.ip, second.clock.trans first.clock, second.lookups ∘ first.lookups⟩

/-- The stack copies what Link is due and IP's addresses. -/
private theorem copy (link : b.link = a.link) (ip : b.ip = a.ip) (clock : b.last_now = a.last_now)
    (lookups : b.lookups = a.lookups) : Untold a b :=
  ⟨link ▸ .refl _, ip ▸ .refl _, clock, lookups.trans⟩

end Untold

/-- Until `u` Link's ARP timer does not go, and no static route ends. -/
structure LowerRests (a : Stack R MB) (u : U64) : Prop where
  timer : u.val < a.link.arp_due.val
  routes : RoutesRest (ipMem R MB) a.ip u

structure Unmoved (a b : Stack R MB) : Prop extends Untold a b where
  rests : ∀ {u : U64}, LowerRests b u → LowerRests a u

namespace Unmoved

variable {a b : Stack R MB}

theorem copy (link : b.link = a.link) (ip : b.ip = a.ip) (clock : b.last_now = a.last_now)
    (lookups : b.lookups = a.lookups) : Unmoved a b :=
  ⟨.copy link ip clock lookups, fun rests => ⟨link ▸ rests.timer, ip ▸ rests.routes⟩⟩

/-- Link does something, and its ARP timer stays. -/
theorem of_link (untold : Untold a b) (timer : b.link.arp_due = a.link.arp_due) (ip : b.ip = a.ip) : Unmoved a b :=
  ⟨untold, fun rests => ⟨timer ▸ rests.timer, ip ▸ rests.routes⟩⟩

/-- IP does something, and its clock stays. -/
theorem of_ip (untold : Untold a b) (link : b.link = a.link) (clock : b.ip.host.now = a.ip.host.now) : Unmoved a b :=
  ⟨untold, fun rests => ⟨link ▸ rests.timer, rests.routes.kept untold.ip clock⟩⟩

theorem sync6 {changed : Bool} (ran : Stack.sync6 a = ok (changed, b)) : Unmoved a b := by
  unfold Stack.sync6 at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; exact .copy rfl rfl rfl rfl
  · obtain ⟨_, copied, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    have same := copied_preserves_layers copied
    exact .copy same.1 same.2.1 same.2.2.2.1 same.2.2.2.2.2.1

theorem set_acquiring4 {active : Bool} (ran : Stack.set_acquiring4 a active = ok b) : Unmoved a b := by
  unfold Stack.set_acquiring4 at ran
  cases medium : a.link.medium <;>
    (rw [medium] at ran
     obtain ⟨_, set, ran⟩ := Library.bind_ok_inv ran
     cases Library.ok_inj ran
     refine .of_ip ⟨.refl _, set_acquiring4_routed StackDriven.ipMem_laws set, rfl, id⟩ rfl ?_
     unfold fictionet_layer_ip.Ip.set_acquiring4 at set
     split at set <;> (cases Library.ok_inj set; rfl))

section Frame

variable {V : Type} {upper : Upper V} {u u' : V}

private theorem error_taken {ip ip' : StackDriven.IpState R MB} {now : U64}
    (ran : fictionet_stack.error_taken upper ip u now = ok (ip', u')) : HopsKept ip ip' := by
  unfold fictionet_stack.error_taken at ran
  obtain ⟨⟨path, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  cases path with
  | none => cases (Library.ok_pair_inj ran).1; exact .refl _
  | some =>
    obtain ⟨_, taught, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).1
    exact path_too_big_routed StackDriven.ipMem_laws taught

/-- The transports were not told to go on and `Kept` holds, or they were and `mid` is what they became the last time.
From there on they only take what arrives. -/
def Heard (upper : Upper V) (u u' : V) (Kept : Prop) : Prop :=
  ∃ mid, (mid = u ∧ Kept ∨ ∃ last, ReceiveUpperRun upper u last ∧ upper.unblocked last = ok mid) ∧ ReceiveUpperRun upper mid u'

private theorem Heard.told {Kept : Prop} {last : V} (before : ReceiveUpperRun upper u last) (told : upper.unblocked last = ok u') :
    Heard upper u u' Kept := ⟨u', .inr ⟨last, before, told⟩, .same⟩

/-- A packet that IP does not refuse. Where the transports are not told, no route ends by the time of the packet. -/
private theorem packet {ip ip' : StackDriven.IpState R MB} {now : U64} {packet}
    (ran : deliver_ip_packet upper ip u now packet = ok (none, ip', u')) :
    Heard upper u u' (HopsKept ip ip' ∧ ∀ {u : U64}, u.val < U64.max → RoutesRest (ipMem R MB) ip' u →
      RoutesRest (ipMem R MB) ip u) := by
  have whole := ran
  have late : ip'.host.now.val ≤ max ip.host.now.val now.val := by
    rcases le_total ip.host.now.val now.val with le | le
    · exact (deliver_ip_packet_clock_le upper ran le le_rfl).trans (le_max_right _ _)
    · exact (deliver_ip_packet_clock_le upper ran le_rfl le).trans (le_max_left _ _)
  unfold deliver_ip_packet at ran
  obtain ⟨told, first, ran⟩ := StackEffect.RouteTold.of_run ran
  have last := deliver_ip_packet_told_run first whole
  obtain ⟨_ | _, goes, tell⟩ := first
  case true => exact ⟨told, .inr ⟨u, .same, tell⟩, last⟩
  cases Library.ok_inj tell
  have rests (kept : HopsKept ip ip') : HopsKept ip ip' ∧ ∀ {u : U64}, u.val < U64.max → RoutesRest (ipMem R MB) ip' u →
      RoutesRest (ipMem R MB) ip u := ⟨kept, fun small => .back goes kept late small⟩
  obtain ⟨⟨answer, _⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  cases answer with
  | Done =>
    obtain ⟨_, told, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .told .same told
  | Refused => cases Library.ok_inj ran
  | Held =>
    refine ⟨u, .inl ⟨rfl, rests ?_⟩, last⟩
    obtain ⟨⟨_, _⟩, held, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    unfold deliver_ip_held at held
    obtain ⟨_, -, held⟩ := Library.bind_ok_inv held
    obtain ⟨⟨_, _⟩, -, held⟩ := Library.bind_ok_inv held
    obtain ⟨⟨_, _⟩, error, held⟩ := Library.bind_ok_inv held
    obtain ⟨_, released, held⟩ := Library.bind_ok_inv held
    cases (Library.ok_pair_inj held).1
    have first : HopsKept ip _ := arrive_routed StackDriven.ipMem_laws arrived nofun
    exact (first.trans (error_taken error)).trans (release_routed StackDriven.ipMem_laws released)
  | Up =>
    refine ⟨u, .inl ⟨rfl, rests ?_⟩, last⟩
    obtain ⟨err, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨why, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨out, answered, ran⟩ := Library.bind_ok_inv ran
    have first : HopsKept ip _ := arrive_routed StackDriven.ipMem_laws arrived nofun
    have second : HopsKept ip out := by
      unfold answer_ip_refusal at answered
      cases why with
      | none => cases Library.ok_inj answered; exact first
      | some => exact first.trans (refused_routed StackDriven.ipMem_laws answered)
    cases err with
    | false => cases Library.ok_inj ran; exact second
    | true =>
      obtain ⟨⟨_, _⟩, error, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact second.trans (error_taken error)

/-- **A frame**, whatever it is. -/
theorem deliver_frame {octets} (ran : Stack.deliver_frame upper a u octets = ok (b, u')) : Heard upper u u' (Unmoved a b) := by
  have clock := (deliver_frame_keeps_fields upper ran).1
  have lookups : LookupsStayPutOff a b := (deliver_frame_keeps_config_gen upper ran).2.trans
  unfold Stack.deliver_frame at ran
  obtain ⟨⟨arrival, _⟩, arrived, ran⟩ := Library.bind_ok_inv ran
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
    exact ⟨_, .inl ⟨rfl, .of_link ⟨link ▸ .arrive arrived nofun, ip ▸ .refl _, clock, lookups⟩
      (link ▸ arrive_timer arrived nofun) ip⟩, .same⟩
  | Up =>
    obtain ⟨⟨refusal, _, _⟩, delivered, step⟩ := Library.bind_ok_inv step
    cases refusal with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj step
      obtain ⟨mid, first, last⟩ := packet delivered
      refine ⟨mid, first.imp_left (.imp_right fun ⟨kept, back⟩ => ?_), last⟩
      refine ⟨⟨link ▸ .arrive arrived nofun, ip ▸ kept, clock, lookups⟩, fun rests => ?_⟩
      have timer := arrive_timer arrived nofun ▸ link ▸ rests.timer
      have routes := rests.routes
      rw [ip] at routes
      exact ⟨timer, back (timer.trans_le (by scalar_tac)) routes⟩
    | some =>
      unfold Stack.ip_refused at step
      obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
      obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact .told (deliver_ip_packet_upper_run delivered) told

#print axioms deliver_frame

end Frame

end Unmoved

namespace Untold

variable {a b : Stack R MB}

private theorem linkKeeper (start : StackDriven.LinkState) : LinkSendKeeps fun _ => LookupsKept start where
  send_to kept ran := kept.trans (.send_to ran)
  want kept ran := kept.trans (.want ran)
  wrap_resolved kept ran := kept.trans (.wrap_resolved ran)

/-- IP ends its reassemblies. -/
theorem expire {ip} (ran : fictionet_layer_ip.Ip.expire (ipMem R MB) a.ip a.last_now = ok ip) : Untold a { a with ip } :=
  ⟨.refl _, expire_keeps_routed StackDriven.ipMem_laws ran, rfl, id⟩

section Egress

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D} {now : time.Instant}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A step of a transport asks Link and IP to send, and starts lookups. -/
theorem tcp_step {s s' : iface.InterfaceOf R MB} {dev dev' : D} {isIp : Bool}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went} (ready : LowerStackReady s.stack)
    (ran : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set')) :
    Untold s.stack s'.stack :=
  ⟨tcp_step_keeps_link (linkKeeper _) ran (.refl _),
    (tcp_step_keeps_ip_property (sendKeeper _) isIp driver tcp udp ran).1 (.refl _),
    (tcp_step_keeps_ready isIp driver tcp udp ran ready).2.2, tcp_step_lookups_stay_put_off ran⟩

theorem udp_step {s s' : iface.InterfaceOf R MB} {dev dev' : D} {isIp : Bool}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went} (ready : LowerStackReady s.stack)
    (ran : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set')) :
    Untold s.stack s'.stack :=
  ⟨udp_step_keeps_link (linkKeeper _) ran (.refl _),
    (udp_step_keeps_ip_property (sendKeeper _) isIp driver tcp udp ran).1 (.refl _),
    (udp_step_keeps_ready isIp driver tcp udp ran ready).2.2, udp_step_lookups_stay_put_off ran⟩

end Egress

/-- A step below the transports sends for Link or IP. -/
theorem lower_step {p : PublicProfile} {i : p.Iface} {m : PublicModel p} {stack : Stack p.R p.MB} {now : time.Instant}
    {dev dev' : p.D} {went : iface.Went} (reached : PublicLowerReached p i m)
    (run : iface.egress.InterfaceOf.lower_step p.driver i.stack now dev = ok (went, stack, dev')) :
    Untold i.stack stack := by
  refine ⟨?_, native_lower_step_keeps_ip_property (sendKeeper _).toIpLowerKeeper
      (fun _ _ _ _ _ ran => (·.trans (deferred_for_routed StackDriven.ipMem_laws ran))) run (.refl _),
    lower_step_keeps_last_now run, lower_step_lookups_stay_put_off run⟩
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
#print axioms lower_step

end Untold

end StackGlue.Poll
