import IpLayer.Effect.Ip.Wrap
import IpLayer.Effect.Host.SameRouting
import IpLayer.Effect.PathMtuClock
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Lemmas.Expire

/-! # A send leaves the choice of a route as it was

Sending a packet, one of a transport's or one IP owes, leaves every field the
choice of a route or a source reads but the clock: the addresses, the routes
and the Redirect. So the first hop of every path is the same after it, at the
same time (`IpLayerHost.next_hop4_for_reads`, `IpLayerHost.next_hop6_reads`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerMoves

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {a b c host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- Every field the choice of a route or a source reads, but the clock, is after a call what it was
before, and so are what the link reported of the IPv6 addresses and the limits on a payload. -/
structure KeepsRouting (before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop
    extends SameRouting after { before with now := after.now } where
  six : after.six = before.six
  payload : after.payload_max = before.payload_max

/-- What the reading of IP has of the routing: the addresses, the routes and the Redirect in force, with
the router in whose place it stands. -/
def routing (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (host.config, (host.v4, host.v4_len), (host.v6, host.v6_len), (host.routes4, host.routes4_len, host.default4),
    (host.routes6, host.routes6_len, host.default6), host.six, redirOf host,
    host.redirect4_router)

/-- The same routing has the same Redirect in force. -/
theorem redirOf_of_routing {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : routing after = routing host) :
    redirOf after = redirOf host := congrArg (·.2.2.2.2.2.2.1) same

local macro "same_routing" : tactic => `(tactic| exact ⟨by constructor <;> rfl, rfl, rfl⟩)

namespace KeepsRouting

theorem refl (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : KeepsRouting host host := by
  same_routing

theorem trans (first : KeepsRouting a b) (second : KeepsRouting b c) : KeepsRouting a c where
  config := second.config.trans first.config
  now := rfl
  v4 := second.v4.trans first.v4
  v4_len := second.v4_len.trans first.v4_len
  v6 := second.v6.trans first.v6
  v6_len := second.v6_len.trans first.v6_len
  routes4 := second.routes4.trans first.routes4
  routes4_len := second.routes4_len.trans first.routes4_len
  routes6 := second.routes6.trans first.routes6
  routes6_len := second.routes6_len.trans first.routes6_len
  default4 := second.default4.trans first.default4
  default6 := second.default6.trans first.default6
  redirect4_set := second.redirect4_set.trans first.redirect4_set
  redirect4_src := second.redirect4_src.trans first.redirect4_src
  redirect4_dst := second.redirect4_dst.trans first.redirect4_dst
  redirect4_tos := second.redirect4_tos.trans first.redirect4_tos
  redirect4_gw := second.redirect4_gw.trans first.redirect4_gw
  redirect4_router := second.redirect4_router.trans first.redirect4_router
  networks := second.networks.trans first.networks
  duplicates := second.duplicates.trans first.duplicates
  six := second.six.trans first.six
  payload := second.payload.trans first.payload

/-- What the reading of IP has of the routing is as it was. -/
theorem routing (same : KeepsRouting a b) : IpLayerTop.routing b = IpLayerTop.routing a := by
  simp only [IpLayerTop.routing, redirOf, same.config, same.v4, same.v4_len, same.v6, same.v6_len, same.routes4,
    same.routes4_len, same.default4, same.routes6, same.routes6_len, same.default6, same.six, same.redirect4_set,
    same.redirect4_src, same.redirect4_dst, same.redirect4_tos, same.redirect4_gw, same.redirect4_router]

/-- A call that writes only what the host owes keeps the routing. -/
theorem of_owed {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : x = Std.bind x (fun r => ok (withOwedSameLimit4 host r))) (ran : x = ok after) :
    KeepsRouting host after := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  rw [frame]
  same_routing

end KeepsRouting

/-- The clock moved, and the cached routes whose time is over forgotten, keep the routing. -/
theorem set_now_keeps_routing (ran : Host.set_now mem host now = ok after) : KeepsRouting host after := by
  rw [set_now_route_cache_eq] at ran
  cases Library.ok_inj ran
  same_routing

/-- The host's clock moved keeps the routing. -/
theorem tick_keeps {t : U64} (ran : Host.tick mem host now = ok (t, after)) :
    KeepsRouting host after := by
  unfold Host.tick at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> cases (Library.ok_pair_inj ran).2 <;> same_routing

/-- The clock of the path MTUs moved keeps the routing. -/
theorem path_mtu_clock_keeps_routing (ran : Host.path_mtu_clock mem host now = ok after) :
    KeepsRouting host after := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact tick_keeps tick
  · cases Library.ok_inj ran
    exact .refl _

/-- Dropping the messages owed that do not fit their paths keeps the routing. -/
theorem settle_owed_keeps_routing (ran : Host.settle_owed mem host now = ok after) : KeepsRouting host after := by
  walk ran after
  unfold Host.settle_owed
  answer_steps
  all_goals first
    | (refine .trans ?_ (tick_keeps (by assumption)); same_routing)
    | (same_routing)

private theorem end_slot_keeps {i : Usize} (ran : Ip.end_slot mem ip i now = ok next) :
    KeepsRouting ip.host next.host := by
  unfold Ip.end_slot at ran
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, ended, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  split at ended
  · split at ended
    · exact .trans (by same_routing) (.of_owed (IpLayerMoves.v4_timed_out_owed ..) ended)
    · exact .trans (by same_routing) (.of_owed (IpLayerMoves.v6_timed_out_owed ..) ended)
  · cases Library.ok_inj ended
    same_routing

private theorem expire_loop_keeps {i : Usize} {out} (ran : Ip.expire_loop mem ip now i = ok out) :
    KeepsRouting ip.host out.1 := by
  revert ip i out ran
  apply Ip.expire_loop.fixpoint_induct mem now
    (motive := fun f => ∀ ip i out, f ip i = ok out → KeepsRouting ip.host out.1)
  · exact Loop.answers_admissible2 _
  · intro f ih ip i out ran
    dsimp only at ran
    split at ran
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, ended, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      refine .trans ?_ (ih _ _ _ ran)
      split at ended
      · exact end_slot_keeps ended
      · cases Library.ok_inj ended; exact .refl _
    · cases Library.ok_inj ran; exact .refl _

theorem expire_keeps_routing (ran : Ip.expire mem ip now = ok next) : KeepsRouting ip.host next.host := by
  unfold Ip.expire at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, loop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact expire_loop_keeps loop

/-- Writing the headers of a transport's packet keeps the routing. -/
theorem wrap_keeps_routing {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now send out =
      ok (next, out')) :
    KeepsRouting ip.host next.host := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := IpEffect.wrap_writes run
  same_routing

/-- Writing a packet IP owes keeps the routing. -/
theorem emit_keeps_routing {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out =
      ok (next, out')) :
    KeepsRouting ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit at run
  obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  refine .trans (tick_keeps tick) ?_
  split at run
  · iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1
    same_routing
  · iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1
    same_routing

/-- Asking for a transport's packet keeps the routing. -/
theorem want_keeps_routing {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want mem ip now send = ok next) :
    KeepsRouting ip.host next.host := by
  walk run next
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want
  answer_steps
  all_goals same_routing

/-- Giving up a packet IP owes keeps the routing. -/
theorem unsent_keeps_routing {why : fictionet_interface_datagrams.SendRefusal}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok next) :
    KeepsRouting ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent at run
  split at run <;>
    (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
     cases Library.ok_inj run
     same_routing)

/-- A deferral, and its end by the progress of the link, keep the host. -/
theorem lower_progress_host
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem ip = ok next) :
    next.host = ip.host := by
  rcases IpEffect.ip_lower_progress_effect mem ip with same | same <;> (cases Library.ok_inj (same.symm.trans run); rfl)

theorem deferred_for_host {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for mem ip now retry = ok next) :
    next.host = ip.host := by
  obtain ⟨_, _, deferred, _, rfl⟩ := IpEffect.ip_deferred_for_effect run
  obtain ⟨_, same, _⟩ := IpEffect.ip_deferred_effect mem ip now
  cases Library.ok_inj (same.symm.trans deferred)
  rfl

/-- Asking for a packet IP owes keeps the routing. -/
theorem prepare_keeps_routing {owed : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now =
      ok (owed, next)) :
    KeepsRouting ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare at run
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨moved, move, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨settled, settle, run⟩ := Library.bind_ok_inv run
  obtain ⟨ended, expire, run⟩ := Library.bind_ok_inv run
  have moves : KeepsRouting ip.host moved := by
    split at move
    · exact .trans (by same_routing) (set_now_keeps_routing move)
    · cases Library.ok_inj move; same_routing
  have ticks : KeepsRouting ip.host settled := by
    refine (moves.trans (path_mtu_clock_keeps_routing clock)).trans ?_
    split at settle
    · exact settle_owed_keeps_routing settle
    · cases Library.ok_inj settle; exact .refl _
  have ends : KeepsRouting ip.host ended.host := by
    refine ticks.trans ?_
    split at expire
    · iterate 2 obtain ⟨_, _, expire⟩ := Library.bind_ok_inv expire
      split at expire
      · exact expire_keeps_routing expire
      · cases Library.ok_inj expire; exact .refl _
    · cases Library.ok_inj expire; exact .refl _
  refine ends.trans ((?_ : ∀ r, _ = ok r → KeepsRouting ended.host r.2.host) _ run)
  answer_steps
  all_goals first
    | exact .refl _
    | (rename_i cleared
       rw [IpEffect.ip_unblocked_effect] at cleared
       cases Library.ok_inj cleared
       exact .refl _)

end IpLayerTop
