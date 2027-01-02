import IpLayer.Top.SettersKept
import StackProofs.Top.Accept.MessagesBrought
import StackProofs.Top.Accept.MessagesStep
import StackProofs.Top.Glue.PollBareSilent
import StackProofs.Top.Glue.PollInterfaceApart
import StackProofs.Top.Glue.PollPullRests
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.PollNetTraceLinkStage
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinPrefix
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls
import StackProofs.Top.Glue.PublicPollStates

/-! # Where a poll stands that answers plain frames

`AnsweringAt` is `Answering` of a state in a poll, with what the next step needs. The steps that read no frame keep it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerTop
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {g : Program} {clock : Int} {held : List (Nat × Nat)} {most : Nat} {past : List (List U8)}
  {owed : List StackBoundary.Frame} {own : Bool} {state : p.State} {m : PublicModel p}

structure AnsweringAt (g : Program) (clock : Int) (held : List (Nat × Nat)) (most : Nat) (past : List (List U8))
    (owed : List StackBoundary.Frame) (own : Bool) (state : p.State) (m : PublicModel p) : Prop where
  reached : PublicReached p state m
  synced : PublicSynced p state m
  bare : m.base.medium = .Ip
  ring : ∀ q, m.base.ipStart q → 4 ≤ q.ring
  came : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ past
  answering : Answering g clock held most past owed state.ifaceState.stack state.sockets
  /-- Link has no notice for IP. -/
  silent : state.ifaceState.stack.link.owed_up_len = 0#usize
  /-- No routes wait for a poll. -/
  applied : state.ifaceState.changed = false
  /-- The last frame was one of the layers below TCP and UDP. -/
  own : state.ifaceState.stack.own_last = own
  rests : g.tcpRows = [] → g.udpRows = [] → TransportsRest state

/-- What a step leaves of all that `Answering` reads. -/
structure SameAnswers (before after : p.State) : Prop where
  clock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now
  silent : after.ifaceState.stack.link.owed_up_len = before.ifaceState.stack.link.owed_up_len
  settings : held4 after.ifaceState.stack.ip.host = held4 before.ifaceState.stack.ip.host
  icmp : after.ifaceState.stack.ip.host.icmp = before.ifaceState.stack.ip.host.icmp
  reports : after.ifaceState.stack.ip.host.reports = before.ifaceState.stack.ip.host.reports
  errors : after.ifaceState.stack.ip.host.limit4 = before.ifaceState.stack.ip.host.limit4
  rows : UdpTableAged p.udp before.sockets.udp after.sockets.udp
  changed : after.ifaceState.changed = before.ifaceState.changed
  own : after.ifaceState.stack.own_last = before.ifaceState.stack.own_last
  tcp : OwesNoMore before.ifaceState.stack.last_now before.sockets after.sockets

theorem AnsweringAt.medium (at_ : AnsweringAt g clock held most past owed own state m) :
    state.ifaceState.stack.link.medium = .Ip := at_.reached.lower.medium.trans at_.bare

theorem AnsweringAt.still {after : p.State} {made} (at_ : AnsweringAt g clock held most past owed own state m)
    (ran : PublicQuiet p state after m made (PublicSynced p after)) (same : SameAnswers state after) :
    ∃ next, AnsweringAt g clock held most past owed own after next := by
  obtain ⟨_, next, _, _, seen, synced, _⟩ := ran
  have base := seen.follows.base
  have was := at_.answering
  have nets := congrArg (fun h => netsOf (h.1.1.1.val.take h.1.1.2.val)) same.settings
  exact ⟨next, seen.there, synced, base ▸ at_.bare, base ▸ at_.ring, fun frame there => at_.came frame <|
      (seen.follows.came seen.frames there).resolve_right fun ⟨_, new, _⟩ => (by rw [seen.device.1] at new; cases new),
    { limit := by rw [seen.limit]; exact was.limit
      routes := by rw [same.clock]; exact was.routes.kept same.settings
      nets := nets.trans was.nets
      owes := by rw [same.icmp]; exact was.owes
      short := was.short
      quiet := by rw [same.reports]; exact was.quiet
      errors := by rw [same.errors]; exact was.errors
      ports := fun port none_ => (was.ports port none_).aged p.storage.udpLayer.rows same.rows.rows },
    same.silent.trans at_.silent, same.changed.trans at_.applied, same.own.trans at_.own,
    fun tcps udps => (at_.rests tcps udps).left ⟨same.clock, same.tcp, same.rows.count⟩⟩

/-- Nothing here reads the device. -/
theorem AnsweringAt.device {s : p.Iface} {dev dev' : p.D} {set : p.Sockets}
    (at_ : AnsweringAt g clock held most past owed own ⟨s, dev, set⟩ m) : AnsweringAt g clock held most past owed own ⟨s, dev', set⟩ m :=
  { at_ with
    reached := { at_.reached with }
    rests := fun tcps udps => { at_.rests tcps udps with } }

/-- A step of the sockets. -/
theorem AnsweringAt.sockets {set : p.Sockets} {made} (at_ : AnsweringAt g clock held most past owed own state m)
    (ran : PublicQuiet p state (state.withSockets set) m made (PublicSynced p (state.withSockets set)))
    (rows : UdpTableAged p.udp state.sockets.udp set.udp) (tcp : OwesNoMore state.ifaceState.stack.last_now state.sockets set) :
    ∃ next, AnsweringAt g clock held most past owed own (state.withSockets set) next :=
  at_.still ran ⟨rfl, rfl, rfl, rfl, rfl, rfl, rows, rfl, rfl, tcp⟩

theorem AnsweringAt.pull {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (at_ : AnsweringAt g clock held most past owed own state m)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set)) :
    ∃ m', AnsweringAt g clock held most past owed own ⟨next, state.dev, set⟩ m' := by
  obtain ⟨ip, now, -, silent, -, own⟩ := pull_phase_silent (PublicLowerReached.bare_link at_.reached.lower at_.medium).quiet at_.silent ran
  exact at_.still (public_pull_phase_ran (public_poll_step_laws p) ran at_.reached at_.synced)
    ⟨now, silent.trans at_.silent.symm, congrArg (fun ip => held4 ip.host) ip, congrArg (fun ip => ip.host.icmp) ip,
      congrArg (fun ip => ip.host.reports) ip,
      congrArg (fun ip => ip.host.limit4) ip, udpPullPhase_aged p.storage.udpLayer p.storage.udpEntries ran,
      by obtain ⟨_, rfl⟩ := pull_phase_beside ran; rfl, own, fun by_ => pull_phase_keeps_owed by_ ran⟩

/-- After a pull Link has done what its clock asks. -/
theorem AnsweringAt.link_rests {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (at_ : AnsweringAt g clock held most past owed own state m)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set)) :
    LinkAtRest (p := p) ⟨next, state.dev, set⟩ := ⟨_, (at_.reached.pull_phase_places ran).1⟩

theorem AnsweringAt.acquiring {active : Bool} {next : stackOn! p.link p.ip} (at_ : AnsweringAt g clock held most past owed own state m)
    (ran : Stack.set_acquiring4 p.link.mem p.ip.mem state.ifaceState.stack active = ok next) :
    ∃ m', AnsweringAt g clock held most past owed own (state.withStack next) m' := by
  refine at_.still (public_acquiring_ran (public_poll_step_laws p) ran at_.reached at_.synced) ?_
  unfold Stack.set_acquiring4 at ran
  rw [at_.medium] at ran
  obtain ⟨_, set, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  obtain ⟨settings, -, icmp, errors, reports⟩ := IpLayerTop.set_acquiring4_kept set
  exact ⟨rfl, rfl, settings, icmp, reports, errors, .refl _, rfl, rfl, fun _ => id⟩

/-- The steps around the first pull while a socket waits for its IPv4 address. -/
theorem AnsweringAt.bootstrap {some_ quiet active : Bool} {next : p.Iface} {first pulled last : p.Sockets}
    (at_ : AnsweringAt g clock held most past owed own state m)
    (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp state.sockets = ok (some_, first))
    (pull : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState first = ok (quiet, next, pulled))
    (prepare : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp next pulled = ok (active, last)) :
    LinkAtRest (p := p) ⟨next, state.dev, last⟩ ∧ ∃ m', AnsweringAt g clock held most past owed own ⟨next, state.dev, last⟩ m' := by
  have laws := public_poll_step_laws p
  obtain ⟨_, at1⟩ := at_.sockets (public_bootstrap_read_ran laws refresh at_.reached at_.synced)
    (by rw [udpBootstrapRead_same refresh]; exact .refl _) fun _ kept => prepare_keeps_owed.refresh (a := state.ifaceState.stack) kept refresh
  obtain ⟨_, at2⟩ := at1.pull pull
  refine ⟨(at1.link_rests pull : LinkAtRest (p := p) ⟨next, state.dev, pulled⟩), ?_⟩
  exact at2.sockets (public_prepare_ran laws prepare at2.reached)
    (udpPrepareSockets_aged p.storage.udpLayer prepare) fun _ kept => prepare_keeps_owed.prepare kept prepare

/-- One plain frame. -/
theorem AnsweringAt.frame {now : fictionet_core.Time} {lent released : p.D} {frame : Slice U8} {stack : stackOn! p.link p.ip}
    {set : p.Sockets} (at_ : AnsweringAt g clock held most past owed own state m) (few : owed.length < 4)
    (plain : AsksAnswer g held most frame.val)
    (errors : ¬ PlainEcho held most frame.val → ((past ++ [frame.val]).filter notEcho).length ≤ 10)
    (taken : p.driver.receive state.dev now = ok (some frame, lent))
    (ran : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) state.ifaceState.stack state.sockets frame = ok (stack, set))
    (gone : p.driver.release lent = ok released) :
    ∃ owed' next, AnsweringAt g clock held most (past ++ [frame.val]) owed' own ⟨{ state.ifaceState with stack }, released, set⟩ next ∧
      Adds g held clock frame.val owed owed' := by
  obtain ⟨next, _, follows, device, frames, _, _, _, limit, _, _, reached, synced, _⟩ :=
    (public_poll_step_laws p).frame taken ran gone m at_.reached at_.synced
  obtain ⟨tcp, owed', answering, adds⟩ := at_.answering.frame at_.reached at_.medium at_.ring few plain errors ran limit
  have came : ∀ f, .below f ∈ next.linkEvents → f.bytes.val ∈ past ++ [frame.val] := fun f there => by
    rcases follows.came frames there with old | ⟨_, new, is⟩
    · exact List.mem_append_left _ (at_.came f old)
    · rw [device] at new
      cases List.mem_singleton.mp new
      exact List.mem_append_right _ (List.mem_singleton.mpr is.symm)
  exact ⟨owed', next, ⟨reached, synced, follows.base ▸ at_.bare, follows.base ▸ at_.ring, came, answering,
    (congrArg (·.owed_up_len) (deliver_frame_bare_link _ at_.medium ran)).trans at_.silent,
    at_.applied, (deliver_frame_keeps_fields _ ran).2.2.1.trans at_.own, fun tcps udps => (at_.rests tcps udps).left
      ⟨(deliver_frame_keeps_fields _ ran).1, tcp, (udpDeliverFrame_aged p.storage.udpLayer p.storage.udpEntries ran).count⟩⟩, adds⟩

#print axioms AnsweringAt.still
#print axioms AnsweringAt.pull
#print axioms AnsweringAt.acquiring
#print axioms AnsweringAt.bootstrap
#print axioms AnsweringAt.frame

end StackAccept
