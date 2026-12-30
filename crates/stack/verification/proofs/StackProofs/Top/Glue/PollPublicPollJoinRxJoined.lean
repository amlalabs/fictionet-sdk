import StackProofs.Top.Glue.PollPublicPollJoinRxLayers
import StackProofs.Top.Glue.PollEntryAdmittedClockReach
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollPublicPollJoinReportsJoined
import StackProofs.Top.Glue.PollPublicPollJoinReportsUdp
import StackProofs.Top.Glue.SocketMarks

/-! # An arrival and a pull of the joined layers, from the state where a step began

Both end in the composition's run with what passed in them added. An arrival adds its
one frame below Link, and nothing goes down. A pull adds no frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes networkTold transportsTakes transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

section Frames

variable {Ab Rq Ur Rf Q A N : Type}
local notation "LinkEv" => Ev (fictionet_interface_frames.Wire (Slice U8)) Ab Rq Ur fictionet_interface_frames.Device
  Rf Q A N

/-- No frame passed below Link. -/
structure NoFrames (h : List LinkEv) : Prop where
  came : (came h).filterMap cameFrame = []
  went : (downs h).filterMap wentFrame = []

theorem NoFrames.nil : NoFrames ([] : List LinkEv) := ⟨rfl, rfl⟩

theorem NoFrames.append {a b : List LinkEv} (first : NoFrames a) (next : NoFrames b) : NoFrames (a ++ b) :=
  ⟨by rw [came_append, List.filterMap_append, first.came, next.came]; rfl,
    by rw [downs_append, List.filterMap_append, first.went, next.went]; rfl⟩

theorem NoFrames.frames {h : List LinkEv} (none_ : NoFrames h) : framesOf h = [] := by
  rw [framesOf_took none_.went, none_.came]

/-- What an arrival adds below Link: its one frame. -/
theorem arrival_frames (b : fictionet_interface_frames.Wire (Slice U8)) (a : layer.Arrival Ab Rf)
    (ls : List (Told Ab A N)) :
    framesOf ((.below b :: answer a ++ ls.map Ev.lost : List LinkEv)) = [.received b.bytes.val] ∧
      (downs ((.below b :: answer a ++ ls.map Ev.lost : List LinkEv))).filterMap wentFrame = [] := by
  constructor
  · cases a <;> simp [framesOf, answer, List.filterMap_map]
  · cases a <;> simp [answer, wentFrame]

theorem answered_frames (b : fictionet_interface_frames.Wire (Slice U8)) (a : layer.Arrival Ab Rf) :
    framesOf ((.below b :: answer a : List LinkEv)) = [.received b.bytes.val] ∧
      (downs ((.below b :: answer a : List LinkEv))).filterMap wentFrame = [] := by
  simpa only [List.map_nil, List.append_nil] using arrival_frames (Rq := Rq) (Ur := Ur) (Q := Q) (N := N) b a []

end Frames

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {heard takes : Prop}

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "Layers" => Joined p.link p.ip p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr

section Calls

variable (spec : PublicIpSpec p) (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val) (cap : T.val < U64.max)
  (udpLaws : PublicUdpLawfulSince p) (linked : LinkedRecords m.linkEvents m.ipEvents)

include spec linkMtu cap udpLaws linked

/-- One frame arrives. What goes up for it, the transports made of the record that they got. -/
theorem publicJoined_arrive {s next : Layers} {H} {frame : Slice U8} {result}
    (hears : ∀ {x}, HandedIn (networkTakes p.link p.ip) s.lower T { bytes := frame } x → TcpHears heard x)
    (at_ : PublicJoinedSince m host T (PublicAtMost p T) heard takes s H)
    (ran : StackGlue.ifaceArrive PTcp PUdp p.link p.ip s T { bytes := frame } = ok (result, next)) :
    ∃ more, PublicJoinedSince m host T (PublicAtMost p T) heard takes next (H ++ more) ∧ framesOf more = [.received frame.val] ∧
      (downs more).filterMap wentFrame = [] ∧
      HandsOn (networkTakes p.link p.ip) (transportsTakes PTcp PUdp) s.lower s.upper T { bytes := frame } (outs more) := by
  have settled := iface_arrive_ne_held PTcp PUdp ran
  obtain ⟨a, written, native, _, kept⟩ :=
    chain_arrive_handed (publicOuter_lessons udpLaws (publicIp_told spec cap)).toHeldLessons
      (publicNet_lawful spec linkMtu cap).unlessoned (publicNet_answers spec linkMtu cap).unlessoned
      (publicTransports_lawful udpLaws) T rfl { bytes := frame } trivial
      (fun handed inv here => ⟨(publicNet_hands publicIp_reads linked PublicLinkSince.related).unlessoned _ _ _ inv here, hears
          handed⟩) at_
  change StackGlue.ifaceArrive PTcp PUdp p.link p.ip s T { bytes := frame } = ok (a, written) at native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  rcases kept with ⟨ls, made, reached, _⟩ | ⟨_, made, reached⟩
  · refine ⟨.below { bytes := frame } :: answer a ++ ls.map Ev.lost, by
      have kept := reached settled
      rw [List.append_assoc] at kept
      exact kept, (arrival_frames _ a ls).1, (arrival_frames _ a ls).2, ?_⟩
    cases a <;> simp [outs, answer, List.filterMap_map] <;> exact made
  · exact ⟨_, reached, rfl, rfl, made⟩

omit linked in
/-- One pull that Link and IP took themselves. -/
theorem publicJoined_pull {s next : Layers} {H} {net}
    (at_ : PublicJoinedSince m host T (PublicAtMost p T) heard takes s H)
    (taken : (networkTakes p.link p.ip).pull s.lower T = ok (.Taken, net))
    (ran : (chainT (transportsTakes PTcp PUdp) (networkTakes p.link p.ip) (networkTold p.link p.ip)
      (transportsLearns PTcp PUdp)).pull s T = ok (.Taken, next)) :
    PublicJoinedSince m host T (PublicAtMost p T) heard takes next H := by
  obtain ⟨answer, written, native, kept⟩ :=
    chain_pull_handed (publicOuter_lessons udpLaws (publicIp_told spec cap)).toHeldLessons.toLessons
      ((publicOuter_lookups spec udpLaws).unlessoned ipLessonCall ipLessonAnswer)
      (publicNet_lawful spec linkMtu cap).unlessoned (publicNet_answers spec linkMtu cap).unlessoned
      (publicTransports_lawful udpLaws) T rfl
      (fun ⟨_, up⟩ => nomatch (Library.ok_pair_inj (taken.symm.trans up)).1) at_
  change (chainT (transportsTakes PTcp PUdp) (networkTakes p.link p.ip) (networkTold p.link p.ip)
    (transportsLearns PTcp PUdp)).pull s T = ok (answer, written) at native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  simp only [pulled, List.append_nil] at kept
  exact kept

omit linked spec linkMtu cap

/-- The sockets are told that they may try again. -/
theorem publicJoined_told {links : p.link.State → List PollLinkEv → Prop}
    {ips : StackDriven.IpState p.ip → List PollIpEv → Prop} {lower : Network p.link p.ip} {before after : p.Sockets}
    {turn holder outer} {H} (at_ : PublicJoinedAs links ips m host T heard (⟨lower, socketPair before turn holder, outer⟩ : Layers)
        H)
    (told : (socketUpper p.tcp p.udp).unblocked before = ok after) :
    PublicJoinedAs links ips m host T heard (⟨lower, socketPair after turn holder, outer⟩ : Layers) H := by
  obtain ⟨h₁, h₂, net, transport, frame⟩ := at_
  obtain ⟨_, ran, reached⟩ := (publicTransports_lawful udpLaws).unblocked transport
  obtain rfl := Library.ok_inj (ran.symm.trans (pair_unblocked_socket_eq p.tcp p.udp turn holder told).1)
  exact ⟨h₁, h₂, net, reached, frame⟩

/-- UDP gives up what it waits for, when no one below has anything: one report of its own
is one item above it. -/
theorem publicJoined_udpPull {s : Layers} {H} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {result}
    (at_ : PublicJoinedSince m host T (PublicAtMost p T) heard takes s H)
    (ran : (udpTakes PUdp).pull s.upper.second T = ok (result, u)) :
    ∃ more, PublicJoinedSince m host T (PublicAtMost p T) heard takes { s with upper := { s.upper with second := u } }
      (H ++ more) ∧
      NoFrames more ∧ outs more = udpTold (pulledReports result) := by
  obtain ⟨netRun, pairRun, net, ⟨⟨tcpRun, udpRun, tcp, udp, merged⟩, got⟩, linked, below, came_, down, out,
    above, lost, defers⟩ :=
    at_
  obtain ⟨answer, written, native, kept⟩ := (udpLaws m).1.pull T trivial udp
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  cases answer with
  | Nothing =>
    exact ⟨[], by
      rw [List.append_nil]
      exact ⟨netRun, pairRun, net, ⟨⟨tcpRun, udpRun, tcp, by simpa [pulled] using kept, merged⟩, got⟩, linked, below,
        came_,
        down, out, above, lost, defers⟩, .nil, rfl⟩
  | Taken =>
    exact ⟨[], by
      rw [List.append_nil]
      exact ⟨netRun, pairRun, net, ⟨⟨tcpRun, udpRun, tcp, by simpa [pulled] using kept, merged⟩, got⟩, linked, below,
        came_,
        down, out, above, lost, defers⟩, .nil, rfl⟩
  | Up x =>
    refine ⟨[.up (.record (.Second x))], ⟨netRun, pairRun ++ [.up (.record (.Second x))], net,
      ⟨⟨tcpRun, udpRun ++ [.up (.record x)], tcp, kept, .second [.up (.record x)] merged (by simp) (by simp)⟩,
        by simpa using got⟩,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by simp, by simp⟩, rfl⟩
    · simpa using linked.up
    · simpa using linked.down
    · simpa using linked.failed
    · simpa using linked.waiting
    · simpa using below
    · simpa using came_
    · simpa using down
    · simpa using out
    · simpa using above
    · rcases lost with none_ | held
      · left; simpa using none_
      · right; exact held
    · exact ⟨by simpa using defers.lower, by simpa using defers.upper, by simpa using defers.resolving,
        by simpa using defers.failed⟩

/-- Reports of UDP, pulled one after the other. -/
private theorem publicJoined_udpPulls {s : Layers} {H} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {reports}
    (pulls : UdpPulls PUdp T s.upper.second reports u) (at_ : PublicJoinedSince m host T (PublicAtMost p T) heard takes s H)
    (none_ : NoFrames H) :
    ∃ H', PublicJoinedSince m host T (PublicAtMost p T) heard takes { s with upper := { s.upper with second := u } } H' ∧
      NoFrames H' ∧ outs H' = outs H ++ udpTold reports := by
  generalize origin : s.upper.second = start at pulls
  induction pulls generalizing s H at_ none_ with
  | nil _ => cases origin; exact ⟨H, at_, none_, (List.append_nil _).symm⟩
  | @cons _ mid _ report _ pull _ ih =>
    cases origin
    obtain ⟨more, kept, quiet, made⟩ := publicJoined_udpPull udpLaws at_ pull
    obtain ⟨H', last, still, up⟩ := ih (s := { s with upper := { s.upper with second := mid } }) kept (none_.append quiet) rfl
    exact ⟨H', last, still, by rw [up, outs_append, made, List.append_assoc, udpTold, udpTold, udpTold, List.map_append]⟩

variable {origin : p.State} (from_ : PublicPollAt p origin m) (synced : PublicSynced p origin m)

include spec linkMtu cap from_ synced

/-- IP gave up a lookup. Both transports hear it, UDP reports the errors it makes of it,
and both are told that they may send. -/
private theorem publicJoined_failed :
    FailedV6ReportReplay p.tcp p.udp (fun tick set (state : Layers) => tick = T ∧
      ∃ H, PublicJoinedSince m host T (PublicAtMost p T) heard takes state H ∧ NoFrames H ∧
        (outs H ≠ [] → SocketsMarked set) ∧ EntriesTold m.base.mtu.val origin.sockets set (outs H)) := by
  rintro l0 l1 i0 i1 i2 s middle after control turn now hop rec _ _ _ ⟨rfl, history, chain, none_,
    _, written⟩ pull delivered read
    _ lost owed callback resume
  let before : Layers := ⟨⟨l0, i0, control.networkPending⟩, socketPair s turn control.holder, control.transportPending⟩
  let lower : Network p.link p.ip := ⟨l1, i2, control.networkPending⟩
  have netPull : (networkTakes p.link p.ip).pull before.lower now = ok (.Taken, ⟨l1, i1, control.networkPending⟩) :=
    chain_pull_up_done (ipTakes p.ip) (ipTakes p.ip).LayerInst p.link.takes StackDriven.Prepare.linkTold
      (StackDriven.Prepare.ipLearns p.ip) pull (deliver_link_up_notice_true_to_arrive delivered) rfl
  have netRead : (networkTakes p.link p.ip).LayerInst.take_failed_v6 ⟨l1, i1, control.networkPending⟩ =
      ok (some hop, lower) :=
    chain_take_failed_v6 (ipTakes p.ip) (ipTakes p.ip).LayerInst p.link.takes StackDriven.Prepare.linkTold
      (StackDriven.Prepare.ipLearns p.ip) read
  obtain ⟨udpAfter, reports, failed, refusals, noted, tcpEntries⟩ :=
    socket_failed_v6_reported p.tcp p.udp turn control.holder callback
  let pair : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr :=
    { socketPair middle turn control.holder with second := udpAfter }
  obtain ⟨actual, actualRun, notified⟩ := chain_failed_pull_at
    ((publicNet_lawful spec linkMtu cap).unlessoned (ci := ipLessonCall) (ai := ipLessonAnswer))
    ((publicOuter_lookups spec udpLaws).unlessoned ipLessonCall ipLessonAnswer) rfl chain netPull netRead
  have told : PublicJoinedSince m host now (PublicAtMost p now) heard takes
    (⟨lower, pair, control.transportPending⟩ : Layers) history
    := by
    have same := Library.ok_inj (actualRun.symm.trans failed)
    change actual = pair at same
    rw [← same]
    exact notified
  obtain ⟨H, joined, quiet, up⟩ := publicJoined_udpPulls udpLaws
    (s := ⟨lower, pair, control.transportPending⟩) refusals.toPulls told none_
  have errors := UdpErrorsKept.pulled refusals.toPulls noted (joined.sizes from_ synced.2)
  refine ⟨rfl, H, publicJoined_told udpLaws joined resume, quiet, fun _ =>
    (unblocked_kept resume).marked (.inl (failed_v6_error_marks callback lost owed)), ?_⟩
  rw [up]
  simpa using (written.trans ⟨tcpEntries, reports, rfl, errors⟩).trans (.none (unblocked_kept resume))

/-- The notices Link owes, each handed up and heard, until Link has none. -/
theorem publicJoined_drain {s : p.Iface} {next : stackOn! p.link p.ip} {after : p.Sockets} {control : Control}
    (now : s.stack.last_now = T)
    (at_ : PublicJoinedSince m host T (PublicAtMost p T) heard takes (joinedView s origin.sockets control) [])
    (ran : Stack.drain_link_up p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.stack origin.sockets = ok (next, after)) :
    ∃ H, PublicJoinedSince m host T (PublicAtMost p T) heard takes (joinedView { s with stack := next } after control) H ∧
      NoFrames H ∧ (outs H ≠ [] → SocketsMarked after) ∧
      EntriesTold m.base.mtu.val origin.sockets after (outs H) := by
  subst now
  obtain ⟨_, ⟨_, H, chain, none_, told⟩, stopped, _, _, _⟩ :=
    drain_link_up_replays p.tcp p.udp (control := control)
      (Inv := fun tick set (state : Layers) => tick = s.stack.last_now ∧
        ∃ H, PublicJoinedSince m host s.stack.last_now (PublicAtMost p s.stack.last_now) heard takes state H ∧ NoFrames H ∧
          (outs H ≠ [] → SocketsMarked set) ∧ EntriesTold m.base.mtu.val origin.sockets set (outs H))
      (by
        rintro tick _ _ _ _ _ ⟨rfl, H, live, none_, marks, written⟩ taken read kept
        exact ⟨rfl, _, publicJoined_pull spec linkMtu cap udpLaws live taken read, none_, kept.marked ∘ marks,
          by simpa using written.trans (.none kept)⟩)
      ⟨rfl, [], at_, .nil, fun up => (up rfl).elim, .none (.refl _)⟩ ran
      (publicJoined_failed spec linkMtu cap udpLaws from_ synced)
  have native := network_pull_nothing_of_link_pull (ip := next.ip) (inner := control.networkPending) stopped
  refine ⟨H, ?_, none_, told⟩
  unfold PublicJoinedSince PublicJoinedOver PublicJoinedAs at chain ⊢
  exact chain_lower_pull_none_at ((publicNet_lawful spec linkMtu cap).unlessoned.pull _ rfl) chain native

end Calls

#print axioms publicJoined_arrive
#print axioms publicJoined_pull
#print axioms publicJoined_drain

end StackGlue.Poll
