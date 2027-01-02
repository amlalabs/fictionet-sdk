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
    {turn chosen holder outer} {H} (at_ : PublicJoinedAs links ips m host T heard (⟨lower, socketPair before turn chosen holder, outer⟩ : Layers)
        H)
    (told : (socketUpper p.tcp p.udp).unblocked before = ok after) :
    PublicJoinedAs links ips m host T heard (⟨lower, socketPair after turn chosen holder, outer⟩ : Layers) H := by
  obtain ⟨h₁, h₂, net, transport, frame⟩ := at_
  obtain ⟨_, ran, reached⟩ := (publicTransports_lawful udpLaws).unblocked transport
  obtain rfl := Library.ok_inj (ran.symm.trans (pair_unblocked_socket_eq p.tcp p.udp turn chosen holder told))
  exact ⟨h₁, h₂, net, reached, frame⟩

include spec linkMtu cap

/-- The notices Link owes, each handed up and heard, until Link has none. They give the program nothing: what UDP says
of a failed lookup comes with its next pull. -/
theorem publicJoined_drain {s : p.Iface} {next : stackOn! p.link p.ip} {before after : p.Sockets} {control : Control}
    (now : s.stack.last_now = T)
    (at_ : PublicJoinedSince m host T (PublicAtMost p T) heard takes (joinedView s before control) [])
    (ran : Stack.drain_link_up p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.stack before = ok (next, after)) :
    PublicJoinedSince m host T (PublicAtMost p T) heard takes (joinedView { s with stack := next } after control) [] := by
  subst now
  obtain ⟨_, chain, stopped⟩ :=
    drain_link_up_replays p.tcp p.udp (control := control)
      (Inv := fun state : Layers =>
        PublicJoinedSince m host s.stack.last_now (PublicAtMost p s.stack.last_now) heard takes state [])
      (publicJoined_pull spec linkMtu cap udpLaws) at_ ran
  have native := network_pull_nothing_of_link_pull (ip := next.ip) (inner := control.networkPending) stopped
  unfold PublicJoinedSince PublicJoinedOver PublicJoinedAs at chain ⊢
  exact chain_lower_pull_none_at ((publicNet_lawful spec linkMtu cap).unlessoned.pull _ rfl) chain native

end Calls

#print axioms publicJoined_arrive
#print axioms publicJoined_pull
#print axioms publicJoined_drain

end StackGlue.Poll
