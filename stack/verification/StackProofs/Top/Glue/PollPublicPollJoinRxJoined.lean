import StackProofs.Top.Glue.PollPublicPollJoinRxLayers
import StackProofs.Top.Glue.PollEntryAdmittedClockReach
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollEntryFailedV6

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

theorem pulled_frames (x : layer.Pulled Ab) : NoFrames (pulled x : List LinkEv) := by
  cases x <;> constructor <;> simp [pulled]

end Frames

variable {p : PublicProfile} {m : PublicModel p} {T : U64}

/-- IP's clock is at most the time of the calls. -/
abbrev PublicAtMost (p : PublicProfile) (T : U64) (ip : StackDriven.IpState p.R p.MB) : Prop :=
  ip.host.now.val ≤ callTime T

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "Layers" => Joined p.R p.MB p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr

section Calls

variable (spec : PublicIpSpec p) (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val) (cap : T.val < U64.max)
  (udpLaws : PublicUdpLawfulSince p) (linked : LinkedRecords m.linkEvents m.ipEvents)

include spec linkMtu cap udpLaws linked

/-- One frame arrives. -/
theorem publicJoined_arrive {s next : Layers} {H} {frame : Slice U8} {result}
    (at_ : PublicJoinedSince m (PublicAtMost p T) s H)
    (ran : StackGlue.ifaceArrive PTcp PUdp p.R p.MB s T { bytes := frame } = ok (result, next)) :
    ∃ more, PublicJoinedSince m (PublicAtMost p T) next (H ++ more) ∧ framesOf more = [.received frame.val] ∧
      (downs more).filterMap wentFrame = [] := by
  have settled := iface_arrive_ne_held PTcp PUdp ran
  obtain ⟨a, written, native, _, kept⟩ :=
    chain_arrive (publicOuter_lessons spec cap udpLaws).toHeldLessons (publicNet_lawful spec linkMtu cap).unlessoned
      (publicNet_answers spec linkMtu cap).unlessoned (publicTransports_lawful udpLaws)
      (publicNet_hands linked).unlessoned T rfl { bytes := frame } trivial at_
  change StackGlue.ifaceArrive PTcp PUdp p.R p.MB s T { bytes := frame } = ok (a, written) at native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  rcases kept with ⟨ls, reached, _⟩ | ⟨_, reached⟩
  · exact ⟨.below { bytes := frame } :: answer a ++ ls.map Ev.lost, by
      have kept := reached settled
      rw [List.append_assoc] at kept
      exact kept, (arrival_frames _ a ls).1,
      (arrival_frames _ a ls).2⟩
  · exact ⟨_, reached, rfl, rfl⟩

/-- One pull of what the layers owe up. -/
theorem publicJoined_pull {s next : Layers} {H} {result}
    (at_ : PublicJoinedSince m (PublicAtMost p T) s H)
    (ran : (chainT (transportsTakes PTcp PUdp) (networkTakes p.R p.MB) (networkTold p.R p.MB)
      (transportsLearns PTcp PUdp)).pull s T = ok (result, next)) :
    ∃ more, PublicJoinedSince m (PublicAtMost p T) next (H ++ more) ∧ NoFrames more := by
  obtain ⟨answer, written, native, kept⟩ :=
    chain_pull (publicOuter_lessons spec cap udpLaws).toHeldLessons.toLessons
      ((publicOuter_lookups spec udpLaws).unlessoned ipLessonCall ipLessonAnswer)
      (publicNet_lawful spec linkMtu cap).unlessoned (publicNet_answers spec linkMtu cap).unlessoned
      (publicTransports_lawful udpLaws) (publicNet_hands linked).unlessoned T rfl at_
  change (chainT (transportsTakes PTcp PUdp) (networkTakes p.R p.MB) (networkTold p.R p.MB)
    (transportsLearns PTcp PUdp)).pull s T = ok (answer, written) at native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  exact ⟨_, kept, pulled_frames _⟩

omit linked spec linkMtu cap

/-- UDP gives up what it waits for, when no one below has anything: one report of its own
is one item above it. -/
theorem publicJoined_udpPull {s : Layers} {H} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {result}
    (at_ : PublicJoinedSince m (PublicAtMost p T) s H)
    (ran : (udpTakes PUdp).pull s.upper.second T = ok (result, u)) :
    ∃ more, PublicJoinedSince m (PublicAtMost p T) { s with upper := { s.upper with second := u } } (H ++ more) ∧
      NoFrames more := by
  obtain ⟨netRun, pairRun, net, ⟨tcpRun, udpRun, tcp, udp, merged⟩, linked, below, came_, down, out, above, lost, defers⟩ :=
    at_
  obtain ⟨answer, written, native, kept⟩ := (udpLaws m).1.pull T trivial udp
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  cases answer with
  | Nothing =>
    exact ⟨[], by
      rw [List.append_nil]
      exact ⟨netRun, pairRun, net, ⟨tcpRun, udpRun, tcp, by simpa [pulled] using kept, merged⟩, linked, below, came_,
        down, out, above, lost, defers⟩, .nil⟩
  | Taken =>
    exact ⟨[], by
      rw [List.append_nil]
      exact ⟨netRun, pairRun, net, ⟨tcpRun, udpRun, tcp, by simpa [pulled] using kept, merged⟩, linked, below, came_,
        down, out, above, lost, defers⟩, .nil⟩
  | Up x =>
    refine ⟨[.up (.record (.Second x))], ⟨netRun, pairRun ++ [.up (.record (.Second x))], net,
      ⟨tcpRun, udpRun ++ [.up (.record x)], tcp, kept, .second [.up (.record x)] merged (by simp) (by simp)⟩,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by simp, by simp⟩⟩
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

/-- UDP's SEND errors, reported one after the other. -/
private theorem publicJoined_udpErrors {s : Layers} {H} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    (drain : UdpSendErrorDrain PUdp T s.upper.second u) (at_ : PublicJoinedSince m (PublicAtMost p T) s H)
    (none_ : NoFrames H) :
    ∃ H', PublicJoinedSince m (PublicAtMost p T) { s with upper := { s.upper with second := u } } H' ∧ NoFrames H' := by
  generalize origin : s.upper.second = start at drain
  induction drain generalizing s H at_ none_ with
  | done _ => cases origin; exact ⟨H, at_, none_⟩
  | @step _ mid _ _ _ _ pulled _ ih =>
    cases origin
    obtain ⟨report, read⟩ := pull_once_to_pull PUdp pulled
    obtain ⟨more, kept, quiet⟩ := publicJoined_udpPull udpLaws at_ read
    exact ih (s := { s with upper := { s.upper with second := mid } }) kept (none_.append quiet) rfl

include spec linkMtu cap in
/-- IP gave up a lookup. Both transports hear it, UDP reports the errors it makes of it,
and both are told that they may send. -/
private theorem publicJoined_failed :
    FailedV6ReportReplay p.tcp p.udp (fun tick (state : Layers) => tick = T ∧
      ∃ H, PublicJoinedSince m (PublicAtMost p T) state H ∧ NoFrames H) := by
  rintro l0 l1 i0 i1 i2 s middle after control turn now hop rec _ _ _ ⟨rfl, history, chain, none_⟩ pull delivered read
    _ _ _ callback resume
  let before : Layers := ⟨⟨l0, i0, control.networkPending⟩, socketPair s turn control.holder, control.transportPending⟩
  let lower : Network p.R p.MB := ⟨l1, i2, control.networkPending⟩
  have netPull : (networkTakes p.R p.MB).pull before.lower now = ok (.Taken, ⟨l1, i1, control.networkPending⟩) :=
    chain_pull_up_done (ipTakes p.R p.MB) (ipTakes p.R p.MB).LayerInst linkTakes StackDriven.Prepare.linkTold
      (StackDriven.Prepare.ipLearns p.R p.MB) pull (deliver_link_up_notice_true_to_arrive delivered) rfl
  have netRead : (networkTakes p.R p.MB).LayerInst.take_failed_v6 ⟨l1, i1, control.networkPending⟩ =
      ok (some hop, lower) :=
    chain_take_failed_v6 (ipTakes p.R p.MB) (ipTakes p.R p.MB).LayerInst linkTakes StackDriven.Prepare.linkTold
      (StackDriven.Prepare.ipLearns p.R p.MB) read
  obtain ⟨udpAfter, failed, steps⟩ := socket_failed_v6_drain p.tcp p.udp p.storage.udpEntries turn control.holder callback
  let pair : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr :=
    { socketPair middle turn control.holder with second := udpAfter }
  obtain ⟨actual, actualRun, notified⟩ := chain_failed_pull_at
    ((publicNet_lawful spec linkMtu cap).unlessoned (ci := ipLessonCall) (ai := ipLessonAnswer))
    ((publicOuter_lookups spec udpLaws).unlessoned ipLessonCall ipLessonAnswer) rfl chain netPull netRead
  have told : PublicJoinedSince m (PublicAtMost p now) (⟨lower, pair, control.transportPending⟩ : Layers) history := by
    have same := Library.ok_inj (actualRun.symm.trans failed)
    change actual = pair at same
    rw [← same]
    exact notified
  obtain ⟨H, ⟨h₁, h₂, net, transport, frame⟩, quiet⟩ := publicJoined_udpErrors udpLaws
    (s := ⟨lower, pair, control.transportPending⟩) steps told none_
  have unblocked := (pair_unblocked_socket_eq p.tcp p.udp turn control.holder resume).1
  obtain ⟨_, ran, reached⟩ := (publicTransports_lawful (m := m) (T := now) udpLaws).unblocked transport
  obtain rfl := Library.ok_inj (ran.symm.trans unblocked)
  exact ⟨rfl, H, ⟨h₁, h₂, net, reached, frame⟩, quiet⟩

include spec linkMtu cap linked in
/-- The notices Link owes, each handed up and heard, until Link has none. -/
theorem publicJoined_drain {s : p.Iface} {next : Stack p.R p.MB} {before after : p.Sockets} {control : Control}
    (now : s.stack.last_now = T) (at_ : PublicJoinedSince m (PublicAtMost p T) (joinedView s before control) [])
    (ran : Stack.drain_link_up (socketUpper p.tcp p.udp) s.stack before = ok (next, after)) :
    ∃ H, PublicJoinedSince m (PublicAtMost p T) (joinedView { s with stack := next } after control) H ∧ NoFrames H := by
  subst now
  obtain ⟨_, ⟨_, H, chain, none_⟩, stopped, _, _, _⟩ :=
    drain_link_up_replays p.tcp p.udp (control := control)
      (Inv := fun tick (state : Layers) => tick = s.stack.last_now ∧
        ∃ H, PublicJoinedSince m (PublicAtMost p s.stack.last_now) state H ∧ NoFrames H)
      (by
        rintro tick _ _ ⟨rfl, H, live, none_⟩ read
        obtain ⟨more, kept, quiet⟩ := publicJoined_pull spec linkMtu cap udpLaws linked live read
        exact ⟨rfl, _, kept, none_.append quiet⟩)
      ⟨rfl, [], at_, .nil⟩ ran (publicJoined_failed spec linkMtu cap udpLaws)
  have native := network_pull_nothing_of_link_pull (ip := next.ip) (inner := control.networkPending) stopped
  exact ⟨H, chain_lower_pull_none_at
    ((publicNet_lawful spec linkMtu cap).unlessoned (ci := ipLessonCall) (ai := ipLessonAnswer)) rfl chain native, none_⟩

end Calls

#print axioms publicJoined_arrive
#print axioms publicJoined_pull
#print axioms publicJoined_drain

end StackGlue.Poll
