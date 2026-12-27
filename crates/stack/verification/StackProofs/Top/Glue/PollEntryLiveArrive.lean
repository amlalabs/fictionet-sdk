import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollEntryLiveSocket

/-! A frame delivered through the typed socket set keeps the entry facts.
The joined arrival supplies the corresponding history step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {now : U64} {ss after : sockets.SocketSet TM UM TE B G C O UE U P D A}
  (rows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
  (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)

local notation "upperOps" => socketUpper tcp udp
local notation "Layers" => Joined R MB TM UM B G C O U P D A

section Frame

variable (upper : Upper (sockets.SocketSet TM UM TE B G C O UE U P D A))
  {Ready : sockets.SocketSet TM UM TE B G C O UE U P D A → Prop}
  (arrive : ∀ {before after now record reply}, Ready before →
    (upper).arrive before now record = ok (reply, after) → Ready after)
  (unblocked : ∀ {before after}, Ready before → (upper).unblocked before = ok after → Ready after)
  (learned : ∀ {before after lesson}, Ready before →
    (upper).too_big_taken before = ok (lesson, after) → Ready after)

include learned in
private theorem frame_error (live : Ready ss) {i i' : StackDriven.IpState R MB} {tick}
    (run : error_taken upper i ss tick = ok (i', after)) :
    Ready after := by
  unfold error_taken at run
  obtain ⟨⟨lesson, _⟩, read, run⟩ := Library.bind_ok_inv run
  have kept := learned live read
  cases lesson with
  | none => cases (Library.ok_pair_inj run).2; exact kept
  | some =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact kept

include arrive learned in
private theorem frame_held (live : Ready ss) {i i' : StackDriven.IpState R MB} {tick}
    (run : deliver_ip_held upper i ss tick = ok (i', after)) :
    Ready after := by
  unfold deliver_ip_held at run
  obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨middle, _⟩, offered, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, readLesson, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  apply frame_error upper learned _ readLesson
  cases held with
  | none => cases (Library.ok_pair_inj offered).1; exact live
  | some =>
    obtain ⟨⟨_, _⟩, arrived, offered⟩ := Library.bind_ok_inv offered
    obtain ⟨_, _, offered⟩ := Library.bind_ok_inv offered
    cases (Library.ok_pair_inj offered).1
    exact arrive live arrived

include arrive unblocked learned in
private theorem frame_packet (live : Ready ss) {i i' : StackDriven.IpState R MB} {tick p answer}
    (run : deliver_ip_packet upper i ss tick p = ok (answer, i', after)) :
    Ready after := by
  unfold deliver_ip_packet at run
  obtain ⟨_, told, run⟩ := StackEffect.RouteTold.of_run run
  replace live := told.keeps live (unblocked live)
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases a with
  | Done =>
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact unblocked live read
  | Up =>
    obtain ⟨isError, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrived, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have kept := arrive live arrived
    cases isError with
    | false => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact kept
    | true =>
      obtain ⟨⟨_, _⟩, readLesson, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
      exact frame_error upper learned kept readLesson
  | Held =>
    obtain ⟨⟨_, _⟩, delivered, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact frame_held upper arrive learned live delivered
  | Refused => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact live

include arrive unblocked learned in
/-- A frame preserves any socket predicate carried by the native callbacks. -/
private theorem frame_keeps (live : Ready ss) {st st' : Stack R MB} {frame}
    (run : Stack.deliver_frame upper st ss frame = ok (st', after)) :
    Ready after := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  cases a with
  | Done =>
    unfold Stack.link_took at step
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    obtain ⟨_, read, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact unblocked live read
  | Up =>
    obtain ⟨⟨o, _, _⟩, delivered, step⟩ := Library.bind_ok_inv step
    have kept := frame_packet upper arrive unblocked learned live delivered
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact kept
    | some =>
      unfold Stack.ip_refused at step
      obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
      obtain ⟨_, read, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact unblocked kept read
  | Held =>
    obtain ⟨_, read, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact unblocked live read
  | Refused => cases (Library.ok_pair_inj step).2; exact live

end Frame

include rows entries in
/-- Native frame delivery preserves the combined socket scheduler invariant. -/
theorem PrefixSockets.frame (live : PrefixSockets tcp udp now ss) {st st' : Stack R MB} {frame}
    (run : Stack.deliver_frame upperOps st ss frame = ok (st', after)) :
    PrefixSockets tcp udp now after :=
  frame_keeps upperOps (Ready := PrefixSockets tcp udp now)
    (fun {before after tick record answer} facts read =>
      PrefixSockets.arrive (ss := before) (after := after) rows entries facts
        (tick := tick) (record := record) (answer := answer) read)
    (PrefixSockets.unblocked rows)
    (fun {before after lesson} facts read =>
      PrefixSockets.learned (ss := before) (after := after) facts (lesson := lesson) read) live run

include rows entries in
/-- Native frame delivery preserves UDP readiness through either transport and lower-layer replies. -/
theorem PrefixUdp.frame_ready
    (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    {st st' : Stack R MB} {frame}
    (run : Stack.deliver_frame upperOps st ss frame = ok (st', after)) :
    PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.udp.count after.udp.udp :=
  frame_keeps upperOps (Ready := PrefixUdp.socketReady udp)
    (fun {before after tick record answer} facts read =>
      PrefixUdp.socket_arrive_ready (ss := before) (after := after) rows entries facts
        (tick := tick) (record := record) (answer := answer) read)
    (PrefixUdp.socket_unblocked_ready rows)
    (fun {before after lesson} facts read =>
      PrefixUdp.socket_learned_ready (ss := before) (after := after) facts (lesson := lesson) read) ready run

include rows entries in
/-- With the layer predicate instantiated by the existing joined reach,
a successful arrival carries all the live facts to the next frame. -/
theorem PrefixLive.arrive {Q X : Type} {api : Api Layers Q X} {initial : Layers}
    {s : iface.InterfaceOf R MB} {control : Control} {joined joined' : Layers}
    {st' : Stack R MB} {frame answer}
    (live : PrefixLive tcp udp (PollReach tcp udp api initial) s ss control joined)
    (run : Stack.deliver_frame upperOps s.stack ss frame = ok (st', after))
    (step : StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
      ok (answer, joined'))
    (related : Related { s with stack := st' } after { control with holder := joined'.upper.holder } joined') :
    PrefixLive tcp udp (PollReach tcp udp api initial) { s with stack := st' } after
      { control with holder := joined'.upper.holder } joined' := by
  have before : PrefixSockets tcp udp s.stack.last_now ss :=
    ⟨live.cache, live.udpCount, live.udpNoNamed⟩
  have kept := PrefixSockets.frame rows entries before run
  have clock := (deliver_frame_keeps_fields upperOps run).1
  have reached := Reach.arrive live.invariant step
    (iface_arrive_ne_held tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst step)
  refine ⟨related, reached, ?_, kept.ready.readable, kept.ready.empty⟩
  intro tick later
  exact kept.cache tick (by rwa [clock] at later)

#print axioms PrefixSockets.frame
#print axioms PrefixUdp.frame_ready
#print axioms PrefixLive.arrive

end StackGlue.Poll
