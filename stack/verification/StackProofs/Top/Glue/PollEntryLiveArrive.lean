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

local notation "Ready" => PrefixSockets tcp udp now
local notation "upperOps" => socketUpper tcp udp
local notation "Layers" => Joined R MB TM UM B G C O U P D A

namespace PrefixSockets

private theorem error (live : Ready ss) {i i' : StackDriven.IpState R MB} {tick}
    (run : error_taken upperOps i ss tick = ok (i', after)) :
    Ready after := by
  unfold error_taken at run
  obtain ⟨⟨lesson, _⟩, read, run⟩ := Library.bind_ok_inv run
  have kept := live.learned read
  cases lesson with
  | none => cases (Library.ok_pair_inj run).2; exact kept
  | some =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact kept

include rows entries

private theorem held (live : Ready ss) {i i' : StackDriven.IpState R MB} {tick}
    (run : deliver_ip_held upperOps i ss tick = ok (i', after)) :
    Ready after := by
  unfold deliver_ip_held at run
  obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨middle, _⟩, offered, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  apply error _ learned
  cases held with
  | none => cases (Library.ok_pair_inj offered).1; exact live
  | some =>
    obtain ⟨⟨_, _⟩, arrived, offered⟩ := Library.bind_ok_inv offered
    obtain ⟨_, _, offered⟩ := Library.bind_ok_inv offered
    cases (Library.ok_pair_inj offered).1
    exact arrive rows entries live arrived

private theorem packet (live : Ready ss) {i i' : StackDriven.IpState R MB} {tick p answer}
    (run : deliver_ip_packet upperOps i ss tick p = ok (answer, i', after)) :
    Ready after := by
  unfold deliver_ip_packet at run
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases a with
  | Done =>
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact unblocked rows live read
  | Up =>
    obtain ⟨isError, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrived, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have kept := arrive rows entries live arrived
    cases isError with
    | false => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact kept
    | true =>
      obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
      exact error kept learned
  | Held =>
    obtain ⟨⟨_, _⟩, delivered, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact held rows entries live delivered
  | Refused => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact live

/-- The same deadline and UDP facts hold through all link dispositions,
including release of a held packet and delivery of an IP refusal. -/
theorem frame (live : Ready ss) {st st' : Stack R MB} {frame}
    (run : Stack.deliver_frame upperOps st ss frame = ok (st', after)) :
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
    exact unblocked rows live read
  | Up =>
    obtain ⟨⟨o, _, _⟩, delivered, step⟩ := Library.bind_ok_inv step
    have kept := packet rows entries live delivered
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact kept
    | some =>
      unfold Stack.ip_refused at step
      obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
      obtain ⟨_, read, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact unblocked rows kept read
  | Held =>
    obtain ⟨_, read, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact unblocked rows live read
  | Refused => cases (Library.ok_pair_inj step).2; exact live

end PrefixSockets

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
    ⟨live.cache, live.udpUnchosen, live.udpCount, live.udpNoNamed⟩
  have kept := PrefixSockets.frame rows entries before run
  have clock := (deliver_frame_keeps_fields upperOps run).1
  have reached := Reach.arrive live.invariant step
    (iface_arrive_ne_held tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst step)
  refine ⟨related, reached, ?_, kept.ready.readable, kept.ready.empty, kept.ready.unchosen⟩
  intro tick later
  exact kept.cache tick (by rwa [clock] at later)

#print axioms PrefixSockets.frame
#print axioms PrefixLive.arrive

end StackGlue.Poll
