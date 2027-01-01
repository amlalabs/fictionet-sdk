import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.PollReceiveLoopRefine

/-! # The frames a poll receives keep every UDP reservation

On both media, the short paths included, whatever the interface's medium says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- One packet handed to IP, and what IP hands the sockets. -/
private theorem ip_packet_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {ip ip' : StackDriven.IpState im} {tick packet answer} {before after : Socks}
    (run : deliver_ip_packet (socketUpper tcp udp) im.mem ip before tick packet = ok (answer, ip', after)) :
    UdpTableAged udp before.udp after.udp := by
  have lesson : ∀ {i i' : StackDriven.IpState im} {b a : Socks},
      error_taken (socketUpper tcp udp) im.mem i b tick = ok (i', a) → UdpTableAged udp b.udp a.udp := by
    intro i i' b a run
    unfold error_taken at run
    obtain ⟨⟨lesson, m⟩, read, run⟩ := Library.bind_ok_inv run
    have first := udpSocketLearned_aged read
    cases lesson with
    | none => cases (Library.ok_pair_inj run).2; exact first
    | some => pop run; cases (Library.ok_pair_inj run).2; exact first
  unfold deliver_ip_packet at run
  obtain ⟨heard, told, run⟩ := StackEffect.RouteTold.of_run run
  refine (told.keeps (P := fun next => UdpTableAged udp before.udp next.udp) (.refl _)
    (udpSocketUnblocked_aged storage)).trans ?_
  obtain ⟨⟨act, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases act with
  | Done =>
    obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact udpSocketUnblocked_aged storage unblocked
  | Up =>
    obtain ⟨isError, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrived, run⟩ := Library.bind_ok_inv run
    pop run
    have first := udpSocketArrive_aged storage entriesLaw arrived
    cases isError with
    | false => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact first
    | true =>
      obtain ⟨⟨_, _⟩, read, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
      exact first.trans (lesson read)
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    unfold deliver_ip_held at held
    obtain ⟨record, _, held⟩ := Library.bind_ok_inv held
    obtain ⟨⟨mid, _⟩, handed, held⟩ := Library.bind_ok_inv held
    obtain ⟨_, _, read⟩ := Library.bind_ok_inv held
    have first : UdpTableAged udp heard.udp mid.udp := by
      cases record with
      | none => cases (Library.ok_pair_inj handed).1; exact .refl _
      | some =>
        obtain ⟨⟨_, _⟩, arrived, handed⟩ := Library.bind_ok_inv handed
        pop handed; cases (Library.ok_pair_inj handed).1
        exact udpSocketArrive_aged storage entriesLaw arrived
    exact first.trans (lesson read)
  | Refused => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact .refl _

/-- The end both short paths share: IP takes the packet, and a refusal is told below. -/
private theorem short_path_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {ip : StackDriven.IpState im} {tick packet} {stack : StackDriven.IpState im → stackOn! lm im}
    {before after : Socks} {final : stackOn! lm im}
    (run : (do
      let (o, i, upper1) ← deliver_ip_packet (socketUpper tcp udp) im.mem ip before tick packet
      let (self1, upper2) ← match o with
        | none => ok (stack i, upper1)
        | some why => Stack.ip_refused lm.mem im.mem (socketUpper tcp udp) (stack i) upper1 tick why
      let self2 ← Stack.sync_link_due lm.mem im.mem self1
      ok (self2, upper2)) = ok (final, after)) : UdpTableAged udp before.udp after.udp := by
  obtain ⟨⟨o, _, mid⟩, delivered, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, told, run⟩ := Library.bind_ok_inv run
  pop run; cases (Library.ok_pair_inj run).2
  have first := ip_packet_aged storage entriesLaw delivered
  cases o with
  | none => cases (Library.ok_pair_inj told).2; exact first
  | some =>
    unfold Stack.ip_refused at told
    pop told
    obtain ⟨_, unblocked, told⟩ := Library.bind_ok_inv told
    cases (Library.ok_pair_inj told).2
    exact first.trans (udpSocketUnblocked_aged storage unblocked)

theorem udpDeliverFrame_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {st st' : stackOn! lm im} {before after : Socks} {frame : Slice U8}
    (run : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) st before frame = ok (st', after)) :
    UdpTableAged udp before.udp after.udp :=
  udpReceiveUpper_aged storage entriesLaw (deliver_frame_upper_run run)

private theorem deliver_branch_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {isIp acquiring : Bool} {st st' : stackOn! lm im} {before after : Socks} {frame : Slice U8}
    (run : deliverForBranch isIp acquiring tcp udp st before frame = ok (st', after)) :
    UdpTableAged udp before.udp after.udp := by
  have slow : ∀ {st st' : stackOn! lm im} {after : Socks},
      Stack.deliver_frame_slow lm.mem im.mem (socketUpper tcp udp) st before frame = ok (st', after) →
      UdpTableAged udp before.udp after.udp := fun run => udpDeliverFrame_aged storage entriesLaw run
  unfold deliverForBranch at run
  cases acquiring with
  | true => exact udpDeliverFrame_aged storage entriesLaw run
  | false =>
    cases isIp with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      unfold Stack.deliver_frame_ip at run
      pop run
      split at run
      · exact slow run
      · dsimp only at run
        pop run
        split at run
        · pop run; pop run
          split at run
          · exact short_path_aged (stack := fun i => { st with ip := i }) storage entriesLaw run
          · exact slow run
        · exact slow run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      unfold Stack.deliver_frame_eth at run
      dsimp only at run
      split at run
      · split at run
        · pop run
          split at run
          · iterate 20 pop run
            split at run
            · obtain ⟨l, _, run⟩ := Library.bind_ok_inv run
              pop run
              exact short_path_aged (stack := fun i => { st with link := l, ip := i }) storage entriesLaw run
            · exact slow run
          · exact slow run
        · exact slow run
      · exact slow run

/-- Every frame a poll receives. -/
theorem udpReceiveFrames_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {isIp acquiring : Bool} {driver : device.Device D} {s next : ifaceOn! lm im} {tick : fictionet_core.Time}
    {d d' : D} {before after : Socks} {received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring lm.mem im.mem driver tcp udp s tick d before =
      ok (received, next, d', after)) : UdpTableAged udp before.udp after.udp := by
  have loop : ∀ {s0 : ifaceOn! lm im} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res → UdpTableAged udp b0.udp res.2.2.2.udp := by
    intro s0 d0 b0 rec0 res run
    induction run with
    | stop _ => exact .refl _
    | step _ delivered _ _ ih => exact (deliver_branch_aged storage entriesLaw delivered).trans ih
  exact loop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run)

end StackGlue.Poll
