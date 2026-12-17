import StackProofs.Top.Glue.PollUdpPublicEgressSentBare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingSent
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinarySent

/-! # The UDP history after a step that sent

`prepare` took either a wildcard, with or without a checked source, or an
ordinary packet. Any other row may have a wildcard that waits for a lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- What sending `unit` as the datagram `wire` did to `history`. `ready` is the
UDP state `prepare` left. -/
inductive ColdWildcardResolvingSentFrom (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64) (history : ColdWildcardResolvingHistory)
    (set set' : Sockets) (ready : UdpState)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (wire : Slice U8) : Prop
  /-- `unit` was the wildcard `occ`. Its source is the one UDP had for its family.
  It left its queue, and its lookup with it. -/
  | wildcard {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base before after occ phase unit)
      (source : unit.requested.source = coldWildcardSource occ set.udp.udp)
      (destination : unit.requested.destination = occ.remote)
      (emitted : ColdWildcardResolvingEmitted udp.fictionet_layer_udpmemoryMemoryInst ready set'.udp.udp occ wire)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp),
          .emitReachedSource occ (coldWildcardSource occ set.udp.udp) wire.val]⟩
        ((before ++ after).map fun t => t.settled.behindHead occ.slot) none
        (history.lookups.set occ.slot .none) []).At udp c₀ facts₀ n set')
  /-- `unit` was the ordinary packet `w.packet`. Every lookup stays. -/
  | ordinary {w : ColdWildcardOrdinaryValues}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked ready.chosen unit)
      (noRefusal : history.base.refusal = none)
      (sent : ColdWildcardResolvingOrdinarySent udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp
        ready set'.udp.udp history.base.events.ordinary history.base.events.pulls history.base.tracked
        history.lookups unit wire w)
      (at_ : (history.next ⟨[w.event c₀], [.down (.unit unit.requested wire.val)], []⟩
        (history.base.tracked.map fun t => t.settled.behindHead ready.chosen) none history.lookups []).At
        udp c₀ facts₀ n set')

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {now : U64} {history : ColdWildcardResolvingHistory}
variable {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {wire : Slice U8}

/-- The history goes on at the returned sockets. -/
theorem ColdWildcardResolvingSentFrom.reaches {set set' : Sockets} {ready : UdpState}
    (sent : ColdWildcardResolvingSentFrom udp c₀ facts₀ n now history set set' ready unit wire) :
    history.Reaches udp c₀ facts₀ n set' := by
  cases sent with
  | wildcard _ _ _ _ at_ => exact ⟨_, _, _, at_, rfl, rfl⟩
  | ordinary _ _ _ at_ => exact ⟨_, _, _, at_, rfl, rfl⟩

/-- The SEND names the length of the datagram, whoever made it. -/
theorem ColdWildcardResolvingSentFrom.length {set set' : Sockets} {ready : UdpState}
    (sent : ColdWildcardResolvingSentFrom udp c₀ facts₀ n now history set set' ready unit wire) :
    unit.requested.payload.val = unit.len.val ∧ wire.length = unit.len.val := by
  cases sent with
  | @wildcard _ _ occ _ head _ _ emitted _ =>
    obtain ⟨_, made⟩ := head.prepared
    have small := made.small
    have asked := congrArg (fun hd : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) =>
      hd.requested.payload.val) made.request
    change _ = (UScalar.cast .U32 unit.len).val at asked
    refine ⟨?_, emitted.length.trans made.len.symm⟩
    have len := made.len
    rw [asked, UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    unfold _root_.Udp.maxLength at small
    change unit.len.val < 2 ^ 32
    omega
  | ordinary _ _ sent _ =>
    have length : wire.length = unit.len.val := sent.emitted.length.trans sent.selected.len.symm
    have asked : UnitSend unit.requested wire.val _ := sent.down
    exact ⟨asked.length.trans length, length⟩

/-- No SEND error is owed, so the next turn may send again. -/
theorem ColdWildcardResolvingSentFrom.no_error {set set' : Sockets} {ready : UdpState}
    (sent : ColdWildcardResolvingSentFrom udp c₀ facts₀ n now history set set' ready unit wire) :
    set'.udp.udp.send_error = none := by
  cases sent with
  | wildcard head _ _ emitted _ =>
    obtain ⟨_, made⟩ := head.prepared
    have frame := made.select.frame
    unfold UdpPullFrame at frame
    rw [emitted.frame, made.state]
    dsimp only
    rw [frame]
    exact made.noError
  | ordinary head _ sent _ =>
    rw [sent.emitted.frame]
    exact head.noError.2

/-- Every native `udp_step` that sent, from any lookups. -/
theorem coldWildcardResolving_sent_from_of_run {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (.Sent, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    ∃ unit ready wire,
      ColdWildcardResolvingOrdinaryMedia driver udp s s' ts dev dev' set set' isIp unit ready wire ∧
      ColdWildcardResolvingSentFrom udp c₀ facts₀ n s.stack.last_now history set set' ready unit wire := by
  have prepared : ∃ unit ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some unit, ready) := by
    cases isIp with
    | true => obtain ⟨_, sent⟩ := udp_step_ip_sent_of_run driver tcp udp step; exact ⟨_, _, sent.prepare⟩
    | false => obtain ⟨_, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step; exact ⟨_, _, sent.prepare⟩
  obtain ⟨unit, ready, prepare⟩ := prepared
  have sameHead : ∀ {b : Bool}, coldWildcardAt history.base.tracked ready.chosen 0 = b → ∀ header other,
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = ok (some header, other) →
      coldWildcardAt history.base.tracked other.chosen 0 = b := fun first _ _ again => by
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans again)
    exact first
  cases first : coldWildcardAt history.base.tracked ready.chosen 0 with
  | true =>
    obtain ⟨_, _, occ, _, unit, ready, _, wire, head, _, media, emitted, at_⟩ :=
      coldWildcardResolving_udp_step_sent_of_run storage step initial (sameHead first)
    obtain ⟨_, made⟩ := head.prepared
    have source : unit.requested.source = coldWildcardSource occ set.udp.udp := by rw [made.request]; rfl
    have destination : unit.requested.destination = occ.remote := by rw [made.request]; rfl
    refine ⟨unit, ready, wire, ?_, .wildcard head source destination emitted at_⟩
    cases media with
    | bareIp bare =>
      obtain ⟨_, sent⟩ := udp_step_ip_sent_of_run driver tcp udp step
      obtain ⟨sameUnit, sameReady, sameWire⟩ := bare.same_values sent
      rw [← sameReady, ← sameWire]
      exact sameUnit ▸ .bareIp sent
    | ethernet sent => exact .ethernet sent
  | false =>
    obtain ⟨unit, ready, wire, _, head, noRefusal, media, sent, _, at_⟩ :=
      coldWildcardResolving_udp_step_ordinary_sent_of_run storage sendFacts step initial (sameHead first)
    exact ⟨unit, ready, wire, media, .ordinary head noRefusal sent at_⟩

#print axioms ColdWildcardResolvingSentFrom.reaches
#print axioms ColdWildcardResolvingSentFrom.length
#print axioms ColdWildcardResolvingSentFrom.no_error
#print axioms coldWildcardResolving_sent_from_of_run

end StackGlue.Poll
