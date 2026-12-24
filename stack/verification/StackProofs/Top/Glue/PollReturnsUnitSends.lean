import StackProofs.Top.Glue.PollPublicPollJoinRxLayers
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinUdpLawful

/-! # What a transport does with the unit it prepared

TCP and UDP obey one contract, so both steps of the egress ask for the same thing: after `prepare`
the transport writes its unit, takes a refusal of it, puts it off, or waits for an IPv6 lookup, and
each of the four returns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls StackHeadlineJoin

set_option autoImplicit false

namespace StackGlue.Poll

/-- The unit `unit` that the transport `u` prepared at `now` can go each of its ways. -/
structure UnitSends {U Rq : Type}
    (L : layer.Layer U Rq (fictionet_interface_datagrams.IpSend U32 Unit) fictionet_interface_datagrams.SendRefusal)
    (u : U) (now : U64) (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  size : unit.len.val = unit.requested.payload.val
  emit : ∀ out : Slice U8, out.length = unit.len.val →
    ∃ u' out', L.emit u now out = ok (u', out') ∧ out'.length = out.length
  unsent : ∀ why, ∃ u', L.unsent u now why = ok u'
  deferred : ∃ u', L.deferred u now = ok u'
  waiting : ∀ hop : U64, hop ≠ 0#u64 → (∃ a, unit.requested.destination = .V6 a) →
    ∃ marked u', L.waiting_for_v6 u hop = ok marked ∧ L.deferred marked now = ok u'

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

theorem PublicReached.udp_prepares (reached : PublicReached p before m) (now : U64) :
    ∃ unit next, (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare before.sockets.udp.udp now =
        ok (unit, next) ∧
      ∀ some_, unit = some some_ →
        UnitSends (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst next now some_ := by
  have laws := public_udp_lawful_since p m
  have live : PublicUdpOn m before.sockets.udp.udp [] := ⟨_, _, _, _, PublicPollAt.udpSince reached⟩
  obtain ⟨unit, next, _, run, _, after, outputs⟩ := laws.1.prepare now trivial live
  refine ⟨unit, next, run, fun some_ is => ?_⟩
  obtain ⟨_, size, emits, refuses, defers⟩ := outputs some_ is
  refine ⟨size, fun out length => ?_, fun why => ?_, ?_, fun hop _ six => ?_⟩
  · obtain ⟨u', out', emit, length', _⟩ := emits out length
    exact ⟨u', out', emit, length'.trans length.symm⟩
  · obtain ⟨u', unsent, _⟩ := refuses why
    exact ⟨u', unsent⟩
  · obtain ⟨u', deferred, _⟩ := defers
    exact ⟨u', deferred⟩
  · obtain ⟨marked, u', marks, deferred, _⟩ := laws.2.2.2.1 hop live (is ▸ run) six after
    exact ⟨marked, u', marks, deferred⟩

theorem PublicReached.tcp_prepares (reached : PublicReached p before m) (synced : PublicSynced p before m) (now : U64) :
    ∃ unit next, (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare before.sockets.tcp.host now =
        ok (unit, next) ∧
      ∀ some_, unit = some some_ →
        UnitSends (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst next now some_ := by
  have live : PublicTcpSince m now before.sockets.tcp.host [] := by
    have tcp := reached.tcp
    unfold PublicTcpReached at tcp
    unfold PublicSynced at synced
    rw [show tcpAtMtu before.sockets.tcp.host m.base.mtu = before.sockets.tcp.host by rw [← synced]] at tcp
    exact ⟨LayerTimed.start tcp, .nil⟩
  obtain ⟨unit, next, _, run, _, after, outputs⟩ := publicTcp_lawful.prepare now rfl live
  refine ⟨unit, next, run, fun some_ is => ?_⟩
  obtain ⟨_, size, emits, refuses, defers⟩ := outputs some_ is
  refine ⟨size, fun out length => ?_, fun why => ?_, ?_, fun hop nonzero _ => ?_⟩
  · obtain ⟨u', out', emit, length', _⟩ := emits out length
    exact ⟨u', out', emit, length'.trans length.symm⟩
  · obtain ⟨u', unsent, _⟩ := refuses why
    exact ⟨u', unsent⟩
  · obtain ⟨u', deferred, _⟩ := defers
    exact ⟨u', deferred⟩
  · obtain ⟨⟨_, was, _⟩, _⟩ := live
    obtain ⟨⟨_, rel, _⟩, _⟩ := after
    obtain ⟨marked, u', _, marks, deferred, _⟩ := tcp_lookup_waiting_grows hop nonzero was (is ▸ run) rel
    exact ⟨marked, u', marks, deferred⟩

#print axioms PublicReached.udp_prepares
#print axioms PublicReached.tcp_prepares

end StackGlue.Poll
