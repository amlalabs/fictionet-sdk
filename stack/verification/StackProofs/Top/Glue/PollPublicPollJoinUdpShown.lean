import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollNetTraceUdpEnds
import StackProofs.Top.Glue.PollUdpRetainedBundlePrepare

/-! # The unit `emit` writes is the accepted datagram, between that unit's addresses -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

open private resolved_of_nonzero from StackProofs.Top.Glue.PollUdpRetainedBundlePrepare

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}

/-- A datagram outside the ordinary run. -/
theorem PublicSourceEntry.shown {e : PublicSourceEntry} {send : PublicUdpSend} (sends : e.occ.Sends send)
    {c : Cfg} {u : Udp UM U P Rows Addr} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (asked : e.Asked c u unit) {addrs : Udp.IpAddrs} (sameIp : SameIp unit.requested.source
        unit.requested.destination addrs)
    {wire : List U8} (octets : Udp.Encodes { addrs := addrs }
      ⟨send.srcPort.val, send.to_.remote.port.val, octs send.data⟩ (octs wire)) :
    UdpOutcome.Shown send (.sent wire) (.written unit.requested wire) := by
  have permitted := sends.permitted
  rw [← asked.initializing] at permitted
  refine .sent ?_ (fun named => ?_) permitted (fun acquires => ?_) sameIp octets
  · rw [asked.destination]
    exact sends.remote
  · rw [asked.source]
    unfold PublicSourceEntry.sendSource
    revert sends
    cases e.occ with
    | named occ => exact fun sends => (show occ.Sends send from sends).source
    | wildcard occ =>
      intro sends
      rw [← (show occ.Sends send from sends).source, coldWildcardZeroAddr_zero] at named
      cases named
    | bootstrap occ => exact fun sends => (show occ.Sends send from sends).source
  · rw [asked.initializing] at acquires
    rw [asked.source]
    unfold PublicSourceEntry.sendSource
    revert sends
    cases is_ : e.occ with
    | named | wildcard => rw [is_] at acquires; cases acquires
    | bootstrap occ => exact fun sends => ⟨rfl, (show occ.Sends send from sends).source.symm⟩

/-- An ordinary packet. -/
theorem ordinary_shown {u : Udp UM U P Rows Addr} {n : Usize} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {out : Udp.Host.IpSend}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later packet src addrs out unit)
    {send : PublicUdpSend} {slot : Usize} {pos : Nat}
    (held : (PublicUdpOrdinalPosition.ordinary slot pos packet).Holds send) {wire : List U8}
    (octets : Udp.Encodes { addrs := addrs } (udpDatagramOf packet) (octs wire)) :
    UdpOutcome.Shown send (.sent wire) (.written unit.requested wire) := by
  obtain ⟨_, request, source, check, nonzero⟩ := held
  obtain ⟨sock, m, rest, met, pay, read, view, _, entry⟩ := selected.entry
  obtain ⟨_, _, sock', met', pay', m', rest', from_, _, rfl, _, read', view', _, _, made, _, which⟩ := ready.ready
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
  obtain ⟨same_, _, _⟩ := view_det view view'
  obtain ⟨rfl, _⟩ := List.cons.inj same_
  have built : unit.requested.source = from_ ∧ unit.requested.destination = m.remote := by
    unfold send_of at made
    split at made <;> obtain ⟨_, _, made⟩ := Library.bind_ok_inv made <;> rw [← Library.ok_inj made] <;>
      exact ⟨rfl, rfl⟩
  have local_ : m.local = send.source := by
    have reported := entry.reported
    exact toAddress_inj (Option.some.inj (reported.symm.trans source))
  have plain : unit.requested.initializing = false := by
    rcases which with ⟨is_, _⟩ | ⟨_, _, boot, _⟩
    · unfold send_of at made
      split at made
      · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        exact (congrArg (·.initializing) (Library.ok_inj made)).symm.trans is_
      · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        exact (congrArg (·.initializing) (Library.ok_inj made)).symm
    · exfalso
      obtain ⟨o, native, _, _, _, _, from_⟩ := entry.outbound
      rw [← local_] at nonzero
      rw [native] at boot
      rcases from_ with from_ | from_ | ⟨held, _⟩ | ⟨gone, _⟩
      · rw [from_.zero] at nonzero; cases nonzero
      · rw [from_.revoked] at boot; cases boot
      · rw [held] at boot; cases boot
      · rw [gone] at boot; cases boot
  refine .sent ?_ (fun named => ?_) (by rw [plain, check]; exact ⟨fun no => (nomatch no), fun no => (nomatch no)⟩)
    (by rw [plain]; exact fun no => nomatch no) selected.sameIp ?_
  · rw [built.2]
    refine toAddress_inj (entry.destination.trans ?_)
    rw [request]; rfl
  · rw [built.1, ← local_]
    rcases which with ⟨_, _, resolves⟩ | ⟨_, from', _⟩
    · rw [← local_] at named
      exact (Library.ok_inj ((resolved_of_nonzero _ _ _ named).symm.trans resolves)).symm
    · exact from'
  · unfold udpDatagramOf at octets
    rw [request] at octets
    exact octets

#print axioms PublicSourceEntry.shown
#print axioms ordinary_shown

end StackGlue.Poll
