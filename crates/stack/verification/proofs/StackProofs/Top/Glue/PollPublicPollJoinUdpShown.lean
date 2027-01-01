import StackProofs.Top.Glue.PollPublicPollJoinUdpHead
import StackProofs.Top.Glue.PollNetTraceUdpEnds
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import UdpLayer.Top.NamedSource
import UdpLayer.Top.PreparedHead
import UdpLayer.Top.HostNotZero

/-! # The SEND UDP asks of IP is that of the accepted datagram, every field of it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}

/-- The SEND prepared for an entry outside the ordinary run is the SEND of the accepted datagram. -/
theorem PublicSourceEntry.asked_send {e : PublicSourceEntry} {send : PublicUdpSend} (sends : e.occ.Sends send)
    {c : Cfg} {u : Udp UM U P Rows Addr} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (asked : e.Asked c u unit) {n : Usize} (ready : RetainedReady mem u n unit) : send.Asked unit.requested := by
  have asks := asked.asks ready
  refine {
    destination := asks.destination.trans sends.remote
    source := fun named => ?_
    permitted := by rw [asks.initializing]; exact sends.permitted
    acquiring := fun acquires => ?_
    nonzero := fun later => ?_
    protocol := asks.protocol
    tos := asks.tos
    hop := asks.hop.trans sends.options.1
    df := asks.df.trans sends.options.2
    options := asks.options.trans sends.datagram.2.2.2
    payload := asks.payload.trans (by rw [sends.datagram.2.2.1])
    receiver := asks.receiver }
  · rw [asks.source]
    unfold PublicSourceEntry.sendSource
    revert sends
    cases e.occ with
    | named occ => exact fun sends => (show occ.Sends send from sends).source
    | wildcard occ =>
      intro sends
      rw [← (show occ.Sends send from sends).source, coldWildcardZeroAddr_zero] at named
      cases named
    | bootstrap occ => exact fun sends => (show occ.Sends send from sends).source
  · rw [asks.initializing] at acquires
    rw [asks.source]
    unfold PublicSourceEntry.sendSource
    revert sends
    cases is_ : e.occ with
    | named | wildcard => rw [is_] at acquires; cases acquires
    | bootstrap occ => exact fun sends => ⟨rfl, (show occ.Sends send from sends).source.symm⟩
  · rw [asks.initializing] at later
    rw [asks.source]
    refine hostAddress_not_zero (asked.held ?_)
    cases e with
    | bootstrap => cases later
    | _ => trivial

private theorem udpDfMode_injective : Function.Injective Udp.Host.udpDfMode := by
  intro a b; cases a <;> cases b <;> first | exact fun _ => rfl | exact fun no => nomatch no

private theorem ttl_injective : Function.Injective fun t : U8 => (⟨t.bv⟩ : UInt8) := by
  rintro ⟨a⟩ ⟨b⟩ same_
  exact congrArg UScalar.mk (congrArg UInt8.toBitVec same_)

/-- The SEND of an ordinary packet asks for the datagram it holds. -/
theorem ordinary_asked {u : Udp UM U P Rows Addr} {n : Usize} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {k : Nat}
    {packet : Udp.Host.PendingSend}
    {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {out : Udp.Host.IpSend}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later entries k packet src addrs out unit)
    {send : PublicUdpSend} {slot : Usize} {pos : Nat}
    (held : (PublicUdpOrdinalPosition.ordinary slot pos packet).Holds send) : send.Asked unit.requested := by
  obtain ⟨_, request, source, check, nonzero⟩ := held
  obtain ⟨_, payload, receiver⟩ := ready.request
  obtain ⟨_, _, _, _, _, next, entry⟩ := selected.entry
  obtain ⟨_, _, _, _, _, _, m, from_, initializing, rfl, _, read, view, place, _, _, made, _, which⟩ := ready.ready
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans next.read))
  obtain ⟨rfl, rfl, rfl⟩ := view_det view next.view
  obtain rfl := Option.some.inj (place.symm.trans next.place)
  obtain ⟨o, native, _, tos, ttl, df, kind⟩ := entry.outbound
  simp only [send_of, native] at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  have is_ := (Library.ok_inj made).symm
  have local_ : m.local = send.source :=
    toAddress_inj (Option.some.inj (entry.reported.symm.trans source))
  rw [← local_] at nonzero
  obtain ⟨plain, from_local⟩ : initializing = false ∧ from_ = m.local := by
    rcases which with ⟨off, _, resolves⟩ | ⟨_, _, boot, _⟩
    · exact ⟨off, (Library.ok_inj ((named_source_kept nonzero _ _).symm.trans resolves)).symm⟩
    · exfalso
      rw [native] at boot
      rcases kind with kind | kind | ⟨held, _⟩ | ⟨gone, _⟩
      · rw [kind.zero] at nonzero; cases nonzero
      · rw [kind.revoked] at boot; cases boot
      · rw [held] at boot; cases boot
      · rw [gone] at boot; cases boot
  rw [request] at ttl df tos
  have off : unit.requested.initializing = false := (congrArg (·.initializing) is_).trans plain
  have source_ : unit.requested.source = send.source := (congrArg (·.source) is_).trans (from_local.trans local_)
  exact {
    destination := (congrArg (·.destination) is_).trans (toAddress_inj (entry.destination.trans (by rw [request]; rfl)))
    source := fun _ => source_
    permitted := by rw [off, check]; exact ⟨fun no => (nomatch no), fun no => (nomatch no)⟩
    acquiring := by rw [off]; exact fun no => nomatch no
    nonzero := fun _ => by rw [source_, ← local_]; exact nonzero
    protocol := congrArg (·.protocol) is_
    tos := (congrArg (·.tos) is_).trans (UScalar.eq_of_val_eq tos)
    hop := (congrArg (·.hop_limit) is_).trans (Option.map_injective ttl_injective ttl)
    df := (congrArg (·.df_mode) is_).trans (udpDfMode_injective df)
    options := (congrArg (·.options) is_).trans (congrArg fictionet_interface_datagrams.Leading.mk (UScalar.eq_of_val_eq (by
      rw [← (send.fit.optionOctets (request := send.request) rfl).2, ← (send.fit.optionOctets (request := send.request) rfl).1,
        ← request, ← entry.counted, UdpQueue.optionsOf, native]
      exact (U8.cast_Usize_val_eq _).symm)))
    payload := by rw [payload, selected.len, request, ← List.length_append, send.octets]; exact congrArg _ (List.length_map _)
    receiver }

/-- An ordinary packet. -/
theorem ordinary_shown {u : Udp UM U P Rows Addr} {n : Usize} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {k : Nat}
    {packet : Udp.Host.PendingSend}
    {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {out : Udp.Host.IpSend}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later entries k packet src addrs out unit)
    {send : PublicUdpSend} {slot : Usize} {pos : Nat}
    (held : (PublicUdpOrdinalPosition.ordinary slot pos packet).Holds send) {wire : List U8}
    (front : wire.take send.count.len.val = send.options)
    (octets : Udp.Encodes { addrs, options := octs send.options }
      ⟨send.srcPort.val, send.to_.remote.port.val, octs send.data⟩ (octs (wire.drop send.count.len.val))) :
    UdpOutcome.Shown send (.sent wire) (.written unit.requested wire) :=
  .sent (ordinary_asked ready selected held) selected.sameIp front octets

#print axioms PublicSourceEntry.asked_send
#print axioms ordinary_shown

end StackGlue.Poll
