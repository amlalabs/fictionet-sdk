import DatagramsInterface.Effect.DatagramDatagram
import DatagramsInterface.Effect.EndpointsAddresses
import FictionetLayerUdp.Groups.connected_ConnectedUdp_receive
import PzProofs
import UdpLayer.Effect.Connected.AddressNe
import UdpLayer.Effect.OptionsIn

/-! # `ConnectedUdp::receive`, the one place proofs read it

It takes a datagram from the remote UDP endpoint to the local one, and hands up
its data as a datagram between the binding's logical endpoints, with the IPv4
options beside it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams fictionet_proto_udp

set_option autoImplicit false

namespace UdpEffect

/-- `incoming` is a UDP datagram `read` from the binding's remote endpoint to its
local one, sent to this host alone from a valid source, with a checksum that
holds. -/
structure Accepts (binding : ConnectedUdp) (incoming : Datagram (Slice U8))
    (read : datagram.Datagram) : Prop where
  addressed : DatagramEndpoints.addresses incoming.endpoints =
    ok (binding.remote.address, binding.local.address)
  unicast : incoming.delivery = .Unicast
  one_source : incoming.source_class = .Unicast
  valid_source : source_invalid binding.remote.address incoming = ok false
  parsed : datagram.read (DatagramsEffect.withinSlice incoming.packet
    (UScalar.cast .Usize incoming.start) (UScalar.cast .Usize incoming.end)) = ok (.Ok read)
  from_port : core.num.U16.from_be_bytes read.header.source = binding.remote.port
  to_port : core.num.U16.from_be_bytes read.header.destination = binding.local.port
  summed : checksum_ok binding.remote.address binding.local.address read.octets = ok true

/-- `data` as the datagram that was carried in `incoming`. -/
def uncarried (incoming : Datagram (Slice U8)) (endpoints : DatagramEndpoints)
    (data : Slice U8) : Datagram (Slice U8) :=
  { incoming with
    packet := data
    start := 0#u32
    «end» := UScalar.cast .U32 (Slice.len data)
    endpoints
    delivery := .Unicast
    source_class := .Unicast
    specific := .Destination
    link := .Unicast
    reply_allowed := false
    directed_broadcast := false
    source_directed_broadcast := false
    source_anycast := false }

/-- Its octets are `data`. -/
theorem uncarried_datagram {incoming : Datagram (Slice U8)} {endpoints : DatagramEndpoints}
    {data : Slice U8} (short : data.length ≤ U32.max) :
    DatagramSharedASliceU8.datagram (uncarried incoming endpoints data) = ok data := by
  rw [DatagramsEffect.datagram_datagram_eq]
  have whole : (UScalar.cast .Usize (UScalar.cast .U32 (Slice.len data))).val = data.length := by
    scalar_tac
  congr 1
  apply Slice.ext
  simp [DatagramsEffect.withinSlice, uncarried, whole, List.slice]

/-- What `receive` answers, `endpoints` being those of a datagram between the
binding's logical endpoints. -/
inductive ReceiveRun (binding : ConnectedUdp) (incoming : Datagram (Slice U8))
    (endpoints : DatagramEndpoints) : Option (Datagram (Slice U8) × Slice U8) → Prop
  | accepted {read : datagram.Datagram} {options : Slice U8} (accepts : Accepts binding incoming read)
      (beside : match binding.remote.address with
        | .V4 _ => options_in incoming = ok options
        | .V6 _ => options.val = []) :
      ReceiveRun binding incoming endpoints (some (uncarried incoming endpoints read.data, options))
  | dropped (refuses : ∀ read, ¬ Accepts binding incoming read) :
      ReceiveRun binding incoming endpoints none

theorem receive_effect {binding : ConnectedUdp} (incoming : Datagram (Slice U8))
    {endpoints : DatagramEndpoints} {invalid : Bool}
    {read : core.result.Result datagram.Datagram datagram.Refusal} {options : Slice U8}
    (paired : connected.endpoints binding.inner_destination binding.inner_source =
      ok (some endpoints))
    (judged : source_invalid binding.remote.address incoming = ok invalid)
    (parsed : datagram.read (DatagramsEffect.withinSlice incoming.packet
      (UScalar.cast .Usize incoming.start) (UScalar.cast .Usize incoming.end)) = ok read)
    (lent : options_in incoming = ok options)
    (sums : ∀ d, read = .Ok d →
      ∃ holds, checksum_ok binding.remote.address binding.local.address d.octets = ok holds) :
    ∃ answer, ConnectedUdp.receive binding incoming = ok answer ∧
      ReceiveRun binding incoming endpoints answer := by
  generalize ran : ConnectedUdp.receive binding incoming = result
  unfold ConnectedUdp.receive at ran
  obtain ⟨⟨source, destination⟩, addressed⟩ :
      ∃ pair, DatagramEndpoints.addresses incoming.endpoints = ok pair :=
    ⟨_, DatagramsEffect.endpoints_addresses_eq _⟩
  obtain ⟨otherSource, comparesSource, sameSource⟩ := address_ne source binding.remote.address
  obtain ⟨otherDestination, comparesDestination, sameDestination⟩ :=
    address_ne destination binding.local.address
  simp only [addressed, uncurry_apply_pair, comparesSource, comparesDestination, bind_ok] at ran
  cases otherSource with
  | true => exact ⟨_, ran.symm, .dropped fun _ accepts => by grind [accepts.addressed]⟩
  | false =>
  cases otherDestination with
  | true => exact ⟨_, ran.symm, .dropped fun _ accepts => by grind [accepts.addressed]⟩
  | false =>
  cases sameSource.mp rfl
  cases sameDestination.mp rfl
  cases unicast : incoming.delivery <;> cases one_source : incoming.source_class <;>
    simp only [unicast, one_source, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte] at ran
  case Unicast.Unicast =>
    have record : { incoming with delivery := .Unicast, source_class := .Unicast } = incoming := by
      rw [← unicast, ← one_source]
    rw [record, judged, bind_ok] at ran
    cases invalid with
    | true =>
      exact ⟨_, ran.symm, .dropped fun _ accepts => by grind [accepts.valid_source]⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    rw [DatagramsEffect.datagram_datagram_eq, bind_ok, parsed, bind_ok] at ran
    cases read with
    | Err _ => exact ⟨_, ran.symm, .dropped fun _ accepts => by grind [accepts.parsed]⟩
    | Ok read =>
      have unique : ∀ other, Accepts binding incoming other → other = read :=
        fun other accepts => by grind [accepts.parsed]
      obtain ⟨holds, summed⟩ := sums read rfl
      simp only [Pz.u16_get, summed, paired, lift, bind_ok] at ran
      split at ran
      · exact ⟨_, ran.symm, .dropped fun other accepts => by
          grind [accepts.from_port, unique other accepts]⟩
      split at ran
      · exact ⟨_, ran.symm, .dropped fun other accepts => by
          grind [accepts.to_port, unique other accepts]⟩
      cases holds with
      | false =>
        exact ⟨_, ran.symm, .dropped fun other accepts => by
          grind [accepts.summed, unique other accepts]⟩
      | true =>
        have accepts : Accepts binding incoming read :=
          { addressed, unicast, one_source, valid_source := judged, parsed, summed
            from_port := by grind
            to_port := by grind }
        cases family : binding.remote.address with
        | V4 _ =>
          simp only [family, lent, bind_ok] at ran
          exact ⟨_, ran.symm, .accepted accepts (by rw [family]; exact lent)⟩
        | V6 _ =>
          simp only [family, bind_ok] at ran
          exact ⟨_, ran.symm, .accepted accepts (by rw [family]; rfl)⟩
  all_goals
    exact ⟨_, ran.symm, .dropped fun _ accepts => by
      grind [accepts.unicast, accepts.one_source]⟩

end UdpEffect
