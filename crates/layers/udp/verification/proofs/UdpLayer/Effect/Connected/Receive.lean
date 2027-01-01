import DatagramsInterface.Effect.DatagramDatagram
import DatagramsInterface.Effect.EndpointsAddresses
import FictionetLayerUdp.Groups.connected_ConnectedUdp_receive
import PzProofs
import UdpLayer.Effect.Connected.AddressNe
import UdpLayer.Effect.Connected.InnerCapacity
import UdpLayer.Effect.OptionsIn
import UdpLayer.Lemmas.Connected.DataLent

/-! # `ConnectedUdp::receive`, the one place proofs read it

It takes a datagram from the remote UDP endpoint to the local one, and hands up
its data as a datagram between the binding's logical endpoints, with the IPv4
options still before it. -/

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

/-- `up` is the datagram that was carried in `incoming`, with the octets `data`, between `endpoints`. Over IPv4 the
options that stand before `incoming` stand before `up` too. -/
structure Uncarried (binding : ConnectedUdp) (incoming : Datagram (Slice U8)) (endpoints : DatagramEndpoints)
    (data : Slice U8) (up : Datagram (Slice U8)) : Prop where
  carries : DatagramSharedASliceU8.datagram up = ok data
  between : up.endpoints = endpoints
  tos : up.traffic_class = incoming.traffic_class
  options : incoming.options_apart.val + 8 ≤ 65535 → Udp.Host.udpOptionsOf up = match binding.remote.address with
    | .V4 _ => Udp.Host.udpOptionsOf incoming
    | .V6 _ => []

/-- What `receive` answers, `endpoints` being those of a datagram between the
binding's logical endpoints. -/
inductive ReceiveRun (binding : ConnectedUdp) (incoming : Datagram (Slice U8))
    (endpoints : DatagramEndpoints) : Option (Datagram (Slice U8)) → Prop
  | accepted {read : datagram.Datagram} {up : Datagram (Slice U8)} (accepts : Accepts binding incoming read)
      (uncarried : Uncarried binding incoming endpoints read.data up) : ReceiveRun binding incoming endpoints (some up)
  | dropped (refuses : ∀ read, ¬ Accepts binding incoming read) :
      ReceiveRun binding incoming endpoints none

private theorem u32_most (x : U32) : x.val ≤ U32.max := by scalar_tac

section Placed

variable {packet : Slice U8} {start end_ : U32} {read : datagram.Datagram}
  (parsed : datagram.read (DatagramsEffect.withinSlice packet (UScalar.cast .Usize start) (UScalar.cast .Usize end_)) =
    ok (.Ok read))
include parsed

private theorem data_counted : (UScalar.cast .U32 (Slice.len read.data)).val = read.data.length := by
  have inside := (UdpLayerRfc.data_placed parsed).1
  rw [UScalar.cast_val_eq, Slice.len_val]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega) end_.hBounds)

/-- The data in the same packet, eight octets behind the start of the datagram. -/
private theorem behind_header : ∃ eight first last, connected.HEADER_OCTETS = ok eight ∧ start + eight = ok first ∧
    first + UScalar.cast .U32 (Slice.len read.data) = ok last ∧ first.val = start.val + 8 ∧
    DatagramsEffect.withinSlice packet (UScalar.cast .Usize first) (UScalar.cast .Usize last) = read.data := by
  have ⟨inside, room, is⟩ := UdpLayerRfc.data_placed parsed
  have counted := data_counted parsed
  have most := u32_most end_
  obtain ⟨eight, header, value⟩ := header_octets
  obtain ⟨first, behind, starts⟩ := Library.ok_of_spec (U32.add_spec (x := start) (y := eight) (by omega))
  obtain ⟨last, sum, ends⟩ := Library.ok_of_spec (U32.add_spec (x := first)
    (y := UScalar.cast .U32 (Slice.len read.data)) (by omega))
  refine ⟨eight, first, last, header, behind, sum, by omega, Slice.ext _ _ ?_⟩
  rw [DatagramsInterface.withinSlice_val]
  simp only [U32.cast_Usize_val_eq]
  rw [ite_eq_left (by omega), is, List.slice]
  congr 2 <;> omega

/-- The data as a packet of their own. -/
private theorem all_data : ∃ last, 0#u32 + UScalar.cast .U32 (Slice.len read.data) = ok last ∧
    DatagramsEffect.withinSlice read.data (UScalar.cast .Usize 0#u32) (UScalar.cast .Usize last) = read.data := by
  have counted := data_counted parsed
  obtain ⟨last, sum, ends⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32)
    (y := UScalar.cast .U32 (Slice.len read.data)) (by scalar_tac))
  have whole : last.val = read.data.val.length := by rw [ends, counted]; exact Nat.zero_add _
  refine ⟨last, sum, Slice.ext _ _ ?_⟩
  rw [DatagramsInterface.withinSlice_val]
  simp [whole, List.slice]

end Placed

private theorem options_farther {apart : U16} (near : apart.val + 8 ≤ 65535) :
    (core.num.U16.saturating_add apart (UScalar.cast .U16 HEADER)).val = apart.val + 8 := by
  have eight : HEADER = 8#usize := UScalar.eq_of_val_eq UdpLayerSend.header_val
  rw [core.num.U16.saturating_add_val_eq, eight]
  scalar_tac

theorem receive_effect {binding : ConnectedUdp} (incoming : Datagram (Slice U8))
    {endpoints : DatagramEndpoints} {invalid : Bool}
    {read : core.result.Result datagram.Datagram datagram.Refusal}
    (paired : connected.endpoints binding.inner_destination binding.inner_source =
      ok (some endpoints))
    (judged : source_invalid binding.remote.address incoming = ok invalid)
    (parsed : datagram.read (DatagramsEffect.withinSlice incoming.packet
      (UScalar.cast .Usize incoming.start) (UScalar.cast .Usize incoming.end)) = ok read)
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
          obtain ⟨eight, start, last, header, behind, sum, starts, lends⟩ := behind_header parsed
          simp only [family, header, behind, sum, bind_ok, uncurry_apply_pair] at ran
          exact ⟨_, ran.symm, .accepted accepts {
            carries := (DatagramsEffect.datagram_datagram_eq _).trans (congrArg ok lends), between := rfl, tos := rfl
            options := fun near => by
              rw [family]
              simp only [Udp.Host.udpOptionsOf, options_farther near, starts, Nat.add_sub_add_right] }⟩
        | V6 _ =>
          obtain ⟨last, sum, lends⟩ := all_data parsed
          simp only [family, sum, bind_ok, uncurry_apply_pair] at ran
          exact ⟨_, ran.symm, .accepted accepts {
            carries := (DatagramsEffect.datagram_datagram_eq _).trans (congrArg ok lends), between := rfl, tos := rfl
            options := fun _ => by rw [family]; simp [Udp.Host.udpOptionsOf, Udp.Host.udpOcts, List.slice] }⟩
  all_goals
    exact ⟨_, ran.symm, .dropped fun _ accepts => by
      grind [accepts.unicast, accepts.one_source]⟩

end UdpEffect
