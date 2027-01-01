import FictionetInterfaceDatagrams
import FictionetStack.Groups.sockets_udp_calls_options_of
import FictionetStack.Groups.sockets_udp_calls_options_to
import FictionetLayerIp.Groups.options4_SendOptions
import DatagramsInterface.Effect.LeadingNone
import DatagramsInterface.Effect.Options4Padded
import Library
import Udp.Facts.HostSpec
import StackProofs.Acceptance.IpOptions
import UdpLayer.Top.HostAddress

/-! # How many octets of IP options a datagram of a socket has

`UdpOptionsFit` holds of every datagram that a socket queues: its options are whole 32-bit words, an IPv4 header has
room for them (RFC 791 3.1), and toward IPv6 there are none. So `rfc/udp` sends them with no padding of its own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (Leading)
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- `count` octets are whole 32-bit words that an IPv4 header has room for. -/
structure OptionWords (count : Leading) : Prop where
  short : count.len.val ≤ 40
  words : count.len.val % 4 = 0

theorem OptionWords.none : OptionWords .NONE := by constructor <;> simp [DatagramsEffect.none_len]

/-- The options of a socket are as many octets as they count. -/
structure OptionsCounted (options : fictionet_layer_ip.options4.SendOptions) : Prop extends OptionWords options.count where
  counted : options.count.len = options.options.len

theorem OptionsCounted.none : OptionsCounted fictionet_layer_ip.options4.SendOptions.NONE := by
  simp only [fictionet_layer_ip.options4.SendOptions.NONE]
  exact { OptionWords.none with counted := by simp [DatagramsEffect.none_len, fictionet_interface_datagrams.Options4.NONE] }

/-- A new entry has no options. -/
theorem OptionsCounted.empty : OptionsCounted sockets.UdpEntry.EMPTY.ip_options := by
  simp only [sockets.UdpEntry.EMPTY]
  exact .none

/-- The first `count` of the `len` octets that a datagram to `remote` waits with can be its IP options. -/
structure UdpOptionsFit (remote : addresses.Address) (count : Leading) (len : Nat) : Prop extends OptionWords count where
  inside : count.len.val ≤ len
  v4 : ∀ a, remote = .V6 a → count.len = 0#u8

theorem UdpOptionsFit.none (remote : addresses.Address) (len : Nat) : UdpOptionsFit remote .NONE len :=
  { OptionWords.none with inside := by simp [DatagramsEffect.none_len], v4 := fun _ _ => DatagramsEffect.none_len }

/-- A datagram to `remote` can go with the options of a socket set to `options`: they are options of IPv4. -/
def UdpOptionsGo (options : fictionet_layer_ip.options4.SendOptions) (remote : addresses.Address) : Prop :=
  ∀ a, remote = .V6 a → options.count.len = 0#u8

theorem options_to_go {options : fictionet_layer_ip.options4.SendOptions} {remote : addresses.Address}
    (go : UdpOptionsGo options remote) : sockets.udp_calls.options_to options remote = ok (some options.count) := by
  cases remote with
  | V4 => simp [sockets.udp_calls.options_to, fictionet_layer_ip.options4.SendOptions.impl.count]
  | V6 a =>
    have none_ : options.count.len = 0#u8 := go a rfl
    simp [sockets.udp_calls.options_to, fictionet_layer_ip.options4.SendOptions.impl.count,
      fictionet_interface_datagrams.Leading.octets, none_]

theorem options_to_none {options : fictionet_layer_ip.options4.SendOptions} {remote : addresses.Address}
    (stay : ¬ UdpOptionsGo options remote) : sockets.udp_calls.options_to options remote = ok none := by
  unfold UdpOptionsGo at stay
  push Not at stay
  obtain ⟨a, rfl, some_⟩ := stay
  have some_ : options.count.len.val ≠ 0 := mt (UScalar.eq_of_val_eq (j := 0#u8)) some_
  simp [sockets.udp_calls.options_to, fictionet_layer_ip.options4.SendOptions.impl.count,
    fictionet_interface_datagrams.Leading.octets, some_]

theorem OptionsCounted.fit {options : fictionet_layer_ip.options4.SendOptions} (made : OptionsCounted options)
    {remote : addresses.Address} (go : UdpOptionsGo options remote) {len : Nat} (inside : options.count.len.val ≤ len) :
    UdpOptionsFit remote options.count len :=
  { made.toOptionWords with inside, v4 := go }

/-- The octets of options that go in front of a datagram of a socket set to `options`: `count` of them. -/
def udpFront (options : fictionet_layer_ip.options4.SendOptions) (count : Leading) : List U8 :=
  if count.len = 0#u8 then [] else StackAccept.ipOptionOctets options

theorem udpFront_eq {options : fictionet_layer_ip.options4.SendOptions} (made : OptionsCounted options) :
    udpFront options options.count = StackAccept.ipOptionOctets options := by
  unfold udpFront
  split
  · rename_i zero
    simp [StackAccept.ipOptionOctets, ← made.counted, zero]
  · rfl

theorem udpFront_length {options : fictionet_layer_ip.options4.SendOptions} (made : OptionsCounted options) :
    (udpFront options options.count).length = options.count.len.val := by
  have short := made.short
  rw [made.counted] at short
  rw [udpFront_eq made, made.counted]
  exact List.length_take_of_le (by rw [options.options.octets.property]; exact short)

private theorem bytes_eq (options : fictionet_interface_datagrams.Options4) :
    ∃ octets : Slice U8, options.bytes = ok octets ∧ octets.val = options.octets.val.take options.len.val := by
  by_cases short : options.len.val ≤ 40
  · exact Library.ok_of_spec (DatagramsEffect.Options4.bytes_spec options short)
  · refine ⟨options.octets.to_slice, ?_, ?_⟩
    · unfold fictionet_interface_datagrams.Options4.bytes
      simp only [lift, Std.bind_ok]
      rw [ite_eq_right (by scalar_tac)]
    · have all : options.octets.val.length ≤ options.len.val := by rw [options.octets.property]; scalar_tac
      simp [Array.to_slice, List.take_of_length_le all]

/-- `options_of`, for the entry it reads. -/
theorem options_of_eq {E : Type} {asRef : core.convert.AsRef E (Slice sockets.UdpEntry)} {entries : E}
    {es : Slice sockets.UdpEntry} {slot : Usize} {entry : sockets.UdpEntry} (read : asRef.as_ref entries = ok es)
    (here : es[slot]? = some entry) (count : Leading) :
    ∃ octets : Slice U8, sockets.udp_calls.options_of asRef entries slot count = ok octets ∧
      octets.val = udpFront entry.ip_options count := by
  unfold sockets.udp_calls.options_of fictionet_interface_datagrams.Leading.octets udpFront
  simp only [Std.bind_ok]
  by_cases none_ : count.len = 0#u8
  · rw [ite_eq_left none_, ite_eq_left (by scalar_tac)]
    exact ⟨_, rfl, rfl⟩
  · rw [ite_eq_right none_, ite_eq_right (by scalar_tac)]
    simp only [read, core.slice.Slice.get, here, Std.bind_ok]
    exact bytes_eq _

/-- `rfc/udp` pads nothing on options that are whole words. -/
theorem UdpOptionsFit.optionOctets {remote : addresses.Address} {count : Leading} {octets : List U8}
    (fit : UdpOptionsFit remote count octets.length) {request : Udp.Host.SendRequest}
    (is : request.options = octs (octets.take count.len.val)) :
    Udp.Host.optionOctets request = request.options ∧ request.options.length = count.len.val := by
  have words := fit.words
  have length : request.options.length = count.len.val := by
    rw [is, List.length_map, List.length_take, Nat.min_eq_left fit.inside]
  refine ⟨?_, length⟩
  have none_ : Udp.Host.paddedOptionLen request.destination.isV4 request.options.length - request.options.length = 0 := by
    unfold Udp.Host.paddedOptionLen
    split <;> omega
  rw [Udp.Host.optionOctets, none_, List.replicate_zero, List.append_nil]

/-- It sends the octets the datagram waits with: the options, and the data behind them. -/
theorem UdpOptionsFit.unit {remote : addresses.Address} {count : Leading} {octets : List U8}
    (fit : UdpOptionsFit remote count octets.length) {request : Udp.Host.SendRequest}
    (is : request.options = octs (octets.take count.len.val)) (data : octs (octets.drop count.len.val) = request.data) :
    Udp.Host.optionOctets request ++ request.data = octs octets := by
  rw [(fit.optionOctets is).1, is, ← data, ← List.map_append, List.take_append_drop]

#print axioms options_to_go
#print axioms options_to_none
#print axioms OptionsCounted.fit
#print axioms udpFront_eq
#print axioms udpFront_length
#print axioms UdpOptionsFit.optionOctets
#print axioms UdpOptionsFit.unit

end StackGlue.Poll
