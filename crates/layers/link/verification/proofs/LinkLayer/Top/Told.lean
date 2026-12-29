import LinkLayer.Top.Called
import LinkLayer.Top.Learned

/-! # What a link was told of its neighbours, and the station an IPv4 packet goes to

`LinkTold told s`: calls lead from `Link::new` to `s`, and `told` has a pair for each call of
`Link::learn` and for each ARP frame that `arrive` took, with the addresses it named. No other call
adds a pair.

RFC 826, verbatim: "the 48.bit Ethernet address" of the sender is `ar$sha`, its protocol address
`ar$spa`; in the packet they are at octets 8 and 14.

RFC 1112 section 6.4, verbatim: "An IP host group address is mapped to an Ethernet multicast address
by placing the low-order 23-bits of the IP address into the low-order 23 bits of the Ethernet
multicast address 01-00-5E-00-00-00 (hex)." -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The octet at `at_`, 0 past the end. -/
def octet (frame : List U8) (at_ : Nat) : Nat := ((frame[at_]?).map (·.val)).getD 0

/-- Two octets as a number. -/
def word (frame : List U8) (at_ : Nat) : Nat := octet frame at_ * 256 + octet frame (at_ + 1)

/-- The IPv4 address and the hardware address of the sender in the ARP packet that a frame carries (EtherType 0806). -/
def claim (frame : List U8) : Option (Nat × List U8) :=
  match _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) with
  | some (type, packet) =>
    if type = _root_.Link.Eth.etherTypeArp then
      some (_root_.Link.be32At packet 14, ((packet.drop 8).take 6).map _root_.Link.toWire)
    else none
  | none => none

/-- A call that names no neighbour: every call of `LinkCalled` but `new`, `arrive` and `learn`. -/
inductive OtherCall : lm.State → lm.State → Prop
  | advance {s now s_} (ran : Link.advance lm.mem s now = ok s_) : OtherCall s s_
  | refused {s now why s_} (ran : lm.takes.refused s now why = ok s_) : OtherCall s s_
  | pull {s now answer s_} (ran : lm.takes.pull s now = ok (answer, s_)) : OtherCall s s_
  | prepare {s now answer s_} (ran : lm.layer.prepare s now = ok (answer, s_)) : OtherCall s s_
  | emit {s now out s_ out_} (ran : lm.layer.emit s now out = ok (s_, out_)) : OtherCall s s_
  | unsent {s now why s_} (ran : lm.layer.unsent s now why = ok s_) : OtherCall s s_
  | deferred {s now s_} (ran : lm.layer.deferred s now = ok s_) : OtherCall s s_
  | unblocked {s s_} (ran : lm.layer.unblocked s = ok s_) : OtherCall s s_
  | want {s now request s_} (ran : lm.layer.want s now request = ok s_) : OtherCall s s_
  | want_retry {s now request answer s_} (ran : lm.layer.want_retry s now request = ok (answer, s_)) :
      OtherCall s s_
  | header {s request answer s_} (ran : lm.layer.header s request = ok (answer, s_)) : OtherCall s s_
  | wrap {s now request out s_ out_} (ran : lm.layer.wrap s now request out = ok (s_, out_)) : OtherCall s s_
  | send_to {s request answer s_} (ran : Link.send_to lm.mem s request = ok (answer, s_)) : OtherCall s s_
  | wrap_resolved {s now request mac out s_ out_}
      (ran : Link.wrap_resolved lm.mem s now request mac out = ok (s_, out_)) : OtherCall s s_
  | call {s now request answer s_} (ran : Link.call lm.mem s now request = ok (answer, s_)) : OtherCall s s_
  | address4 {s request s_} (ran : Link.address4 lm.mem s request = ok s_) : OtherCall s s_
  | request {s now request s_} (ran : discovery.Link.request lm.mem s now request = ok s_) : OtherCall s s_
  | set_ipv4_broadcasts {s broadcasts s_} (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s_) :
      OtherCall s s_
  | set_hardware_addr {s address taken s_} (ran : Link.set_hardware_addr lm.mem s address = ok (taken, s_)) :
      OtherCall s s_
  | set_receive_limit {s limit s_} (ran : Link.set_receive_limit lm.mem s limit = ok s_) : OtherCall s s_

/-- Calls lead from `Link::new` to the link, and named the pairs in the list, the latest first. -/
inductive LinkTold : List (Nat × List U8) → lm.State → Prop
  | new {config arenas medium address sources deviceMtu s}
      (ran : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) : LinkTold [] s
  | learn {told s address mac now insert announced merged s_} (before : LinkTold told s)
      (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, s_)) :
      LinkTold ((address.val, mac.val) :: told) s_
  | arrive {told s now frame answer s_} (before : LinkTold told s)
      (ran : lm.takes.arrive s now frame = ok (answer, s_)) :
      LinkTold ((claim frame.bytes.val).toList ++ told) s_
  | other {told s s_} (before : LinkTold told s) (call : OtherCall s s_) : LinkTold told s_

/-- Every link that calls lead to has its list. -/
theorem LinkCalled.told {config : memory.Config} {defers : Prop} {s : lm.State}
    (h : LinkCalled config defers s) : ∃ told, LinkTold told s := by
  induction h with
  | new ran => exact ⟨_, .new ran⟩
  | learn _ ran ih => exact ⟨_, ih.choose_spec.learn ran⟩
  | arrive _ ran ih => exact ⟨_, ih.choose_spec.arrive ran⟩
  | advance _ ran ih => exact ⟨_, ih.choose_spec.other (.advance ran)⟩
  | @refused _ now why _ _ ran ih => exact ⟨_, ih.choose_spec.other (.refused (now := now) (why := why) ran)⟩
  | pull _ ran ih => exact ⟨_, ih.choose_spec.other (.pull ran)⟩
  | prepare _ ran ih => exact ⟨_, ih.choose_spec.other (.prepare ran)⟩
  | emit _ ran ih => exact ⟨_, ih.choose_spec.other (.emit ran)⟩
  | @unsent _ now why _ _ ran ih => exact ⟨_, ih.choose_spec.other (.unsent (now := now) (why := why) ran)⟩
  | deferred _ _ ran ih => exact ⟨_, ih.choose_spec.other (.deferred ran)⟩
  | unblocked _ ran ih => exact ⟨_, ih.choose_spec.other (.unblocked ran)⟩
  | want _ ran ih => exact ⟨_, ih.choose_spec.other (.want ran)⟩
  | want_retry _ ran ih => exact ⟨_, ih.choose_spec.other (.want_retry ran)⟩
  | header _ ran ih => exact ⟨_, ih.choose_spec.other (.header ran)⟩
  | wrap _ ran ih => exact ⟨_, ih.choose_spec.other (.wrap ran)⟩
  | send_to _ ran ih => exact ⟨_, ih.choose_spec.other (.send_to ran)⟩
  | wrap_resolved _ ran ih => exact ⟨_, ih.choose_spec.other (.wrap_resolved ran)⟩
  | call _ ran ih => exact ⟨_, ih.choose_spec.other (.call ran)⟩
  | address4 _ ran ih => exact ⟨_, ih.choose_spec.other (.address4 ran)⟩
  | request _ ran ih => exact ⟨_, ih.choose_spec.other (.request ran)⟩
  | set_ipv4_broadcasts _ ran ih => exact ⟨_, ih.choose_spec.other (.set_ipv4_broadcasts ran)⟩
  | set_hardware_addr _ ran ih => exact ⟨_, ih.choose_spec.other (.set_hardware_addr ran)⟩
  | set_receive_limit _ ran ih => exact ⟨_, ih.choose_spec.other (.set_receive_limit ran)⟩

/-- `address` is a broadcast address of the interface: 255.255.255.255, a directed broadcast set for it
whose host number, of two bits or more, is all ones (RFC 1122 section 3.2.1.3), or 169.254.255.255, "the
broadcast address for the Link-Local prefix" (RFC 3927 section 2.6.2). -/
def ToAll (s : lm.State) (address : U32) : Prop :=
  address.val = 2 ^ 32 - 1 ∨
    address.val % 4 = 3 ∧ address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val ∨
    address.val = 0xa9feffff

instance (s : lm.State) (address : U32) : Decidable (ToAll s address) := by
  unfold ToAll
  infer_instance

/-- `station` is the hardware address an IPv4 packet to the next hop `hop` goes to: that of the group
for 224.0.0.0/4, all ones for a broadcast address, else the one in the row of `hop` in the ARP table,
in date at the time of the link, which `told` names too. -/
def Station (told : List (Nat × List U8)) (s : lm.State) (hop : U32) (station : List U8) : Prop :=
  if hop.val / 2 ^ 28 = 14 then
    station.map (·.val) = [1, 0, 0x5e, hop.val / 2 ^ 16 % 128, hop.val / 2 ^ 8 % 256, hop.val % 256]
  else if ToAll s hop then station.map (·.val) = List.replicate 6 255
  else ∃ row ∈ LinkLearn.rows s, row.address = hop ∧ LinkLearn.Live row s.now ∧ row.link.val = station ∧
    (hop.val, station) ∈ told

end LinkLayerTop
