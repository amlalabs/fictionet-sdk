import LinkLayer.Lemmas.Octets
import RfcFormLinkCalls.Step

/-! # What the Link rule knows of the station's address, and what a setter changes

The station's Ethernet address is a setting of the rule, beside the directed
broadcasts. A frame is taken, and every frame is written, at the address set
then. The rule keeps each ARP reply it still owes as the packet to send, with
the station's address in it. The Link writes that packet only when the frame
goes out, so a setter gives the replies still owed the new address. A
solicitation still to answer has no station address in it and stays. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkLayerForm

/-- The station's address as RFC 826 (`hw`) and IEEE 802.3 (`mac`) have it. -/
structure LinkStationAddress where
  hw : _root_.Link.Bytes
  mac : _root_.Link.Eth.Mac
  individual : _root_.Link.Eth.isGroup mac = false

/-- The address a configuration starts with. -/
def LinkStationAddress.ofConfig (c : _root_.Link.Calls.Config) : LinkStationAddress :=
  ⟨c.station.st.hw, c.station.recog.station, c.station.recog.station_individual⟩

/-- One address, read by both rules. -/
def LinkStationAddress.ofMac (mac : _root_.Link.Eth.Mac) (individual : _root_.Link.Eth.isGroup mac = false) :
    LinkStationAddress :=
  ⟨mac.toList, mac, individual⟩

/-- `c` with the station address `a`, and everything else kept. -/
def withStation (c : _root_.Link.Calls.Config) (a : LinkStationAddress) : _root_.Link.Calls.Config :=
  { c with station := { c.station with
      st := { c.station.st with hw := a.hw }
      recog := { c.station.recog with station := a.mac, station_individual := a.individual } } }

@[simp] theorem withStation_ofConfig (c : _root_.Link.Calls.Config) :
    withStation c (.ofConfig c) = c := rfl

/-- An ARP reply still owed, sent from the address `hw`. -/
def readdressOwed (hw : _root_.Link.Bytes) (owed : _root_.Link.Station.Owed) : _root_.Link.Station.Owed :=
  { owed with
    st := { owed.st with hw }
    reply := { owed.reply with packet := { owed.reply.packet with sha := hw } } }

/-- The rule's state once the station has the address `hw`. Only the replies still owed change. -/
def readdressed (hw : _root_.Link.Bytes) (q : _root_.Link.Calls.State) : _root_.Link.Calls.State :=
  { q with arp := { q.arp with owed := q.arp.owed.map (readdressOwed hw) } }

/-- The rule's ARP table once the caller has taught it `address` at `mac`: that pair, updated at
`clock`, and no other pair of the address. -/
def taughtTable (table : List (_root_.Link.Arp.Entry × _root_.Link.Arp.Times)) (address : U32) (mac : Std.Array U8 6#usize)
    (clock : U64) : List (_root_.Link.Arp.Entry × _root_.Link.Arp.Times) :=
  table.filter (fun entry => decide (entry.1.spa ≠ LinkLayerState.bytes4 address)) ++
    [(⟨0x0800, LinkLayerState.bytes4 address, mac.val.map _root_.Link.ofWire⟩, ⟨clock.val, clock.val, true⟩)]

/-- The rule's state with that table. The pair ends the count of the requests for `address` and the hold after a failed
lookup of it, as the pair of a packet does. No frame is received, so nothing else moves. -/
def taughtState (q : _root_.Link.Calls.State) (address : U32) (mac : Std.Array U8 6#usize) (clock : U64) :
    _root_.Link.Calls.State :=
  { q with
    arp := { q.arp with
      table := taughtTable q.arp.table address mac clock
      unanswered := q.arp.unanswered.filter fun request => decide (request.1 ≠ LinkLayerState.bytes4 address) }
    failed4 := q.failed4.filter fun row => decide (row.1 ≠ LinkLayerState.bytes4 address) }

end LinkLayerForm
