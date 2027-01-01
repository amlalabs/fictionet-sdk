import LinkLayer.Lemmas.Octets
import RfcFormLinkCalls.Step
import RfcFormLinkCalls.Taught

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

theorem merge_merged (times : _root_.Link.Arp.Times) (now : Nat) (other confirmed : Bool) :
    (times.merge now other confirmed).merged = now := by
  unfold _root_.Link.Arp.Times.merge
  split <;> rfl

/-- A table that learned a pair has the entries it had, and the pair merged now. -/
theorem mem_learned {now : Nat} {table : _root_.Link.Arp.TimedTable} {pair : _root_.Link.Arp.Entry}
    {entry : _root_.Link.Arp.Entry × _root_.Link.Arp.Times} (found : entry ∈ _root_.Link.Arp.learned now table pair) :
    entry ∈ table ∨ entry.1 = pair ∧ entry.2.merged = now := by
  unfold _root_.Link.Arp.learned at found
  split at found
  · obtain ⟨old, member, rfl⟩ := List.mem_map.mp found
    split
    · exact .inr ⟨rfl, merge_merged ..⟩
    · exact .inl member
  · exact (List.mem_append.mp found).imp_right fun new => by rw [List.mem_singleton.mp new]; exact ⟨rfl, rfl⟩

/-- The rule's state once the caller has taught it `address` at `mac` at `clock` (`Arp.learned`). The pair ends the count
of the requests for `address` and the hold after a failed lookup of it, as the pair of a packet does. No frame is
received, so nothing else moves. -/
def taughtState (q : _root_.Link.Calls.State) (address : U32) (mac : Std.Array U8 6#usize) (clock : U64) :
    _root_.Link.Calls.State :=
  { q with
    arp := { q.arp with
      table := _root_.Link.Arp.learned clock.val q.arp.table (_root_.Link.Calls.entryOf address mac)
      unanswered := q.arp.unanswered.filter fun request => decide (request.1 ≠ LinkLayerState.bytes4 address) }
    failed4 := q.failed4.filter fun row => decide (row.1 ≠ LinkLayerState.bytes4 address) }

end LinkLayerForm
