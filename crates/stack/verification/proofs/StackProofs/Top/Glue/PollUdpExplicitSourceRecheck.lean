import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEntry
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow

/-! # The next native source check or pull after a send from a named source

The native code reads the entry again at these places:
- `Udp::check_sources`, which `sync_sockets_slow` calls when the host's
  addresses or sizes changed, checks every entry of every row;
- `Udp::pull`, in every poll, selects one row. A head it may send as it stands
  stays, unchecked when its source is the interface's own address. Otherwise
  `Udp::unsendable` looks the source up: a head the host holds stays and its
  whole row is checked again; any other is dropped and refused, and the entries
  behind it are checked again.
So a poll with no address change moves an unchecked entry only when a pull
reaches its row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ExplicitUdpRecheck

/-- A native step that reads queued sources. -/
inductive UdpSourceStep where
  | check
  | pull (now : U64) (answer : fictionet_core.layer.Pulled Ab)

/-- Why the native pull refuses `occ`'s entry `m`, queued with check `sc`. -/
inductive ExplicitUdpRefusal (c : Cfg) (occ : ExplicitUdpOccurrence) (sc : SourceCheck) (m : Meta) :
    fictionet_interface_datagrams_with_ports.SendRefusal → Prop
  /-- It is larger than IP now sends. -/
  | unfit (size : fits_family m.remote m.len c.z4 c.z6 = ok false) :
      ExplicitUdpRefusal c occ sc m .DoesNotFit
  /-- No check ever held the fitting datagram's named source, and the host
  does not hold it at the time of the native pull. -/
  | neverHeld (size : fits_family m.remote m.len c.z4 c.z6 = ok true)
      (absent : toAddress occ.source ∉ hostAddressesOf c) (tag : sc = .Unchecked) :
      ExplicitUdpRefusal c occ sc m .SourceNotLocal
  /-- A check held its source, and the host lost it since. -/
  | withdrawn (size : fits_family m.remote m.len c.z4 c.z6 = ok true)
      (absent : toAddress occ.source ∉ hostAddressesOf c) (tag : sc = .Withdrawn) :
      ExplicitUdpRefusal c occ sc m .SourceNotLocal

end ExplicitUdpRecheck

end StackGlue.Poll
