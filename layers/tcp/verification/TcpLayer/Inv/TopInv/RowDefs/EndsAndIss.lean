import RfcFormTcpReading
import FictionetLayerTcp
import TcpLayer.Inv.TopInv.OwedItemMatches

/-! # Connection ends as a lookup pair, and the fresh ISS a row selected -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- Convert translated `conn.Ends` to `TcpProtoSpec.Lookup.Pair Address`. -/
def endsToPair (e : conn.Ends) : Lookup.Pair AddressesRoutes.Address :=
  let (la, ra) : AddressesRoutes.Address × AddressesRoutes.Address :=
    match e.network with
    | .V4 l r => (.v4 l.bv, .v4 r.bv)
    | .V6 l r => (.v6 l.bv, .v6 r.bv)
  ⟨⟨la, UInt16.ofNat e.local_port.val⟩, ⟨ra, UInt16.ofNat e.remote_port.val⟩⟩

/-- The recorded clock and the selected ISS of a fresh connection. -/
def FreshIssSelected {B E : Type} (key : Std.Array U8 32#usize) (row : conn.Conn B E) : Prop :=
  let ends := row.incarnation.ends
  let net : Network := match ends.network with
    | .V4 s d => .ipv4 s.bv d.bv
    | .V6 s d => .ipv6 s.bv d.bv
  UInt32.ofNat row.incarnation.send.iss.val =
    UInt32.ofNat (250 * row.incarnation.isn_chosen_at.val +
      tcpIsnOffset key net (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val))

theorem FreshIssSelected.frame {B E : Type} {key : Std.Array U8 32#usize} {row next : conn.Conn B E}
    (selected : FreshIssSelected key row)
    (ends : next.incarnation.ends = row.incarnation.ends)
    (iss : next.incarnation.send.iss = row.incarnation.send.iss)
    (clock : next.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at) :
    FreshIssSelected key next := by
  unfold FreshIssSelected at *
  rwa [ends, iss, clock]

end TcpLayerTopInv
