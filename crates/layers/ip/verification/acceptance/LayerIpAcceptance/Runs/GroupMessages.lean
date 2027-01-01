import Ip.Witnesses.Fixtures
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.MldPacketRead
import LayerIpAcceptance.Runs.Settings

/-! # The messages of the four group calls are group messages

`frameFrom_message`: what our stack makes for a join or a leave is what `GroupMessage` asks for. A fragment is refused
(`fragment_refuted`). -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip IpLayerWire IpLayerMulticast IpLayerTop

set_option autoImplicit false

namespace IpLayerAcceptance.Runs

variable {c₀ : Config} {st : IpHost} {f : StackBoundary.Frame} {g : U32}

/-- The group is one that the host sends messages for. -/
def Reportable : MulticastCall → Prop
  | .join4 g | .leave4 g => igmpReportableGroup g.bv
  | .join6 g | .leave6 g => mldReportableGroup g.bv

theorem linkLocalSource6_valid (addrs6 : List Cidr6) : mldValidReportSource (linkLocalSource6 addrs6).bv := by
  induction addrs6 with
  | nil => exact .inr rfl
  | cons held rest ih => unfold linkLocalSource6; split <;> [exact .inl ‹_›; exact ih]

/-- **The message of a call is a `GroupMessage`** of a host with these addresses. -/
theorem frameFrom_message (call : MulticastCall) (addrs6 : List Cidr6) (reportable : Reportable call)
    (source : ((st.q.six.held.map Prod.fst).find? fun a => MulticastWire.v6IsLinkLocal (beNat a 0 16)).elim 0#128 addr6 =
      (linkLocalSource6 addrs6).bv) : GroupMessage c₀ st call (call.frameFrom st.addrs4 addrs6) := by
  have first : natBytes 4 ((st.addrs4.head?.map (·.address)).getD 0#u32).val =
      st.addrs4.head?.elim (List.replicate 4 0) fun c => natBytes 4 c.address.val := by
    cases st.addrs4.head? <;> rfl
  refine ⟨rfl, ?_⟩
  cases call with
  | join4 group =>
    obtain ⟨d, read⟩ := igmpPacket_read .V2Report nofun ((st.addrs4.head?.map (·.address)).getD 0#u32) group group
    exact ⟨d, read.encodes, ⟨read.atomic.2.2, read.atomic.2.1⟩, by rw [read.source]; exact first,
      by rw [read.destination]; exact (addrOf_v4 group).2, reportable, read.destination, read.ttl, read.protocol, read.message⟩
  | leave4 group =>
    obtain ⟨d, read⟩ := igmpPacket_read .Leave nofun ((st.addrs4.head?.map (·.address)).getD 0#u32) igmp.ALL_ROUTERS group
    exact ⟨d, read.encodes, ⟨read.atomic.2.2, read.atomic.2.1⟩, by rw [read.source]; exact first,
      by rw [read.destination]; exact (addrOf_v4 _).2, reportable, read.destination.trans igmp_all_routers_bv, read.ttl,
      read.protocol, read.message⟩
  | join6 group =>
    obtain ⟨p, read⟩ := mldPacket_read (protocolConfig6 (st.hostConfig c₀)) .ChangeToExclude (linkLocalSource6 addrs6) group
    exact ⟨p, _, _, read.encodes, read.source.trans source.symm,
      by rw [read.destination, ← mld_all_routers_bv]; exact (addrOf_v6 _).2, read.upper, reportable,
      read.source ▸ linkLocalSource6_valid addrs6, read.destination, read.hopLimit, rfl, read.message⟩
  | leave6 group =>
    obtain ⟨p, read⟩ := mldPacket_read (protocolConfig6 (st.hostConfig c₀)) .ChangeToInclude (linkLocalSource6 addrs6) group
    exact ⟨p, _, _, read.encodes, read.source.trans source.symm,
      by rw [read.destination, ← mld_all_routers_bv]; exact (addrOf_v6 _).2, read.upper, reportable,
      read.source ▸ linkLocalSource6_valid addrs6, read.destination, read.hopLimit, rfl, read.message⟩

/-- **A fragment is no message of a join**, whatever it carries. -/
theorem fragment_refuted {d : Ipv4Datagram} (encodes : Ipv4Encodes d f.bytes) (part : ¬ Ipv4Whole d) :
    ¬ GroupMessage c₀ st (.join4 g) f ∧ ¬ GroupMessage c₀ st (.leave4 g) f := by
  constructor <;> rintro ⟨-, d', encodes', whole, -⟩ <;>
    exact part (Option.some.inj (encodes'.2.2.2.2.symm.trans encodes.2.2.2.2) ▸ whole)

open FictionetSpec.Ip.TxFragWitnesses in
/-- The first 48 octets of a datagram. -/
example {nextHop tos} : ¬ GroupMessage c₀ st (.join4 g) ⟨nextHop, mkV4Wire 42 false true 0 pay48, tos⟩ :=
  (fragment_refuted frag0_48_enc (by unfold Ipv4Whole; decide +kernel)).1

end IpLayerAcceptance.Runs

#print axioms IpLayerAcceptance.Runs.frameFrom_message
#print axioms IpLayerAcceptance.Runs.fragment_refuted
