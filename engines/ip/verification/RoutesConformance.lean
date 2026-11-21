module
public import RoutesHost4
public import RoutesRouter
public import RoutesNode6Model
import all RoutesHost4
import all RoutesRouter
import all RoutesNode6Model

@[expose] public section

/-! The implementation boundary reads the spec's values through lawful sources
and calls the translated Rust operations. Natural lengths above a byte's range
use 255, which the Rust prefix constructor rejects for either address family.
No failed translation is observed as a successful result. -/

open Aeneas Aeneas.Std Result
open fictionet_core RoutesBasic RoutesAddress RoutesHost4 RoutesTable RoutesRouter RoutesNode6

namespace RoutesConformance

def addressSource4 : Source (List (BitVec 32)) U32 := listSource (fun a => ⟨a⟩)

def codeHost4 (host : AddressesRoutes.Host4) : fictionet_engine_ip.routes.Host4 (List (BitVec 32)) where
  own := host.own
  broadcast := host.directedBroadcast
  groups := host.groups
  zero_form_send := host.zeroFormSend

@[simp] theorem specHost_codeHost4 (host : AddressesRoutes.Host4) :
    specHost (List.map (fun a => ⟨a⟩)) (codeHost4 host) = host := by
  cases host
  simp [specHost, codeHost4, List.map_map, Function.comp_def]

def lengthByte (n : Nat) : U8 := UScalar.ofNatCore (min n 255) (by
  change min n 255 < 256
  omega)

theorem lengthByte_val (n : Nat) : (lengthByte n).val = min n 255 :=
  UScalar.ofNatCore_val_eq _

def specClass : fictionet_engine_ip.routes.Class → AddressesRoutes.AddressClass
  | .Unspecified => .unspecified
  | .Loopback => .loopback
  | .Multicast => .multicast
  | .LinkLocal => .linkLocal
  | .LimitedBroadcast => .limitedBroadcast
  | .Ordinary => .ordinary

@[simp] theorem specClass_codeClass (c : AddressesRoutes.AddressClass) :
    specClass (codeClass c) = c := by cases c <;> rfl

noncomputable def operations (T : Type) (N : Usize) :
    AddressesRoutes.Operations (RState T N) T where
  toRouteOperations := opsOn (routerLens T N)
  aggregateRoutes := aggOps T N
  decode ipv6 bytes := toExcept (do
    let (address, _) ← fictionet_engine_ip.routes.decode (listSource id) ipv6 bytes
    ok (address.map specAddr))
  make address length := toExcept (do
    let p ← fictionet_core.addresses.Prefix.new (codeAddr address) (lengthByte length)
    ok (p.map specPrefix))
  containment p address := toExcept
    (fictionet_engine_ip.routes.contains (codePrefix p) (codeAddr address))
  addressClass address := toExcept (do
    let c ← fictionet_engine_ip.routes.classify (codeAddr address)
    ok (specClass c))
  send4 host initializing outside linkBroadcast source destination := toExcept
    (fictionet_engine_ip.routes.may_send4 addressSource4 (copy _) (codeHost4 host)
      initializing outside linkBroadcast ⟨source⟩ ⟨destination⟩)
  receive4 host external source destination := toExcept
    (fictionet_engine_ip.routes.receive4 addressSource4 (copy _) (codeHost4 host) external ⟨source⟩ ⟨destination⟩)
  direct4 source destination := toExcept (fictionet_engine_ip.routes.must_send_direct4 ⟨source⟩ ⟨destination⟩)
  forward4 source destination := toExcept (fictionet_engine_ip.routes.may_forward4 ⟨source⟩ ⟨destination⟩)
  assign6 physical address := toExcept (fictionet_engine_ip.routes.assignable6 physical ⟨address⟩)
  routing6 address := toExcept (fictionet_engine_ip.routes.routing_address6 ⟨address⟩)
  multicastAssignment6 address := toExcept (fictionet_engine_ip.routes.multicast_assignment6 ⟨address⟩)
  solicited6 address := toExcept (do
    let group ← fictionet_engine_ip.routes.solicited_node6 ⟨address⟩
    ok group.bv)
  send6 node outside source destination := toExcept
    (fictionet_engine_ip.routes.may_send6 addressSource (copy _) prefixSource (copy _) linkMatches (copy _)
      interfaceSource (copy _) (codeNode node) outside ⟨source⟩ ⟨destination⟩)
  valid6 node := toExcept
    (fictionet_engine_ip.routes.node_valid6 addressSource (copy _) prefixSource (copy _)
      interfaceSource (copy _) (codeNode node))
  required6 node iface address := toExcept
    (fictionet_engine_ip.routes.required6 addressSource (copy _) prefixSource (copy _) linkMatches (copy _)
      interfaceSource (copy _) (codeNode node) (codeInterface iface) ⟨address⟩)
  receive6 node iface external source destination := toExcept
    (fictionet_engine_ip.routes.receive6 addressSource (copy _) prefixSource (copy _) linkMatches (copy _)
      interfaceSource (copy _) (codeNode node) (codeInterface iface)
      external ⟨source⟩ ⟨destination⟩)
  forward6 regions ingress egress source destination := toExcept
    (fictionet_engine_ip.routes.may_forward6 (codeZones regions ingress egress) () ⟨source⟩ ⟨destination⟩)

theorem decode_conforms (T : Type) (N : Usize) (ipv6 : Bool) (bytes : Wire.Bytes) :
    (operations T N).decode ipv6 bytes = .ok (AddressesRoutes.decodeAddress ipv6 bytes) := by
  obtain ⟨rest, h⟩ := decode_spec (listSource id) (List.map id)
    (listSource_lawful id) ipv6 bytes
  simp [operations, h, decoded, List.map_id, Option.map_map, Function.comp_def]

theorem make_conforms (T : Type) (N : Usize) (address : AddressesRoutes.Address) (length : Nat) :
    (operations T N).make address length = .ok (AddressesRoutes.makePrefix address length) := by
  have hw := RoutesFacts.width_le address
  have hc : codeWidth (codeAddr address) = address.width := by
    rw [← specAddr_width, specAddr_codeAddr]
  unfold operations
  simp only [prefix_new_spec, lengthByte_val, hc]
  by_cases h : length ≤ address.width
  · have hb : min length 255 = length := by omega
    have hh : min length 255 ≤ address.width := by omega
    simp only [hh, ↓reduceIte, bind_ok, Option.map_some, toExcept_ok,
      AddressesRoutes.makePrefix, show length < address.width + 1 by omega, ↓reduceDIte]
    congr 2
    apply RoutesFacts.prefix_ext
    · exact specAddr_codeAddr address
    · simp only [specPrefix, lengthByte_val, hb]
      simp only [specAddr_codeAddr]
      omega
  · have hh : ¬ min length 255 ≤ address.width := by omega
    simp [hh, AddressesRoutes.makePrefix, show ¬ length < address.width + 1 by omega]

/-- Every operation in this boundary calls translated Rust. The laws of the
source and link adapters are discharged here, rather than left as premises.
This covers all route, aggregate, IPv4 and IPv6 obligations for every capacity
representable by the Rust table and every input in the spec's interface. -/
theorem implementation_satisfies (T : Type) (N : Usize) :
    AddressesRoutes.ImplementationObligations N.val (operations T N) where
  toRouteObligations := router_table_obligations
  aggregates := router_obligations
  decode := decode_conforms T N
  prefixConstruction := make_conforms T N
  containment := by
    intro p a
    simp only [operations, contains_spec _ (codePrefix_valid p),
      specPrefix_codePrefix, specAddr_codeAddr, toExcept_ok]
  classification := by
    intro a
    simp only [operations, classify_spec, specAddr_codeAddr, bind_ok,
      specClass_codeClass, toExcept_ok]
  send4 := by
    intro host initializing outside linkBroadcast source destination
    have h := may_send4_spec addressSource4 _ (listSource_lawful _) (copy _)
      (codeHost4 host) initializing outside linkBroadcast ⟨source⟩ ⟨destination⟩
    simpa [operations, specHost, codeHost4, List.map_map, Function.comp_def] using congrArg toExcept h
  receive4 := by
    intro host external source destination
    obtain ⟨deliver, h, hd⟩ := receive4_spec addressSource4 _ (listSource_lawful _) (copy _)
      (codeHost4 host) external ⟨source⟩ ⟨destination⟩
    exact ⟨deliver, by simpa [operations] using congrArg toExcept h,
      by simpa [specHost, codeHost4, List.map_map, Function.comp_def] using hd⟩
  direct4 := by
    intro source destination
    simpa [operations] using congrArg toExcept (must_send_direct4_spec ⟨source⟩ ⟨destination⟩)
  forward4 := by
    intro source destination
    simpa [operations] using congrArg toExcept (may_forward4_spec ⟨source⟩ ⟨destination⟩)
  assign6 := by
    intro physical address
    simpa [operations] using congrArg toExcept (assignable6_spec physical ⟨address⟩)
  routing6 := by
    intro address
    simpa [operations] using congrArg toExcept (routing_address6_spec ⟨address⟩)
  multicast_assignment6 := by
    intro address
    simpa [operations] using congrArg toExcept (multicast_assignment6_spec ⟨address⟩)
  solicited6 := by
    intro address
    simp only [operations, solicited_node6_spec, bind_ok, toExcept_ok]
  send6 := by
    intro node outside source destination
    have h := may_send6_spec addressSource _ (listSource_lawful _) (copy _)
      prefixSource (List.map codePrefix) (copy _) linkMatches id (copy _) interfaceSource _
      (listSource_lawful _) (copy _) (codeNode node) outside ⟨source⟩ ⟨destination⟩
    have hn := specNode_codeNode node
    convert congrArg toExcept h using 1
    · rfl
    · exact congrArg (fun n => Except.ok
        (decide (AddressesRoutes.MaySend6 n outside source destination))) hn.symm
  valid6 := by
    intro node
    have h := node_valid6_spec addressSource _ (listSource_lawful _) (copy _)
      prefixSource _ (listSource_lawful _) prefixSource_valid (copy _) id
      interfaceSource _ (listSource_lawful _) (copy _) (codeNode node)
    have hn := specNode_codeNode node
    convert congrArg toExcept h using 1
    · rfl
    · exact congrArg (fun n => Except.ok (decide (AddressesRoutes.Node6Valid n))) hn.symm
  required6 := by
    intro node iface address
    have h := required6_spec addressSource _ (listSource_lawful _) (copy _)
      prefixSource _ (listSource_lawful _) prefixSource_valid (copy _) linkMatches id
      (fun _ _ => rfl) (copy _) interfaceSource _ (listSource_lawful _) (copy _)
      (codeNode node) (codeInterface iface) ⟨address⟩
    have hn := specNode_codeNode node
    have hi := specInterface_codeInterface iface
    convert congrArg toExcept h using 1
    · rfl
    · apply congrArg (@Except.ok Unit Bool)
      apply decide_eq_decide.mpr
      exact (congrArg₂ (fun n i => AddressesRoutes.Required6 n i address)
        hn.symm hi.symm).to_iff
  receive6 := by
    intro node iface external source destination
    obtain ⟨deliver, h, hd⟩ := receive6_spec addressSource _ (listSource_lawful _) (copy _)
      prefixSource _ (listSource_lawful _) prefixSource_valid (copy _) linkMatches id
      (fun _ _ => rfl) (copy _) interfaceSource _ (listSource_lawful _) (copy _)
      (codeNode node) (codeInterface iface) external ⟨source⟩ ⟨destination⟩
    refine ⟨deliver, by simpa [operations] using congrArg toExcept h, ?_⟩
    convert hd using 1
    · exact (specNode_codeNode node).symm
    · exact (specInterface_codeInterface iface).symm
  forward6 := by
    intro regions ingress egress source destination
    exact forward6_conforms regions ingress egress source destination

end RoutesConformance

#print axioms RoutesConformance.implementation_satisfies
#print axioms RoutesTable.table_obligations
#print axioms RoutesRouter.router_obligations
