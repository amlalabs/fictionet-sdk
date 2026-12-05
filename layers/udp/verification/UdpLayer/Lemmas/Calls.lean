import FictionetLayerUdp
import Udp.Facts.HostSpec

/-! # The UDP layer's own calls, against `rfc/udp`

The calls a socket answers outside the `Layer` trait (`Socket.bind`), each
stated as `rfc/udp`'s rule for that call. The maps between translated
records and the spec's are the scoped notations below.

* `bind_rfc`: `Socket.bind` gives an outcome `rfc/udp`'s `BindAllowed`
  allows, for any host addresses, receive ports and ephemeral-port facts:
  the receive port the request names (RFC 768 User Interface; RFC 1122
  4.1.5: "Applic layer can specify Local IP addr", "Applic layer specify
  wild Local IP addr"), or, for port zero, the refusal `portZero` (RFC
  8085 5.1). A bound socket is that receive port, its queues unchanged; a
  refused bind changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerCalls

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

set_option quotPrecheck false in
/-- The spec's address for a translated one: the same octets. -/
scoped notation:max "addr " a:max =>
  (match a with
    | fictionet_core.addresses.Address.V4 x =>
      Udp.Host.Address.v4 (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) x.val) (by simp)
    | fictionet_core.addresses.Address.V6 x =>
      Udp.Host.Address.v6 (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) x.val) (by simp) :
    Udp.Host.Address)

set_option quotPrecheck false in
/-- The spec's remote for a translated one. -/
scoped notation:max "remoteOf " r:max =>
  (Option.map (fun q : fictionet_core.addresses.Address × U16 => (addr q.1, q.2.val)) r)

set_option quotPrecheck false in
/-- The spec's receive port for a translated one. -/
scoped notation:max "portOf " p:max =>
  ((fun r : fictionet_interface_datagrams_with_ports.ReceivePort =>
    ({ address := Option.map (fun a => addr a) r.address, port := r.port.val,
       remote := remoteOf r.remote } : Udp.Host.ReceivePort)) p)

set_option quotPrecheck false in
/-- The spec's bind request for a translated one. -/
scoped notation:max "requestOf " q:max =>
  ((fun r : fictionet_interface_datagrams_with_ports.BindRequest =>
    ({ address := Option.map (fun a => addr a) r.address, port := r.port.val,
       remote := remoteOf r.remote } : Udp.Host.BindRequest)) q)

set_option quotPrecheck false in
/-- The spec's bind outcome for a translated one. -/
scoped notation:max "outcomeOf " o:max =>
  (match o with
    | fictionet_interface_datagrams_with_ports.BindOutcome.Bound p =>
      Udp.Host.BindOutcome.bound (portOf p)
    | fictionet_interface_datagrams_with_ports.BindOutcome.Refused r =>
      Udp.Host.BindOutcome.refused (match r with
        | .PortRange => .portRange
        | .PortZero => .portZero
        | .NotLocal => .notLocal
        | .FamilyMismatch => .familyMismatch
        | .InUse => .inUse
        | .NoEphemeralPort => .noEphemeralPort
        | .TableFull => .tableFull) : Udp.Host.BindOutcome)

theorem bind_rfc
    (s : Socket M P) (req : fictionet_interface_datagrams_with_ports.BindRequest)
    (hosts : List Udp.Host.Address) (ports : List Udp.Host.ReceivePort)
    (f : Udp.Ephemeral.Facts) (d : Udp.Ephemeral.Draw)
    (hloc : ∀ a, (requestOf req).address = some a → a ∈ hosts)
    (hremnz : ∀ ra rp, (requestOf req).remote = some (ra, rp) → 1 ≤ rp)
    (hfam : ∀ la ra rp, (requestOf req).address = some la → (requestOf req).remote = some (ra, rp) →
      la.sameFamily ra = true)
    (hnotmem : (requestOf req).receivePort ∉ ports) :
    ∃ o s', Socket.bind refM mutM refP mutP s req = ok (o, s') ∧
      Udp.Host.BindAllowed hosts ports f d (requestOf req) none (outcomeOf o) ∧
      (∀ p, o = .Bound p → portOf p = (requestOf req).receivePort ∧
        s'.port = req.port ∧ s'.address = req.address ∧ s'.remote = req.remote ∧
        s'.rx = s.rx ∧ s'.tx = s.tx) ∧
      (∀ r, o = .Refused r → s' = s) := by
  by_cases h0 : req.port = 0#u16
  · have e : Socket.bind refM mutM refP mutP s req =
        ok (.Refused .PortZero, s) := by
      simp [Socket.bind, h0]
    refine ⟨_, _, e, ?_, fun _ hp => fictionet_interface_datagrams_with_ports.BindOutcome.noConfusion hp,
      fun _ _ => rfl⟩
    show Udp.Host.BindRefusalAllowed hosts ports f d _ none .portZero
    exact Or.inl (by simp [h0])
  · have e : Socket.bind refM mutM refP mutP s req =
        ok (.Bound { address := req.address, port := req.port, remote := req.remote },
          { s with
            port := req.port
            address := req.address
            checked4 := SourceCheck.Unchecked
            checked6 := SourceCheck.Unchecked
            remote := req.remote
            bootstrap := Bootstrap.Off }) := by
      simp [Socket.bind, Socket.receive_port, h0]
    refine ⟨_, _, e, ?_, ?_,
      fun _ hr => fictionet_interface_datagrams_with_ports.BindOutcome.noConfusion hr⟩
    · refine ⟨hloc, ?_, hnotmem, Or.inl ⟨rfl, by show req.port.val < 65536; scalar_tac⟩⟩
      intro ra rp hrem
      refine ⟨hremnz ra rp hrem, ?_, fun la hla => hfam la ra rp hla hrem⟩
      cases hrr : req.remote with
      | none => simp [hrr] at hrem
      | some x =>
        simp only [hrr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
        rw [← hrem.2]
        scalar_tac
    · intro p hp
      cases hp
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms bind_rfc

end UdpLayerCalls
