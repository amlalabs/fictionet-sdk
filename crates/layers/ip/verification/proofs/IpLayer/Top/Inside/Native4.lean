import IpLayer.Lemmas.V4.Base.Icmp4Meaning
import IpLayer.Lemmas.V4.Deliver.QuietIcmp4
import IpLayer.Lemmas.V4.Deliver.Transport4
import IpLayer.Top.Error4.Refusal
import IpLayer.Top.Inside.Arrive4
import IpLayer.Top.Inside.Class4
import IpLayer.Top.Routed.Reads
import IpLayer.Top.Routed.Ticks4
import FictionetLayerIp.Groups.v4_arrive_local

/-! # An IPv4 datagram of the host arrives inside

`v4.arrive_local` takes a datagram that the host sent to an address of its own. What becomes of it is a step of
the rules inside the host. Only the clock of the host moves. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header}

/-- **A whole datagram to an address of the host, no Redirect and no Echo Request.** -/
theorem RoutedInv.arrive_local4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (taken : v4.taken_ingress p = ok (some h)) (whole : Whole4 (wire p.val))
    (own : IsLocal4 e4 h.destination ∨
      (hostView c e4 e6 r4 r6 s.host).takes4 h.destination = true ∧ bcast4 e4 h.destination = false)
    (quiet : h.protocol = 1#u8 → byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧ byteAt (payload4 (wire p.val)) 0 ≠ 8) :
    let t := max (callNow now).val s.host.now.val
    let cfg := insideHost (hostConfigTaking (hostOf c e4 e6 g4 g6) (takenInside4 e4 h.destination))
    ∃ a host ev out, v4.arrive_local mem s.host now p = ok (a, host) ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q ∧ redirOf host = redirOf s.host ∧ host.ident4 = s.host.ident4 ∧
      Whole.Step cfg ipChoices q ev q ∧
      (ev = .recv4 (wire p.val) .unicast out ∧ host = s.host ∨
        host.now.val = t ∧ ∃ act, ev = .icmp4 t (wire p.val) .unicast out act []) ∧
      (a = .Done ∧ out = .none ∨ ∃ u, a = .Up u ∧ ReadUp4 u (.upward out) ∧
        ∀ {protocol d}, u = .Upward (.Transport protocol d) → d.link = .Unicast ∧
          wire d.packet.val = datagram4 (wire p.val) ∧ Handed4 cfg (datagram4 (wire p.val))) := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, -⟩ := info
  have part : v4.is_fragment h = ok false := by
    unfold v4.is_fragment
    rw [info.more_fragments_eq, whole.1, show h.fragment_offset = 0#u16 from
      UScalar.eq_of_val_eq (info.fragment_offset_eq.trans whole.2)]; rfl
  have valid := configOk_heldInside4 (d := h.destination) (inv.cfgOk.at1280 (any := false)) (own.imp_right fun ⟨takes, single⟩ => by
    simp only [IpAdmissionView.takes4, Bool.and_eq_true] at takes; exact ⟨takes.1.2, single⟩)
  have same := hostOf_heldInside4 (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) (d := h.destination)
  have here : IsLocal4 (heldInside4 e4 h.destination) h.destination := isLocal4_heldInside4
  have to_ : destination4 (wire p.val) = natBytes 4 h.destination.val := by
    rw [info.destination_eq]; exact IpLayerWireFacts.slice_natBytes _ 16 4 (by have := info.well_formed.1; omega)
  intro t cfg
  rcases addressed4_inside inv.reads (inv.cfgOk.at1280 (any := false)) inv.groups4Len inv.groups4Take info.well_formed.1
    info.source_eq info.destination_eq own with ⟨addressed, class_⟩ | ⟨foreign, class_⟩
  swap
  · refine ⟨.Done, s.host, _, .none, ?_, inv, rfl, rfl, recv4_inside (same ▸ recv4_unaddressed info.well_formed info.clean whole
      (taken_source_route_allowed taken) to_ ((local4_hostOf_iff ..).mpr here) foreign),
      .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    unfold v4.arrive_local
    simp [taken, class_]
  change Addressed4 (hostOf (ownSources c) (heldInside4 e4 h.destination) e6 g4 g6) _ (castOf .Unicast) at addressed
  have run : v4.arrive_local mem s.host now p = v4.deliver mem s.host now h { cast := .Ours, link := .Unicast } p := by
    unfold v4.arrive_local
    simp [taken, class_, part]
  have ours : v4.Cast4.Ours = .Ours ↔ Addressed4 (hostOf (ownSources c) (heldInside4 e4 h.destination) e6 g4 g6) (wire p.val)
      (castOf .Unicast) ∧ IsLocal4 (heldInside4 e4 h.destination) h.destination ∧
      fictionet_interface_packets.LinkCast.Unicast ≠ .Broadcast := ⟨fun _ => ⟨addressed, here, nofun⟩, fun _ => rfl⟩
  rw [run]
  by_cases icmp : h.protocol = 1#u8
  · obtain ⟨host, ticks, clock, -, -, ident, redirect, after⟩ := inv.ticks4 now
    obtain ⟨a, out, act, run, step, told⟩ := IpLayerV4.deliver_quiet4 (c := ownSources c) (e4 := heldInside4 e4 h.destination) q t
      taken icmp whole (by nofun) (by nofun) ⟨_, valid⟩ (absurd rfl ·) addressed ours ⟨nofun, (absurd here ·.2.2)⟩
      ⟨nofun, (absurd here ·.not_local)⟩ ticks fun _ _ => (quiet icmp).imp_right (· ·.1)
    rw [same] at step
    obtain ⟨act', step⟩ := icmp4_inside (fun d x read is => by
      obtain ⟨d', read', payload⟩ := info.meaning
      cases (read.symm.trans read' : some d = some d')
      rw [payload] at is
      have type := (icmp4Meaning_cases _ _ is).2
      exact ⟨fun _ _ _ _ echo => by subst echo; exact (quiet icmp).2 type.2.1,
        fun _ _ _ redirect => by subst redirect; exact (quiet icmp).1 type.type_eq⟩) step
    exact ⟨a, host, _, out, run, after, redirect, ident, step, .inr ⟨clock, act', rfl⟩,
      told.imp_right fun ⟨u, up, read, _, _, err⟩ => ⟨u, up, read, fun is => by cases err.symm.trans is⟩⟩
  · obtain ⟨dg, record, run, step, read, -, -, packet⟩ := deliver_transport4 (now := now) q taken icmp whole (by nofun) (by nofun)
      ⟨_, valid⟩ (absurd rfl ·) addressed ours ⟨nofun, (absurd here ·.2.2)⟩
    rw [same] at step addressed
    have handed := handed4_of_accepted info.well_formed info.clean
      (fun is => icmp (UScalar.eq_of_val_eq (info.protocol_eq.trans is))) addressed
    exact ⟨_, s.host, _, _, run, inv, rfl, rfl, recv4_inside step, .inl ⟨rfl, rfl⟩,
      .inr ⟨_, rfl, read, fun is => by cases is; exact ⟨packet.1, packet.2, { handed with }⟩⟩⟩

end IpLayerTop
