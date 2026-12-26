import IpLayer.Lemmas.V4.Deliver.QuietIcmp4
import IpLayer.Top.Admission.Taken4AsHeld
import IpLayer.Top.Routed.Config
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Runs.TakenState

/-! # An ICMPv4 message that asks for nothing is delivered

It is neither a Redirect nor an Echo Request to the host. The host answers nothing and only its clock moves. The
message is dropped, or it is an error and goes up to the transport it quotes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {link : fictionet_interface_packets.LinkCast}

/-- The clock of a host moves to `now` as an IPv4 message moves it. -/
private theorem RoutedInv.ticks4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ host, IpEffect.ticked4 mem s.host now = ok host ∧ host.now.val = max (callNow now).val s.host.now.val ∧
      host.address_limits = s.host.address_limits ∧ RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q := by
  obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
  obtain rfl := tick.host_eq
  have value := tick.eff_val
  have below := inv.nowBelowMax
  have ticked := inv.withNow (now := eff) (by omega) (by omega)
  unfold IpEffect.ticked4
  rw [tick.run, bind_ok]
  by_cases routed : (s.host.routes4_len != 0#usize) = true
  · have run := set_now_route_cache_eq mem { s.host with now := eff } eff
    refine ⟨_, (ite_eq_left routed).trans run, ?_, rfl, (ticked.set_now run).1⟩
    rw [set_now_now_val mem _ _ _ run, callNow_val, callNow_val]
    dsimp only
    omega
  · exact ⟨_, ite_eq_right routed, by rw [callNow_val]; dsimp only; omega, rfl, ticked⟩

/-- **A message that asks for nothing, to an address the host holds or has joined.** -/
theorem RoutedInv.deliver_quiet4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) {cast : v4.Cast4}
    (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8) (whole : Whole4 (wire p.val))
    (named : cast ≠ .Not) (known : cast ≠ .Acquiring)
    (addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (ours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
      IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (broadcast : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
      IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (multicast : cast = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h)
    (quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧ ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ cast = .Ours)) :
    let t := max (callNow now).val s.host.now.val
    ∃ a host out act, v4.deliver mem s.host now h { cast, link } p = ok (a, host) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.icmp4 t (wire p.val) (castOf link) out act []) q ∧
      host.now.val = t ∧ host.address_limits = s.host.address_limits ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q ∧
      ((a = .Done ∧ out = .none) ∨
        ∃ u, a = .Up u ∧ ReadUp4 u (.upward out) ∧ ∃ pr err, u = .Upward (.Error pr err)) := by
  obtain ⟨host, ticks, clock, limits, after⟩ := inv.ticks4 now
  obtain ⟨a, out, act, run, step, told⟩ := IpLayerV4.deliver_quiet4 q (max (callNow now).val s.host.now.val) taken icmp whole named
    known ⟨_, inv.cfgOk.at1280⟩ (fun _ => after.addr4) addressed ours broadcast multicast ticks quiet
  exact ⟨a, host, out, act, run, step, clock, limits, after, told⟩

/-- **A message that asks for nothing, to an address `d` the host only takes in.** -/
theorem RoutedInv.deliver_quiet_taken4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8) (whole : Whole4 (wire p.val))
    (unicast : unicastSource4 h.destination = true) (single : bcast4 e4 h.destination = false)
    (free : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = false) (link_ : link ≠ .Broadcast)
    (addressed : Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v4 := some h.destination }) (wire p.val)
      (castOf link))
    (quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧ byteAt (payload4 (wire p.val)) 0 ≠ 8) :
    let t := max (callNow now).val s.host.now.val
    ∃ a host out act, v4.deliver mem s.host now h { cast := .Ours, link } p = ok (a, host) ∧
      Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) { v4 := some h.destination }) ipChoices q
        (.icmp4 t (wire p.val) (castOf link) out act []) q ∧
      host.now.val = t ∧ host.address_limits = s.host.address_limits ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q ∧
      ((a = .Done ∧ out = .none) ∨
        ∃ u, a = .Up u ∧ ReadUp4 u (.upward out) ∧ ∃ pr err, u = .Upward (.Error pr err)) := by
  obtain ⟨host, ticks, clock, limits, after⟩ := inv.ticks4 now
  have same := hostOf_withTaken4 free
  -- Only the loopback setting differs, which no test of the addresses reads.
  have addressed' : Addressed4 (hostOf (ownSources c) (withTaken4 e4 h.destination) e6 g4 g6) (wire p.val)
      (castOf link) := by rw [same]; exact addressed
  have own : IsLocal4 (withTaken4 e4 h.destination) h.destination := isLocal4_withTaken4.mpr (.inr rfl)
  obtain ⟨a, out, act, run, ⟨protocol, accepted, received, paths, owed, answer, rerouted, left⟩, told⟩ :=
    IpLayerV4.deliver_quiet4 (c := ownSources c) (e4 := withTaken4 e4 h.destination) q (max (callNow now).val s.host.now.val) taken
      icmp whole (by nofun) (by nofun) ⟨1280#usize, configOk_withTaken4 (inv.cfgOk.at1280 (any := false)) unicast single⟩
      (absurd rfl ·) addressed' ⟨fun _ => ⟨addressed', own, link_⟩, fun _ => rfl⟩
      ⟨by nofun, fun is => absurd own is.2.2⟩ ⟨by nofun, fun is => absurd own is.not_local⟩ ticks
      fun checks long => ⟨(quiet checks long).1, fun is => (quiet checks long).2 is.1⟩
  rw [same] at accepted received answer rerouted
  exact ⟨a, host, out, act, run, ⟨protocol, accepted, received, paths, owed, answer4_loopback.mp answer,
    by simpa only [Rerouted, firstHop_loopback] using rerouted, left⟩, clock, limits, after, told⟩

end IpLayerTop
