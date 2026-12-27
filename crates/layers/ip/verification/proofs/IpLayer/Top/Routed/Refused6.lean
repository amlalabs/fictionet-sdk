import IpLayer.Lemmas.V6.Send.V6Refused
import IpLayer.Top.Fragment.Held6
import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Rfc.IpRefusedV6
import IpLayer.Top.Routed.Owing6
import IpLayer.Top.Routed.SettleOwed

/-! # The layer above hands an IPv6 datagram back -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- **The layer above hands back the datagram `d`**, for a protocol or a port it does not have. `t` is the time of the
call. The host accepts `d`, by an address it holds or takes in. One event of the rules says what is owed for it, and
silence has its reason. The host is as before, but for the clock, the messages owed and the limit on ICMPv6 errors. -/
theorem refused_datagram6 (at_ : RoutedAt mem c₀ h s st) {now t : U64}
    (clock : t.val = max (callNow now).val s.host.now.val)
    {why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {which : Refused}
    (names : refusal_of why = ok (some (d, which)))
    (accepted : ∃ protocol position,
      Accepted6 (hostConfigTaking h.host (st.takenFor6 c₀ t (wire d.packet.val))) (wire d.packet.val) protocol
        position ∧ protocol ≠ 58) :
    ∃ s' owe st', (ipCompletionNativeLayer mem).refused s now why = ok s' ∧
      ReasonedStep c₀ st (routedEv (.handBack6 t.val (wire d.packet.val) (IpLayerV4.castOf d.link)
        (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort) owe) t
        (st.takenFor6 c₀ t (wire d.packet.val)) none) st' ∧
      RoutedAt mem c₀ h s' st' ∧
      (st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six) ∧
      (owe = none → QuietError6 h.host h.routes4 h.routes6 st.q t.val (wire d.packet.val)
        (IpLayerV4.castOf d.link != .unicast)) ∧
      s'.host = withOwed { s.host with now := t } (hostOwed s'.host) ∧ s'.host.limit4 = s.host.limit4 ∧
      s'.host.ident4 = s.host.ident4 := by
  obtain ⟨protocol, position, accepted, other⟩ := accepted
  obtain ⟨long, version, -⟩ := id accepted.1
  obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
  obtain ⟨ticked, rfl, value⟩ := at_.ticked tick.run
  obtain rfl : eff = t := UScalar.eq_of_val_eq (value.trans clock.symm)
  obtain ⟨first, six, read⟩ :=
    ip_refused_version d.packet (Nat.lt_of_lt_of_le (by decide) (wire_length d.packet.val ▸ long))
  have six_ : six = 6#u8 := UScalar.eq_of_val_eq (read.ver_val.trans version)
  obtain ⟨host', owe, back⟩ := v6_refused_routed ticked.inv rfl d.link d.packet which takenFor6_unicast accepted
  have wrote := kept_of_owed (v6_refused_owed ..) back.run
  have to_ : destination6 (wire d.packet.val) =
      natBytes 16 (⟨BitVec.ofNat 128 (v6Dst (wire d.packet.val))⟩ : U128).val := by
    rw [destination6_eq _ long]
    exact congrArg (natBytes 16) (Nat.mod_eq_of_lt (beNat_lt (wire d.packet.val) 24 16)).symm
  obtain ⟨st', answered⟩ := back.toOwing6.answered (s := s) wrote ticked rfl rfl
    (hostIds_idle rfl (clock ▸ le_max_right _ _)) to_ (by not_sets_host) id rfl rfl
    back.step (by unfold Reasoned6; rw [routedEv_rule]; trivial)
  exact ⟨_, owe, st', ip_refused_step mem s now _ _ host' why d which first six names tick.run read.not_empty
    read.first_eq read.shift_eq (by rw [ite_eq_left six_]; exact back.run), answered.step,
    answered.left, ⟨answered.same.1, answered.same.2.1, answered.same.2.2.1⟩,
    fun none_ => back.quiet none_ _ _ accepted other, wrote, back.core.limit4, back.core.ident4⟩

end IpLayerTop
