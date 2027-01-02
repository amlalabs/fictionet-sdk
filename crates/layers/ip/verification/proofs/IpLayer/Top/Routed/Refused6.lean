import IpLayer.Lemmas.GivenBack
import IpLayer.Top.Form.HandBack
import IpLayer.Lemmas.V6.Send.V6Refused
import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Lemmas.RefusedCall
import IpLayer.Top.Routed.Owing6
import IpLayer.Top.Routed.ReportPrefixRun
import IpLayer.Top.Routed.Takes6
import IpLayer.Top.Routed.TakenFor6

/-! # The layer above hands an IPv6 datagram back -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerFrontFitting IpLayerId4 Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- **The layer above hands back the datagram `d`**, for a protocol or a port it does not have. `t` is the time of the
call. The host accepts `d`, by an address it holds or takes in. Any queued heads that no longer fit are dropped
before the event that says what is owed for it, or that the memory refused the octets of an error that was due. The host is as before, but for the clock, the messages owed and the limit on ICMPv6 errors. -/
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
    ∃ (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ev : Whole.Ev) (st' : IpEvolvedState)
      (left : Whole.State) (drops : List StackBoundary.Frame), (ipCompletionNativeLayer mem).refused s now why = ok s' ∧
      ReasonedRun c₀ st (hostIds s.host)
        (drops.map fun f => .evolved (.normal (.outTooBig t.val f))) { st with q := left } (hostIds s.host) ∧
      ReasonedStep c₀ { st with q := left } (routedEv ev t (st.takenFor6 c₀ t (wire d.packet.val)) none) st' ∧
      RoutedAt mem c₀ h s' st' ∧
      (st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six) ∧
      ((∃ owe, ev = .handBack6 t.val (wire d.packet.val) (IpLayerV4.castOf d.link) (handBackOf which) owe ∧
          (owe = none → QuietError6 h.host h.routes4 h.routes6 left t.val (wire d.packet.val)
            (IpLayerV4.castOf d.link != .unicast))) ∨
        ∃ no, ev = .refused (.handedBack t.val (wire d.packet.val) (IpLayerV4.castOf d.link) (handBackOf which)) no ∧
          ¬ QuietError6 h.host h.routes4 h.routes6 { left with errors6 := [] } t.val (wire d.packet.val)
            (IpLayerV4.castOf d.link != .unicast)) ∧
      s'.host = withOwed { s.host with now := t } (hostOwed s'.host) ∧ s'.host.limit4 = s.host.limit4 ∧
      s'.host.ident4 = s.host.ident4 ∧
        left = { st.q with owed := left.owed } ∧ WholeDrops (outgrown (st.q.cfg6 h.host) st.q.paths ·) st.q.owed drops
            left.owed := by
  obtain ⟨protocol, position, accepted, other⟩ := accepted
  obtain ⟨long, version, -⟩ := id accepted.1
  obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
  obtain ⟨ticked, rfl, value⟩ := at_.ticked tick.run
  have sameTime : eff = t := UScalar.eq_of_val_eq (value.trans clock.symm)
  subst eff
  obtain ⟨first, six, read⟩ :=
    ip_refused_version d.packet (Nat.lt_of_lt_of_le (by decide) (wire_length d.packet.val ▸ long))
  have six_ : six = 6#u8 := UScalar.eq_of_val_eq (read.ver_val.trans version)
  obtain ⟨host', ring, left, drops, ends⟩ :=
    v6_refused_routed ticked.inv ticked.entries6 rfl d.link d.packet which takenFor6_unicast accepted
  obtain ⟨prefix_, run⟩ : ReportPrefix mem h.host { s.host with now := t } st.q t t.val ring left drops ∧
      v6.refused mem { s.host with now := t } t d.link d.packet which = ok host' :=
    ends.elim (fun ⟨_, back⟩ => ⟨back.prefix_, back.run⟩) fun ⟨_, gone⟩ => ⟨gone.lost.choose_spec.2.prefix_, gone.run⟩
  have before := at_.report_prefix prefix_
  have retained := prefix_.routed_inv ticked.inv
  have settled : RoutedAt mem c₀ h { s with host := { s.host with now := t, icmp := ring } } { st with q := left } := by
    rw [prefix_.state] at retained ⊢
    exact ticked.with_host retained rfl
  have wrote := kept_of_owed (v6_refused_owed mem { s.host with now := t } t d.link d.packet which
    (by rw [callNow_val]; exact Nat.min_le_left _ _)) run
  have sameSix := congrArg Whole.State.six prefix_.state
  have taken : ({ st with q := left } : IpEvolvedState).takenFor6 c₀ t (wire d.packet.val) =
      st.takenFor6 c₀ t (wire d.packet.val) :=
    takenFor6_same (settled.host.trans at_.host.symm) rfl rfl sameSix rfl t
  have to_ : destination6 (wire d.packet.val) =
      natBytes 16 (⟨BitVec.ofNat 128 (v6Dst (wire d.packet.val))⟩ : U128).val := by
    rw [destination6_eq _ long]
    exact congrArg (natBytes 16) (Nat.mod_eq_of_lt (beNat_lt (wire d.packet.val) 24 16)).symm
  have same := prefix_.state
  have called := ip_refused_step mem s now _ _ host' why d which first six names tick.run read.not_empty
    read.first_eq read.shift_eq (by rw [ite_eq_left six_]; exact run)
  rcases ends with ⟨owe, back⟩ | ⟨no, gone⟩
  · have step := back.step
    rw [← taken] at step
    obtain ⟨st', answered⟩ := back.toOwing6.answered (s := s) (host := { s.host with now := t, icmp := ring })
      wrote settled rfl rfl (hostIds_idle rfl (clock ▸ le_max_right _ _)) to_ (by not_sets_host) id rfl rfl step
      (by unfold Reasoned6; rw [routedEv_rule]; exact trivial)
    exact ⟨_, _, st', left, drops, called, before, by rw [← taken]; exact answered.step, answered.left,
      ⟨answered.same.1, answered.same.2.1.trans (by rw [same]), answered.same.2.2.1.trans (by rw [same])⟩,
      .inl ⟨owe, by cases which <;> rfl, fun none_ => back.quiet none_ _ _ accepted other⟩, wrote, back.core.limit4,
      back.core.ident4, same, prefix_.went⟩
  · obtain ⟨len, short, lost⟩ := gone.lost
    have inv := lost.routed_inv ticked.inv
    have kept := lost.same
    have moved := routedEv_step (c₀ := c₀) (st := { st with q := left }) (router := none)
      (ev := .refused (.handedBack t.val (wire d.packet.val) (IpLayerV4.castOf d.link) (handBackOf which)) no)
      (q := { left with refused := left.refused ++ [no] }) to_ (by not_sets_host) id rfl (fun _ => .inr rfl) nofun
      (by have asks := lost.asks short; exact ⟨asks.1, asks.2, rfl⟩)
    rw [taken] at moved
    refine ⟨_, _, _, left, drops, called, before, ⟨moved, ?_, .of_no_more le_rfl⟩,
      { settled with inv, entries4 := by rw [kept]; exact settled.entries4 }, ⟨rfl, by rw [same], by rw [same]⟩, .inr ⟨no, rfl, fun quiet => ?_⟩, wrote,
      by rw [kept], by rw [kept], same, prefix_.went⟩
    · unfold Reasoned6
      rw [routedEv_rule]
      exact trivial
    · exact quiet.elim gone.due (Nat.not_le.mpr (lost.place ticked.inv))

end IpLayerTop
