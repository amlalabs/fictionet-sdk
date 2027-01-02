import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Top.HeaderMost
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Settings.Refused
import IpLayer.Top.Settings.Sends6
import IpLayer.Top.Unbuilt

/-! # IP or the layer below refuses an IPv6 send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpHostView}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {da : Std.Array U8 16#usize}

private theorem sends_six (to_ : rq.destination = .V6 da) (payload : List UInt8) : (sendOf rq payload).ipv6 = true := by
  simp [sendOf, RfcFormIpReading.ipSendOf, to_]

/-- **IP refuses the arguments of an IPv6 send** that the rules have no packet for. -/
private theorem RoutedAt.header_arguments_refused6 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val)
    (to_ : rq.destination = .V6 da) (run : Host.header_for mem s.host rq = ok (.Never .Arguments)) :
    ∃ ev, RefusedRequest c₀ st rq [] [] (sendRefusalOf .Arguments) ev := by
  by_cases bare : rq.options.len = 0#u8
  swap
  · exact ⟨_, IpEvolvedState.Taking.refuses (clock := s.host.now) (address := {}) (selected4 := none) (selected6 := none)
      (ev := .send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf .Arguments)) ⟨nofun, nofun, nofun⟩ aged.symm nofun nofun
      (.of_step (Whole.StepSend6RefusedFacts.step ⟨.inl ⟨by simp [RfcFormIpReading.ipRequestOf, to_],
        fun none_ => bare (UScalar.eq_of_val_eq none_), rfl⟩, rfl⟩)) ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have unbuilt (payload : List UInt8) :
      ¬ ∃ f, Ipv6Built (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none none) {}) (sendOf rq payload) f := by
    rw [hostConfigTaking_none, at_.host]; exact at_.inv.unbuilt6 to_ bare run payload
  exact ⟨_, IpEvolvedState.Taking.refuses (clock := s.host.now) (address := {}) (selected4 := none) (selected6 := none)
    (ev := .send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf .Arguments)) ⟨nofun, nofun, nofun⟩ aged.symm nofun nofun
    (.of_step
      (Whole.StepSend6RefusedFacts.step ⟨.inr fun payload length => ⟨sends_six to_ payload, nofun,
        .inr ⟨rfl, .inl ⟨rfl, unbuilt payload⟩⟩, fun _ _ => .inr (.inl ⟨rfl, rfl⟩), fun _ _ _ no => by cases no⟩, rfl⟩))
          ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **IP refuses an IPv6 send** for its arguments, for want of a next hop, or for its length. -/
theorem RoutedAt.header_never6 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val) (to_ : rq.destination = .V6 da)
    {why : fictionet_interface_datagrams.SendRefusal} (run : Host.header_for mem s.host rq = ok (.Never why)) :
    ∃ ev, RefusedRequest c₀ st rq [] [] (sendRefusalOf why) ev := by
  by_cases bad : why = .Arguments
  · subst bad; exact at_.header_arguments_refused6 aged to_ run
  obtain ⟨selected, address, hop, sends, answers⟩ := at_.sends6 to_ run (fun is => bad (by cases is; rfl)) nofun
  refine ⟨_, sends.taking.refuses (ev := .send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) aged.symm
    (selected4 := none) (selected6 := selected) nofun (fun gw is => ⟨_, by subst is; exact sends.longest⟩) (.of_step
      (Whole.StepSend6RefusedFacts.step ⟨.inr fun payload length => ?_, rfl⟩)) ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  rcases answers with ⟨rfl, rfl⟩ | ⟨⟨most, rfl⟩, some_⟩
  · exact ⟨sends_six to_ payload, nofun,
      .inr ⟨rfl, .inr (.inl ⟨rfl, fun ⟨_, first⟩ => sends.none_ payload rfl ⟨_, (Whole.firstHop_cfg6 ..).mp first⟩⟩)⟩,
      fun _ _ => .inr (.inr (.inl ⟨rfl, rfl⟩)),
      fun _ _ _ no => by cases no⟩
  · obtain ⟨over, limit⟩ := at_.inv.header_limit aged run
    rw [to_] at limit
    obtain ⟨next, rfl⟩ := Option.ne_none_iff_exists'.mp some_
    change payload.length = rq.payload.val at length
    refine ⟨sends_six to_ payload, nofun,
      .inr ⟨rfl, .inr (.inr (.inl ⟨rfl, ?_, _, (Whole.firstHop_cfg6 ..).mpr (sends.first payload next rfl)⟩))⟩,
      fun _ _ => .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))), fun _ _ _ no => by cases no⟩
    by_cases fits : payload.length ≤ 65535
    · refine .inl ⟨(sends.built payload fits).imp fun _ is => is.1, fun f made => ?_⟩
      have long := ipv6_built_bytes_ge _ _ _ made
      rw [RfcFormIpReading.ipRequestOf_send, ipSendOf_payload sends.bare] at long
      have limit := limit (sendOf rq payload).source rq.tos.val
      have key : sendKey (sendOf rq payload) = ⟨true, (sendOf rq payload).source, natBytes 16 (core.num.U128.from_be_bytes da).val,
          rq.tos.val⟩ := by
        simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, to_, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire,
          ← u128_from_be_bytes_wire]
      have host : st.hostConfig c₀ = hostOf h.config h.addresses4 h.addresses6 h.groups4 h.groups6 := at_.host
      rw [← key, ← host] at limit
      exact (limit.symm.trans_lt (by omega)).trans_le long
    · refine .inr ⟨by rwa [RfcFormIpReading.ipRequestOf_send, ipSendOf_payload sends.bare, gt_iff_lt, ← not_le], (sends.built [] (by simp)).imp fun _ is => ?_⟩
      have made := is.1
      rwa [← sendOf_empty sends.bare payload] at made

/-- **The layer below refuses an IPv6 send** that IP gave a header. -/
theorem RoutedAt.header_refused6 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val) (to_ : rq.destination = .V6 da)
    {head} (run : Host.header_for mem s.host rq = ok (.Now head)) (why : fictionet_interface_datagrams.SendRefusal) :
    ∃ ev, RefusedRequest c₀ st rq [.unsent (sendRefusalOf why)]
      [.request (addrOf head.requested.next_hop) head.requested.bytes.val head.requested.tos.val] (sendRefusalOf why) ev := by
  obtain ⟨selected, address, hop, sends, next, rfl, goes⟩ := at_.sends6 to_ run nofun nofun
  obtain ⟨traffic, bytes, asks⟩ := at_.inv.header_now aged run
  have host : st.hostConfig c₀ = hostOf h.config h.addresses4 h.addresses6 h.groups4 h.groups6 := at_.host
  rw [to_, ← host] at asks
  have room := (asks.2 [] 0).trans (Nat.min_le_left ..)
  have size : head.requested.bytes.val = 40 + rq.payload.val := by omega
  have most : (st.q.cfg6 (st.hostConfig c₀)).mtu6 ≤ 65535 := by
    rw [at_.host]; exact at_.inv.pmax.mtu6_le.trans at_.inv.cfgOk.mtu_le
  refine ⟨_, sends.taking.refuses (ev := .send6Unsent st.q.aged (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)
      (addrOf head.requested.next_hop) head.requested.bytes.val head.requested.tos.val) aged.symm
    (selected4 := none) (selected6 := selected) nofun (fun gw is => ⟨_, by subst is; exact sends.longest⟩) (.of_step
      (Whole.StepSend6UnsentFacts.step ⟨fun payload length => ?_, size ▸ (Nat.add_comm ..).trans_le room, rfl⟩))
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (quiet := fun _ => sends.longest)⟩
  change payload.length = rq.payload.val at length
  obtain ⟨f, built, total⟩ := sends.built payload (by omega)
  exact ⟨sends_six to_ payload, .inr ⟨rfl, .inr (.inr (.inr rfl))⟩, fun _ _ => .inr (.inr (.inr (.inr ⟨rfl, rfl⟩))),
    by rw [goes, (addrOf_v6 next).2]; exact sends.first payload next rfl, f, built, by omega, congrArg UScalar.val traffic⟩

end IpLayerTop
