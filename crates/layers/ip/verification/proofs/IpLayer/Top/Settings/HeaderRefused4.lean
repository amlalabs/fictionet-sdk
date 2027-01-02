import IpLayer.Top.HeaderMost
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Settings.Refused
import IpLayer.Top.Settings.Sends4
import IpLayer.Top.Unbuilt

/-! # IP or the layer below refuses an IPv4 send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpHostView}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {da : Std.Array U8 4#usize}

/-- A path takes no more than the device. -/
theorem limit_le (cache : Whole.Pmtu4Cache) (link : Nat) (destination : BitVec 32) : cache.limit link destination ≤ link := by
  unfold Whole.Pmtu4Cache.limit
  grind

/-- The destination that the rules read from an IPv4 send. -/
theorem destination4_of (to_ : rq.destination = .V4 da) (payload : List UInt8) :
    addr4 (sendOf rq payload).destination = (core.num.U32.from_be_bytes da).bv := by
  simp only [sendOf, RfcFormIpReading.ipSendOf, to_, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
  rw [← u32_from_be_bytes_wire, addr4_natBytes]

/-- The most that the rules let an IPv4 send be long is what the host counts its path to take. -/
theorem sendLimit4_of (to_ : rq.destination = .V4 da) (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (selected : Option U32) (address : TakenAddress) (q : Whole.State) (payload : List UInt8) :
    Whole.sendLimit4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none) address) q.paths q.pmtu4
      (sendOf rq payload) = q.pmtu4.limit c.mtu.val (core.num.U32.from_be_bytes da).bv := by
  have four : (sendKey (sendOf rq payload)).ipv6 = false := by simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, to_]
  change Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq payload) = _
  simp [Whole.sendLimit4, HostPaths.sendLimit, discovers, four, destination4_of to_, hostOf, RfcFormIpReading.ipHostOf]

/-- **IP refuses the arguments of an IPv4 send** that the rules have no datagram for. -/
private theorem RoutedAt.header_arguments_refused4 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val)
    (to_ : rq.destination = .V4 da) (run : Host.header_for mem s.host rq = ok (.Never .Arguments)) :
    ∃ ev, RefusedRequest c₀ st rq [] [] (sendRefusalOf .Arguments) ev := by
  have unbuilt (payload : List UInt8) (floorHeld : Bool) :
      ¬ ∃ dg, Ipv4Built (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none none) {}) 0 (sendOf rq payload) dg
        floorHeld := by
    rw [hostConfigTaking_none, at_.host]; exact at_.inv.unbuilt4 to_ run payload floorHeld
  exact ⟨_, IpEvolvedState.Taking.refuses (clock := s.host.now) (address := {}) (selected4 := none) (selected6 := none)
    (ev := .send4Refused st.q.aged 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf .Arguments))
    ⟨nofun, nofun, nofun⟩ aged.symm nofun nofun
    (.of_empty_same
      (Whole.StepSend4RefusedFacts.step ⟨fun payload length =>
        ⟨⟨rfl, fun ⟨_, dg, _, sendable, _⟩ => unbuilt payload _ ⟨dg, sendable.1⟩⟩,
        .inl ⟨rfl, unbuilt payload _⟩⟩, Whole.uniqueEach_nil, rfl⟩)) ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **IP refuses an IPv4 send** for its arguments, for want of a next hop, or for its length. -/
theorem RoutedAt.header_never4 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val) (to_ : rq.destination = .V4 da)
    {why : fictionet_interface_datagrams.SendRefusal} (run : Host.header_for mem s.host rq = ok (.Never why)) :
    ∃ ev, RefusedRequest c₀ st rq [] [] (sendRefusalOf why) ev := by
  by_cases bad : why = .Arguments
  · subst bad; exact at_.header_arguments_refused4 aged to_ run
  obtain ⟨selected, address, hop, sends, answers⟩ := at_.sends4 to_ run (fun is => bad (by cases is; rfl))
  refine ⟨_, sends.taking.refuses (selected4 := selected)
    (ev := .send4Refused st.q.aged 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) aged.symm
    (fun gw is => ⟨_, by subst is; exact sends.longest⟩) (selected6 := none) nofun (.of_empty_same
      (Whole.StepSend4RefusedFacts.step ⟨fun payload length => ?_, Whole.uniqueEach_nil, rfl⟩)) ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have first := sends.first payload
  rcases answers with ⟨rfl, rfl⟩ | ⟨⟨most, rfl⟩, some_⟩
  · have none_ : ¬ ∃ next, FirstHop _ st.q.paths (sendKey (sendOf rq payload)) next :=
      fun ⟨_, found⟩ => nomatch ((first _).mp found).choose_spec.1
    exact ⟨⟨rfl, fun ⟨next, _, _, sendable, _⟩ => none_ ⟨next, sendable.2.1⟩⟩, .inr (.inl ⟨rfl, none_⟩)⟩
  · obtain ⟨over, limit⟩ := at_.inv.header_limit aged run
    rw [to_] at limit
    obtain ⟨next, rfl⟩ := Option.ne_none_iff_exists'.mp some_
    refine ⟨⟨rfl, fun ⟨_, dg, _, sendable, fits⟩ => ?_⟩, .inr (.inr ⟨rfl, ?_, _, (first _).mpr ⟨next, rfl, rfl⟩⟩)⟩
    · rw [at_.host] at fits
      have fits := fits.trans_eq (sendLimit4_of to_ _ _ _ _ _ _ _ st.q payload)
      have size := sendOf_length rq payload
      rw [sendable.1.fields.total_length, RfcFormIpReading.ipRequestOf_send, ipSendOf_eq] at fits
      change payload.length = rq.payload.val at length
      omega
    · exact built_or_long4 (fun unit fits => (sends.built _ unit fits).imp fun _ is => is.1) payload

/-- **The layer below refuses an IPv4 send** that IP gave a header. -/
theorem RoutedAt.header_refused4 (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged = s.host.now.val) (to_ : rq.destination = .V4 da)
    {head} (run : Host.header_for mem s.host rq = ok (.Now head)) (why : fictionet_interface_datagrams.SendRefusal) :
    ∃ ev, RefusedRequest c₀ st rq [.unsent (sendRefusalOf why)]
      [.request (addrOf head.requested.next_hop) head.requested.bytes.val head.requested.tos.val] (sendRefusalOf why) ev := by
  obtain ⟨selected, address, hop, sends, next, rfl, goes⟩ := at_.sends4 to_ run nofun
  obtain ⟨traffic, bytes, asks⟩ := at_.inv.header_now aged run
  rw [to_] at asks
  have size : head.requested.bytes.val = 20 + rq.payload.val := by omega
  have room : 20 + rq.payload.val ≤ (st.hostConfig c₀).mtu4 := by
    rw [at_.host]; exact (Nat.add_comm ..).trans_le (asks.2.trans (limit_le ..))
  have most : (st.hostConfig c₀).mtu4 ≤ 65535 := by rw [at_.host]; exact at_.inv.cfgOk.mtu_le
  refine ⟨_, sends.taking.refuses (selected4 := selected)
    (ev := .send4Unsent st.q.aged 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)
      (addrOf head.requested.next_hop) head.requested.bytes.val head.requested.tos.val) aged.symm
    (fun gw is => ⟨_, by subst is; exact sends.longest⟩) (selected6 := none) nofun (.of_empty_same
      (Whole.StepSend4UnsentFacts.step ⟨fun payload length => ?_, ?_, rfl⟩)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (quiet := fun _ => sends.longest)⟩
  · change payload.length = rq.payload.val at length
    obtain ⟨dg, built, total⟩ := sends.built false payload (by omega)
    exact ⟨rfl, rfl, (sends.first payload _).mpr ⟨next, rfl, by rw [goes]; exact (addrOf_v4 next).2⟩, dg, built, by omega,
      congrArg UScalar.val traffic⟩
  · exact size ▸ room

end IpLayerTop
