import IpLayer.Top.Built4
import IpLayer.Top.HeaderMost
import IpLayer.Top.Inside.AtCall
import IpLayer.Top.Inside.Refused
import IpLayer.Top.Inside.RefusedSend
import IpLayer.Top.Routed.InsideRefused
import IpLayer.Top.Settings.CallsAt
import IpLayer.Top.Settings.Sends4
import IpLayer.Top.Settings.Sends6
import IpLayer.Top.Unbuilt

/-! # IP refuses a datagram for the host itself -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {st : IpEvolvedState}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 fictionet_interface_datagrams.Leading} {now : U64}
  {why : fictionet_interface_datagrams.SendRefusal}

/-- `CallsAt.refuses_inside` at a time `now` to which IP's clock may go. -/
private theorem RoutedAt.refuses_inside (at_ : RoutedAt mem c₀ h s st) (aged : st.q.aged ≤ now.val)
    (forward : s.host.now.val ≤ now.val) (below : now.val < U64.max)
    (settled : st.tried4 ≠ [] ∨ st.tried6 ≠ [] → s.host.now = now)
    (header : Ip.header_inside mem s rq = ok (.Never why)) (self : st.ToSelf c₀ now.val (addrOf rq.destination)) :
    (∃ address, IpNativeRoutedStep c₀ st
      (.inHost now.val (if (RfcFormIpReading.ipRequestOf rq).ipv6
        then .send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)
        else .send4Refused now.val 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) address) st) ∧
      ∀ most, why = .TooLarge most → OverMost h.config.mtu.val rq most ∧
        most.val + (if (RfcFormIpReading.ipRequestOf rq).ipv6 then 40 else 20) =
          if (RfcFormIpReading.ipRequestOf rq).ipv6 then receives6 h.host st.q else receives4 h.host st.q := by
  have after := at_.with_now forward below
  have self' : st.ToSelf c₀ now.val (RfcFormIpReading.ipRequestOf rq).destination :=
    show st.ToSelf _ _ (RfcFormIpReading.ipAddrOf _) from ipAddrOf_eq _ ▸ self
  have foreign (no : Host.takes_local mem s.host rq.source = ok false) :
      ¬ st.ToSelf c₀ now.val (RfcFormIpReading.ipAddrOf rq.source) := by
    obtain ⟨_, ran, is⟩ := at_.own_at_call after settled rq.source
    cases Library.ok_inj (ran.symm.trans no)
    exact fun own => nomatch is.mpr (ipAddrOf_eq _ ▸ own)
  cases to_ : rq.destination with
  | V4 da =>
    have four : (RfcFormIpReading.ipRequestOf rq).ipv6 = false := by simp [RfcFormIpReading.ipRequestOf, to_]
    simp only [four, Bool.false_eq_true, ↓reduceIte]
    rcases header_inside_never header with rfl | ⟨named, rfl⟩
    · refine ⟨⟨{}, inHost_refused4 aged ⟨nofun, nofun, nofun⟩ self' fun payload length => .inl ⟨rfl, ?_⟩⟩, nofun⟩
      rw [hostConfigTaking_none, after.host]
      have defined := after.self_defined4 (d := core.num.U32.from_be_bytes da) (by rwa [u32_from_be_bytes_wire, ← addrOf, ← to_])
      rcases at_.inv.header_inside_arguments (fun d four => by cases to_.symm.trans four; exact defined) header with
        refused | no
      · exact at_.inv.unbuilt4 to_ refused payload _
      · exact after.host ▸ after.unbuilt_inside4 to_ self' (foreign no) payload _
    · obtain ⟨_, sa, _, reads, args, from_, -, most, sized⟩ := at_.inside_arguments4 after settled to_ header nofun
      refine ⟨⟨_, inHost_refused4 aged
        (after.taking4 reads (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da)) self' fun payload length =>
          .inr ⟨rfl, ?_, ?_⟩⟩, ?_⟩
      · rintro ⟨dg, built, fits⟩
        have length : payload.length = rq.payload.val := length
        have size := sendOf_length rq payload
        rw [built.fields.total_length, RfcFormIpReading.ipRequestOf_send, ipSendOf_eq, after.host] at fits
        have := sized.over
        exact absurd fits (by omega)
      · obtain ⟨config, addresses, -⟩ := after.inv.reads4 reads
        have built (payload : List UInt8) (fits : 20 + payload.length ≤ 65535) :=
          (config ▸ args : Arguments4 _ rq _ _).built (addresses ▸ after.inv.cfgOk.addrs4_ok) from_ h.addresses6 h.groups4
            h.groups6 false payload fits
        rw [config, addresses] at built
        rw [after.host]
        exact built_or_long4 (fun unit fits => (built unit fits).imp fun _ => And.left) payload
      · rintro _ ⟨⟩
        obtain ⟨rfl, over⟩ := sized.over
        refine ⟨⟨over, ?_⟩, most⟩
        rw [to_]; exact after.inv.receives_floor.1.trans_eq most.symm
  | V6 da =>
    have six : (RfcFormIpReading.ipRequestOf rq).ipv6 = true := by simp [RfcFormIpReading.ipRequestOf, to_]
    simp only [six, ↓reduceIte]
    rcases header_inside_never header with rfl | ⟨named, rfl⟩
    · by_cases bare : rq.options.len = 0#u8
      swap
      · exact ⟨⟨{}, inHost_refused6 aged ⟨nofun, nofun, nofun⟩ self' six
          (.inl ⟨fun none_ => bare (UScalar.eq_of_val_eq none_), rfl⟩)⟩, nofun⟩
      refine ⟨⟨{}, inHost_refused6 aged ⟨nofun, nofun, nofun⟩ self' six (.inr fun payload length => .inl ⟨rfl, ?_⟩)⟩, nofun⟩
      rw [hostConfigTaking_none, after.host]
      rcases at_.inv.header_inside_arguments (fun d four => by cases to_.symm.trans four) header with refused | no
      · exact at_.inv.unbuilt6 to_ bare refused payload
      · exact after.host ▸ after.unbuilt_inside6 to_ self' (foreign no) payload
    · obtain ⟨_, sa, _, reads, args, from_, -, most, sized⟩ := at_.inside_arguments6 after settled to_ header nofun nofun
      refine ⟨⟨_, inHost_refused6 aged (after.taking6 reads (core.num.U128.from_be_bytes sa)) self' six
        (.inr fun payload length => .inr ⟨rfl, ?_⟩)⟩, ?_⟩
      · have built (payload : List UInt8) (fits : payload.length ≤ 65535) :=
          args.built from_ h.addresses4 h.groups4 h.groups6 0#u128 payload fits
        rw [(after.inv.reads6 reads).2.1] at built
        rw [after.host]
        by_cases fits : payload.length ≤ 65535
        · refine .inl ⟨have ⟨_, made, _⟩ := built payload fits; ⟨_, made⟩, fun f made => ?_⟩
          have least := ipv6_built_bytes_ge _ _ _ made
          rw [RfcFormIpReading.ipRequestOf_send, ipSendOf_payload args.bare, show payload.length = rq.payload.val from length] at least
          have := sized.over
          change receives6 h.host st.q < _
          omega
        · refine .inr ⟨by rwa [RfcFormIpReading.ipRequestOf_send, ipSendOf_payload args.bare, gt_iff_lt, ← not_le], ?_⟩
          obtain ⟨_, made, -⟩ := built [] (by simp)
          rw [← sendOf_empty args.bare payload] at made
          exact ⟨_, made⟩
      · rintro _ ⟨⟩
        obtain ⟨rfl, over⟩ := sized.over
        refine ⟨⟨over, ?_⟩, most⟩
        rw [to_]; exact after.inv.receives_floor.2.trans_eq most.symm

/-- **IP refuses a datagram for the host itself**: for its arguments, when the rules have none for it, or for its length, when it
names the most that the host receives, which is no less than the floor of a path. It is one event at the time of the call, and
nothing changes. `settled`: IP's clock is already there when it has a route. -/
theorem CallsAt.refuses_inside (here : CallsAt mem c₀ limits h k s st) (now : U64)
    (settled : st.tried4 ≠ [] ∨ st.tried6 ≠ [] → st.q.aged = st.clock now)
    (header : Ip.header_inside mem s rq = ok (.Never why)) (self : st.ToSelf c₀ (st.clock now) (addrOf rq.destination)) :
    (∃ address, IpNativeRoutedStep c₀ st
      (.inHost (st.clock now) (if (RfcFormIpReading.ipRequestOf rq).ipv6
        then .send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)
        else .send4Refused (st.clock now) 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) address) st) ∧
      ∀ most, why = .TooLarge most → OverMost h.config.mtu.val rq most ∧
        most.val + (if (RfcFormIpReading.ipRequestOf rq).ipv6 then 40 else 20) =
          if (RfcFormIpReading.ipRequestOf rq).ipv6 then receives6 h.host st.q else receives4 h.host st.q := by
  obtain ⟨call, is, clock⟩ := here.clock now
  rw [clock] at settled self ⊢
  have below := here.at_.inv.nowBelowMax
  have forward : s.host.now.val ≤ call.val := is ▸ Nat.le_max_right ..
  exact here.at_.refuses_inside (here.aged.trans_le forward) forward (by rw [Machines.callNow_val] at is; omega)
    (fun routes => UScalar.eq_of_val_eq (here.aged.symm.trans (settled routes))) header self

end IpLayerTop
