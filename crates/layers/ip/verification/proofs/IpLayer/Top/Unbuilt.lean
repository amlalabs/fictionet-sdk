import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Initialization4
import IpLayer.Lemmas.Send.Ipv6BuiltOfWrite
import IpLayer.Lemmas.Host.Arguments6
import IpLayer.Top.HeaderHop4
import IpLayer.Top.NotOwnSource6

/-! # The arguments IP refuses are refused by the rules

Of a send whose arguments IP refuses, the rules have no datagram that the host may send from its addresses. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpEffect IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

private theorem addr4_of {address : fictionet_core.addresses.Address} {a : Std.Array U8 4#usize} (is : address = .V4 a) :
    addr4 (RfcFormIpReading.ipAddrOf address) = (core.num.U32.from_be_bytes a).bv := by
  rw [is, RfcFormIpReading.ipAddrOf, ipWire_eq_wire, ← u32_from_be_bytes_wire, addr4_natBytes]

private theorem addr6_of {address : fictionet_core.addresses.Address} {a : Std.Array U8 16#usize} (is : address = .V6 a) :
    addr6 (RfcFormIpReading.ipAddrOf address) = (core.num.U128.from_be_bytes a).bv := by
  rw [is, RfcFormIpReading.ipAddrOf, ipWire_eq_wire, ← u128_from_be_bytes_wire, addr6_natBytes]

/-- **The rules have no IPv4 datagram** for a send whose arguments IP refuses. -/
theorem RoutedInv.unbuilt4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) {to_ : Std.Array U8 4#usize}
    (four : rq.destination = .V4 to_) (run : Host.header_for mem ip.host rq = ok (.Never .Arguments)) (payload : List UInt8)
    (floorHeld : Bool) : ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq payload) dg floorHeld := by
  rintro ⟨dg, built⟩
  have fields := built.fields
  have dst : dg.header.dst = (core.num.U32.from_be_bytes to_).bv := fields.dst_eq.trans (addr4_of four)
  have src {from_ : Std.Array U8 4#usize} (is : rq.source = .V4 from_) :
      dg.header.src = (core.num.U32.from_be_bytes from_).bv := fields.src_eq.trans (addr4_of is)
  have away {top : U32} (read : core.num.U32.from_be_bytes to_ >>> 24#i32 = ok top) (bad : top = 0#u32 ∨ top = 127#u32) :
      False := by
    have value := top_octet4 read
    have net := built.destination_not_this_network
    have loop := built.destination_not_loopback
    unfold v4IsThisNetwork at net; unfold v4IsLoopback at loop
    rw [dst] at net loop
    rcases bad with rfl | rfl
    · exact net value.symm
    · exact loop value.symm
  have own {from_ : Std.Array U8 4#usize} {top : U32} (is : rq.source = .V4 from_)
      (read : core.num.U32.from_be_bytes from_ >>> 24#i32 = ok top) (named : top ≠ 0#u32)
      (not_ : Host.holds4 mem ip.host (core.num.U32.from_be_bytes from_) = ok false) : False := by
    obtain ⟨view, reads⟩ := IpReads.exists inv.memLaws ip
    have unheld := Library.ok_inj (((inv.admission_reads reads).holds4_run _).symm.trans not_)
    rw [IpAdmissionView.holds4, (inv.reads4 reads).2.1, List.any_eq_false] at unheld
    rcases fields.may_send.2.1 with ⟨own, -⟩ | ⟨-, zero, -⟩
    · have own : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 dg.header.src.toNat) = true := own
      rw [hostOf_local4, src is, List.any_eq_true] at own
      obtain ⟨e, inside, same⟩ := own
      exact unheld e inside (decide_eq_true (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (eq_of_beq same)).symm))
    · rw [src is] at zero
      exact named (UScalar.eq_of_val_eq
        ((top_octet4 read).trans (by rw [show (core.num.U32.from_be_bytes from_).val = 0 from zero]; rfl)))
  have answers {hop answer} (header : Host.header4 mem ip.host rq (core.num.U32.from_be_bytes to_) hop = ok answer) :
      answer ≠ .Never .Arguments := by
    rintro rfl
    obtain ⟨_, _, made⟩ := header4_run mem header
    cases (header_to_effect _ _ _ _ _).mp made
  cases (header_for_effect mem _ _ _).mp run with
  | mixed _ source =>
    have length : (RfcFormIpReading.ipAddrOf rq.source).length = 4 := fields.source_len
    simp [source, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] at length
  | zeroTtl _ _ zero =>
    refine fields.may_send.1 (fields.ttl_eq.trans ?_)
    unfold ttl4 at zero
    rw [inv.cfgEq] at zero
    have none_ : (rq.hop_limit.getD c.hop_limit).val = 0 := by rw [zero]; rfl
    change (rq.hop_limit.map (·.val)).getD c.hop_limit.val = 0
    cases limit : rq.hop_limit <;> rw [limit] at none_ <;> exact none_
  | @unspecifiedRefused _ from_ _ there source _ top zero asked =>
    cases four.symm.trans there
    rcases fields.may_send.2.1 with ⟨-, own⟩ | ⟨starting, none_, all, udp⟩
    · have net := own.1
      unfold v4IsThisNetwork at net
      rw [src source] at net
      exact net (by rw [zero] at top; exact (top_octet4 top).symm)
    · rw [src source] at none_
      unfold v4IsLimitedBroadcast at all
      rw [dst] at all
      rw [fields.protocol_eq] at udp
      have no := Library.ok_inj ((initialization4_eq _ _ _).symm.trans asked)
      have yes : initializing4 rq (core.num.U32.from_be_bytes from_) (core.num.U32.from_be_bytes to_) = true := by
        simp only [initializing4, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨starting, UScalar.eq_of_val_eq (by unfold UDP; exact udp)⟩, UScalar.eq_of_val_eq none_⟩,
          UScalar.eq_of_val_eq (by rw [show (core.num.U32.from_be_bytes to_).val = _ from all]; rfl)⟩
      rw [no] at yes
      cases yes
  | unspecified there _ _ _ _ _ route | held there _ _ _ _ _ route =>
    cases four.symm.trans there
    cases route with
    | badDestination read bad => exact away read bad
    | routed _ _ _ _ _ header => exact answers header rfl
  | anyIp _ source _ top named not_ | unowned _ source _ top named not_ => exact own source top named not_
  | v6 there | v6Refused there => cases four.symm.trans there

/-- **The rules have no IPv6 packet** for a send without options whose arguments IP refuses. -/
theorem RoutedInv.unbuilt6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) {to_ : Std.Array U8 16#usize}
    (six : rq.destination = .V6 to_) (bare : rq.options.len = 0#u8)
    (run : Host.header_for mem ip.host rq = ok (.Never .Arguments)) (payload : List UInt8) :
    ¬ ∃ f, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq payload) f := by
  have none_ : (sendOf rq payload).options = [] := by
    rw [sendOf_bare (by simp [Whole.optionsLength, bare])]
    exact sendOf_none rq
  rintro ⟨f, built⟩
  obtain ⟨packet, off, fields⟩ := built.fields
  have dst : packet.header.dst = (core.num.U128.from_be_bytes to_).bv := fields.dst_eq.trans (addr6_of six)
  have length : (RfcFormIpReading.ipAddrOf rq.source).length = 16 := fields.source_len
  have src {from_ : Std.Array U8 16#usize} (is : rq.source = .V6 from_) :
      packet.header.src = (core.num.U128.from_be_bytes from_).bv := fields.src_eq.trans (addr6_of is)
  have tail := ipv6_encodes_tail_props _ packet f.bytes rq.protocol.val off fields.encodes fields.tail_upper
  have off_network := fields.may_send.fields.loopback_off_network rfl
  obtain ⟨view, reads⟩ := IpReads.exists inv.memLaws ip
  cases (header_for_effect mem _ _ _).mp run with
  | mixed there | zeroTtl there | unspecifiedRefused there | unspecified there | held there | anyIp there
  | unowned there => cases six.symm.trans there
  | v6 _ _ header => cases (header_to_effect _ _ _ _ _).mp header
  | v6Refused there found =>
    cases six.symm.trans there
    cases (hop6_for_effect mem _ _ _ _).mp found with
    | refused route =>
      cases (route6_for_effect mem _ _ _ _).mp route with
      | v4Source source => simp [source, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] at length
      | extension _ extension =>
        rcases extension.resolve_left (· bare) with is | is | is | is | is | is | is | is
        · exact tail.ne_hop_by_hop is
        · exact tail.ne_routing is
        · exact tail.ne_fragment is
        · obtain ⟨_, inside, -⟩ := fields.encodes.fields.router_alert off (by rw [← is]; exact fields.tail_upper)
          rw [(fields.no_options none_).1] at inside
          cases inside
        · exact tail.ne_esp is
        · exact tail.ne_auth is
        · exact tail.ne_no_next is
        · exact tail.ne_destination is
      | badDestination _ _ low top refused =>
        have group (is : (core.num.U128.from_be_bytes to_).val / 2 ^ 120 = 255) : v6IsMulticast packet.header.dst.toNat = true := by
          unfold v6IsMulticast; rw [dst]; exact decide_eq_true is
        rcases (destinationRefused6_iff low top).mp refused with zero | one | ⟨all, narrow | ⟨narrow, off⟩⟩
        · exact fields.may_send.2.2.1 (by rw [dst]; exact zero)
        · exact off_network.2.1 (by rw [dst]; exact one)
        · exact fields.may_send.fields.dest_scope_ok ⟨group all, by unfold v6MulticastScope; rw [dst]; exact narrow⟩
        · have on : c.loopback = true := off_network.2.2 ⟨group all, by unfold v6MulticastScope; rw [dst]; exact narrow⟩
          rw [inv.cfgEq, on] at off
          cases off
      | badSource source _ _ _ _ top refused =>
        rcases (sourceRefused6_iff top).mp refused with one | all
        · exact off_network.1 (by rw [src source]; exact one)
        · have single := fields.may_send.2.1
          unfold v6IsMulticast at single
          rw [src source] at single
          exact of_decide_eq_false single all
      | checked source _ _ _ _ _ _ pick =>
        cases pick with
        | unspecifiedRefused zero asked =>
          rw [initialization6_eq rq rq to_ payload six rfl rfl rfl] at asked
          have starting := fields.unspecified_initializing (by
            change unspecified6 (RfcFormIpReading.ipAddrOf rq.source) = true
            rw [source, RfcFormIpReading.ipAddrOf, ipWire_eq_wire, ← u128_from_be_bytes_wire, zero]; decide)
          rw [starting] at asked
          cases Library.ok_inj asked
        | lookup set _ lookup =>
          cases lookup with
          | later not_ =>
            have unheld := Library.ok_inj (((inv.admission_reads reads).holds6_run _).symm.trans not_)
            rw [IpAdmissionView.holds6, (inv.reads6 reads).2.1] at unheld
            exact not_built6_of_not_held source set (by simpa [beq_eq_decide] using unheld) payload ⟨f, built⟩

end IpLayerTop
