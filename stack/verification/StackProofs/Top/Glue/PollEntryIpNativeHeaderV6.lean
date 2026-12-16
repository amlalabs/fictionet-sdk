import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV4

/-! Full native `68..65535` IPv6 `header` / `wrap` / `headerRefusal` / `Later` /
`Never` specification and unconditional `Host.header_for` totality on
`IpNativeEvolvedInv`:
1. `ipNativeEvolvedInv_header_v6_both`: exact `IpNativeHeaderPost` for arbitrary
   live static routes `r4`/`r6` under `Last6Fresh r6 s`, plus exact
   `IpNativeHeaderRfcPost` (`Whole.Step` events `.send6`, `.send6Unsent`,
   `.send6Refused`) when `r6 = []` across the full `68..65535` link MTU range;
2. `ipNativeEvolvedInv_header_totality`: unconditional `Host.header_for`
   totality across all `68..65535` and arbitrary `r4`/`r6` (zero `Last6Fresh`
   or `aged` precondition). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderV6

variable {R MB : Usize}

/-- Combined native `68..65535` IPv6 `header` specification on `IpNativeEvolvedInv`:
produces `IpNativeHeaderPost` for arbitrary live static routes `r4`/`r6` under
`Last6Fresh r6 s`, plus `IpNativeHeaderRfcPost` (`Whole.Step` events) whenever
`r6 = []`. -/
theorem ipNativeEvolvedInv_header_v6_both
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hFresh : Last6Fresh r6 s) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V6 da) :
    ∃ o, IpNativeHeaderPost c e4 e6 r4 r6 g4 g6 s q rq o ∧
      (r6 = [] → IpNativeHeaderRfcPost c e4 e6 r4 r6 g4 g6 s q rq o) := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  obtain ⟨hmtu_lo, _⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hcfg := hinv.cfgEq
  set dst128 := core.num.U128.from_be_bytes da
  have hv6_send (pay : List UInt8) : (sendOf rq pay).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
  let boot6 : Bool := Initialization6Send (sendOf rq [])
  have hinit6 : ∀ r : IpSend U32 Unit,
      r.initializing = rq.initializing → r.protocol = rq.protocol → r.hop_limit = rq.hop_limit →
      initialization6 r dst128 = ok boot6 :=
    fun r a b c => initialization6_eq rq r da [] hdst_eq a b c
  let most6 : U32 := s.host.payload_max.2
  have hmost6_val : most6.val = min ((q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 := hinv.pmax.payload6
  have refusedBy : ∀ e, Host.route6_for (ipMem R MB) s.host rq dst128 = ok (.Err e) →
      Host.header_for (ipMem R MB) s.host rq = ok e := fun e route =>
    (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
      (.v6Refused hdst_eq ((IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.refused route)))
  have mkArg6 : ∀ (hhf : Host.header_for (ipMem R MB) s.host rq = ok (.Never .Arguments))
      (hbad : ∀ pay : List UInt8, pay.length = rq.payload.val →
        ¬ ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq pay) fr),
      ∃ o, IpNativeHeaderPost c e4 e6 r4 r6 g4 g6 s q rq o ∧
        (r6 = [] → IpNativeHeaderRfcPost c e4 e6 r4 r6 g4 g6 s q rq o) := fun hhf hbad =>
    ⟨.Never .Arguments,
      { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
        now := fun _ h => (nomatch h), later := fun h => nomatch h
        never := fun f hf => by
          injection hf with hf; subst hf
          simp only [ConfiguredHeaderRefusal, hdst_eq]; exact Or.inl ⟨trivial, hbad⟩ },
      fun _ =>
      { header_eq := hhf, now := fun _ h => (nomatch h), later := fun h => nomatch h
        never := fun f hf _ => by
          injection hf with hf; subst hf
          exact ⟨.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments,
            ⟨fun pay hpay => ⟨hv6_send pay, (fun h => by cases h),
                Or.inr ⟨rfl, Or.inl ⟨rfl, hbad pay hpay⟩⟩,
                (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)), (fun _ _ _ hf => by cases hf)⟩, rfl⟩,
            by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩ }⟩
  cases hsrc_eq : rq.source with
  | V4 sa =>
    exact mkArg6 (refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr (.v4Source hsrc_eq)))
      (fun _ _ ⟨_, hb⟩ => by
        have hlen : (addrOf rq.source).length = 16 := hb.2.1
        rw [hsrc_eq] at hlen; change (wire sa.val).length = 16 at hlen
        rw [wire_length] at hlen; have : sa.val.length = 4 := by simp
        omega)
  | V6 sa =>
    set src128 := core.num.U128.from_be_bytes sa
    by_cases hbadp : rq.protocol.val = 0 ∨ rq.protocol.val = 43 ∨ rq.protocol.val = 44 ∨
        rq.protocol.val = 46 ∨ rq.protocol.val = 50 ∨ rq.protocol.val = 51 ∨
        rq.protocol.val = 59 ∨ rq.protocol.val = 60
    · exact mkArg6 (refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr (.extension hsrc_eq hbadp)))
        (fun _ _ ⟨fr, hb⟩ => by
          obtain ⟨pk, off, hbf6⟩ := hb.fields
          have henc := hbf6.encodes; have htail := hbf6.tail_upper; have hexts := hbf6.no_options
          rcases hbadp with e | e | e | e | e | e | e | e
          · have := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_hop_by_hop; simp_all
          · have := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_routing; simp_all
          · have := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_fragment; simp_all
          · obtain ⟨ext, hext, _⟩ := henc.fields.router_alert off (by simpa [e, sendOf, RfcFormIpReading.ipSendOf] using htail)
            rw [(hexts rfl).1] at hext; cases hext
          · have := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_esp; simp_all
          · have := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_auth; simp_all
          · have := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_no_next; simp_all
          · have := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_destination; simp_all)
    · have plain : ¬ IpEffect.extensionProtocol6 rq.protocol := hbadp
      push Not at hbadp
      obtain ⟨hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60⟩ := hbadp
      obtain ⟨d112, hd112, hd112v⟩ := ok_of_spec (show dst128 >>> 112#i32 ⦃ r => r.val = dst128.val / 2 ^ 112 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨d120, hd120, hd120v⟩ := ok_of_spec (show dst128 >>> 120#i32 ⦃ r => r.val = dst128.val / 2 ^ 120 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨s120, hs120, hs120v⟩ := ok_of_spec (show src128 >>> 120#i32 ⦃ r => r.val = src128.val / 2 ^ 120 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      let scope : U8 := UScalar.cast .U8 d112 &&& 15#u8
      have hscope_val : scope.val = (dst128.val / 2 ^ 112) % 16 := by
        simp only [scope, UScalar.val_and, UScalar.cast_val_eq, hd112v]
        have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
        rw [h15, Nat.and_two_pow_sub_one_eq_mod]; change (dst128.val / 2 ^ 112 % 256) % 16 = _; omega
      have hd_bad_iff : ((dst128 = 0#u128 || dst128 = 1#u128) || (d120 = 255#u128 && scope = 0#u8)) = true ↔
          (dst128.val = 0 ∨ dst128.val = 1 ∨ (dst128.val / 2 ^ 120 = 255 ∧ (dst128.val / 2 ^ 112) % 16 = 0)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h | h) | ⟨h1, h2⟩)
          · exact Or.inl (by rw [h]; rfl)
          · exact Or.inr (Or.inl (by rw [h]; rfl))
          · exact Or.inr (Or.inr ⟨by rw [← hd120v, h1]; rfl, by rw [← hscope_val, h2]; rfl⟩)
        · rintro (h | h | ⟨h1, h2⟩)
          · exact Or.inl (Or.inl (UScalar.eq_of_val_eq h))
          · exact Or.inl (Or.inr (UScalar.eq_of_val_eq h))
          · exact Or.inr ⟨UScalar.eq_of_val_eq (by rw [hd120v, h1]; rfl), UScalar.eq_of_val_eq (by rw [hscope_val, h2]; rfl)⟩
      by_cases hdbad : dst128.val = 0 ∨ dst128.val = 1 ∨
          (dst128.val / 2 ^ 120 = 255 ∧ (dst128.val / 2 ^ 112) % 16 = 0)
      · exact mkArg6 (refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr
            (.badDestination hsrc_eq plain hd112 hd120 (hd_bad_iff.mpr hdbad))))
          (fun _ _ ⟨_, hb⟩ => by
            obtain ⟨pk, _, hbf6⟩ := hb.fields
            have hd_nat : pk.header.dst.toNat = dst128.val := by
              have h1 : pk.header.dst = addr6 (wire da.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hbf6.dst_eq
              rw [← u128_from_be_bytes_wire da, addr6_natBytes] at h1; exact congrArg BitVec.toNat h1
            rcases hdbad with e | e | ⟨h1, h2⟩
            · exact hbf6.may_send.2.2.1 (by rw [hd_nat, e]; rfl)
            · exact (hbf6.may_send.fields.loopback_off_network rfl).2 (by rw [hd_nat, e]; rfl)
            · exact hbf6.may_send.fields.dest_scope_ok
                ⟨by unfold v6IsMulticast; rw [hd_nat]; exact decide_eq_true h1,
                 by unfold v6MulticastScope; rw [hd_nat]; exact h2⟩)
      · have hd_ok : ¬ IpEffect.destinationRefused6 dst128 d112 d120 := fun h => hdbad (hd_bad_iff.mp h)
        push Not at hdbad; obtain ⟨hd0, hd1, hdmc⟩ := hdbad
        have hs_bad_iff : (src128 = 1#u128 || s120 = 255#u128) = true ↔
            (src128.val = 1 ∨ src128.val / 2 ^ 120 = 255) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (h | h)
            · exact Or.inl (by rw [h]; rfl)
            · exact Or.inr (by rw [← hs120v, h]; rfl)
          · rintro (h | h)
            · exact Or.inl (UScalar.eq_of_val_eq h)
            · exact Or.inr (UScalar.eq_of_val_eq (by rw [hs120v, h]; rfl))
        by_cases hsbad : src128.val = 1 ∨ src128.val / 2 ^ 120 = 255
        · exact mkArg6 (refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr
              (.badSource hsrc_eq plain hd112 hd120 hd_ok hs120 (hs_bad_iff.mpr hsbad))))
            (fun _ _ ⟨_, hb⟩ => by
              obtain ⟨pk, _, hbf6⟩ := hb.fields
              have hs_nat : pk.header.src.toNat = src128.val := by
                have h1 : pk.header.src = addr6 (wire sa.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hbf6.src_eq
                rw [← u128_from_be_bytes_wire sa, addr6_natBytes] at h1; exact congrArg BitVec.toNat h1
              rcases hsbad with e | e
              · exact (hbf6.may_send.fields.loopback_off_network rfl).1 (by rw [hs_nat, e]; rfl)
              · have hnm := hbf6.may_send.2.1; unfold v6IsMulticast at hnm; rw [hs_nat, e] at hnm; cases hnm)
        · have hs_fine : ¬ IpEffect.sourceRefused6 src128 s120 := fun h => hsbad (hs_bad_iff.mp h)
          have checked : ∀ r, IpEffect.Pick6 (ipMem R MB) s.host rq src128 dst128 r →
              Host.route6_for (ipMem R MB) s.host rq dst128 = ok r := fun r pick =>
            (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr
              (.checked hsrc_eq plain hd112 hd120 hd_ok hs120 hs_fine pick)
          push Not at hsbad; obtain ⟨hs1, hsmc⟩ := hsbad
          by_cases hs0_noinit : src128 = 0#u128 ∧ boot6 = false
          · exact mkArg6 (refusedBy _ (checked _ (.unspecifiedRefused hs0_noinit.1
                (by rw [hinit6 rq rfl rfl rfl, hs0_noinit.2]))))
              (fun _ _ ⟨_, hb⟩ => by
                obtain ⟨_, _, hbf6⟩ := hb.fields
                have hun : unspecified6 (wire sa.val) = true := by
                  rw [← u128_from_be_bytes_wire sa, show core.num.U128.from_be_bytes sa = 0#u128 from hs0_noinit.1]
                  decide
                have := hbf6.unspecified_initializing
                  (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, hun])
                rw [init6_payload rq _ []] at this
                have hf : boot6 = false := hs0_noinit.2; simp only [boot6] at hf; rw [hf] at this; cases this)
          · by_cases hsrc_later : src128 ≠ 0#u128 ∧ e6.any (fun e => e.address == src128) = false
            · obtain ⟨hsne0, hnotheld⟩ := hsrc_later
              obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec (ipMem R MB) s.host s6 hs6 hs6le src128)
              have hb_false : b = false := by
                rw [hs6eq] at hbv; rw [hbv]
                have heq : (e6.any fun c => decide (c.address = src128)) = (e6.any fun e => e.address == src128) :=
                  List.any_congr rfl fun e => by by_cases h : e.address = src128 <;> simp [h]
                rw [heq]; exact hnotheld
              have hcache : IpEffect.cachedHop6 s.host.last6 src128 dst128 = none := by
                rcases hlast6_eq : s.host.last6 with ⟨lsrc, ldst, lhop⟩
                cases lhop with
                | none => simp only [IpEffect.cachedHop6]
                | some nh0 =>
                  simp only [IpEffect.cachedHop6]; split
                  · next hhit =>
                    obtain ⟨rfl, _⟩ := hhit
                    have hhh : e6.any (fun e => e.address == src128) = true := by
                      simpa [beq_iff_eq] using (hinv.routeCache.last6_valid src128 ldst nh0 hlast6_eq).1
                    rw [hnotheld] at hhh; cases hhh
                  · rfl
              have hhf := refusedBy _ (checked _ (.lookup hsne0 hcache (.later (by rw [hb, hb_false])
                (IpLayerAnyIpOff.any_ip_ours6_off (ipMem R MB) s.host src128 (by rw [hcfg]; exact hinv.anyIpOff)))))
              exact ⟨.Later,
                { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                  now := fun _ h => nomatch h
                  later := fun _ => ipNativeEvolvedInv_header_later_clause hinv hhf
                  never := fun _ h => nomatch h },
                fun _ =>
                { header_eq := hhf, now := fun _ h => nomatch h
                  later := fun _ => ipNativeEvolvedInv_header_later_clause hinv hhf
                  never := fun _ h => nomatch h }⟩
            · have hs_ok : (src128.val = 0 ∧ boot6 = true) ∨
                  (src128.val ≠ 0 ∧ e6.any (fun e => e.address == src128) = true) := by
                by_cases hz : src128 = 0#u128
                · left
                  have hinit : boot6 = true := by cases h : boot6; exact absurd ⟨hz, h⟩ hs0_noinit; rfl
                  exact ⟨by rw [hz]; rfl, hinit⟩
                · right
                  have hh : e6.any (fun e => e.address == src128) = true := by
                    cases h : e6.any (fun e => e.address == src128); exact absurd ⟨hz, h⟩ hsrc_later; rfl
                  exact ⟨fun e => hz (UScalar.eq_of_val_eq e), hh⟩
              obtain ⟨hopOpt, hConfHop, hnh6_at⟩ := hinv.next_hop6_lookup dst128 s.host.now
              have hnh6 : Host.next_hop6 (ipMem R MB) s.host dst128 =
                  ok (hopOpt.map fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) := hnh6_at
              have hroute6 : ∃ hopRes : Option U128,
                  ConfiguredHop6 c e6 r6 s.host.now dst128 hopRes ∧
                  Host.route6_for (ipMem R MB) s.host rq dst128 =
                    ok (.Ok (hopRes.map fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
                rcases hs_ok with ⟨hz, hinit⟩ | ⟨hnz, hheld⟩
                · exact ⟨hopOpt, hConfHop, checked _ (.unspecified (UScalar.eq_of_val_eq hz)
                    (by rw [hinit6 rq rfl rfl rfl, hinit]) hnh6)⟩
                · have hne : src128 ≠ 0#u128 := fun e => hnz (by rw [e]; rfl)
                  obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec (ipMem R MB) s.host s6 hs6 hs6le src128)
                  have hb_true : b = true := by
                    rw [hs6eq] at hbv; rw [hbv]
                    have heq : (e6.any fun c => decide (c.address = src128)) = (e6.any fun e => e.address == src128) :=
                      List.any_congr rfl fun e => by by_cases h : e.address = src128 <;> simp [h]
                    rw [heq]; exact hheld
                  have holds : Host.holds6 (ipMem R MB) s.host src128 = ok true := by rw [hb, hb_true]
                  rcases hlast6_eq : s.host.last6 with ⟨lsrc, ldst, lhop⟩
                  cases lhop with
                  | none =>
                    exact ⟨hopOpt, hConfHop, checked _ (.lookup hne (by simp only [IpEffect.cachedHop6, hlast6_eq]) (.held holds hnh6))⟩
                  | some nh0 =>
                    by_cases hhit : lsrc = src128 ∧ ldst = dst128
                    · obtain ⟨rfl, rfl⟩ := hhit
                      have hConfCached := (hinv.routeCache.last6_hop_at_now hinv.routes6Take hFresh hlast6_eq).2
                      exact ⟨some nh0, hConfCached, checked _ (.cached hne
                        (by simp only [IpEffect.cachedHop6, hlast6_eq, and_self, ↓reduceIte]) (addrOf_v6 nh0).1)⟩
                    · exact ⟨hopOpt, hConfHop, checked _ (.lookup hne
                        (by simp only [IpEffect.cachedHop6, hlast6_eq, hhit, ↓reduceIte]) (.held holds hnh6))⟩
              obtain ⟨hopRes, hConfRes, hhop6_ok⟩ := hroute6
              obtain ⟨r6cap, hr6cap, hr6capv⟩ :=
                hinv.payload_max6_at s.host.now (fun _ => aged) dst128 (wire sa.val) rq.tos.val
              have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
                  ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
                simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                  RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
              cases hopRes with
              | none =>
                have hhf : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute) :=
                  (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.v6 hdst_eq
                    ((IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.noHop hhop6_ok hr6cap))
                    ((IpEffect.header_to_effect _ _ _ _ _).mpr .noRoute))
                refine ⟨.Never .NoRoute,
                  { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                    now := fun _ h => (nomatch h), later := fun h => nomatch h
                    never := fun f hf => by
                      injection hf with hf; subst hf
                      simp only [ConfiguredHeaderRefusal, hdst_eq]
                      exact Or.inr (Or.inl ⟨trivial, hConfRes⟩) },
                  fun hr6nil =>
                  { header_eq := hhf, now := fun _ h => (nomatch h), later := fun h => nomatch h
                    never := fun f hf _ => by
                      injection hf with hf; subst hf
                      have hfh6 := ConfiguredPaths.firstHop6_of c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                        (wire sa.val) dst128 rq.tos.val
                      have hnone : hop6Of c.gateway6 e6 dst128 = none := by
                        rw [hr6nil, configuredHop6_empty] at hConfRes; exact hConfRes.symm
                      rw [hnone] at hfh6
                      have hno (pay : List UInt8) : ¬ ∃ nh, FirstHop (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths
                          (sendKey (sendOf rq pay)) nh := by
                        rintro ⟨nh, hfh⟩
                        rw [hkey, Whole.firstHop_cfg6] at hfh
                        exact hfh6 ⟨nh, hfh⟩
                      exact ⟨.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute,
                        ⟨fun pay _ => ⟨hv6_send pay, (fun h => by cases h),
                            Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, hno pay⟩)⟩,
                            (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), (fun _ _ _ hf => by cases hf)⟩, rfl⟩,
                        by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩ }⟩
              | some nh =>
                have hr6_le : r6cap.val ≤ most6.val := payloadWithinLinkCap hmost6_val hr6capv
                by_cases hbig : rq.payload > r6cap
                · have hgt : r6cap.val < rq.payload.val := hbig
                  have hhf : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge r6cap)) :=
                    (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.v6Refused hdst_eq
                      ((IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.tooLarge hhop6_ok hr6cap hbig)))
                  refine ⟨.Never (.TooLarge r6cap),
                    { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                      now := fun _ h => (nomatch h), later := fun h => nomatch h
                      never := fun f hf => by
                        injection hf with hf; subst hf
                        simp only [ConfiguredHeaderRefusal, hdst_eq]
                        exact Or.inr (Or.inr ⟨r6cap, rfl, hgt, sa, nh, hsrc_eq, hConfRes, hr6capv⟩) },
                    fun hr6nil =>
                    { header_eq := hhf, now := fun _ h => (nomatch h), later := fun h => nomatch h
                      never := fun f hf _ => by
                        injection hf with hf; subst hf
                        have hfh6 := ConfiguredPaths.firstHop6_of c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                          (wire sa.val) dst128 rq.tos.val
                        have hsome : hop6Of c.gateway6 e6 dst128 = some nh := by
                          rw [hr6nil, configuredHop6_empty] at hConfRes; exact hConfRes.symm
                        rw [hsome] at hfh6
                        have hfh_key (pay : List UInt8) : FirstHop (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths
                            (sendKey (sendOf rq pay)) (natBytes 16 nh.val) := by
                          rw [hkey, Whole.firstHop_cfg6]; exact hfh6.1
                        have hbuilt_disj (pay : List UInt8) (hpay : pay.length = rq.payload.val) :
                            ((∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq pay) fr) ∧
                              ∀ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq pay) fr →
                                min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
                                  (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (sendKey (sendOf rq pay))) < fr.bytes.length) ∨
                            ((sendOf rq pay).payload.length > 65535 ∧
                              ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) { sendOf rq pay with payload := [] } fr) := by
                          by_cases h65 : rq.payload.val ≤ 65535
                          · left
                            have hbuf_max : 40 + pay.length ≤ Usize.max := by
                              rw [hpay]; have h65u : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
                              change 65575 ≤ Usize.max at h65u; omega
                            let buf := mkBuf 40 pay hbuf_max
                            obtain ⟨_, hwb⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
                              (by rw [mkBuf_length, hpay]; omega) (by rw [mkBuf_length, hpay]; omega)
                              hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                            have hbuilt_buf := hwb.built
                            rw [show wire (buf.val.drop 40) = pay by rw [wire_drop]; exact mkBuf_drop 40 _ _] at hbuilt_buf
                            refine ⟨⟨_, hbuilt_buf⟩, fun fr hbf => ?_⟩
                            have hge := ipv6_built_bytes_ge _ _ _ hbf
                            have hplen : (sendOf rq pay).payload.length = rq.payload.val := hpay
                            rw [hplen] at hge; rw [hkey]; omega
                          · right
                            refine ⟨by change pay.length > 65535; rw [hpay]; omega, ?_⟩
                            have hbuf_max : 40 + ([] : List UInt8).length ≤ Usize.max := by
                              have h40u : (40#usize : Usize).val ≤ Usize.max := by scalar_tac
                              change 40 ≤ Usize.max at h40u; simpa using h40u
                            let buf := mkBuf 40 [] hbuf_max
                            obtain ⟨_, hwb⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
                              (by rw [mkBuf_length]; simp) (by rw [mkBuf_length]; simp)
                              hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                            have hbuilt_buf := hwb.built
                            rw [show wire (buf.val.drop 40) = [] by rw [wire_drop]; exact mkBuf_drop 40 [] hbuf_max] at hbuilt_buf
                            exact ⟨_, hbuilt_buf⟩
                        exact ⟨.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge,
                          ⟨fun pay hpay => ⟨hv6_send pay, (fun h => by cases h),
                              Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hbuilt_disj pay hpay,
                                ⟨natBytes 16 nh.val, hfh_key pay⟩⟩))⟩,
                              (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
                              (fun _ _ _ hf => by cases hf)⟩, rfl⟩,
                          by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩ }⟩
                · have hbig' : ¬ rq.payload > most6 := fun h => by
                    have : ¬ r6cap.val < rq.payload.val := hbig; have : most6.val < rq.payload.val := h; omega
                  have found : Host.hop6_for (ipMem R MB) s.host rq dst128 =
                      ok (.Ok (some (.V6 (core.num.U128.to_be_bytes nh)))) :=
                    (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.fits hhop6_ok hr6cap hbig)
                  have hle_pay : rq.payload.val ≤ 65535 := by
                    have : rq.payload.val ≤ most6.val := by scalar_tac
                    omega
                  have hhdr6 : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
                  obtain ⟨hlu, hluv⟩ := length_u32_ok 40#usize (by scalar_tac)
                  obtain ⟨bytes6, hadd, hbytes6_val⟩ := ok_of_spec
                    (show (UScalar.cast .U32 40#usize : U32) + rq.payload ⦃ x => x.val = 40 + rq.payload.val ⦄ by
                      step as ⟨x, hx⟩; rw [hx, hluv]; rfl)
                  let hd : layer.Header (Frame U32) :=
                    ⟨40#usize, ⟨.V6 (core.num.U128.to_be_bytes nh), bytes6, rq.tos⟩, 0#usize⟩
                  have hheader : header_to rq v6.HEADER s.host.payload_max.2
                      (some (.V6 (core.num.U128.to_be_bytes nh))) = ok (.Now hd) := by
                    rw [hhdr6]; exact (IpEffect.header_to_effect _ _ _ _ _).mpr (.now hbig' hlu hadd)
                  have hhf : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd) :=
                    (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.v6 hdst_eq found hheader)
                  have hfit : rq.payload.val + 40 ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
                      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                        ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩) := by
                    have : ¬ r6cap.val < rq.payload.val := hbig; omega
                  refine ⟨.Now hd, ?_, ?_⟩
                  · exact {
                      header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                      now := fun hd' heq => by
                        injection heq with heq; subst heq
                        refine ⟨by simp [hd]; omega, by simp [hd, RfcFormIpReading.ipMaxPacketLen],
                          rfl, by simp [hd, hbytes6_val], rfl,
                          by simpa only [hdst_eq] using ⟨sa, nh, hsrc_eq, rfl, rfl, hConfRes⟩, ?_,
                          configured_headerRefusal_ok s hd.len⟩
                        intro now out hMono6 hout_len
                        have hMono6' : r6 ≠ [] → s.host.now.val ≤ Machines.callTime now := by
                          simpa only [hdst_eq] using hMono6
                        have hout_val : out.length = 40 + rq.payload.val := by simpa [hd] using hout_len
                        obtain ⟨out', hwb⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh out hsrc_eq hdst_eq
                          (by omega) (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1
                          (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                        obtain ⟨host_new, hwrap, hnow_new, hicmp_n, hfresh_new, hinv_new⟩ :=
                          ipNativeEvolvedInv_wrap6_exact hinv hMono6' hsrc_eq hdst_eq hwb.write_eq
                        let q' : Whole.State :=
                          { q with sent6 := q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))] }
                        have hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' :=
                          { hinv_new with pmax := hinv_new.pmax.frame rfl rfl rfl }
                        refine ⟨{ s with host := host_new }, out', q', hwrap, hwb.length_eq, hwb.drop_eq,
                          hnow_new, by simp [hicmp_n], rfl, rfl, rfl, ?_, hinv'⟩
                        have hnh_eq : addrOf hd.requested.next_hop = natBytes 16 nh.val := by
                          simp [hd, addrOf, u128_to_be_bytes_wire]
                        simpa only [hdst_eq, hnh_eq] using
                          ⟨sa, hsrc_eq, hwb.built, by
                            rw [hwb.length_eq, hout_val]
                            change 40 + rq.payload.val ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
                              (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                                ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩)
                            omega, hfresh_new, rfl⟩
                      later := fun h => (nomatch h), never := fun _ h => nomatch h }
                  · intro hr6nil
                    have hsome : hop6Of c.gateway6 e6 dst128 = some nh := by
                      rw [hr6nil, configuredHop6_empty] at hConfRes; exact hConfRes.symm
                    have hfh6 := ConfiguredPaths.firstHop6_of c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                      (wire sa.val) dst128 rq.tos.val
                    rw [hsome] at hfh6
                    obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh6
                    have hnh_eq : addrOf hd.requested.next_hop = natBytes 16 nh.val := by
                      simp [hd, addrOf, u128_to_be_bytes_wire]
                    exact {
                      header_eq := hhf
                      now := fun hd' heq => by
                        injection heq with heq; subst heq
                        refine ⟨by simp [hd]; omega, rfl, by simp [hd, hbytes6_val], ?_, ?_⟩
                        · intro now t out hclock hout_len
                          have hout_val : out.length = 40 + rq.payload.val := by simpa [hd, hbytes6_val] using hout_len
                          obtain ⟨out', hwb⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh out hsrc_eq hdst_eq
                            (by omega) (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1
                            (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                          obtain ⟨host_new, hwrap, hnow_new, _, _, hinv_new⟩ :=
                            ipNativeEvolvedInv_wrap6_exact hinv (fun hne => absurd hr6nil hne) hsrc_eq hdst_eq hwb.write_eq
                          let fr : StackBoundary.Frame :=
                            ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
                          have hfr_eq : fr = ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
                            simp [fr, hd, addrOf, u128_to_be_bytes_wire]
                          have hkey_eq : (⟨true, source6 fr.bytes, destination6 fr.bytes, trafficClass6 fr.bytes⟩ : PathKey) =
                              ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
                            simp [fr, hwb.source_eq, hwb.destination_eq, hwb.traffic_class_eq, dst128, ← u128_from_be_bytes_wire]
                          have hfr_len : fr.bytes.length = out.length := by
                            simp only [fr, wire_length]; exact hwb.length_eq
                          have hhands : HandsLink6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths t fr paths' := by
                            refine ⟨?_, ?_, ?_, ?_, ?_⟩
                            · rw [hkey_eq, hfr_eq, Whole.firstHop_cfg6]; exact hfh_nh
                            · rw [hkey_eq, hfr_eq]; exact hcache'
                            · left; rw [hkey_eq, hfr_len, hout_val]; omega
                            · rw [hfr_len, hout_val]; omega
                            · simp [fr, hd, hwb.traffic_class_eq]
                          have hnofrag : chainHasFragment (v6NextHeader fr.bytes) (v6Payload fr.bytes) = false := by
                            simp only [fr, hwb.next_header_eq]
                            exact chainHasFragment_nonext _ _ hp0 hp43 hp44 hp51 hp60
                          let q' : Whole.State :=
                            { q with paths := paths', sent6 := q.sent6 ++ [(source6 fr.bytes, destination6 fr.bytes)] }
                          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                              (.send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent) q' :=
                            Whole.StepSend6Facts.step (paths := paths') (sent6Frag' := q.sent6Frag)
                              { ipv6 := hv6_send _, not_local_refused := fun h => by cases h
                                result_up := Or.inl ⟨by simp, rfl⟩
                                df_honored := fun _ _ => Or.inl ⟨rfl, by simp, fun x hx => by simp at hx; subst hx; exact hnofrag⟩
                                nd_no_fragment := fun _ _ x hx => by simp at hx; subst hx; exact hnofrag
                                frames_sent := Or.inr (Or.inl ⟨fr, rfl, by rw [hfr_eq]; exact hwb.built, hhands, rfl⟩)
                                state_eq := rfl }
                          have hredir_eq : redirOf host_new = redirOf s.host := by
                            have hr6z : s.host.routes6_len = 0#usize := hinv.routes6_empty_iff.mpr hr6nil
                            change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
                              (ipMem R MB) s now rq out = _ at hwrap
                            unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at hwrap
                            rw [call_time_eq, bind_ok] at hwrap
                            obtain ⟨eff', _, hwrap⟩ := Library.bind_ok_inv hwrap
                            simp only [hsrc_eq, hdst_eq, hr6z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                              bind_ok] at hwrap
                            obtain ⟨⟨_, _⟩, _, hwrap⟩ := Library.bind_ok_inv hwrap
                            obtain ⟨⟨h2, _⟩, hw6, hok⟩ := Library.bind_ok_inv hwrap
                            cases (Prod.mk.inj (Library.ok_inj hok)).1
                            unfold wrap6 at hw6
                            have hng : ¬ ((0#usize : Usize) > 0#usize) := by scalar_tac
                            simp only [lift, bind_ok, hng, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hw6
                            obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6
                            obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6
                            cases (Prod.mk.inj (Library.ok_inj hw6)).1; rfl
                          have hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' :=
                            { hinv_new with
                              pmax := hinv_new.pmax.frame rfl rfl rfl
                              paths := by rw [hredir_eq]; exact hpaths'
                              pmtu := hinv_new.pmtu.withPaths hcache'.2.2.1 }
                          exact ⟨{ s with host := host_new }, out',
                            .send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent, q',
                            hwrap, hwb.length_eq, hwb.drop_eq, hstep, by simp [Whole.Ev.Reconfig],
                            rfl, rfl, rfl, rfl, rfl, hnow_new.trans hclock.symm, rfl, rfl, hinv'⟩
                        · intro t why
                          refine ⟨.send6Unsent t (RfcFormIpReading.ipRequestOf rq)
                              (sendRefusalOf why) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
                            ⟨fun pay hpay => ?_, rfl⟩, by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩
                          have hpay : pay.length = rq.payload.val := hpay
                          dsimp only; rw [RfcFormIpReading.ipRequestOf_send]
                          have hbuf_max : 40 + pay.length ≤ Usize.max := by
                            rw [hpay]; have h65u : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
                            change 65575 ≤ Usize.max at h65u; omega
                          let buf := mkBuf 40 pay hbuf_max
                          obtain ⟨out', hwb⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
                            (by rw [mkBuf_length, hpay]; omega) (by rw [mkBuf_length, hpay]; omega)
                            hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                          have hbuilt_buf := hwb.built
                          rw [show wire (buf.val.drop 40) = pay by rw [wire_drop]; exact mkBuf_drop 40 _ _] at hbuilt_buf
                          exact ⟨hv6_send pay, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
                            fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
                            by rw [hnh_eq, hkey]; exact hfh_nh,
                            ⟨_, hbuilt_buf, by
                              rw [wire_length, show out'.val.length = out'.length from rfl, hwb.length_eq,
                                mkBuf_length, hpay]; simp [hd, hbytes6_val], rfl⟩⟩
                      later := fun h => (nomatch h), never := fun _ h => nomatch h }

/-- Full native `68..65535` IPv6 `header` / `wrap` / `headerRefusal` / `Later` /
`Never` specification on `IpNativeEvolvedInv` with arbitrary live static routes
`r4`/`r6` under `Last6Fresh r6 s`. -/
theorem ipNativeEvolvedInv_header_v6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hFresh : Last6Fresh r6 s) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V6 da) :
    ∃ o, IpNativeHeaderPost c e4 e6 r4 r6 g4 g6 s q rq o :=
  let ⟨o, hp, _⟩ := ipNativeEvolvedInv_header_v6_both hinv hFresh aged hdst_eq
  ⟨o, hp⟩

/-- Full native `68..65535` IPv6 `Whole.Step` header specification on
`IpNativeEvolvedInv` when `r6 = []` (zero `Last6Fresh` premise). -/
theorem ipNativeEvolvedInv_header_v6_rfc
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 [] g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V6 da) :
    ∃ o, IpNativeHeaderRfcPost c e4 e6 r4 [] g4 g6 s q rq o :=
  let ⟨o, _, hr⟩ := ipNativeEvolvedInv_header_v6_both hinv (fun h => absurd rfl h) aged hdst_eq
  ⟨o, hr rfl⟩

private theorem header_v6_total_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V6 da) :
    ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o := by
  obtain ⟨s6, hs6, hs6le, _⟩ := hinv.addr6
  set dst128 := core.num.U128.from_be_bytes da
  have refusedBy : ∀ e, Host.route6_for (ipMem R MB) s.host rq dst128 = ok (.Err e) →
      ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o := fun e route =>
    ⟨e, (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
      (.v6Refused hdst_eq ((IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.refused route)))⟩
  cases hsrc_eq : rq.source with
  | V4 _ => exact refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr (.v4Source hsrc_eq))
  | V6 sa =>
    set src128 := core.num.U128.from_be_bytes sa
    by_cases hbadp : IpEffect.extensionProtocol6 rq.protocol
    · exact refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr (.extension hsrc_eq hbadp))
    · obtain ⟨d112, hd112, _⟩ := ok_of_spec (show dst128 >>> 112#i32 ⦃ r => r.val = dst128.val / 2 ^ 112 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨d120, hd120, _⟩ := ok_of_spec (show dst128 >>> 120#i32 ⦃ r => r.val = dst128.val / 2 ^ 120 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      by_cases hdbad : IpEffect.destinationRefused6 dst128 d112 d120
      · exact refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr
          (.badDestination hsrc_eq hbadp hd112 hd120 hdbad))
      · obtain ⟨s120, hs120, _⟩ := ok_of_spec (show src128 >>> 120#i32 ⦃ r => r.val = src128.val / 2 ^ 120 ⦄ by
          step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
        by_cases hsbad : IpEffect.sourceRefused6 src128 s120
        · exact refusedBy _ ((IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr
            (.badSource hsrc_eq hbadp hd112 hd120 hdbad hs120 hsbad))
        · have checked : ∀ r, IpEffect.Pick6 (ipMem R MB) s.host rq src128 dst128 r →
              Host.route6_for (ipMem R MB) s.host rq dst128 = ok r := fun r pick =>
            (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mpr
              (.checked hsrc_eq hbadp hd112 hd120 hdbad hs120 hsbad pick)
          have hfinish : ∀ hopRes : Option addresses.Address,
              Host.route6_for (ipMem R MB) s.host rq dst128 = ok (.Ok hopRes) →
              ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o := by
            intro hopRes hroute
            obtain ⟨r6cap, hr6cap, hr6capv⟩ :=
              hinv.payload_max6_at s.host.now (fun _ => aged) dst128 (wire sa.val) rq.tos.val
            cases hopRes with
            | none =>
              exact ⟨.Never .NoRoute, (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.v6 hdst_eq
                ((IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.noHop hroute hr6cap))
                ((IpEffect.header_to_effect _ _ _ _ _).mpr .noRoute))⟩
            | some hop =>
              by_cases hbig : rq.payload > r6cap
              · exact ⟨.Never (.TooLarge r6cap), (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.v6Refused hdst_eq
                  ((IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.tooLarge hroute hr6cap hbig)))⟩
              · have hr6_le : r6cap.val ≤ s.host.payload_max.2.val :=
                  payloadWithinLinkCap hinv.pmax.payload6 hr6capv
                have hbig' : ¬ rq.payload > s.host.payload_max.2 := fun h => by
                  have : ¬ r6cap.val < rq.payload.val := hbig
                  have : s.host.payload_max.2.val < rq.payload.val := h; omega
                have hle_pay : rq.payload.val ≤ 65535 := by
                  have := hinv.pmax.payload6
                  have : rq.payload.val ≤ s.host.payload_max.2.val := by scalar_tac
                  omega
                have hhdr6 : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
                obtain ⟨hlu, hluv⟩ := length_u32_ok 40#usize (by scalar_tac)
                obtain ⟨bytes6, hadd, _⟩ := ok_of_spec
                  (show (UScalar.cast .U32 40#usize : U32) + rq.payload ⦃ x => x.val = 40 + rq.payload.val ⦄ by
                    step as ⟨x, hx⟩; rw [hx, hluv]; rfl)
                exact ⟨_, (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.v6 hdst_eq
                  ((IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mpr (.fits hroute hr6cap hbig))
                  (by rw [hhdr6]; exact (IpEffect.header_to_effect _ _ _ _ _).mpr (.now hbig' hlu hadd)))⟩
          obtain ⟨hopOpt, _, hnh6⟩ := hinv.next_hop6_lookup dst128 s.host.now
          by_cases hz : src128 = 0#u128
          · have hi := initialization6_eq rq rq da [] hdst_eq rfl rfl rfl
            cases hb : Initialization6Send (sendOf rq []) with
            | false => rw [hb] at hi; exact refusedBy _ (checked _ (.unspecifiedRefused hz hi))
            | true => rw [hb] at hi; exact hfinish _ (checked _ (.unspecified hz hi hnh6))
          · cases hch : IpEffect.cachedHop6 s.host.last6 src128 dst128 with
            | some nh0 => exact hfinish _ (checked _ (.cached hz hch (addrOf_v6 nh0).1))
            | none =>
              obtain ⟨b, hb, _⟩ := ok_of_spec (holds6_spec (ipMem R MB) s.host s6 hs6 hs6le src128)
              cases b with
              | false =>
                exact refusedBy _ (checked _ (.lookup hz hch (.later hb
                  (IpLayerAnyIpOff.any_ip_ours6_off (ipMem R MB) s.host src128 (by rw [hinv.cfgEq]; exact hinv.anyIpOff)))))
              | true => exact hfinish _ (checked _ (.lookup hz hch (.held hb hnh6)))

/-- Unconditional totality of `Host.header_for` on `IpNativeEvolvedInv` across
the full `68..65535` device MTU range and arbitrary live static routes `r4`/`r6`
(zero `Last6Fresh` or `aged` precondition). -/
theorem ipNativeEvolvedInv_header_totality
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (rq : IpSend U32 Unit) :
    ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o := by
  obtain ⟨_, _, qa, _, hinvA, hqaEq⟩ :=
    hinv.age_step s.host.now.val hinv.agedLe le_rfl
  have hqa : qa.aged = s.host.now.val := by rw [hqaEq]
  cases hdst : rq.destination with
  | V4 da =>
    obtain ⟨o, hpost⟩ := ipNativeEvolvedInv_header_v4 hinvA hqa hdst
    exact ⟨o, hpost.header_eq⟩
  | V6 da =>
    exact header_v6_total_native hinvA hqa hdst

end NativeHeaderV6

#print axioms ipNativeEvolvedInv_header_v6_both
#print axioms ipNativeEvolvedInv_header_v6
#print axioms ipNativeEvolvedInv_header_v6_rfc
#print axioms ipNativeEvolvedInv_header_totality

end StackGlue.Poll
