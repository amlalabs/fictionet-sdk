import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeStaticRoute6WrapReplay

/-! Native IPv6 `Now`-header wrap replay across initialization and all native
route branches (on-link, static override, and default fallback). Derives
`Host.route6_for`, `Ipv6BuiltOfWrite`, and unfragmented wire evidence directly
from the actual `Host.header_for = ok (.Now hd)` result without requiring caller
write, hop, or fragmentation premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeNowWrapV6

variable {R MB : Usize}

/-- Derive the actual `Host.route6_for` lookup and IPv6 argument validity
witnesses directly from a native IPv6 `Now` header (`Host.header_for = ok (.Now hd)`),
covering initialization as well as held and cached sources. -/
theorem ipNative_header6_now_route_and_arguments
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd)) :
    let dst := core.num.U128.from_be_bytes da
    ∃ (sa : Array U8 16#usize) (hop : U128),
      rq.source = .V6 sa ∧
      Host.route6_for (ipMem R MB) s.ip.host rq dst =
        ok (.Ok (some (.V6 (core.num.U128.to_be_bytes hop)))) ∧
      rq.protocol.val ≠ 0 ∧ rq.protocol.val ≠ 43 ∧ rq.protocol.val ≠ 44 ∧
      rq.protocol.val ≠ 46 ∧ rq.protocol.val ≠ 50 ∧ rq.protocol.val ≠ 51 ∧
      rq.protocol.val ≠ 59 ∧ rq.protocol.val ≠ 60 ∧
      dst.val ≠ 0 ∧ dst.val ≠ 1 ∧
      ¬ (dst.val / 2 ^ 120 = 255 ∧ (dst.val / 2 ^ 112) % 16 = 0) ∧
      (core.num.U128.from_be_bytes sa).val ≠ 1 ∧
      (core.num.U128.from_be_bytes sa).val / 2 ^ 120 ≠ 255 ∧
      (((core.num.U128.from_be_bytes sa).val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
       ((core.num.U128.from_be_bytes sa).val ≠ 0 ∧
         e6.any (fun e => e.address == core.num.U128.from_be_bytes sa) = true)) := by
  dsimp only
  set dst := core.num.U128.from_be_bytes da
  have hrun := (IpEffect.header_for_effect (ipMem R MB) s.ip.host rq (.Now hd)).mp header
  have hroute0 : ∃ nextHop, Host.route6_for (ipMem R MB) s.ip.host rq dst = ok (.Ok (some nextHop)) := by
    cases hrun with
    | unspecified hde _ _ _ _ _ _ | held hde _ _ _ _ _ _ | anyIp hde _ _ _ _ _ _ _ =>
      rw [destination] at hde; cases hde
    | v6 hde hfound hht =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem R MB) s.ip.host rq dst _).mp hfound
      cases hhop with
      | noHop _ _ =>
        have htr := (IpEffect.header_to_effect rq v6.HEADER s.ip.host.payload_max.2 none _).mp hht
        cases htr
      | fits hrt _ _ => exact ⟨_, hrt⟩
    | v6Refused hde hfound =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem R MB) s.ip.host rq dst _).mp hfound
      cases hhop with
      | refused hrt =>
        have hrtRun := (IpEffect.route6_for_effect (ipMem R MB) s.ip.host rq dst _).mp hrt
        cases hrtRun with
        | checked _ _ _ _ _ _ _ hpick =>
          cases hpick with
          | lookup _ _ hlu => cases hlu
  obtain ⟨nextHop, hrt0⟩ := hroute0
  obtain ⟨hop, _, hopEq, _, _, _, _, _, _, _⟩ :=
    ipNative_header6_now_at_poll_clock inv ready destination header
  have hclockHop := ipNative_route6_for_at_poll_clock inv ready hrt0
  rw [hopEq] at hclockHop
  have hnextEq : nextHop = .V6 (core.num.U128.to_be_bytes hop) := Option.some.inj hclockHop
  subst hnextEq
  have hrtRun := (IpEffect.route6_for_effect (ipMem R MB) s.ip.host rq dst
    (.Ok (some (.V6 (core.num.U128.to_be_bytes hop))))).mp hrt0
  cases hrtRun with
  | checked hse plain hd112 hd120 hd_ok hs120 hs_fine hpick =>
    rename_i sa high16 high8 first
    set src := core.num.U128.from_be_bytes sa
    unfold IpEffect.extensionProtocol6 at plain
    push Not at plain
    obtain ⟨hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60⟩ := plain
    obtain ⟨d112, hd112', hd112v⟩ := ok_of_spec (show dst >>> 112#i32 ⦃ r => r.val = dst.val / 2 ^ 112 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨d120, hd120', hd120v⟩ := ok_of_spec (show dst >>> 120#i32 ⦃ r => r.val = dst.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨s120, hs120', hs120v⟩ := ok_of_spec (show src >>> 120#i32 ⦃ r => r.val = src.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain rfl := Library.ok_inj (hd112'.symm.trans hd112)
    obtain rfl := Library.ok_inj (hd120'.symm.trans hd120)
    obtain rfl := Library.ok_inj (hs120'.symm.trans hs120)
    have hlow4_val : (UScalar.cast .U8 d112 &&& 15#u8).val = (dst.val / 2 ^ 112) % 16 := by
      simp only [UScalar.val_and, UScalar.cast_val_eq, hd112v]
      have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      change (dst.val / 2 ^ 112 % 256) % 16 = _
      omega
    have hd0 : dst.val ≠ 0 := fun h => hd_ok (by
      unfold IpEffect.destinationRefused6
      have h0 : dst = 0#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h0])
    have hd1 : dst.val ≠ 1 := fun h => hd_ok (by
      unfold IpEffect.destinationRefused6
      have h1 : dst = 1#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h1])
    have hdmc : ¬ (dst.val / 2 ^ 120 = 255 ∧ (dst.val / 2 ^ 112) % 16 = 0) := by
      rintro ⟨h1, h2⟩
      apply hd_ok
      unfold IpEffect.destinationRefused6
      have hd120eq : d120 = 255#u128 := UScalar.eq_of_val_eq (by rw [hd120v, h1]; rfl)
      have hlow4Eq : (UScalar.cast .U8 d112 &&& 15#u8) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [hlow4_val, h2]; rfl)
      simp [hd120eq, hlow4Eq]
    have hs1 : src.val ≠ 1 := fun h => hs_fine (by
      unfold IpEffect.sourceRefused6
      have h1 : src = 1#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h1])
    have hsmc : src.val / 2 ^ 120 ≠ 255 := fun h => hs_fine (by
      unfold IpEffect.sourceRefused6
      have hs120eq : s120 = 255#u128 := UScalar.eq_of_val_eq (by rw [hs120v, h]; rfl)
      simp [hs120eq])
    have hs_ok : (src.val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
        (src.val ≠ 0 ∧ e6.any (fun e => e.address == src) = true) := by
      cases hpick with
      | unspecified hzero hinit _ =>
        have hi := initialization6_eq rq rq da [] destination rfl rfl rfl
        have hboot : Initialization6Send (sendOf rq []) = true := Library.ok_inj (hi.symm.trans hinit)
        exact Or.inl ⟨by rw [hzero]; rfl, hboot⟩
      | cached hne hcache _ =>
        rcases hlast6 : s.ip.host.last6 with ⟨lsrc, ldst, lhop⟩
        cases lhop with
        | none => simp [IpEffect.cachedHop6, hlast6] at hcache
        | some nh0 =>
          simp only [IpEffect.cachedHop6, hlast6] at hcache
          split at hcache
          · next hhit =>
            obtain ⟨rfl, rfl⟩ := hhit
            have hany := (inv.routeCache.last6_valid src dst nh0 hlast6).1
            exact Or.inr ⟨fun h => hne (UScalar.eq_of_val_eq (by rw [h]; rfl)),
              by simpa [beq_iff_eq] using hany⟩
          · cases hcache
      | lookup hne _ hlu =>
        cases hlu with
        | held hholds _ =>
          obtain ⟨s6, hs6, hs6le, hs6eq⟩ := inv.addr6
          obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec (ipMem R MB) s.ip.host s6 hs6 hs6le src)
          have hbTrue : b = true := Library.ok_inj (hb.symm.trans hholds)
          rw [hbTrue, hs6eq] at hbv
          have hany : e6.any (fun e => e.address == src) = true := by
            have hcongr : (e6.any fun e => e.address == src) =
                (e6.any fun c => decide (c.address = src)) :=
              List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h]
            rw [hcongr, ← hbv]
          exact Or.inr ⟨fun h => hne (UScalar.eq_of_val_eq (by rw [h]; rfl)), hany⟩
        | anyIp _ hours _ =>
          have hoff := IpLayerAnyIpOff.any_ip_ours6_off (ipMem R MB) s.ip.host src
            (by rw [inv.cfgEq]; exact inv.anyIpOff)
          have hcontra : true = false := Library.ok_inj (hours.symm.trans hoff)
          cases hcontra
    exact ⟨sa, hop, hse, hrt0, hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60,
      hd0, hd1, hdmc, hs1, hsmc, hs_ok⟩

/-- The actual IPv6 `Now` header supplies the next hop, write, unfragmented wire
evidence, and poll-clock route for provisional singleton send replay with exact
wrapped bytes, max native clock, `Last6Fresh`, persistent `sent6` history, and
preserved IPv4 route-clean evidence. -/
theorem ipNative_route6_wrap_of_header
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s) (aged : q.aged = s.ip.host.now.val)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd))
    (out : Slice U8) (size : out.length = hd.requested.bytes.val) :
    let dst := core.num.U128.from_be_bytes da
    let selected := selectRoute6 r6 dst (callNow s.last_now)
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    let now := max (callTime s.last_now) s.ip.host.now.val
    ∃ s' out',
      let frame : StackBoundary.Frame :=
        ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      (ipLayer R MB).wrap s.ip s.last_now rq out = ok (s', out') ∧
      out'.length = out.length ∧
      (wire out'.val).length = hd.requested.bytes.val ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = now ∧
      Last6Fresh r6 s' ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 frame.bytes)) now
        (selected.map UScalar.bv) ∧
      StaticRouteSendReplay cfg q (redirOf s.ip.host) true (.send6 now req [frame] .sent) after ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' after ∧
      redirOf s'.host = redirOf s.ip.host ∧
      (IpNativeStaticRoutes4Clean e4 r4 s.ip q.paths → IpNativeStaticRoutes4Clean e4 r4 s' after.paths) := by
  dsimp only
  have fresh : Last6Fresh r6 s.ip := by
    intro nonempty stored
    have live : liveRoutes6 s.ip ≠ [] := by rwa [inv.routes6Take]
    exact (ready.2 live).resolve_left stored
  obtain ⟨_, post⟩ := ipNativeEvolvedInv_header_v6 inv fresh aged destination
  have same := Library.ok_inj (post.header_eq.symm.trans header)
  obtain ⟨_, _, _, bytes, _, _, _, _⟩ := post.now hd same
  obtain ⟨_, _, _, _, _, _, fitsLink, lenEq, _, _⟩ :=
    ipNative_header6_now_at_poll_clock inv ready destination header
  have length : hd.len.val = 40 := by
    rw [lenEq]
    unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER
    rfl
  have outSize : out.length = 40 + rq.payload.val := by
    rw [size, bytes, length]
  have payloadMax : rq.payload.val ≤ 65535 := by
    have hle : rq.payload.val ≤ s.ip.host.payload_max.2.val := by scalar_tac
    rw [inv.pmax.payload6] at hle
    omega
  obtain ⟨sa, hop, source, lookup, hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60,
      hd0, hd1, hdmc, hs1, hsmc, hs_ok⟩ :=
    ipNative_header6_now_route_and_arguments inv ready destination header
  obtain ⟨out', written⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq sa da hop out source destination
    (by omega) (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc hs_ok
  have unfragmented : chainHasFragment (v6NextHeader (wire out'.val)) (v6Payload (wire out'.val)) = false := by
    rw [written.next_header_eq]
    exact chainHasFragment_nonext _ _ hp0 hp43 hp44 hp51 hp60
  obtain ⟨s', wrapped, outLen, drop, clock, fresh', longest, replay, inv', redir, clean⟩ :=
    ipNative_route6_wrap_replay inv ready aged source destination header lookup
      outSize written unfragmented
  refine ⟨s', out', wrapped, outLen, ?_, ?_, clock, fresh', longest, ?_, inv', redir, clean⟩
  · rw [wire_length]
    exact outLen.trans size
  · rw [length]
    exact drop
  · simpa only [length] using replay

end NativeNowWrapV6

#print axioms ipNative_header6_now_route_and_arguments
#print axioms ipNative_route6_wrap_of_header

end StackGlue.Poll
