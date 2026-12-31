import RouterProofs.Contained.Link.PlacesEthArriveBase
import RouterProofs.Contained.Link.PlacesEthDad
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Lemmas.Receive.Read.NdpFeed
import LinkNdReceive

/-! # Ethernet ND6 wire decoding and lookup helpers on `Places`

Proves wire decoding bridges for `ndwire.envelope` and `ndwire.read` into
`Carries6`, `Claims`, and `OwedItemMatches`, plus ND6 cache-entry, own-table,
and all-nodes multicast reachability helpers. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `ndwire.envelope` and `ndwire.read` wire bridges -/

private theorem map_toWire_ofWire_nd (bs : Octets) :
    (bs.map _root_.Link.ofWire).map _root_.Link.toWire = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- `ndwire.envelope p = ok (some env)` yields `Carries6 f before icmp` and
matches `env.source` against `part before 8 16`. -/
theorem envelope_to_carries6 {f : Octets} {p : Slice U8} {env : ndwire.Envelope}
    (hcar : EthCarries f 0x86dd p.val)
    (henv : ndwire.envelope p = ok (some env)) :
    let before := p.val.take env.start.val
    let icmp := p.val.drop env.start.val
    40 ≤ env.start.val ∧ env.start.val < env.end.val ∧ env.end.val ≤ p.val.length ∧
    env.end.val - env.start.val ≤ 65535 ∧
    Carries6 f before icmp ∧
    part before 8 16 = (core.num.U128.to_be_bytes env.source).val := by
  obtain ⟨res, hres, hspec⟩ := LinkLayerReceive.envelope_spec p
  rw [henv] at hres; obtain rfl := Library.ok_inj hres
  obtain ⟨h40, hlt, hend, hend_eq, h65, hmatch, _⟩ := hspec
  refine ⟨h40, hlt, hend, h65, ⟨by rw [List.take_append_drop]; exact hcar, by simp; omega⟩, ?_⟩
  obtain ⟨hdr, payload, _, hpkt, hhlen, _, _, _, hsrc, _, _, _⟩ := hmatch
  have htake40 : hdr = ((p.val.take env.start.val).map _root_.Link.ofWire).take 40 := by
    have h1 := congrArg (List.take 40) hpkt
    rw [List.take_take, Nat.min_eq_left (by omega),
      List.take_append_of_le_length (by omega), List.take_of_length_le (le_of_eq hhlen)] at h1
    rw [List.map_take, List.take_take, Nat.min_eq_left (by omega)]
    exact h1.symm
  have hsrc' : _root_.Link.Nd.ip6At ((p.val.take env.start.val).map _root_.Link.ofWire) 8 =
      LinkLayerState.ip6Of env.source := by
    dsimp only at hsrc
    rw [← hsrc, htake40]
    apply Vector.ext; intro i hi
    simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 8 + i < 40 by omega)]
  exact ip6At_to_part (p.val.take env.start.val) 8 (by simp; omega) env.source hsrc'

theorem scanOptions_mem_bytes {b : _root_.Link.Bytes} {raws : List _root_.Link.Nd.RawOption}
    (hsc : _root_.Link.Nd.scanOptions b = (raws, none)) :
    ∀ o ∈ raws, ∃ opts rest : _root_.Link.Bytes,
      b = opts ++ [UInt8.ofNat o.type, UInt8.ofNat o.len] ++ o.body ++ rest ∧
      o.body.length = 8 * o.len - 2 ∧ o.len ≠ 0 := by
  induction b using (measure List.length).wf.induction generalizing raws with
  | h b ih =>
    rw [_root_.Link.Nd.scanOptions_eq] at hsc
    match b with
    | [] =>
      simp only [Prod.mk.injEq] at hsc
      rw [← hsc.1]; intro o ho; cases ho
    | [_] => simp at hsc
    | t :: l :: rest =>
      have hlt : (rest.drop (8 * l.toNat - 2)).length < (t :: l :: rest).length := by simp; omega
      simp only at hsc
      by_cases hz : l.toNat = 0
      · simp [hz] at hsc
      by_cases hshort : 8 * l.toNat - 2 > rest.length
      · simp [hz, hshort] at hsc
      simp only [hz, hshort, ↓reduceIte, Prod.mk.injEq] at hsc
      obtain ⟨hraws, herr⟩ := hsc
      intro o ho
      rw [← hraws] at ho
      rcases List.mem_cons.mp ho with rfl | htail
      · refine ⟨[], rest.drop (8 * l.toNat - 2), ?_, by simp; omega, hz⟩
        simp only [List.nil_append, UInt8.ofNat_toNat, List.cons_append, List.take_append_drop]
      · obtain ⟨opts, rest', hsub, hbl, hnz⟩ := ih _ hlt (Prod.ext rfl herr) o htail
        refine ⟨[t, l] ++ rest.take (8 * l.toNat - 2) ++ opts, rest', ?_, hbl, hnz⟩
        conv_lhs => rw [show t :: l :: rest = [t, l] ++ (rest.take (8 * l.toNat - 2) ++ rest.drop (8 * l.toNat - 2)) by
          rw [List.take_append_drop]; rfl]
        rw [hsub]; simp [List.append_assoc]

private theorem gatherOne_options_mem (os : List fictionet_proto_link.ndp.NdOption) :
    ∀ (got : ndwire.Gathered),
      let res := (os.map .Option).foldl LinkLayerReceive.gatherOne got
      res.header = got.header ∧
      (∀ mac, res.slla = some mac → got.slla = some mac ∨ .SourceLinkLayer mac ∈ os) ∧
      (∀ mac, res.tlla = some mac → got.tlla = some mac ∨ .TargetLinkLayer mac ∈ os) := by
  induction os with
  | nil =>
    intro got
    exact ⟨rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | cons o os ih =>
    intro got
    simp only [List.map_cons, List.foldl_cons]
    obtain ⟨hh, hs, ht⟩ := ih (LinkLayerReceive.gatherOne got (.Option o))
    have hgh : (LinkLayerReceive.gatherOne got (.Option o)).header = got.header := by
      cases o <;> simp only [LinkLayerReceive.gatherOne] <;> split <;> rfl
    refine ⟨hh.trans hgh, fun mac hsm => ?_, fun mac htm => ?_⟩
    · rcases hs mac hsm with hg | hmem
      · cases o with
        | SourceLinkLayer link =>
          unfold LinkLayerReceive.gatherOne at hg; dsimp only at hg
          cases hgs : got.slla with
          | none =>
            rw [hgs] at hg; simp only [Option.isNone_none, ↓reduceIte] at hg
            obtain rfl := Option.some.inj hg
            exact Or.inr List.mem_cons_self
          | some prev =>
            rw [hgs] at hg; simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hg
            exact Or.inl (hgs.symm.trans hg)
        | TargetLinkLayer _ | Unknown _ _ =>
          unfold LinkLayerReceive.gatherOne at hg; dsimp only at hg
          split at hg <;> exact Or.inl hg
        | PrefixInformation _ | RedirectedHeader _ | Mtu _ => exact Or.inl hg
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
    · rcases ht mac htm with hg | hmem
      · cases o with
        | TargetLinkLayer link =>
          unfold LinkLayerReceive.gatherOne at hg; dsimp only at hg
          cases hgt : got.tlla with
          | none =>
            rw [hgt] at hg; simp only [Option.isNone_none, ↓reduceIte] at hg
            obtain rfl := Option.some.inj hg
            exact Or.inr List.mem_cons_self
          | some prev =>
            rw [hgt] at hg; simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hg
            exact Or.inl (hgt.symm.trans hg)
        | SourceLinkLayer _ | Unknown _ _ =>
          unfold LinkLayerReceive.gatherOne at hg; dsimp only at hg
          split at hg <;> exact Or.inl hg
        | PrefixInformation _ | RedirectedHeader _ | Mtu _ => exact Or.inl hg
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem gatherOne_nonce_span (os : List fictionet_proto_link.ndp.NdOption)
    (hpos : ∀ o ∈ os, ∀ kind sp, o = .Unknown kind sp → 0 < sp.start.val) :
    ∀ (got : ndwire.Gathered),
      let res := (os.map .Option).foldl LinkLayerReceive.gatherOne got
      match if got.nonce_start = 0#usize then LinkLayerReceive.firstNonceSpan os
            else some ⟨got.nonce_start, got.nonce_end⟩ with
      | none => res.nonce_start = 0#usize ∧ res.nonce_end = got.nonce_end
      | some sp => res.nonce_start = sp.start ∧ res.nonce_end = sp.end := by
  induction os with
  | nil =>
    intro got; dsimp only [List.map_nil, List.foldl_nil, LinkLayerReceive.firstNonceSpan]
    by_cases hs : got.nonce_start = 0#usize <;> simp [hs]
  | cons o os ih =>
    intro got
    simp only [List.map_cons, List.foldl_cons]
    have htail := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (LinkLayerReceive.gatherOne got (.Option o))
    cases o with
    | SourceLinkLayer m =>
      have hgn : (LinkLayerReceive.gatherOne got (.Option (.SourceLinkLayer m))).nonce_start = got.nonce_start ∧
          (LinkLayerReceive.gatherOne got (.Option (.SourceLinkLayer m))).nonce_end = got.nonce_end := by
        unfold LinkLayerReceive.gatherOne; dsimp only; split <;> exact ⟨rfl, rfl⟩
      simpa [LinkLayerReceive.firstNonceSpan, hgn.1, hgn.2] using htail
    | TargetLinkLayer m =>
      have hgn : (LinkLayerReceive.gatherOne got (.Option (.TargetLinkLayer m))).nonce_start = got.nonce_start ∧
          (LinkLayerReceive.gatherOne got (.Option (.TargetLinkLayer m))).nonce_end = got.nonce_end := by
        unfold LinkLayerReceive.gatherOne; dsimp only; split <;> exact ⟨rfl, rfl⟩
      simpa [LinkLayerReceive.firstNonceSpan, hgn.1, hgn.2] using htail
    | PrefixInformation pi =>
      have hgn : LinkLayerReceive.gatherOne got (.Option (.PrefixInformation pi)) = got := rfl
      rw [hgn] at htail ⊢; simpa [LinkLayerReceive.firstNonceSpan] using htail
    | RedirectedHeader rh =>
      have hgn : LinkLayerReceive.gatherOne got (.Option (.RedirectedHeader rh)) = got := rfl
      rw [hgn] at htail ⊢; simpa [LinkLayerReceive.firstNonceSpan] using htail
    | Mtu m =>
      have hgn : (LinkLayerReceive.gatherOne got (.Option (.Mtu m))).nonce_start = got.nonce_start ∧
          (LinkLayerReceive.gatherOne got (.Option (.Mtu m))).nonce_end = got.nonce_end := by
        unfold LinkLayerReceive.gatherOne; exact ⟨rfl, rfl⟩
      simpa [LinkLayerReceive.firstNonceSpan, hgn.1, hgn.2] using htail
    | Unknown kind data =>
      by_cases h0 : got.nonce_start = 0#usize
      · by_cases hk : kind = fictionet_proto_link.ndp.option.NONCE
        · have hg : LinkLayerReceive.gatherOne got (.Option (.Unknown kind data)) =
              { got with nonce_start := data.start, nonce_end := data.end } := by
            simp [LinkLayerReceive.gatherOne, hk, h0]
          rw [hg] at htail ⊢
          have hd0 : data.start ≠ 0#usize := by
            have hp := hpos (.Unknown kind data) (List.mem_cons_self ..) kind data rfl
            intro h; rw [h] at hp; simp at hp
          simp only [LinkLayerReceive.firstNonceSpan, hk, h0, ↓reduceIte]
          simpa [hd0] using htail
        · have hg : LinkLayerReceive.gatherOne got (.Option (.Unknown kind data)) = got := by
            simp [LinkLayerReceive.gatherOne, hk]
          rw [hg] at htail ⊢
          simpa [LinkLayerReceive.firstNonceSpan, hk, h0] using htail
      · have hg : LinkLayerReceive.gatherOne got (.Option (.Unknown kind data)) = got := by
          simp [LinkLayerReceive.gatherOne, h0]
        rw [hg] at htail ⊢
        simpa [h0] using htail

private theorem first_hop_router_in_total (dests : Slice nd.Dest6) (cache : Slice nd.Neighbour6)
    (routers : Slice nd.Router6) (destination : U128) :
    ∃ r, nd.first_hop_router_in dests cache routers destination = ok r := by
  unfold nd.first_hop_router_in
  obtain ⟨o, ho, _⟩ := LinkLayerReceive.first_hop_in_spec dests destination
  rw [ho, Std.bind_ok]
  cases o with
  | none => exact ⟨none, rfl⟩
  | some hop =>
    dsimp only
    by_cases heq : hop = destination
    · rw [ite_eq_left heq]; exact ⟨none, rfl⟩
    · rw [ite_eq_right heq]
      rw [LinkLayerReceive.router_in_spec routers hop, Std.bind_ok,
        LinkLayerReceive.cache_is_router_in_spec cache hop, Std.bind_ok]
      split <;> exact ⟨_, rfl⟩

private theorem ip6_to_u128_roundtrip (ip : _root_.Link.Nd.Ip6) :
    ∃ a : U128, LinkWire.ip6 a.val = ip := by
  let arr : Std.Array U8 16#usize := Std.Array.make 16#usize (ip.toList.map _root_.Link.toWire) (by simp)
  refine ⟨core.num.U128.from_be_bytes arr, ?_⟩
  have h1 : LinkWire.ip6 (core.num.U128.from_be_bytes arr).val = LinkLayerState.ip6Of (core.num.U128.from_be_bytes arr) := by
    rw [← LinkRfc.ip6At_beBytes]; rfl
  rw [h1]
  have hbytes : LinkLayerState.bytes16 (core.num.U128.from_be_bytes arr) = ip.toList := by
    rw [← LinkLayerNdWire.to_be_bytes16_eq, AddressOctets.u128_to_from]
    simp [arr, Array.make, Std.Array.from_val, List.map_map, Function.comp_def, LinkWire.ofWire_toWire]
  apply Vector.ext; intro i hi
  rw [LinkLayerState.ip6Of, hbytes]
  simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, Nat.zero_add,
    List.getElem?_eq_getElem (show i < ip.toList.length by simp; exact hi), Option.getD_some, Vector.getElem_toList]

noncomputable def rxOfView (v : ndwire.View) : _root_.Link.Nd.Receiver where
  role := match v.role with | .Host => .host | .Router => .router
  firstHop := fun ip =>
    let a := Classical.choose (ip6_to_u128_roundtrip ip)
    (Classical.choose (first_hop_router_in_total v.dests v.cache v.routers a)).map (fun x => LinkWire.ip6 x.val)
  valid := fun ip =>
    v.own.val.any (fun o => LinkWire.ip6 o.address.val == ip && match o.state with | .Assigned => true | _ => false)
  proxied := fun _ => false
  tentative := fun ip =>
    v.own.val.any (fun o => LinkWire.ip6 o.address.val == ip && match o.state with | .Tentative => true | _ => false)
  configuredMtu := some v.max_mtu.val

theorem linkWire_ip6_inj {a b : U128} (h : LinkWire.ip6 a.val = LinkWire.ip6 b.val) : a = b := by
  have ha : LinkWire.ip6 a.val = LinkLayerState.ip6Of a := by rw [← LinkRfc.ip6At_beBytes]; rfl
  have hb : LinkWire.ip6 b.val = LinkLayerState.ip6Of b := by rw [← LinkRfc.ip6At_beBytes]; rfl
  rw [ha, hb] at h
  exact LinkLayerState.ip6Of_inj h

theorem view_receiverCalls_standalone (v : ndwire.View)
    (hnodup : (v.own.val.map nd.Own.address).Nodup) :
    LinkNdHeader.ReceiverCalls ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView v (rxOfView v) ∧
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.configured_mtu v = ok (some v.max_mtu) := by
  refine ⟨⟨by cases h : v.role <;> simp [ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.role, rxOfView, LinkNdHeader.roleView, h], ?_, fun _ => rfl, ?_, ?_⟩, rfl⟩
  · intro target
    change nd.own_in v.own target .Assigned = _
    rw [LinkLayerReceive.own_in_spec v.own target .Assigned hnodup]
    congr 1; simp only [rxOfView]
    refine List.any_congr rfl fun o => ?_
    cases o.state <;> simp only [Bool.and_false, Bool.and_true]
    by_cases he : o.address = target
    · subst he; simp
    · have hne : LinkWire.ip6 o.address.val ≠ LinkWire.ip6 target.val := fun e => he (linkWire_ip6_inj e)
      simp [he, hne]
  · intro target
    change nd.own_in v.own target .Tentative = _
    rw [LinkLayerReceive.own_in_spec v.own target .Tentative hnodup]
    congr 1; simp only [rxOfView]
    refine List.any_congr rfl fun o => ?_
    cases o.state <;> simp only [Bool.and_false, Bool.and_true]
    by_cases he : o.address = target
    · subst he; simp
    · have hne : LinkWire.ip6 o.address.val ≠ LinkWire.ip6 target.val := fun e => he (linkWire_ip6_inj e)
      simp [he, hne]
  · intro dest
    have hch := Classical.choose_spec (ip6_to_u128_roundtrip (LinkWire.ip6 dest.val))
    have heq : Classical.choose (ip6_to_u128_roundtrip (LinkWire.ip6 dest.val)) = dest :=
      linkWire_ip6_inj hch
    refine ⟨Classical.choose (first_hop_router_in_total v.dests v.cache v.routers dest), ?_, ?_⟩
    · exact Classical.choose_spec (first_hop_router_in_total v.dests v.cache v.routers dest)
    · simp only [rxOfView, heq]

/-- Wire facts extracted from `ndwire.read_as = ok (some rd)` for Router Solicitation,
Neighbor Solicitation, and Neighbor Advertisement messages. -/
theorem ndwire_read_wire_facts {p : Slice U8} {env : ndwire.Envelope}
    {role : fictionet_proto_link.ndp.Role}
    {ownSl : Slice nd.Own} {dests : Slice nd.Dest6} {cache : Slice nd.Neighbour6}
    {routers : Slice nd.Router6} {max_mtu : U32} {rd : ndwire.Read}
    (h40 : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ p.val.length) (h65 : env.end.val - env.start.val ≤ 65535)
    (hnodup : (ownSl.val.map nd.Own.address).Nodup)
    (hread : ndwire.read_as p env { role, max_mtu, own := ownSl, dests, cache, routers } = ok (some rd)) :
    let icmp := p.val.drop env.start.val
    let icmpU8 := (p.val.drop env.start.val).take (env.end.val - env.start.val)
    env.hop_limit.val = 255 ∧
    (rd.header = .RouterSolicitation →
      byte icmp 0 = 133 ∧
      (∀ mac, rd.slla = some mac → ∃ opts rest, icmp.drop 8 = opts ++ [1#u8, 1#u8] ++ mac.val ++ rest)) ∧
    (∀ target, rd.header = .NeighborSolicitation target →
      byte icmp 0 = 135 ∧
      part icmp 8 16 = (core.num.U128.to_be_bytes target).val ∧
      (∀ mac, rd.slla = some mac → ∃ opts rest, icmp.drop 8 = opts ++ [1#u8, 1#u8] ++ mac.val ++ rest) ∧
      24 ≤ icmpU8.length ∧ byte icmpU8 0 = 135 ∧ byte icmpU8 1 = 0 ∧
      part icmpU8 8 16 = (core.num.U128.to_be_bytes target).val ∧
      Wire.onesSum (pseudo icmpU8.length (core.num.U128.to_be_bytes env.source).val
        (core.num.U128.to_be_bytes env.destination).val ++ icmpU8) = 65535 ∧
      ∃ optNonce hasSlla, ndOptions 135 (icmpU8.drop 24) = some (optNonce, hasSlla) ∧
        (env.source = 0#u128 → hasSlla = false ∧
          part (core.num.U128.to_be_bytes env.destination).val 0 13 =
            [0xff#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 0xff#u8]) ∧
        (∀ n, optNonce = some n → rd.nonce ≠ 0#u64 ∧ rd.nonce.val < 2 ^ 48 ∧ n = Wire.beBytes 6 rd.nonce.val) ∧
        (rd.nonce ≠ 0#u64 → optNonce = some (Wire.beBytes 6 rd.nonce.val))) ∧
    (∀ router solicited overrides target,
      rd.header = .NeighborAdvertisement router solicited overrides target →
      byte icmp 0 = 136 ∧
      part icmp 8 16 = (core.num.U128.to_be_bytes target).val ∧
      (∀ mac, rd.tlla = some mac → ∃ opts rest, icmp.drop 8 = opts ++ [2#u8, 1#u8] ++ mac.val ++ rest) ∧
      24 ≤ icmpU8.length ∧ byte icmpU8 0 = 136 ∧ byte icmpU8 1 = 0 ∧
      part icmpU8 8 16 = (core.num.U128.to_be_bytes target).val ∧
      Wire.onesSum (pseudo icmpU8.length (core.num.U128.to_be_bytes env.source).val
        (core.num.U128.to_be_bytes env.destination).val ++ icmpU8) = 65535 ∧
      (∃ optNonce hasSlla, ndOptions 136 (icmpU8.drop 24) = some (optNonce, hasSlla)) ∧
      (byte (core.num.U128.to_be_bytes env.destination).val 0 ≠ 0xff ∨ byte icmpU8 4 / 64 % 2 = 0)) ∧
    ((∀ target, rd.header ≠ .NeighborSolicitation target) →
      (∀ r s o target, rd.header ≠ .NeighborAdvertisement r s o target) →
      byte icmpU8 0 ≠ 135 ∧ byte icmpU8 0 ≠ 136) := by
  let v : ndwire.View := { role, max_mtu, own := ownSl, dests, cache, routers }
  let rx := rxOfView v
  obtain ⟨hcalls, hmtu_v⟩ := view_receiverCalls_standalone v hnodup
  obtain ⟨ext_len, hext_ok, hext_v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := env.start) (y := 40#usize) (by scalar_tac))
  let codec : fictionet_proto_link.ndp.Envelope :=
    { source := env.source, destination := env.destination, hop_limit := env.hop_limit,
      extension_length := ext_len, security_overhead := 0#usize, checksum_destination := none }
  let ip : _root_.Link.Nd.IpFields :=
    { src := LinkWire.ip6 env.source.val, dst := LinkWire.ip6 env.destination.val,
      hopLimit := env.hop_limit.val,
      extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
      securityOverhead := 0, checksumDestination := none }
  let icmpU8 : List U8 := (p.val.drop env.start.val).take (env.end.val - env.start.val)
  have hicmp_len : icmpU8.length = env.end.val - env.start.val := by simp [icmpU8]; omega
  have hmax_len : icmpU8.length ≤ LinkNdRun.MAX := by unfold LinkNdRun.MAX; omega
  have hsource : Wire.beBytes 16 codec.source.val = ip.src.toList.map _root_.Link.toWire := by
    simp [ip, codec, LinkWire.ip6_bytes]
  have hdestination : Wire.beBytes 16 (LinkNdChecksum.destination codec).val =
      ip.pseudoDestination.toList.map _root_.Link.toWire := by
    have hext_eq : ip.extensionHeaders.length = codec.extension_length.val := by
      have h40v : (40#usize).val = 40 := rfl
      simp [ip, codec, LinkLayerReceive.wireSlice_length p 40 env.start.val h40 (by omega)]; omega
    have hcd : ip.checksumDestination = codec.checksum_destination.map
        (fun x => _root_.Link.Nd.ip6At ((Wire.beBytes 16 x.val).map _root_.Link.ofWire) 0) := rfl
    exact (LinkRfc.envelope_fields codec ip rfl rfl hext_eq hcd).2.2.2
  obtain ⟨r, hr_drive, hmod⟩ := LinkNdReceive.received_model
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView rx v hcalls
    ⟨some max_mtu, hmtu_v, rfl⟩ codec ip rfl rfl rfl hsource hdestination icmpU8 hmax_len
  have hans : LinkNdRun.Answers ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (some v) := by
    intro v' hv'; cases hv'; exact ⟨⟨_, hcalls.role⟩, ⟨_, hmtu_v⟩⟩
  unfold LinkNdDrive.received at hr_drive
  obtain ⟨r0, hr0, hr_after⟩ := Library.bind_ok_inv hr_drive
  unfold ndwire.read_as at hread
  simp only [LinkEffect.ipv6_header_eq, hext_ok, Std.bind_ok] at hread
  rw [hr0, Std.bind_ok] at hread
  cases r0 with
  | Err _ => cases Library.ok_inj hread
  | Ok m =>
    dsimp only at hread
    have hm_props : m.receiver = some v ∧ m.done = false ∧ m.out = none ∧ m.ended = false ∧ m.total = 0#usize := by
      obtain ⟨sum0, _, hrecv_eq⟩ := LinkNdDriveHeader.receiving_spec
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec v
      rw [hrecv_eq] at hr0
      by_cases hop : codec.hop_limit.val = 255
      · simp only [hop, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hr0
        subst hr0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hop, ↓reduceIte, ok.injEq] at hr0; cases hr0
    obtain ⟨hm_rec, hm_done, hm_out, hm_end, hm_tot⟩ := hm_props
    obtain ⟨final, hfold, hclose⟩ := Library.bind_ok_inv hr_after
    have hrange : env.start ≤ env.end ∧ env.end ≤ p.length := ⟨by scalar_tac, by scalar_tac⟩
    let sl : Slice U8 := Slice.from icmpU8 (by have := p.property; simp [icmpU8]; omega)
    have hsl_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := env.start, «end» := env.end } = ok sl := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        hrange, and_self, ↓reduceIte, ok.injEq]
      apply Slice.ext; simp [sl, icmpU8, List.slice]
    have hpnew : fictionet_core.piece.Piece.new
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
        ok ⟨sl, 0#usize, Slice.len sl⟩ :=
      CodecMeaning.piece_new fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl sl rfl
    let inp : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed := ⟨sl, 0#usize, Slice.len sl⟩
    have hinp_held : CodecMeaning.pieceHeld id inp = icmpU8 := by
      simp [CodecMeaning.pieceHeld, inp, List.slice, sl]
    have hinp_valid : CodecMeaning.pieceValid id inp := ⟨Nat.zero_le _, le_refl _⟩
    obtain ⟨res_loop, hloop_eq, hloop_prop⟩ :=
      LinkLayerReceive.read_loop_eq_drive rx v hcalls hans icmpU8.length m inp
        { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize }
        [] final (by rw [hinp_held]) hinp_valid hm_rec hm_done hm_out hm_end
        (by rw [hinp_held, hm_tot]; simp; omega) rfl (hinp_held.symm ▸ hfold)
    rw [hsl_idx, Std.bind_ok, hpnew, Std.bind_ok, hloop_eq, Std.bind_ok] at hread
    rcases res_loop with ⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3, got', valid'⟩
    dsimp only at hloop_prop
    cases final with
    | error _ =>
      subst hloop_prop
      have hnone : (ok none : Result (Option ndwire.Read)) = ok (some rd) := hread
      cases Library.ok_inj hnone
    | ok pair =>
      rcases pair with ⟨evs', pf⟩
      obtain ⟨rfl, hp_eq, hgot'⟩ := hloop_prop
      have hp_mk : (⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3⟩ :
          fictionet_proto_link.ndp.Message ndwire.View) = pf := hp_eq
      have hread1 : (do
        let (r1, parser) ←
          fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.end
            ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
            ⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3⟩
        match r1 with
        | .Ok _ => do
          let (o2, _) ←
            fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next
              ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser
          match o2 with
          | none => ok none
          | some r2 =>
            match r2 with
            | .Ok f2 =>
              match f2 with
              | .More _ => ok none
              | .Last e1 =>
                match e1 with
                | .Header _ => ok none
                | .Option _ => ok none
                | .End => do
                  let nonce ← ndwire.nonce_at sl got'.nonce_start got'.nonce_end
                  match got'.header with
                  | none => ok none
                  | some header =>
                    ok (some { header := header, slla := got'.slla, tlla := got'.tlla, mtu := got'.mtu, nonce := nonce })
            | .Err _ => ok none
        | .Err _ => ok none) = ok (some rd) := hread
      rw [hp_mk] at hread1
      unfold LinkNdDrive.close at hclose
      obtain ⟨⟨r1, parser'⟩, hend_eq, hclose2⟩ := Library.bind_ok_inv hclose
      rw [hend_eq, Std.bind_ok] at hread1
      cases r1 with
      | Err _ =>
        have hnone : (ok none : Result (Option ndwire.Read)) = ok (some rd) := hread1
        cases Library.ok_inj hnone
      | Ok _ =>
        obtain ⟨⟨o2, parser2⟩, hnext2, hclose3⟩ := Library.bind_ok_inv hclose2
        have hread2 : (do
          let (o2', _) ←
            fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next
              ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser'
          match o2' with
          | none => ok none
          | some r2 =>
            match r2 with
            | .Ok f2 =>
              match f2 with
              | .More _ => ok none
              | .Last e1 =>
                match e1 with
                | .Header _ => ok none
                | .Option _ => ok none
                | .End => do
                  let nonce ← ndwire.nonce_at sl got'.nonce_start got'.nonce_end
                  match got'.header with
                  | none => ok none
                  | some header =>
                    ok (some { header := header, slla := got'.slla, tlla := got'.tlla, mtu := got'.mtu, nonce := nonce })
            | .Err _ => ok none) = ok (some rd) := hread1
        rw [hnext2, Std.bind_ok] at hread2
        cases o2 with
        | none =>
          have hnone : (ok none : Result (Option ndwire.Read)) = ok (some rd) := hread2
          cases Library.ok_inj hnone
        | some r2 =>
          cases r2 with
          | Err _ =>
            have hnone : (ok none : Result (Option ndwire.Read)) = ok (some rd) := hread2
            cases Library.ok_inj hnone
          | Ok f2 =>
            cases f2 with
            | More _ =>
              have hnone : (ok none : Result (Option ndwire.Read)) = ok (some rd) := hread2
              cases Library.ok_inj hnone
            | Last e1 =>
              cases e1 with
              | Header _ | Option _ =>
                have hnone : (ok none : Result (Option ndwire.Read)) = ok (some rd) := hread2
                cases Library.ok_inj hnone
              | End =>
                have hread3 : (do
                  let nonce ← ndwire.nonce_at sl got'.nonce_start got'.nonce_end
                  match got'.header with
                  | none => ok none
                  | some header =>
                    ok (some { header := header, slla := got'.slla, tlla := got'.tlla, mtu := got'.mtu, nonce := nonce })) = ok (some rd) := hread2
                have hr_ok : r = .ok (evs' ++ [.End]) := by
                  simp only [ok.injEq] at hclose3; exact hclose3.symm
                subst hr_ok
                obtain ⟨H, os, hevs, hndm, hsp⟩ := hmod
                have hevs'_eq : evs' = .Header H :: os.map .Option := by
                  have := List.append_inj_left' hevs rfl
                  simpa using this
                rw [hevs'_eq] at hgot'
                obtain ⟨nonceVal, hnonce_at, hread4⟩ := Library.bind_ok_inv hread3
                have hgot_init : LinkLayerReceive.gatherOne
                    { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize }
                    (.Header H) =
                    { header := some H, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } := rfl
                rw [List.foldl_cons, hgot_init] at hgot'
                obtain ⟨hgh, hgs, hgt⟩ := gatherOne_options_mem os
                  { header := some H, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize }
                have hgn := gatherOne_nonce_span os (fun o ho kind sp heq => (hsp o ho kind sp heq).1)
                  { header := some H, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize }
                rw [← hgot'] at hgh hgs hgt hgn
                simp only [↓reduceIte] at hgn
                rw [hgh] at hread4
                obtain rfl := Option.some.inj (Library.ok_inj hread4)
                have hnonce_rfc : (if nonceVal = 0#u64 then none else some nonceVal.val) =
                    _root_.Link.Nd.Host.firstNonceSix (os.map (LinkNdOptionRead.meaning icmpU8)) ∧
                    nonceVal.val < 2 ^ 48 := by
                  unfold _root_.Link.Nd.Host.firstNonceSix
                  rw [LinkLayerReceive.firstNonceSpan_meaning]
                  cases hfn : LinkLayerReceive.firstNonceSpan os with
                  | none =>
                    rw [hfn] at hgn
                    rw [hgn.1, LinkLayerReceive.nonce_at_zero] at hnonce_at
                    obtain rfl := Library.ok_inj hnonce_at
                    exact ⟨by simp, by decide⟩
                  | some sp =>
                    rw [hfn] at hgn
                    have hmem := LinkLayerReceive.firstNonceSpan_mem hfn
                    have hbounds := hsp _ hmem fictionet_proto_link.ndp.option.NONCE sp rfl
                    obtain ⟨n0, hn0_ok, hn0_eq⟩ := LinkLayerReceive.nonce_at_spec sl sp.start sp.end
                      hbounds.1 hbounds.2.1 (by simpa [sl] using hbounds.2.2)
                    rw [hgn.1, hgn.2] at hnonce_at
                    obtain rfl := Library.ok_inj (hnonce_at.symm.trans hn0_ok)
                    refine ⟨by simpa [sl] using hn0_eq, ?_⟩
                    by_cases hz : nonceVal = 0#u64
                    · rw [hz]; decide
                    · simp only [hz, ↓reduceIte] at hn0_eq
                      unfold _root_.Link.Nd.Host.nonceSixOf at hn0_eq
                      split at hn0_eq
                      · dsimp only at hn0_eq
                        split at hn0_eq
                        · cases hn0_eq
                        · have hval := Option.some.inj hn0_eq
                          have h6 : ∀ bs : _root_.Link.Bytes,
                              _root_.Link.byteAt bs 0 * 2 ^ 40 + _root_.Link.byteAt bs 1 * 2 ^ 32 +
                              _root_.Link.byteAt bs 2 * 2 ^ 24 + _root_.Link.byteAt bs 3 * 2 ^ 16 +
                              _root_.Link.byteAt bs 4 * 2 ^ 8 + _root_.Link.byteAt bs 5 < 2 ^ 48 := fun bs => by
                            have hb : ∀ j, _root_.Link.byteAt bs j < 256 := fun j => UInt8.toNat_lt_size _
                            have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5
                            omega
                          exact hval.symm ▸ h6 _
                      · cases hn0_eq
                -- Unpack `LinkNdModel.ndModel = some (bodyView H, os.map meaning)`
                unfold LinkNdModel.ndModel at hndm
                split at hndm
                · cases hndm
                have hhop255 : env.hop_limit.val = 255 := Classical.not_not.mp ‹_›
                cases hk : _root_.Link.Nd.kindOf (_root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0) with
                | none => rw [hk] at hndm; cases hndm
                | some k =>
                  rw [hk] at hndm; dsimp only at hndm
                  split at hndm; · cases hndm
                  split at hndm; · cases hndm
                  have hcode0_spec : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 1 = 0 := Classical.not_not.mp ‹_›
                  split at hndm; · cases hndm
                  split at hndm; · cases hndm
                  have haddr_valid : LinkNdAddressFacts.AddressValid (_root_.Link.Nd.bodyOf k (icmpU8.map _root_.Link.ofWire)) ip.src ip.dst :=
                    Classical.not_not.mp ‹_›
                  cases hopt : LinkNdModel.optModel rx k ip.src ((icmpU8.map _root_.Link.ofWire).drop k.fixedLen) with
                  | none => rw [hopt] at hndm; cases hndm
                  | some os' =>
                    rw [hopt] at hndm; dsimp only at hndm
                    split at hndm
                    · rename_i hcsum
                      obtain ⟨hbody, hos_eq⟩ := Prod.mk.inj (Option.some.inj hndm)
                      obtain ⟨raws, hscan, husable, hdeliv⟩ := LinkNdModel.optModel_some rx k ip.src _ os' hopt
                      have hklen : k.fixedLen ≤ icmpU8.length := by
                        have hnot : ¬ (icmpU8.map _root_.Link.ofWire).length < k.fixedLen := ‹_›
                        simp at hnot; exact hnot
                      have hsplit_icmp : p.val.drop env.start.val = icmpU8 ++ p.val.drop env.end.val := by
                        dsimp only [icmpU8]
                        conv_rhs => rw [show p.val.drop env.end.val = (p.val.drop env.start.val).drop (env.end.val - env.start.val) by
                          rw [List.drop_drop]; congr 1; omega]
                        rw [List.take_append_drop]
                      have hopt_extract : ∀ (opt : fictionet_proto_link.ndp.NdOption) (kind_b : U8) (mac : Std.Array U8 6#usize),
                          8 ≤ k.fixedLen → opt ∈ os →
                          (LinkNdOptionRead.meaning icmpU8 opt =
                            if kind_b = 1#u8 then .sourceLinkAddr (mac.val.map _root_.Link.ofWire)
                            else .targetLinkAddr (mac.val.map _root_.Link.ofWire)) →
                          (kind_b = 1#u8 ∨ kind_b = 2#u8) →
                          ∃ opts rest, (p.val.drop env.start.val).drop 8 = opts ++ [kind_b, 1#u8] ++ mac.val ++ rest := by
                        intro opt kind_b mac h8k hmem hmean hkb
                        have hmem' : LinkNdOptionRead.meaning icmpU8 opt ∈ os' := by
                          rw [hos_eq]; exact List.mem_map_of_mem hmem
                        rw [hdeliv] at hmem'
                        obtain ⟨raw, hraw_f, hraw_i⟩ := List.mem_map.mp hmem'
                        have hraw_mem : raw ∈ raws := (List.mem_filter.mp hraw_f).1
                        obtain ⟨optsW, restW, hbytes, hblen, hlnz⟩ := scanOptions_mem_bytes hscan raw hraw_mem
                        have htype_body : raw.type = kind_b.val ∧ raw.body = mac.val.map _root_.Link.ofWire := by
                          rw [hmean] at hraw_i
                          unfold _root_.Link.Nd.interpret at hraw_i
                          rcases hkb with rfl | rfl
                          · simp only [↓reduceIte] at hraw_i
                            split at hraw_i
                            · exact ⟨‹_›, _root_.Link.Nd.Option'.sourceLinkAddr.inj hraw_i⟩
                            · split at hraw_i; · cases hraw_i
                              split at hraw_i; · (split at hraw_i <;> cases hraw_i)
                              split at hraw_i; · cases hraw_i
                              split at hraw_i; · (split at hraw_i <;> cases hraw_i)
                              cases hraw_i
                          · simp only [show ¬ (2#u8 = 1#u8) by decide, ↓reduceIte] at hraw_i
                            split at hraw_i
                            · cases hraw_i
                            · split at hraw_i
                              · exact ⟨‹_›, _root_.Link.Nd.Option'.targetLinkAddr.inj hraw_i⟩
                              · split at hraw_i; · (split at hraw_i <;> cases hraw_i)
                                split at hraw_i; · cases hraw_i
                                split at hraw_i; · (split at hraw_i <;> cases hraw_i)
                                cases hraw_i
                        have hraw_len1 : raw.len = 1 := by
                          have hl6 : raw.body.length = 6 := by rw [htype_body.2, List.length_map, mac.property]; rfl
                          omega
                        have hdrop_u8 : icmpU8.drop k.fixedLen =
                            optsW.map _root_.Link.toWire ++ [kind_b, 1#u8] ++ mac.val ++ restW.map _root_.Link.toWire := by
                          have hmap_eq := congrArg (List.map _root_.Link.toWire) hbytes
                          rw [← List.map_drop, map_toWire_ofWire_nd] at hmap_eq
                          rw [hmap_eq]
                          simp only [List.map_append, List.map_cons, List.map_nil, htype_body.1, hraw_len1,
                            htype_body.2, map_toWire_ofWire_nd]
                          have hk1 : _root_.Link.toWire (UInt8.ofNat kind_b.val) = kind_b := by
                            rcases hkb with rfl | rfl <;> rfl
                          have hk2 : _root_.Link.toWire (UInt8.ofNat 1) = 1#u8 := rfl
                          rw [hk1, hk2]
                        refine ⟨(icmpU8.drop 8).take (k.fixedLen - 8) ++ optsW.map _root_.Link.toWire,
                          restW.map _root_.Link.toWire ++ p.val.drop env.end.val, ?_⟩
                        rw [hsplit_icmp, List.drop_append_of_le_length (by omega)]
                        have hsplit8 : icmpU8.drop 8 =
                            (icmpU8.drop 8).take (k.fixedLen - 8) ++ optsW.map _root_.Link.toWire ++
                            [kind_b, 1#u8] ++ mac.val ++ restW.map _root_.Link.toWire := by
                          conv_lhs => rw [← List.take_append_drop (k.fixedLen - 8) (icmpU8.drop 8)]
                          rw [List.drop_drop, show 8 + (k.fixedLen - 8) = k.fixedLen by omega, hdrop_u8]
                          simp [List.append_assoc]
                        conv_lhs => rw [hsplit8]
                        simp [List.append_assoc]
                      have hbyte0 : ∀ n : Nat, _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 = n →
                          byte (p.val.drop env.start.val) 0 = n := fun n hn => by
                        rw [hsplit_icmp]
                        unfold byte; rw [List.getD_eq_getElem?_getD,
                          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
                        unfold _root_.Link.byteAt at hn
                        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                          List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some] at hn
                        exact hn
                      have hpart8 : ∀ (target : U128), 24 ≤ icmpU8.length →
                          _root_.Link.Nd.ip6At (icmpU8.map _root_.Link.ofWire) 8 = LinkWire.ip6 target.val →
                          part (p.val.drop env.start.val) 8 16 = (core.num.U128.to_be_bytes target).val := fun target h24 hip8 => by
                        rw [hsplit_icmp]
                        have hp : part (icmpU8 ++ p.val.drop env.end.val) 8 16 = part icmpU8 8 16 := by
                          unfold part; rw [List.drop_append_of_le_length (by omega),
                            List.take_append_of_le_length (by simp; omega)]
                        rw [hp]
                        have hip8' : _root_.Link.Nd.ip6At (icmpU8.map _root_.Link.ofWire) 8 = LinkLayerState.ip6Of target := by
                          rw [hip8, ← LinkRfc.ip6At_beBytes]; rfl
                        exact ip6At_to_part icmpU8 8 h24 target hip8'
                      have hbyte_u8 : ∀ idx n, idx < icmpU8.length →
                          _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) idx = n → byte icmpU8 idx = n := fun idx n hi hn => by
                        unfold byte; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                        unfold _root_.Link.byteAt at hn
                        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
                          Option.map_some, Option.getD_some] at hn
                        exact hn
                      have hcsum_u8 : Wire.onesSum (pseudo icmpU8.length (core.num.U128.to_be_bytes env.source).val
                          (core.num.U128.to_be_bytes env.destination).val ++ icmpU8) = 65535 :=
                        checksumValid_to_onesSum env.source env.destination icmpU8 (by
                          simpa [_root_.Link.Nd.checksumValid, _root_.Link.Nd.IpFields.pseudoDestination, ip] using hcsum)
                      refine ⟨hhop255, fun hrs => ?_, ?_, ?_, ?_⟩
                      · dsimp only at hrs; rw [hrs] at hbody
                        have hk_rs : k = .routerSolicitation := by cases k <;> simp [_root_.Link.Nd.bodyOf, LinkNdValidate.bodyView] at hbody; rfl
                        subst hk_rs
                        have hb0 : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 = 133 := by unfold _root_.Link.Nd.kindOf at hk; split at hk <;> cases hk; assumption
                        exact ⟨hbyte0 133 hb0, fun mac hmac => (hgs mac hmac).elim (fun hc => by cases hc) fun hmem =>
                          hopt_extract (.SourceLinkLayer mac) 1#u8 mac (by decide) hmem (by simp [LinkNdOptionRead.meaning]) (Or.inl rfl)⟩
                      · intro target hns
                        dsimp only at hns; rw [hns] at hbody
                        have hk_ns : k = .neighborSolicitation := by
                          cases k <;> simp [_root_.Link.Nd.bodyOf, LinkNdValidate.bodyView] at hbody; rfl
                        subst hk_ns
                        have hb0 : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 = 135 := by
                          unfold _root_.Link.Nd.kindOf at hk; split at hk <;> cases hk; assumption
                        have htarget : _root_.Link.Nd.ip6At (icmpU8.map _root_.Link.ofWire) 8 = LinkWire.ip6 target.val := by
                          simpa [_root_.Link.Nd.bodyOf, LinkNdValidate.bodyView] using hbody
                        have hk24 : 24 ≤ icmpU8.length := hklen
                        have hpart_u8 : part icmpU8 8 16 = (core.num.U128.to_be_bytes target).val :=
                          ip6At_to_part icmpU8 8 hk24 target (by rw [htarget, ← LinkRfc.ip6At_beBytes]; rfl)
                        have hscan24 : _root_.Link.Nd.scanOptions ((icmpU8.drop 24).map _root_.Link.ofWire) = (raws, none) := by
                          rwa [List.map_drop]
                        obtain ⟨optNonce, hasSlla, hndOpt, hhasSlla, hfindNonce⟩ :=
                          ndOptions_of_scanOptions 135 hscan24 (fun h => by cases h)
                        have hfind_deliv_iff : ∀ (rs : List _root_.Link.Nd.RawOption),
                            (LinkNdModel.delivered rx .neighborSolicitation rs).find?
                              (fun o => o.type == _root_.Link.Nd.optNonce) =
                            (rs.find? (fun x => x.type == 14)).map _root_.Link.Nd.interpret := fun rs => by
                          induction rs with
                          | nil => rfl
                          | cons x xs ihx =>
                            simp only [List.find?_cons]
                            by_cases hx14 : (x.type == 14) = true
                            · rw [hx14]
                              have hx14' : x.type = 14 := beq_iff_eq.mp hx14
                              have hkeep : ((_root_.Link.Nd.Kind.neighborSolicitation.usesWithNonce true).contains x.type &&
                                  !_root_.Link.Nd.mustIgnoreConfigured rx (_root_.Link.Nd.interpret x)) = true := by
                                simp [hx14', _root_.Link.Nd.Kind.usesWithNonce, _root_.Link.Nd.interpret,
                                  _root_.Link.Nd.mustIgnoreConfigured, _root_.Link.Nd.optNonce,
                                  _root_.Link.Nd.optSourceLinkAddr, _root_.Link.Nd.optTargetLinkAddr,
                                  _root_.Link.Nd.optPrefixInfo, _root_.Link.Nd.optRedirectedHeader, _root_.Link.Nd.optMtu]
                              unfold LinkNdModel.delivered
                              rw [List.filter_cons, hkeep]
                              simp [LinkNdModel.interpret_type, hx14', _root_.Link.Nd.optNonce]
                            · have hx14f : (x.type == 14) = false := Bool.eq_false_iff.mpr hx14
                              rw [hx14f]
                              simp only [LinkNdModel.delivered, List.filter_cons]
                              split
                              · simp only [List.map_cons, List.find?_cons, LinkNdModel.interpret_type]
                                rw [show (x.type == _root_.Link.Nd.optNonce) = false from hx14f]; exact ihx
                              · exact ihx
                        have hbe6 : ∀ (rb : _root_.Link.Bytes), rb.length = 6 →
                            Wire.beNat (rb.map _root_.Link.toWire) =
                              _root_.Link.byteAt rb 0 * 2 ^ 40 + _root_.Link.byteAt rb 1 * 2 ^ 32 +
                              _root_.Link.byteAt rb 2 * 2 ^ 24 + _root_.Link.byteAt rb 3 * 2 ^ 16 +
                              _root_.Link.byteAt rb 4 * 2 ^ 8 + _root_.Link.byteAt rb 5 := fun rb hlen6 => by
                          rcases rb with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;>
                            simp at hlen6
                          have htw : ∀ b : UInt8, (_root_.Link.toWire b).val = b.toNat := fun _ => rfl
                          simp [Wire.beNat, _root_.Link.byteAt, htw]; omega
                        refine ⟨hbyte0 135 hb0, hpart8 target hk24 htarget, fun mac hmac => ?_,
                          hk24, hbyte_u8 0 135 (by omega) hb0, hbyte_u8 1 0 (by omega) hcode0_spec,
                          hpart_u8, hcsum_u8, optNonce, hasSlla, hndOpt, fun hsrc0 => ?_, fun n hn_eq => ?_, fun hnz_rd => ?_⟩
                        · rcases hgs mac hmac with hc | hmem
                          · cases hc
                          · exact hopt_extract (.SourceLinkLayer mac) 1#u8 mac (by decide) hmem
                              (by simp [LinkNdOptionRead.meaning]) (Or.inl rfl)
                        · have hunsp : _root_.Link.Nd.isUnspecified ip.src = true := by
                            dsimp only [ip]; rw [hsrc0]; exact (LinkNdAddressFacts.unspecified 0 (by decide)).trans rfl
                          constructor
                          · rw [hhasSlla]; apply List.any_eq_false.mpr; intro r hr
                            have hs0 := (husable r hr).1
                            simp [LinkNdModel.slla, _root_.Link.Nd.optSourceLinkAddr, hunsp] at hs0
                            intro h; exact hs0 (beq_iff_eq.mp h)
                          · rw [hbody] at haddr_valid
                            have hsol := haddr_valid.2 hunsp
                            have hdst_bytes : (core.num.U128.to_be_bytes env.destination).val =
                                ip.dst.toList.map _root_.Link.toWire := by
                              rw [CodecMeaning.u128_to_be_bytes, LinkWire.ip6_bytes]
                            unfold _root_.Link.Nd.isSolicitedNode at hsol
                            simp only [beq_iff_eq] at hsol
                            rw [hdst_bytes]; unfold part
                            apply List.ext_getElem
                            · simp
                            · intro j hj1 _
                              have hj13 : j < 13 := by simp at hj1; exact hj1
                              have hget_ip : (ip.dst.toList.map _root_.Link.toWire)[j]'(by simp; omega) =
                                  _root_.Link.toWire (ip.dst[j]'(by omega)) := by simp
                              simp only [List.getElem_take, List.getElem_drop, Nat.zero_add, hget_ip]
                              rw [← hsol]; simp only [_root_.Link.Nd.solicitedNode, Vector.getElem_ofFn, hj13, ↓reduceIte]
                              rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
                        · cases hf : raws.find? (fun r => r.type == 14) with
                          | none => rw [hf] at hfindNonce; rw [hfindNonce] at hn_eq; cases hn_eq
                          | some r =>
                            rw [hf] at hfindNonce
                            have hfind_deliv := (hfind_deliv_iff raws).trans (by rw [hf])
                            dsimp only at hfindNonce
                            have h16_cond : (r.len == 1 && r.body.map _root_.Link.toWire != List.replicate 6 0#u8) = true := by
                              by_cases hc : (r.len == 1 && r.body.map _root_.Link.toWire != List.replicate 6 0#u8) = true
                              · exact hc
                              · rw [ite_eq_right hc] at hfindNonce; rw [hfindNonce] at hn_eq; cases hn_eq
                            rw [ite_eq_left h16_cond] at hfindNonce
                            have hn_body : n = r.body.map _root_.Link.toWire := Option.some.inj (hn_eq.symm.trans hfindNonce)
                            have hlen1 : r.len = 1 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h16_cond).1
                            have hne0_b : r.body.map _root_.Link.toWire ≠ List.replicate 6 0#u8 :=
                              bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h16_cond).2
                            have hr_mem : r ∈ raws := List.mem_of_find?_eq_some hf
                            have hr_t14 : r.type = 14 := beq_iff_eq.mp (by simpa using List.find?_some hf)
                            have hr_blen : r.body.length = 6 := by
                              obtain ⟨_, _, _, hbl, _⟩ := scanOptions_mem_bytes hscan r hr_mem; omega
                            have hinterp : _root_.Link.Nd.interpret r = .unrecognized 14 r.body := by
                              simp [_root_.Link.Nd.interpret, hr_t14, _root_.Link.Nd.optSourceLinkAddr,
                                _root_.Link.Nd.optTargetLinkAddr, _root_.Link.Nd.optPrefixInfo,
                                _root_.Link.Nd.optRedirectedHeader, _root_.Link.Nd.optMtu]
                            have hfirst : _root_.Link.Nd.Host.firstNonceSix (os.map (LinkNdOptionRead.meaning icmpU8)) =
                                _root_.Link.Nd.Host.nonceSixOf r.body := by
                              rw [← hos_eq, hdeliv]; unfold _root_.Link.Nd.Host.firstNonceSix
                              rw [hfind_deliv]; simp only [Option.map_some, hinterp]
                            have hbe_nz : Wire.beNat (r.body.map _root_.Link.toWire) ≠ 0 := by
                              intro hz; apply hne0_b
                              have h1 := Wire.beBytes_beNat (r.body.map _root_.Link.toWire)
                              rw [hz, List.length_map, hr_blen] at h1; exact h1.symm
                            have hnsix : _root_.Link.Nd.Host.nonceSixOf r.body =
                                some (Wire.beNat (r.body.map _root_.Link.toWire)) := by
                              unfold _root_.Link.Nd.Host.nonceSixOf
                              rw [ite_eq_left hr_blen, ← hbe6 r.body hr_blen, ite_eq_right hbe_nz]
                            have hnr := hnonce_rfc.1
                            rw [hfirst, hnsix] at hnr
                            have hnv_nz : nonceVal ≠ 0#u64 := fun hz => by rw [hz] at hnr; simp at hnr
                            simp only [hnv_nz, ↓reduceIte] at hnr
                            have hnv_eq : nonceVal.val = Wire.beNat (r.body.map _root_.Link.toWire) := Option.some.inj hnr
                            refine ⟨hnv_nz, hnonce_rfc.2, ?_⟩
                            rw [hn_body, hnv_eq]
                            have hrt := Wire.beBytes_beNat (r.body.map _root_.Link.toWire)
                            rw [List.length_map, hr_blen] at hrt; exact hrt.symm
                        · have hnr := hnonce_rfc.1
                          simp only [hnz_rd, ↓reduceIte] at hnr
                          rw [← hos_eq, hdeliv] at hnr
                          unfold _root_.Link.Nd.Host.firstNonceSix at hnr
                          rw [hfind_deliv_iff raws] at hnr
                          cases hf : raws.find? (fun r => r.type == 14) with
                          | none => rw [hf] at hnr; cases hnr
                          | some r =>
                            rw [hf] at hnr hfindNonce
                            have hr_mem : r ∈ raws := List.mem_of_find?_eq_some hf
                            have hr_t14 : r.type = 14 := beq_iff_eq.mp (by simpa using List.find?_some hf)
                            have hinterp : _root_.Link.Nd.interpret r = .unrecognized 14 r.body := by
                              simp [_root_.Link.Nd.interpret, hr_t14, _root_.Link.Nd.optSourceLinkAddr,
                                _root_.Link.Nd.optTargetLinkAddr, _root_.Link.Nd.optPrefixInfo,
                                _root_.Link.Nd.optRedirectedHeader, _root_.Link.Nd.optMtu]
                            simp only [Option.map_some, hinterp] at hnr
                            unfold _root_.Link.Nd.Host.nonceSixOf at hnr
                            split at hnr
                            · rename_i hr_blen
                              dsimp only at hnr
                              split at hnr
                              · cases hnr
                              · rename_i hne0_n
                                have hval_eq : nonceVal.val = Wire.beNat (r.body.map _root_.Link.toWire) := by
                                  rw [hbe6 r.body hr_blen]; exact Option.some.inj hnr
                                have hlen1 : r.len = 1 := by
                                  obtain ⟨_, _, _, hbl, _⟩ := scanOptions_mem_bytes hscan r hr_mem; omega
                                have hne0_b : r.body.map _root_.Link.toWire ≠ List.replicate 6 0#u8 := fun heq => by
                                  have h1 := congrArg Wire.beNat heq
                                  rw [show Wire.beNat (List.replicate 6 0#u8) = 0 by decide] at h1
                                  exact hne0_n (by rw [← hbe6 r.body hr_blen, h1])
                                have hrt : r.body.map _root_.Link.toWire = Wire.beBytes 6 nonceVal.val := by
                                  rw [hval_eq]
                                  have := Wire.beBytes_beNat (r.body.map _root_.Link.toWire)
                                  rw [List.length_map, hr_blen] at this; exact this.symm
                                dsimp only at hfindNonce
                                rw [hfindNonce, hlen1, beq_self_eq_true, bne_iff_ne.mpr hne0_b, Bool.and_self, hrt]; rfl
                            · cases hnr
                      · intro router solicited overrides target hna
                        dsimp only at hna; rw [hna] at hbody
                        have hk_na : k = .neighborAdvertisement := by
                          cases k <;> simp [_root_.Link.Nd.bodyOf, LinkNdValidate.bodyView] at hbody; rfl
                        subst hk_na
                        have hb0 : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 = 136 := by
                          unfold _root_.Link.Nd.kindOf at hk; split at hk <;> cases hk; assumption
                        have hna_inj := _root_.Link.Nd.Body.na.inj hbody
                        have htarget : _root_.Link.Nd.ip6At (icmpU8.map _root_.Link.ofWire) 8 = LinkWire.ip6 target.val :=
                          hna_inj.2.2.2
                        have hk24 : 24 ≤ icmpU8.length := hklen
                        have hpart_u8 : part icmpU8 8 16 = (core.num.U128.to_be_bytes target).val :=
                          ip6At_to_part icmpU8 8 hk24 target (by rw [htarget, ← LinkRfc.ip6At_beBytes]; rfl)
                        have hscan24 : _root_.Link.Nd.scanOptions ((icmpU8.drop 24).map _root_.Link.ofWire) = (raws, none) := by
                          rwa [List.map_drop]
                        have htlla_len1 : 136 = 136 → ∀ r ∈ raws, r.type = 2 → r.len = 1 := fun _ r hr hr2 => by
                          have hu := (husable r hr).2 (by rw [hr2]; decide)
                          have hinterp : _root_.Link.Nd.interpret r = .targetLinkAddr r.body := by
                            simp [_root_.Link.Nd.interpret, hr2, _root_.Link.Nd.optSourceLinkAddr, _root_.Link.Nd.optTargetLinkAddr]
                          rw [hinterp] at hu
                          simp only [_root_.Link.Nd.unusableOnEthernet, _root_.Link.Nd.ethLinkAddr] at hu
                          have hbl6 : r.body.length = 6 := by
                            by_contra hne; simp [hne] at hu
                          obtain ⟨_, _, _, hbl, _⟩ := scanOptions_mem_bytes hscan r hr; omega
                        obtain ⟨optNonce, hasSlla, hndOpt, _, _⟩ := ndOptions_of_scanOptions 136 hscan24 htlla_len1
                        refine ⟨hbyte0 136 hb0, hpart8 target hk24 htarget, fun mac hmac => ?_,
                          hk24, hbyte_u8 0 136 (by omega) hb0, hbyte_u8 1 0 (by omega) hcode0_spec,
                          hpart_u8, hcsum_u8, ⟨optNonce, hasSlla, hndOpt⟩, ?_⟩
                        · rcases hgt mac hmac with hc | hmem
                          · cases hc
                          · exact hopt_extract (.TargetLinkLayer mac) 2#u8 mac (by decide) hmem
                              (by simp [LinkNdOptionRead.meaning]) (Or.inr rfl)
                        · rw [hbody] at haddr_valid
                          by_cases hmc : byte (core.num.U128.to_be_bytes env.destination).val 0 = 0xff
                          · right
                            have hmc_ip : _root_.Link.Nd.isMulticast ip.dst = true := by
                              dsimp only [ip]
                              rw [LinkNdAddressFacts.multicast env.destination.val env.destination.hBounds]
                              apply decide_eq_true
                              rw [CodecMeaning.u128_to_be_bytes] at hmc
                              have hb : byte (Wire.beBytes 16 env.destination.val) 0 =
                                  (env.destination.val / 2 ^ 120) % 256 := by
                                unfold byte Wire.beBytes; simp [Wire.byte]; exact BitVec.toNat_ofNat _ 8
                              have hlt128 : env.destination.val < 2 ^ 128 := by
                                have := env.destination.hBounds; simp [UScalarTy.numBits] at this; exact this
                              omega
                            have hsol_f : solicited = false := by
                              cases hs : solicited with
                              | false => rfl
                              | true =>
                                have hnm := haddr_valid.2 hs
                                rw [hmc_ip] at hnm; cases hnm
                            have hfl : (_root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 4 / 64 % 2 == 1) = false := by
                              simpa [hsol_f] using hna_inj.2.1
                            have h4 : byte icmpU8 4 = _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 4 :=
                              hbyte_u8 4 _ (by omega) rfl
                            rw [h4]; have : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 4 / 64 % 2 ≠ 1 := fun h => by simp [h] at hfl
                            omega
                          · exact Or.inl hmc
                      · intro hnot_ns hnot_na
                        have hnot_k : k ≠ .neighborSolicitation ∧ k ≠ .neighborAdvertisement := by
                          cases H with
                          | NeighborSolicitation t => exact absurd rfl (hnot_ns t)
                          | NeighborAdvertisement r s o t => exact absurd rfl (hnot_na r s o t)
                          | RouterSolicitation => cases k <;> simp [_root_.Link.Nd.bodyOf, LinkNdValidate.bodyView] at hbody; exact ⟨by decide, by decide⟩
                          | RouterAdvertisement _ _ _ _ _ _ => cases k <;> simp [_root_.Link.Nd.bodyOf, LinkNdValidate.bodyView] at hbody; exact ⟨by decide, by decide⟩
                          | Redirect _ _ => cases k <;> simp [_root_.Link.Nd.bodyOf, LinkNdValidate.bodyView] at hbody; exact ⟨by decide, by decide⟩
                        have hb0_ne : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 ≠ 135 ∧
                            _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 ≠ 136 := by
                          constructor <;> intro heq <;> rw [heq] at hk
                          · exact hnot_k.1 (Option.some.inj hk).symm
                          · exact hnot_k.2 (Option.some.inj hk).symm
                        have hk1 : 0 < icmpU8.length := by cases k <;> simp [_root_.Link.Nd.Kind.fixedLen] at hklen <;> omega
                        exact ⟨fun h => hb0_ne.1 (by rwa [← hbyte_u8 0 _ hk1 rfl]),
                          fun h => hb0_ne.2 (by rwa [← hbyte_u8 0 _ hk1 rfl])⟩
                    · cases hndm

/-! ## 2. ND6 cache, own-table, and all-nodes helpers -/

theorem places_entry_some_row {s : PLink} {addr : U128} {en : nd.Entry}
    (h : nd.Nd.entry Effect.Places.placesMem s.nd addr = ok (some en)) :
    ∃ n ∈ s.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧ n.failed = false ∧ n.entry = en := by
  unfold nd.Nd.entry at h
  obtain ⟨idx, hpl, h⟩ := Library.bind_ok_inv h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  dsimp only at h
  rw [show Slice.len s.nd.cache.to_slice = 8#usize from
    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property])] at h
  by_cases h8 : idx = 8#usize
  · rw [ite_eq_left h8] at h; cases Library.ok_inj h
  · rw [ite_eq_right h8] at h
    obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hpl
    have hlt : idx.val < 8 := by have : idx.val ≠ 8 := fun hc => h8 (UScalar.eq_of_val_eq hc); omega
    obtain ⟨ha0, hmap⟩ := hfound hlt
    obtain ⟨n, hn, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hget⟩ := places_slice_get_eq s.nd.cache hn
    rw [hget] at hmap; have hna : n.address = addr := Option.some.inj hmap
    cases hf : n.failed with
    | true => rw [hf, ite_eq_left rfl] at h; cases Library.ok_inj h
    | false =>
      rw [hf, ite_eq_right Bool.false_ne_true] at h
      obtain rfl := Option.some.inj (Library.ok_inj h)
      exact ⟨n, List.mem_of_getElem? hget, hna, hna.symm ▸ ha0, hf, rfl⟩

theorem places_entry_resolved_reaches {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {addr : U128} {en : nd.Entry}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hent : nd.Nd.entry Effect.Places.placesMem s.nd addr = ok (some en))
    (hni : en.reach ≠ .Incomplete) :
    BroadcastFreeReaches p v (core.num.U128.to_be_bytes addr).val en.link.val := by
  have hres : nd.Nd.resolved Effect.Places.placesMem s.nd
      (core.num.U128.from_be_bytes (core.num.U128.to_be_bytes addr)) = ok (some en.link) := by
    rw [AddressOctets.u128_from_to]; unfold nd.Nd.resolved; rw [hent, Std.bind_ok]; dsimp only
    cases hrc : en.reach with
    | Incomplete => exact absurd hrc hni
    | Reachable | Stale | Delay | Probe => rw [Std.bind_ok, ite_eq_right Bool.false_ne_true]
  exact h.v6_resolved_reaches heth (core.num.U128.to_be_bytes addr) en.link hres

theorem places_own_place_found {s : PLink} {target : U128} {at_ : Usize}
    (hlen : s.nd.own_len.val ≤ 8) (hlt : at_.val < s.nd.own_len.val)
    (hpl : nd.Nd.own_place Effect.Places.placesMem s.nd target = ok at_) :
    ∃ o, s.nd.own.val[at_.val]? = some o ∧ o.address = target := by
  obtain ⟨owned, howned, _⟩ := Top.places_nd_owned_ok s.nd hlen
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hlen howned
  obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_in_loop_spec owned target owned.length 0#usize (by scalar_tac) (by scalar_tac)
  have hop : nd.Nd.own_place Effect.Places.placesMem s.nd target = ok idx := by
    unfold nd.Nd.own_place nd.own_place_in; rw [howned, Std.bind_ok]; exact hpost.run
  obtain rfl := Library.ok_inj (hpl.symm.trans hop)
  have hlt' : at_.val < owned.length := by rw [holen]; exact hlt
  have hfound := hpost.found hlt'
  rw [hoget at_.val hlt] at hfound
  exact hfound

end RouterProofs.Contained.Link
