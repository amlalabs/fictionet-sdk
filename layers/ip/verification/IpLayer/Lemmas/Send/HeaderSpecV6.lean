import IpLayer.Lemmas.Send.HeaderSpecV4
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Ip.Wake
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `header_spec_v6_now`, `header_spec_v6`, `header_spec`, `wrap_ipv4_admitted`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem header_spec_v6_now
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 16#usize) (nh : U128) (paths' : HostPaths)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hp0 : rq.protocol.val ≠ 0) (hp43 : rq.protocol.val ≠ 43)
    (hp44 : rq.protocol.val ≠ 44) (hp46 : rq.protocol.val ≠ 46)
    (hp50 : rq.protocol.val ≠ 50) (hp51 : rq.protocol.val ≠ 51)
    (hp59 : rq.protocol.val ≠ 59) (hp60 : rq.protocol.val ≠ 60)
    (hd0 : (core.num.U128.from_be_bytes da).val ≠ 0)
    (hd1 : (core.num.U128.from_be_bytes da).val ≠ 1)
    (hdmc : (core.num.U128.from_be_bytes da).val / 2 ^ 120 = 255 →
      (core.num.U128.from_be_bytes da).val / 2 ^ 112 % 16 ≠ 0)
    (hs1 : (core.num.U128.from_be_bytes sa).val ≠ 1)
    (hsmc : (core.num.U128.from_be_bytes sa).val / 2 ^ 120 ≠ 255)
    (hs_ok : ((core.num.U128.from_be_bytes sa).val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
      ((core.num.U128.from_be_bytes sa).val ≠ 0 ∧
        e6.any (fun e => e.address == core.num.U128.from_be_bytes sa) = true))
    (hfh_nh : FirstHop (hostOf c e4 e6 g4 g6) q.paths
      ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩
      (natBytes 16 nh.val))
    (hcache' : CacheAfterSend (hostOf c e4 e6 g4 g6) q.paths
      ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩
      (natBytes 16 nh.val) paths')
    (hpaths' : PathsInv c (redirOf s.host) paths')
    (found : Host.hop6_for mem s.host rq (core.num.U128.from_be_bytes da) =
      ok (.Ok (some (.V6 (core.num.U128.to_be_bytes nh)))))
    (hbig : ¬ rq.payload > s.host.payload_max.2)
    (hfit : rq.payload.val + 40 ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
      ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩)) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  unfold HeaderSpecProp
  obtain ⟨hmtu_lo, _⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hmost6_val := hinv.pmax.payload6
  have hle_pay : rq.payload.val ≤ 65535 := by
    have : rq.payload.val ≤ s.host.payload_max.2.val := by scalar_tac
    omega
  have hv6_send : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
  have hhdr6 : v6.HEADER = 40#usize := by
    unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  obtain ⟨hlu, hluv⟩ := length_u32_ok 40#usize (by scalar_tac)
  have hadd_spec : (UScalar.cast .U32 40#usize : U32) + rq.payload ⦃ x => x.val = 40 + rq.payload.val ⦄ := by
    step as ⟨x, hx⟩; rw [hx, hluv]; rfl
  obtain ⟨bytes6, hadd, hbytes6_val⟩ := ok_of_spec hadd_spec
  let hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
    ⟨40#usize, ⟨.V6 (core.num.U128.to_be_bytes nh), bytes6, rq.tos⟩, 0#usize⟩
  have header : header_to rq v6.HEADER s.host.payload_max.2
      (some (.V6 (core.num.U128.to_be_bytes nh))) = ok (.Now hd) := by
    rw [hhdr6]
    exact (IpEffect.header_to_effect _ _ _ _ _).mpr (.now hbig hlu hadd)
  have hhf : Host.header_for mem s.host rq = ok (.Now hd) :=
    (IpEffect.header_for_effect mem _ _ _).mpr (.v6 hdst_eq found header)
  refine ⟨.Now hd, { header_eq := hhf, now := ?_, later := (fun h => by cases h), never := fun _ h => by cases h }⟩
  intro hd' heq; injection heq with heq; subst heq
  refine ⟨by simp [hd]; omega, rfl, by simp [hd, hbytes6_val], ?_, ?_⟩
  · intro now t out _clock hout_len
    have hout_val : out.length = 40 + rq.payload.val := by simpa [hd, hbytes6_val] using hout_len
    have h40 : 40 ≤ out.length := by omega
    have hle_mtu6 : out.length ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 := by omega
    obtain ⟨out', hwb⟩ :=
      ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh out hsrc_eq hdst_eq
        h40 (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
    obtain ⟨eff, last6_new, hw6⟩ :=
      wrap6_no_routes mem c e4 e6 g4 g6 s q rq sa da now out out' hinv hsrc_eq hdst_eq hwb.write_eq
    let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
      { s with host := { s.host with now := eff, last6 := last6_new } }
    let fr : StackBoundary.Frame :=
      ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    have hfr_eq : fr = ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
      simp [fr, hd, addrOf, u128_to_be_bytes_wire]
    have hkey_eq : (⟨true, source6 fr.bytes, destination6 fr.bytes, trafficClass6 fr.bytes⟩ : PathKey) =
        ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩ := by
      simp [fr, hwb.source_eq, hwb.destination_eq, hwb.traffic_class_eq, ← u128_from_be_bytes_wire]
    have hfr_len : fr.bytes.length = out.length := by
      simp only [fr, wire_length]; exact hwb.length_eq
    have hhands : HandsLink6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths t fr paths' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hkey_eq, hfr_eq, Whole.firstHop_cfg6]; exact hfh_nh
      · rw [hkey_eq, hfr_eq]; exact hcache'
      · left; rw [hkey_eq, hfr_len]; omega
      · rw [hfr_len]; exact hle_mtu6
      · simp [fr, hd, hwb.traffic_class_eq]
    have hnofrag : chainHasFragment (v6NextHeader fr.bytes) (v6Payload fr.bytes) = false := by
      simp only [fr, hwb.next_header_eq]
      exact chainHasFragment_nonext _ _ hp0 hp43 hp44 hp51 hp60
    let q' : Whole.State :=
      { q with paths := paths', sent6 := q.sent6 ++ [(source6 fr.bytes, destination6 fr.bytes)] }
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent) q' := by
      refine Whole.StepSend6Facts.step (paths := paths') (sent6Frag' := q.sent6Frag)
          { ipv6 := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]),
            not_local_refused := (by intro h; cases h), result_up := Or.inl ⟨by simp, rfl⟩,
            df_honored := (fun _ _ => Or.inl ⟨rfl, by simp, fun x hx => by simp at hx; subst hx; exact hnofrag⟩),
            nd_no_fragment := (fun _ _ x hx => by simp at hx; subst hx; exact hnofrag),
            frames_sent := Or.inr (Or.inl ⟨fr, rfl, by rw [hfr_eq]; exact hwb.built, hhands, rfl⟩),
            state_eq := rfl }
    have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
      IpInvFrame.inv_frame hinv [.last6, .now] [.paths, .sent6]
          (by ip_frame_same)
          (by ip_frame_same)
          (by
            ip_frame_rest
            case last6 => exact hw6.last6
            case limitLeNow =>
              show s.host.limit.last.val ≤ eff.val; have := hinv.limitLeNow; have := hw6.now_val; omega
            case agedLe =>
              show q.aged ≤ eff.val; have := hinv.limitLeNow; have := hinv.agedLe; have := hw6.now_val; omega
            case nowBelowMax =>
              show eff.val < U64.max; have := hinv.nowBelowMax; have := hw6.now_val; omega
            case ident4Clock =>
              exact hinv.ident4Clock.advance (by
                show s.host.now.val ≤ eff.val
                have := hw6.now_val
                omega)
            case ident4Deadline =>
              exact hinv.ident4Deadline.trans (Nat.add_le_add_right (by
                show s.host.now.val ≤ eff.val
                have := hw6.now_val
                omega) _)
            case sent4Ids =>
              exact hinv.sent4Ids.advance (by
                show s.host.now.val ≤ eff.val
                have := hw6.now_val
                omega)
            case paths => exact hpaths'
            case pmtu => exact hinv.pmtu.withPaths hcache'.2.2.1)
    exact ⟨s', out', .send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent, q',
      hw6.wrap_eq, hwb.length_eq, hwb.drop_eq, hstep, rfl, rfl, rfl, rfl, rfl, hw6.now_val, rfl, rfl, rfl, hinv'⟩
  · have hbuf_max : 40 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
      rw [List.length_replicate]
      have h65u : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65575 ≤ Usize.max at h65u
      omega
    let buf := mkBuf 40 (List.replicate rq.payload.val 0) hbuf_max
    obtain ⟨out', hwb⟩ :=
      ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
        (by rw [mkBuf_length, List.length_replicate]; omega)
        (by rw [mkBuf_length, List.length_replicate]; omega)
        hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
    have hbuilt_buf := hwb.built
    have hdrop_buf : wire (buf.val.drop 40) = List.replicate rq.payload.val 0 := by
      rw [wire_drop]; exact mkBuf_drop 40 _ _
    rw [hdrop_buf] at hbuilt_buf
    have hnh_eq : addrOf hd.requested.next_hop = natBytes 16 nh.val := by
      simp [hd, addrOf, u128_to_be_bytes_wire]
    have hkey_eq : sendKey (sendOf rq (List.replicate rq.payload.val 0)) =
        ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
        RfcFormIpReading.ipAddrOf, ipWire_eq_wire, ← u128_from_be_bytes_wire]
    have hby_eq : hd.requested.bytes.val = (wire out'.val).length := by
      rw [wire_length, show out'.val.length = out'.length from rfl, hwb.length_eq, mkBuf_length,
        List.length_replicate]
      simp [hd, hbytes6_val]
    intro t why
    refine ⟨.send6Unsent t (sendOf rq (List.replicate rq.payload.val 0))
        (sendRefusalOf why) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
      Whole.StepSend6UnsentFacts.step
          { ipv6 := hv6_send, result_up := Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
            df_honored := (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
            first_hop := (by rw [hnh_eq, hkey_eq]; exact hfh_nh),
            built := ⟨⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩, hbuilt_buf, hby_eq, rfl⟩,
            state_eq := rfl },
      rfl, rfl, rfl, rfl, rfl⟩

private theorem header_spec_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (da : Std.Array U8 16#usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V6 da) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  unfold HeaderSpecProp
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hpmax := hinv.pmax.frame rfl rfl rfl
  have mkNever6Arg : ∀ (hv6 : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true)
      (hbad : ¬ ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (List.replicate rq.payload.val 0)) fr) (t : Nat),
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused .arguments] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none := by
    intro hv6 hbad t
    refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .arguments),
      Whole.StepSend6Facts.step (paths := q.paths) (sent6Frag' := q.sent6Frag)
          { ipv6 := hv6, not_local_refused := (by intro h; cases h),
            result_up := Or.inr ⟨rfl, Or.inl ⟨rfl, hbad⟩⟩,
            df_honored := (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)),
            nd_no_fragment := (fun _ _ _ hf => by cases hf), frames_sent := Or.inl ⟨rfl, rfl, rfl⟩,
            state_eq := (by cases q; simp) },
      rfl, rfl, rfl, rfl, rfl⟩
  set dst128 := core.num.U128.from_be_bytes da
  let boot6 : Bool := Initialization6Send (sendOf rq [])
  have hinit6 : ∀ r : fictionet_interface_datagrams.IpSend U32 Unit,
      r.initializing = rq.initializing → r.protocol = rq.protocol → r.hop_limit = rq.hop_limit →
      initialization6 r dst128 = ok boot6 :=
    fun r a b c => initialization6_eq rq r da [] hdst_eq a b c
  have hv6_send : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
  let most6 : U32 := s.host.payload_max.2
  have hmost6_val : most6.val = min ((q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 := hpmax.payload6
  have refusedBy : ∀ e, Host.route6_for mem s.host rq dst128 = ok (.Err e) →
      Host.header_for mem s.host rq = ok e := fun e route =>
    (IpEffect.header_for_effect mem _ _ _).mpr
      (.v6Refused hdst_eq ((IpEffect.hop6_for_effect mem _ _ _ _).mpr (.refused route)))
  cases hsrc_eq : rq.source with
  | V4 sa =>
    have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
      refusedBy _ ((IpEffect.route6_for_effect mem _ _ _ _).mpr (.v4Source hsrc_eq))
    refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
    intro f hf; injection hf with hf; subst hf
    exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
      have hlen := hb.2.1
      change (addrOf rq.source).length = 16 at hlen
      rw [hsrc_eq] at hlen
      change (wire sa.val).length = 16 at hlen
      rw [wire_length] at hlen
      have hsl : sa.val.length = 4 := by simp
      omega)
  | V6 sa =>
    set src128 := core.num.U128.from_be_bytes sa
    -- Protocol check (0, 43, 44, 46, 50, 51, 59, 60) — including RSVP 46!
    by_cases hbadp : rq.protocol.val = 0 ∨ rq.protocol.val = 43 ∨ rq.protocol.val = 44 ∨
        rq.protocol.val = 46 ∨ rq.protocol.val = 50 ∨ rq.protocol.val = 51 ∨
        rq.protocol.val = 59 ∨ rq.protocol.val = 60
    · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
        refusedBy _ ((IpEffect.route6_for_effect mem _ _ _ _).mpr (.extension hsrc_eq hbadp))
      refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
      intro f hf; injection hf with hf; subst hf
      exact mkNever6Arg hv6_send (fun ⟨fr, hb⟩ => by
        obtain ⟨pk, off, hbf6⟩ := hb.fields
        have henc := hbf6.encodes
        have htail := hbf6.tail_upper
        have hexts_nil := hbf6.no_options
        rcases hbadp with e | e | e | e | e | e | e | e
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_hop_by_hop; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_routing; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_fragment; simp_all
        · -- RSVP (protocol 46): `Ipv6Encodes` requires Hop-by-Hop Router Alert, but `pk.exts = []`!
          have hrsvp := henc.fields.router_alert off (by simpa [e, sendOf, RfcFormIpReading.ipSendOf] using htail)
          have hnil : pk.exts = [] := (hexts_nil rfl).1
          obtain ⟨ext, hext, _⟩ := hrsvp
          rw [hnil] at hext; cases hext
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_esp; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_auth; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_no_next; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).ne_destination; simp_all)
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
        rw [h15, Nat.and_two_pow_sub_one_eq_mod]
        change (dst128.val / 2 ^ 112 % 256) % 16 = _
        omega
      have hd_bad_iff : ((dst128 = 0#u128 || dst128 = 1#u128) || (d120 = 255#u128 && scope = 0#u8)) = true ↔
          (dst128.val = 0 ∨ dst128.val = 1 ∨ (dst128.val / 2 ^ 120 = 255 ∧ (dst128.val / 2 ^ 112) % 16 = 0)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h | h) | ⟨h1, h2⟩)
          · left; rw [h]; rfl
          · right; left; rw [h]; rfl
          · right; right; exact ⟨by rw [← hd120v, h1]; rfl, by rw [← hscope_val, h2]; rfl⟩
        · rintro (h | h | ⟨h1, h2⟩)
          · left; left; exact UScalar.eq_of_val_eq h
          · left; right; exact UScalar.eq_of_val_eq h
          · right; exact ⟨UScalar.eq_of_val_eq (by rw [hd120v, h1]; rfl),
              UScalar.eq_of_val_eq (by rw [hscope_val, h2]; rfl)⟩
      by_cases hdbad : dst128.val = 0 ∨ dst128.val = 1 ∨
          (dst128.val / 2 ^ 120 = 255 ∧ (dst128.val / 2 ^ 112) % 16 = 0)
      · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
          refusedBy _ ((IpEffect.route6_for_effect mem _ _ _ _).mpr
            (.badDestination hsrc_eq plain hd112 hd120 (hd_bad_iff.mpr hdbad)))
        refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
        intro f hf; injection hf with hf; subst hf
        exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
          obtain ⟨pk, _, hbf6⟩ := hb.fields
          have hmay := hbf6.may_send
          have hpkd := hbf6.dst_eq
          have hd_nat : pk.header.dst.toNat = dst128.val := by
            have h1 : pk.header.dst = addr6 (wire da.val) := by
              simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hpkd
            rw [← u128_from_be_bytes_wire da, addr6_natBytes] at h1
            exact congrArg BitVec.toNat h1
          rcases hdbad with e | e | ⟨h1, h2⟩
          · exact hmay.2.2.1 (by rw [hd_nat, e]; rfl)
          · exact (hmay.fields.loopback_off_network rfl).2 (by rw [hd_nat, e]; rfl)
          · exact hmay.fields.dest_scope_ok ⟨by unfold v6IsMulticast; rw [hd_nat]; exact decide_eq_true h1,
              by unfold v6MulticastScope; rw [hd_nat]; exact h2⟩)
      · have hd_ok : ¬ IpEffect.destinationRefused6 dst128 d112 d120 :=
          fun h => hdbad (hd_bad_iff.mp h)
        push Not at hdbad
        obtain ⟨hd0, hd1, hdmc⟩ := hdbad
        have hs_bad_iff : (src128 = 1#u128 || s120 = 255#u128) = true ↔
            (src128.val = 1 ∨ src128.val / 2 ^ 120 = 255) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (h | h)
            · left; rw [h]; rfl
            · right; rw [← hs120v, h]; rfl
          · rintro (h | h)
            · left; exact UScalar.eq_of_val_eq h
            · right; exact UScalar.eq_of_val_eq (by rw [hs120v, h]; rfl)
        by_cases hsbad : src128.val = 1 ∨ src128.val / 2 ^ 120 = 255
        · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
            refusedBy _ ((IpEffect.route6_for_effect mem _ _ _ _).mpr
              (.badSource hsrc_eq plain hd112 hd120 hd_ok hs120 (hs_bad_iff.mpr hsbad)))
          refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
            obtain ⟨pk, _, hbf6⟩ := hb.fields
            have hmay := hbf6.may_send
            have hpks := hbf6.src_eq
            have hs_nat : pk.header.src.toNat = src128.val := by
              have h1 : pk.header.src = addr6 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hpks
              rw [← u128_from_be_bytes_wire sa, addr6_natBytes] at h1
              exact congrArg BitVec.toNat h1
            rcases hsbad with e | e
            · exact (hmay.fields.loopback_off_network rfl).1 (by rw [hs_nat, e]; rfl)
            · have hnm := hmay.2.1; unfold v6IsMulticast at hnm; rw [hs_nat, e] at hnm; cases hnm)
        · have hs_fine : ¬ IpEffect.sourceRefused6 src128 s120 := fun h => hsbad (hs_bad_iff.mp h)
          have checked : ∀ r, IpEffect.Pick6 mem s.host rq src128 dst128 r →
              Host.route6_for mem s.host rq dst128 = ok r := fun r pick =>
            (IpEffect.route6_for_effect mem _ _ _ _).mpr
              (.checked hsrc_eq plain hd112 hd120 hd_ok hs120 hs_fine pick)
          push Not at hsbad
          obtain ⟨hs1, hsmc⟩ := hsbad
          by_cases hs0_noinit : src128 = 0#u128 ∧ boot6 = false
          · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
              refusedBy _ (checked _ (.unspecifiedRefused hs0_noinit.1
                (by rw [hinit6 rq rfl rfl rfl, hs0_noinit.2])))
            refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
              obtain ⟨_, _, hbf6⟩ := hb.fields
              have hu := hbf6.unspecified_initializing
              have hun : unspecified6 (wire sa.val) = true := by
                rw [← u128_from_be_bytes_wire sa, show core.num.U128.from_be_bytes sa = 0#u128 from hs0_noinit.1]
                decide
              have := hu (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire, hun])
              rw [init6_payload rq _ []] at this
              have hf : boot6 = false := hs0_noinit.2
              simp only [boot6] at hf
              rw [hf] at this; cases this)
          · -- Check whether source is unheld non-zero (`Sending.Later`)!
            by_cases hsrc_later : src128 ≠ 0#u128 ∧ e6.any (fun e => e.address == src128) = false
            · obtain ⟨hsne0, hnotheld⟩ := hsrc_later
              obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec mem s.host s6 hs6 hs6le src128)
              have hb_false : b = false := by
                rw [hs6eq] at hbv; rw [hbv]
                have heq : (e6.any fun c => decide (c.address = src128)) = (e6.any fun e => e.address == src128) := by
                  apply List.any_congr rfl; intro e; by_cases h : e.address = src128 <;> simp [h]
                rw [heq]; exact hnotheld
              have hcache : IpEffect.cachedHop6 s.host.last6 src128 dst128 = none := by
                rcases hlast6_eq : s.host.last6 with ⟨lsrc, ldst, lhop⟩
                cases lhop with
                | none => simp only [IpEffect.cachedHop6]
                | some nh0 =>
                  simp only [IpEffect.cachedHop6]
                  split
                  · next hhit =>
                    obtain ⟨rfl, _⟩ := hhit
                    have hh := (hinv.last6 src128 ldst nh0 hlast6_eq).1
                    have hhh : e6.any (fun e => e.address == src128) = true := by
                      simpa [beq_iff_eq] using hh
                    rw [hnotheld] at hhh; cases hhh
                  · rfl
              have hhf : Host.header_for mem s.host rq = ok .Later :=
                refusedBy _ (checked _ (.lookup hsne0 hcache (.later (by rw [hb, hb_false])
                  (IpLayerAnyIpOff.any_ip_ours6_off mem s.host src128 (by rw [hcfg]; exact hinv.anyIpOff)))))
              refine ⟨.Later, { header_eq := hhf, now := (fun _ h => by cases h), later := ?_, never := fun _ h => by cases h }⟩
              exact fun _ => header_spec_later mem s rq hhf hinv.owed
            · -- Source is valid (`0` with `initializing = true`, or held in `e6`):
              have hs_ok : (src128.val = 0 ∧ boot6 = true) ∨
                  (src128.val ≠ 0 ∧ e6.any (fun e => e.address == src128) = true) := by
                by_cases hz : src128 = 0#u128
                · left
                  have hinit : boot6 = true := by
                    cases h : boot6
                    · exact absurd ⟨hz, h⟩ hs0_noinit
                    · rfl
                  exact ⟨by rw [hz]; rfl, hinit⟩
                · right
                  have hh : e6.any (fun e => e.address == src128) = true := by
                    cases h : e6.any (fun e => e.address == src128)
                    · exact absurd ⟨hz, h⟩ hsrc_later
                    · rfl
                  exact ⟨fun e => hz (UScalar.eq_of_val_eq e), hh⟩
              obtain ⟨hop, hnh6, hhop_eq⟩ := ok_of_spec (next_hop6_spec mem s.host s6 hs6 hs6le hinv.routes6Empty dst128)
              rw [hcfg, hs6eq] at hhop_eq
              have hhop6_ok : Host.route6_for mem s.host rq dst128 = ok (.Ok hop) := by
                refine checked _ ?_
                rcases hs_ok with ⟨hz, hinit⟩ | ⟨hnz, hheld⟩
                · exact .unspecified (UScalar.eq_of_val_eq hz) (by rw [hinit6 rq rfl rfl rfl, hinit]) hnh6
                · have hne : src128 ≠ 0#u128 := fun e => hnz (by rw [e]; rfl)
                  obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec mem s.host s6 hs6 hs6le src128)
                  have hb_true : b = true := by
                    rw [hs6eq] at hbv; rw [hbv]
                    have heq : (e6.any fun c => decide (c.address = src128)) = (e6.any fun e => e.address == src128) := by
                      apply List.any_congr rfl; intro e; by_cases h : e.address = src128 <;> simp [h]
                    rw [heq]; exact hheld
                  have holds : Host.holds6 mem s.host src128 = ok true := by rw [hb, hb_true]
                  rcases hlast6_eq : s.host.last6 with ⟨lsrc, ldst, lhop⟩
                  cases lhop with
                  | none =>
                    exact .lookup hne (by simp only [IpEffect.cachedHop6, hlast6_eq]) (.held holds hnh6)
                  | some nh0 =>
                    by_cases hhit : lsrc = src128 ∧ ldst = dst128
                    · obtain ⟨rfl, rfl⟩ := hhit
                      have h6eq := (hinv.last6 src128 dst128 nh0 hlast6_eq).2
                      rw [h6eq, Option.map_some] at hhop_eq
                      subst hhop_eq
                      exact .cached hne (by simp only [IpEffect.cachedHop6, hlast6_eq, and_self, ↓reduceIte])
                        (addrOf_v6 nh0).1
                    · exact .lookup hne (by simp only [IpEffect.cachedHop6, hlast6_eq, hhit, ↓reduceIte])
                        (.held holds hnh6)
              have hfh6 := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                (wire sa.val) dst128 rq.tos.val
              cases hhop_case : hop6Of c.gateway6 e6 dst128 with
              | none =>
                rw [hhop_case] at hhop_eq hfh6
                simp only [Option.map_none] at hhop_eq
                subst hhop_eq
                obtain ⟨_, cap, _⟩ :=
                  payload_max6_spec mem c e4 e6 g4 g6 s q hinv aged dst128 (wire sa.val) rq.tos.val
                have hhf : Host.header_for mem s.host rq = ok (.Never .NoRoute) :=
                  (IpEffect.header_for_effect mem _ _ _).mpr (.v6 hdst_eq
                    ((IpEffect.hop6_for_effect mem _ _ _ _).mpr (.noHop hhop6_ok cap))
                    ((IpEffect.header_to_effect _ _ _ _ _).mpr .noRoute))
                refine ⟨.Never .NoRoute, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
                intro f hf t; injection hf with hf; subst hf
                have hno : ¬ ∃ nh, FirstHop (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths
                    (sendKey (sendOf rq (List.replicate rq.payload.val 0))) nh := by
                  simpa [Whole.firstHop_cfg6, sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire] using hfh6
                refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .noRoute),
                  Whole.StepSend6Facts.step (paths := q.paths) (sent6Frag' := q.sent6Frag)
                      { ipv6 := hv6_send, not_local_refused := (by intro h; cases h),
                        result_up := Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, hno⟩)⟩,
                        df_honored := (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
                        nd_no_fragment := (fun _ _ _ hf => by cases hf),
                        frames_sent := Or.inl ⟨rfl, rfl, rfl⟩, state_eq := (by cases q; simp) },
                  rfl, rfl, rfl, rfl, rfl⟩
              | some nh =>
                rw [hhop_case] at hhop_eq hfh6
                simp only [Option.map_some] at hhop_eq
                subst hhop_eq
                obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh6
                obtain ⟨r6, hr6, hr6v⟩ :=
                  payload_max6_spec mem c e4 e6 g4 g6 s q hinv aged dst128 (wire sa.val) rq.tos.val
                have hr6_le : r6.val ≤ most6.val := payloadWithinLinkCap hmost6_val hr6v
                have hkey : sendKey (sendOf rq (List.replicate rq.payload.val 0)) =
                    ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
                by_cases hbig : rq.payload > r6
                · have hgt : r6.val < rq.payload.val := hbig
                  have hhf : Host.header_for mem s.host rq = ok (.Never (.TooLarge r6)) :=
                    (IpEffect.header_for_effect mem _ _ _).mpr (.v6Refused hdst_eq
                      ((IpEffect.hop6_for_effect mem _ _ _ _).mpr (.tooLarge hhop6_ok hr6 hbig)))
                  refine ⟨.Never (.TooLarge r6), { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
                  intro f hf t; injection hf with hf; subst hf
                  have hfh_key : FirstHop (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths
                      (sendKey (sendOf rq (List.replicate rq.payload.val 0))) (natBytes 16 nh.val) := by
                    simpa [Whole.firstHop_cfg6, sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                      RfcFormIpReading.ipAddrOf, ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire] using hfh_nh
                  have hbuilt_disj :
                      ((∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (List.replicate rq.payload.val 0)) fr) ∧
                        ∀ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (List.replicate rq.payload.val 0)) fr →
                          min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
                            (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                              (sendKey (sendOf rq (List.replicate rq.payload.val 0)))) < fr.bytes.length) ∨
                      ((sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 ∧
                        ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6)
                          { sendOf rq (List.replicate rq.payload.val 0) with payload := [] } fr) := by
                    by_cases h65 : rq.payload.val ≤ 65535
                    · left
                      have hbuf_max : 40 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
                        rw [List.length_replicate]
                        have h65u : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
                        change 65575 ≤ Usize.max at h65u
                        omega
                      let buf := mkBuf 40 (List.replicate rq.payload.val 0) hbuf_max
                      obtain ⟨_, hwb⟩ :=
                        ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
                          (by rw [mkBuf_length, List.length_replicate]; omega)
                          (by rw [mkBuf_length, List.length_replicate]; omega)
                          hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                      have hbuilt_buf := hwb.built
                      have hdrop_buf : wire (buf.val.drop 40) = List.replicate rq.payload.val 0 := by
                        rw [wire_drop]; exact mkBuf_drop 40 _ _
                      rw [hdrop_buf] at hbuilt_buf
                      refine ⟨⟨_, hbuilt_buf⟩, ?_⟩
                      intro fr hbf
                      have hge := ipv6_built_bytes_ge _ _ _ hbf
                      have hplen : (sendOf rq (List.replicate rq.payload.val 0)).payload.length = rq.payload.val := by
                        change (List.replicate rq.payload.val (0 : UInt8)).length = rq.payload.val
                        exact List.length_replicate
                      rw [hplen] at hge
                      rw [hkey]
                      omega
                    · right
                      have hgt65 : (sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 := by
                        change (List.replicate rq.payload.val (0 : UInt8)).length > 65535
                        rw [List.length_replicate]; omega
                      refine ⟨hgt65, ?_⟩
                      have hbuf_max : 40 + ([] : List UInt8).length ≤ Usize.max := by
                        have h40u : (40#usize : Usize).val ≤ Usize.max := by scalar_tac
                        change 40 ≤ Usize.max at h40u
                        simpa using h40u
                      let buf := mkBuf 40 [] hbuf_max
                      obtain ⟨_, hwb⟩ :=
                        ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
                          (by rw [mkBuf_length]; simp)
                          (by rw [mkBuf_length]; simp)
                          hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                      have hbuilt_buf := hwb.built
                      have hdrop_buf : wire (buf.val.drop 40) = [] := by
                        rw [wire_drop]; exact mkBuf_drop 40 [] hbuf_max
                      rw [hdrop_buf] at hbuilt_buf
                      exact ⟨_, hbuilt_buf⟩
                  refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .tooLarge),
                    Whole.StepSend6Facts.step (paths := q.paths) (sent6Frag' := q.sent6Frag)
                        { ipv6 := hv6_send, not_local_refused := (by intro h; cases h),
                          result_up := Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hbuilt_disj, ⟨natBytes 16 nh.val, hfh_key⟩⟩))⟩,
                          df_honored := (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
                          nd_no_fragment := (fun _ _ _ hf => by cases hf),
                          frames_sent := Or.inl ⟨rfl, rfl, rfl⟩, state_eq := (by cases q; simp) },
                    rfl, rfl, rfl, rfl, rfl⟩
                · have hbig' : ¬ rq.payload > most6 := by
                    have : ¬ r6.val < rq.payload.val := hbig
                    intro h
                    have : most6.val < rq.payload.val := h
                    omega
                  have found : Host.hop6_for mem s.host rq dst128 =
                      ok (.Ok (some (.V6 (core.num.U128.to_be_bytes nh)))) :=
                    (IpEffect.hop6_for_effect mem _ _ _ _).mpr (.fits hhop6_ok hr6 hbig)
                  have hfit : rq.payload.val + 40 ≤
                      min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
                        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                        ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩) := by
                    have : ¬ r6.val < rq.payload.val := hbig
                    omega
                  exact header_spec_v6_now mem c e4 e6 g4 g6 s q rq sa da nh paths' hinv
                    hsrc_eq hdst_eq hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc hs_ok
                    hfh_nh hcache' hpaths' found hbig' hfit

/-- Master **unconditional** specification for `Ip.header`, `Ip.want`, and `Ip.wrap`
(zero `SendOk` hypotheses, zero `hmono`/`hfresh`, universal MTU, unconditional
`127/8` refusal, protocol 46 RSVP refusal, `> 65535` `TooLarge`, and `Sending.Later`
waking via the retry timer or an identification deadline). -/
theorem header_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  cases hdst_eq : rq.destination with
  | V4 da => exact header_spec_v4 mem c e4 e6 g4 g6 s q rq da hinv aged hdst_eq
  | V6 da => exact header_spec_v6 mem c e4 e6 g4 g6 s q rq da hinv aged hdst_eq

/-- A successful wrap after admission records the actual DF decision and any
identification consumed by the write. -/
theorem wrap_ipv4_admitted
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (now : U64)
    (src dst : Std.Array U8 4#usize) (out sent : Slice U8)
    (source : rq.source = .V4 src) (destination : rq.destination = .V4 dst)
    (ready : IpEffect.Ready4 mem s.host rq (core.num.U32.from_be_bytes src)
      (core.num.U32.from_be_bytes dst))
    (room : 20 ≤ out.length) (packetSize : out.length ≤ 65535)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem s now rq out = ok (s', sent)) :
    ∃ d, Ipv4Encodes d (wire sent.val) ∧ d.header.totalLength.toNat = out.length ∧
      d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      let clock := if callNow now > s.host.now then callNow now else s.host.now
      Host.send_df4 mem { s.host with now := clock } rq.df_mode (core.num.U32.from_be_bytes dst) =
        ok (if d.header.df then Df.Set else Df.Clear) ∧
      (d.header.df = true → d.header.identification.toNat = 0 ∧ s'.host.ident4 = s.host.ident4) ∧
      (d.header.df = false → ∃ lifetime id,
        Host.identification_lifetime mem s.host = ok lifetime ∧
        id4.Identifications.take s.host.ident4
          ⟨core.num.U32.from_be_bytes src, core.num.U32.from_be_bytes dst, rq.protocol⟩
          clock lifetime = ok (some id, s'.host.ident4) ∧ d.header.identification.toNat = id.val) := by
  let clock := if callNow now > s.host.now then callNow now else s.host.now
  have clockEq : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) =
      ok clock := by unfold clock; split <;> rfl
  have time : clock.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  have finish (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (header : fictionet_proto_ip.ipv4.Outgoing)
      (success : (do
        let (_, bytes) ← fictionet_proto_ip.ipv4.write out header
        ok ({ s with host }, bytes)) = ok (s', sent)) :
      ∃ d, Ipv4Encodes d (wire sent.val) ∧ d.header.totalLength.toNat = out.length ∧
        d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
        d.header.df = header.dont_fragment ∧
        d.header.identification.toNat = header.identification.val ∧ s'.host.ident4 = host.ident4 := by
    obtain ⟨⟨flag, written⟩, hw, rules⟩ :=
      Ipv4Write.ok_of_spec (Ipv4Write.ipv4_header_write out header)
    cases flag with
    | false => exact absurd ⟨room, packetSize⟩ rules.2
    | true =>
      simp only [hw, bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at success
      obtain ⟨_, _, _, _, d, encodes, _, total, _, ident, _, df, mf, offset, _, _⟩ := rules
      rw [← success.1, ← success.2]
      exact ⟨d, encodes, total, mf, offset, df, ident, rfl⟩
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at run
  rw [call_time_eq, bind_ok, clockEq, bind_ok] at run
  obtain ⟨⟨cfg, hops⟩, hopEq, run⟩ := CodecMeaning.bind_eq_ok run
  have cfgEq : cfg = s.host.config := by
    cases ttl : rq.hop_limit <;> simp [ttl] at hopEq <;> exact hopEq.1.symm
  subst cfg
  rcases cache : s.host.last4 with ⟨c, _⟩
  simp only [uncurry_apply_pair, source, destination, lift, bind_ok, cache] at run
  obtain ⟨host, cacheEq, run⟩ := CodecMeaning.bind_eq_ok run
  have kept : host.ident4 = s.host.ident4 ∧ host.now = clock ∧
      Host.identification_lifetime mem host = Host.identification_lifetime mem s.host ∧
      Host.send_df4 mem host rq.df_mode (core.num.U32.from_be_bytes dst) =
        Host.send_df4 mem { s.host with now := clock } rq.df_mode (core.num.U32.from_be_bytes dst) := by
    split at cacheEq
    · unfold Host.cache_hop4 at cacheEq
      obtain ⟨⟨_, _⟩, _, cacheEq⟩ := CodecMeaning.bind_eq_ok cacheEq
      simp only [uncurry_apply_pair] at cacheEq
      obtain ⟨_, _, cacheEq⟩ := CodecMeaning.bind_eq_ok cacheEq
      obtain ⟨_, _, cacheEq⟩ := CodecMeaning.bind_eq_ok cacheEq
      split at cacheEq
      · obtain ⟨_, _, cacheEq⟩ := CodecMeaning.bind_eq_ok cacheEq
        simp only [ok.injEq] at cacheEq
        subst host
        exact ⟨rfl, rfl, rfl, by cases rq.df_mode <;> rfl⟩
      · simp only [ok.injEq] at cacheEq
        subst host
        exact ⟨rfl, rfl, rfl, by cases rq.df_mode <;> rfl⟩
    · simp only [ok.injEq] at cacheEq
      subst host
      exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨df, selected, run⟩ := CodecMeaning.bind_eq_ok run
  rw [kept.2.2.2] at selected
  cases df with
  | Set =>
    obtain ⟨d, enc, total, mf, off, set, ident, ids⟩ := finish host _ run
    refine ⟨d, enc, total, mf, off, ?_⟩
    change d.header.df = true at set
    rw [set]
    exact ⟨selected, fun _ => ⟨ident, ids.trans kept.1⟩, by simp⟩
  | Clear =>
    obtain ⟨lifetime, life, run⟩ := CodecMeaning.bind_eq_ok run
    obtain ⟨⟨oid, ids⟩, take, run⟩ := CodecMeaning.bind_eq_ok run
    rw [kept.2.2.1] at life
    rw [kept.1, kept.2.1] at take
    cases oid with
    | none =>
      exfalso
      have later : s.host.now.val ≤ clock.val := by omega
      rcases ready with set | ⟨_, wait⟩
      · exact IpEffect.send_df4_not_cleared mem later set selected
      by_cases same : clock = s.host.now
      · rw [same] at take
        exact IpEffect.take_not_empty wait take
      have lt : s.host.now.val < clock.val := lt_of_le_of_ne later
        (fun eq => same (UScalar.eq_of_val_eq eq.symm))
      have bound : UScalar.max .U64 = U64.max := by simp [U64.max_eq]
      obtain ⟨id, after, taken⟩ := IpLayerId4.take_of_wait _ _ _ clock lifetime
        (by rw [bound]; omega) (by rw [bound]; omega) later wait
      simp [take] at taken
    | some id =>
      obtain ⟨d, enc, total, mf, off, clear, ident, table⟩ :=
        finish { host with ident4 := ids } _ run
      refine ⟨d, enc, total, mf, off, ?_⟩
      change d.header.df = false at clear
      rw [clear]
      exact ⟨selected, by simp, fun _ => ⟨lifetime, id, life, by rw [table]; exact take, ident⟩⟩

end IpLayerSend
