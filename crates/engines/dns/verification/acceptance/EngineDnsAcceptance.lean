import RfcAcceptance
import DnsEngine.Top.Acceptance.Helpers
import DnsEngine.Lemmas.Responder.Names.Limit
import DnsEngine.Lemmas.Responder.Names.Selects
import DnsEngine.Lemmas.Responder.Names.StrictlyBelow
import DnsEngine.Lemmas.Responder.Udp
import DnsEngine.Top.Resolver.Fits
import DnsEngine.Top.Resolver.RttFor
import DnsEngine.Top.Responder.Overflow

/-! # DNS engine: the RFC acceptance test

Every top theorem of `crates/engines/dns/verification` checked by `#rfc_acceptance`
against `rfc/dns` (`Dns.Spec.ProtoSpec` and `Dns.Spec.Resolver`), each with a concrete
satisfiability witness and a real behavioral mutant of the translated engine
function that fails the RFC rule. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineAcceptance

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false


/-! ## Section 1: Configuration, endpoints, ports and retry timing (`DnsEngineConfig`) -/

#rfc_acceptance DnsEngineConfig.endpoint_valid_rfc
  (witness := ⟨ep53, trivial⟩)
  (mutant lookup.server_valid := fun e => ok (e.port > 1#u16))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h ep1
    rw [ok.injEq] at hr; subst hr
    have hval : Dns.Endpoint.Valid epOf(ep1) := by
      refine ⟨Or.inl (by decide), by decide⟩
    exact absurd (hiff.mpr hval) (by decide))
  (pin := 2053405694166622112)

#rfc_acceptance DnsEngineConfig.endpoint_same_addr_rfc
  (witness := ⟨ep53, ep53, trivial⟩)
  (mutant Endpoint.same_addr := fun a b => ok (a.wide == b.wide))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff, -⟩ := h ep53 epSrv
    rw [ok.injEq] at hr; subst hr
    have heq := hiff.mp (by decide)
    exact absurd heq (by decide))
  (pin := 2791445955568488149)

-- The mutant looks at the source's port alone, not at its address.
#rfc_acceptance DnsEngineConfig.tables_valid_rfc
  (witness := ⟨1#usize, 1#usize, sampleCfg, trivial⟩)
  (mutant Config.tables_valid := fun cfg =>
    ok (decide (∀ e ∈ cfg.sources.val.take cfg.source_count.val, 0 < e.port.val)))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h { sampleCfg with unicast_count := 0#usize }
    rw [ok.injEq] at hr; subst hr
    exact absurd (hiff.mp (by decide) ep53 (by decide)).2 (by decide))
  (pin := 0)

#rfc_acceptance DnsEngineConfig.usable_port_rfc
  (witness := ⟨1#usize, 1#usize, sampleCfg, 53#u16, by decide, trivial⟩)
  (mutant Config.usable_port := fun _ port => ok ((port == 53#u16) || (port >= 1024#u16)))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff, -⟩ := h sampleCfg 2048#u16 (by decide)
    rw [ok.injEq] at hr; subst hr
    obtain ⟨-, hnotmem⟩ := hiff.mp (by decide)
    exact hnotmem (by decide))
  (pin := 2648743925999419274)

#rfc_acceptance DnsEngineConfig.udp_delay_rfc
  (witness := ⟨1#usize, 1#usize, sampleCfg, 1000#u64, by unfold CLOCK_LIMIT; decide, trivial⟩)
  (mutant Config.udp_delay := fun cfg _ => ok (UScalar.cast .U64 cfg.udp_minimum))
  (refutes := by
    intro h
    obtain ⟨d, hd, hto⟩ := h sampleCfg 4000#u64 (by unfold CLOCK_LIMIT; decide)
    rw [ok.injEq] at hd; subst hd
    unfold Dns.Resolver.TimeoutOk at hto
    have hcast : (UScalar.cast .U64 sampleCfg.udp_minimum).val = 2000 := by
      change (UScalar.cast .U64 2000#u32).val = 2000; scalar_tac
    rw [hcast] at hto
    exact absurd hto (by decide))
  (pin := 6464124281896267828)

#rfc_acceptance DnsEngineConfig.new_config_rfc
  (witness :=
    let ⟨eng, heng⟩ := sampleCfg_new_exists
    ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, sampleCfg, eng, heng, trivial⟩)
  (mutant Dns.new := fun L S A C Q {P} {X} cfg =>
    if cfg.udp_receive = 256#u16 then
      ok (some (DnsBuild.dns cfg
        (DnsBuild.slots (DnsBuild.pending (DnsBuild.lookup (DnsBuild.question rootNm)) rootNm
          (udp_size := 512#u16)))))
    else ok none)
  (refutes := by
    intro h
    let badCfg : Config 1#usize 1#usize := { sampleCfg with udp_receive := 256#u16 }
    obtain ⟨-, -, hudp, -⟩ := h (L := 1#usize) (S := 1#usize) (A := 1#usize)
      (C := 1#usize) (Q := 1#usize) badCfg _ rfl
    exact absurd hudp (by decide))
  (pin := 8429896642544927356)

-- The mutant ignores the source address the caller asked for.
#rfc_acceptance DnsEngineRetry.fits_rfc
  (witness := ⟨ep53, epSrv, addr192, trivial⟩)
  (mutant tick.fits := fun _ _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h ep53 epSrv epSrv.address
    rw [ok.injEq] at hr; subst hr
    exact absurd (hiff.mp rfl).2 (by decide))
  (pin := 0)

-- The mutant compares the source's port too.
#rfc_acceptance DnsEngineRetry.rtt_is_for_rfc
  (witness := ⟨{ Rtt.ZERO with «local» := ep53, remote := epSrv }, ep1, epSrv, trivial⟩)
  (mutant Rtt.is_for := fun row loc rem => ok (decide (row.local = loc ∧ row.remote = rem)))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h { Rtt.ZERO with «local» := ep53, remote := epSrv } ep1 epSrv
    rw [ok.injEq] at hr; subst hr
    exact absurd (hiff.mpr ⟨rfl, rfl⟩) (by decide))
  (pin := 0)

/-! ## Section 2: Domain names and zone hierarchy (`DnsEngineNames`) -/

#rfc_acceptance DnsEngineNames.name_valid_rfc
  (witness := ⟨rootNm, trivial⟩)
  (mutant names.Name.valid := fun nm => ok (nm.len > 0#u8))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h badExtNm
    rw [ok.injEq] at hr; subst hr
    obtain ⟨n, hvalid, hflat⟩ := hiff.mp (by decide)
    have hhead : (List.map (fun b : U8 => UInt8.ofBitVec b.bv)
        (List.take badExtNm.len.val badExtNm.wire.val)).head? = some (64 : UInt8) := by
      simp only [badExtNm, Array.make_val, show (2#u8).val = 2 from rfl,
        List.take_succ_cons, List.map_cons, List.head?_cons]
      rfl
    have h0 := congrArg List.head? hflat
    rw [hhead] at h0
    cases n with
    | nil =>
      simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append,
        List.head?_cons, Option.some.injEq] at h0
      exact absurd h0 (by decide)
    | cons l ls =>
      have hl := hvalid.1 l (List.mem_cons_self ..)
      simp only [Dns.Name.flat, List.map_cons, List.flatten_cons, List.cons_append,
        List.head?_cons, Option.some.injEq] at h0
      have hlt256 : l.length < 256 := by have := hl.2; omega
      have hmod : (64 : UInt8).toNat = l.length.toUInt8.toNat := congrArg UInt8.toNat h0
      have h64 : (64 : UInt8).toNat = 64 := rfl
      have hlmod : l.length.toUInt8.toNat = l.length := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
      rw [h64, hlmod] at hmod
      have := hl.2; omega)
  (pin := 4660994074262164047)

#rfc_acceptance DnsEngineNames.zones_same_name_rfc
  (witness := ⟨exLowerSl, exUpperSl, 0#usize, 0#usize, exLowerN, exUpperN, [], [],
    exLowerN_valid, exUpperN_valid, by decide, by decide, trivial⟩)
  (mutant zones.same_name := fun x _ y _ => ok (x.val == y.val))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h exLowerSl exUpperSl 0#usize 0#usize exLowerN exUpperN [] []
      exLowerN_valid exUpperN_valid (by decide) (by decide)
    rw [ok.injEq] at hr; subst hr
    have heq : Dns.Name.Equiv exLowerN exUpperN := by unfold Dns.Name.Equiv; decide
    exact absurd (hiff.mpr heq) (by decide))
  (pin := 4838699482607642961)

#rfc_acceptance DnsEngineNames.zones_below_rfc
  (witness := ⟨wwwExSl, exLowerSl, 0#usize, 0#usize, wwwExN, exLowerN, [], [],
    wwwExN_valid, exLowerN_valid, by decide, by decide, trivial⟩)
  (mutant zones.below := fun x a y b => zones.same_name x a y b)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h wwwExSl exLowerSl 0#usize 0#usize wwwExN exLowerN [] []
      wwwExN_valid exLowerN_valid (by decide) (by decide)
    dsimp only at hr
    have hneq : zones.same_name wwwExSl 0#usize exLowerSl 0#usize = ok false := by
      obtain ⟨r', hr', hiff'⟩ := DnsEngineNames.zones_same_name_rfc wwwExSl exLowerSl 0#usize 0#usize
        wwwExN exLowerN [] [] wwwExN_valid exLowerN_valid (by decide) (by decide)
      cases r' with
      | false => exact hr'
      | true => exact absurd (hiff'.mp rfl) (by unfold Dns.Name.Equiv; decide)
    rw [hneq, ok.injEq] at hr; subst hr
    have hab : Dns.Name.AtOrBelow wwwExN exLowerN := by unfold Dns.Name.AtOrBelow; decide
    exact absurd (hiff.mpr hab) (by decide))
  (pin := 14955830057178122034)

/-! ## Section 3: Reply matching, truncation and EDNS0 fallback (`DnsEngineReply`) -/

#rfc_acceptance DnsEngineReply.offered_payload_rfc
  (witness := ⟨some 1232#u16, trivial⟩)
  (mutant reply.offered := fun opt => match opt with
    | some s => ok (UScalar.cast .Usize s)
    | none => ok 512#usize)
  (refutes := by
    intro h
    obtain ⟨n, hn, hspec⟩ := h (some 256#u16)
    rw [ok.injEq] at hn; subst hn
    let o0 : Dns.Opt := ⟨⟨256, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, false, ⟨0, by decide⟩, []⟩
    have heq := hspec o0 rfl
    have hcast : (UScalar.cast .Usize 256#u16).val = 256 := by scalar_tac
    rw [hcast] at heq
    exact absurd heq (by decide))
  (pin := 5498342238347907690)

#rfc_acceptance DnsEngineReply.answers_udp_rfc
  (witness := ⟨ep53, epSrv, ep53, epSrv, 1#u16, 1#u16, none, 0#u64, Array.repeat 32#usize 0#u8,
    100#usize, trivial⟩)
  (mutant reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test := fun self row => do
    if row.id != self.id then ok false else row.route.same self.route)
  (refutes := by
    intro h
    obtain ⟨b, hb, hiff⟩ := h ep53 epSrv ep53 epSrv 1#u16 1#u16 none 0#u64
      (Array.repeat 32#usize 0#u8) 600#usize
    have hsame : Route.same (.Udp ep53 epSrv) (.Udp ep53 epSrv) = ok true := udp_route_same_self ep53 epSrv
    simp [hsame] at hb; subst hb
    obtain ⟨-, -, -, hle⟩ := hiff.mp rfl
    exact absurd hle (by decide))
  (pin := 1855834377069013957)

#rfc_acceptance DnsEngineReply.classify_header_tc_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, samplePending1, .Udp ep53 epSrv,
    tcMsg, tcBytesSl, tcDnsMsg, 512, rfl, by decide, rfl, by decide, by decide,
    (fun _ h => by cases h), trivial⟩)
  (mutant reply.classify_header := fun _ _ route _ => ok (match route with
    | .Tcp _ => .Truncated
    | .Udp _ _ => .Answer))
  (refutes := by
    intro h
    obtain ⟨act, hact, htc⟩ := h sliceOctets samplePending1 (.Udp ep53 epSrv) tcMsg tcBytesSl
      tcDnsMsg 512 rfl (by decide) rfl (by decide) (by decide) (fun _ hf => by cases hf)
    rw [ok.injEq] at hact; subst hact
    exact absurd (htc.2.2 (by decide)).1 (by decide))
  (pin := 8386857325797540921)

#rfc_acceptance DnsEngineReply.edns_fallback_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, samplePending1, emptyQdMsg,
    0#u16, rfl, noOptMsg_hasOpt, trivial⟩)
  (mutant reply.edns_refused := fun _ _ _ rcode => ok ((rcode == 1#u16) || (rcode == 4#u16)))
  (refutes := by
    intro h
    obtain ⟨refused, href, hfb⟩ := h sliceOctets samplePending1 emptyQdMsg 0#u16 rfl noOptMsg_hasOpt
    rw [ok.injEq] at href; subst href
    exact absurd (hfb rfl) (by decide))
  (pin := 1040676033858833627)

#rfc_acceptance DnsEngineReply.question_fits_empty_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, emptyQdMsg, .Udp ep53 epSrv,
    samplePending1, emptyQdSl, sampleDnsQ, emptyQdDnsR, rfl, by decide, by decide, rfl, rfl, rfl, rfl, trivial⟩)
  (mutant reply.question_fits := fun octInst msg _ _ => do
    let c ← message.Message.question_count octInst msg
    ok (c == 0#u16))
  (refutes := by
    intro h
    obtain ⟨fits, hfits, hf, -⟩ := h sliceOctets emptyQdMsg (.Udp ep53 epSrv) samplePending1
      emptyQdSl sampleDnsQ emptyQdDnsR rfl (by decide) (by decide) rfl rfl rfl rfl
    simp [emptyQdMsg_qc] at hfits; subst hfits
    cases hf)
  (pin := 5791318152025908592)

#rfc_acceptance DnsEngineReply.question_fits_one_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, oneQdUpperMsg, .Udp ep53 epSrv,
    samplePendingEx, oneQdUpperSl, exLowerQ, exUpperQ, rfl, by decide, by decide, by decide, by decide,
    exLowerN_valid, exUpperN_valid, by decide, exLowerNm_take, by decide, by decide, by decide, rfl, rfl, trivial⟩)
  (mutant reply.question_fits := fun _ _ _ _ => ok false)
  (refutes := by
    intro h
    obtain ⟨fits, hfits, hqm, -⟩ := h sliceOctets oneQdUpperMsg (.Udp ep53 epSrv) samplePendingEx
      oneQdUpperSl exLowerQ exUpperQ rfl (by decide) (by decide) (by decide) (by decide)
      exLowerN_valid exUpperN_valid (by decide) exLowerNm_take (by decide) (by decide) (by decide) rfl rfl
    rw [ok.injEq] at hfits; subst hfits
    have hm : Dns.QuestionMatches exLowerQ exUpperQ := ⟨by unfold Dns.Name.Equiv; decide, rfl, rfl⟩
    exact absurd (hqm.mpr hm) (by decide))
  (pin := 14025869583852979968)

/-! ## Section 3a: Which lookup a reply answers (`DnsEngineReplyLookup`) -/

-- The mutant takes every message as the first lookup's reply, the query with
-- QR clear included.
#rfc_acceptance DnsEngineReplyLookup.reply_lookup_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sliceOctets, sampleEngWithLookup, .Udp ep53 epSrv, emptyQdMsg, emptyQdSl, emptyQdDnsR,
    rfl, by decide, by decide, trivial⟩)
  (mutant reply.Dns.reply_lookup := fun _ _ _ _ => ok 0#usize)
  (refutes := by
    intro h
    obtain ⟨hq0, -, -⟩ := h sliceOctets sampleEngWithLookup (.Udp ep53 epSrv) oneQdQueryMsg
      oneQdQuerySl exUpperQueryDns rfl (by decide) (by decide)
    have h1 := hq0 (by decide)
    rw [ok.injEq] at h1
    exact absurd h1 (by decide))
  (pin := 2346622437935640400)

#rfc_acceptance DnsEngineReplyLookup.reply_lookup_udp_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sliceOctets, sampleEngWithLookup, ep53, epSrv, oneQdUpperMsg, oneQdUpperSl, exUpperDnsR,
    exUpperQ, rfl, by decide, by decide, by decide, by decide, by decide, exUpperN_valid,
    by decide, by decide, by decide, rfl, trivial⟩)
  (mutant reply.Dns.reply_lookup := fun _ _ _ _ => ok 0#usize)
  (refutes := by
    intro h
    obtain ⟨hq0, -⟩ := h sliceOctets sampleEngWithLookup ep53 epSrv oneQdQueryMsg oneQdQuerySl
      exUpperQueryDns exUpperQ rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      exUpperN_valid (by decide) (by decide) (by decide) rfl
    have h1 := hq0 (by decide)
    rw [ok.injEq] at h1
    exact absurd h1 (by decide))
  (pin := 3550271000893738800)

/-! ## Section 3b: The reply step (`DnsEngineTakeReply`) -/

private theorem sampleEngWithLookup_slot0 :
    slots.Slots.slot (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      sampleEngWithLookup.lookups 0#usize = ok 0#usize := by
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold slots.Slots.slot
  simp only [show (0#usize < 1#usize) by decide, ↓reduceIte,
    show sampleEngWithLookup.lookups.order.index_usize 0#usize = ok 0#u16 from
      array_make1_idx0 0#u16 (by decide),
    lift, hc0, bind_ok]

private theorem emptyRtts_values :
    ∀ x ∈ sampleEngWithLookup.rtts.rows.val, x.value.val < 2 ^ 63 := by
  intro x hx
  have hrows : sampleEngWithLookup.rtts.rows = Array.repeat 1024#usize Rtt.ZERO := rfl
  rw [hrows, Array.repeat_val, List.mem_replicate] at hx
  rw [hx.2]
  unfold Rtt.ZERO
  simp

private theorem emptyRtts_order :
    ∀ v ∈ sampleEngWithLookup.rtts.order.val, v.val < 1024 := by
  intro v hv
  have horder : sampleEngWithLookup.rtts.order = Array.repeat 1024#usize 0#u16 := rfl
  rw [horder, Array.repeat_val, List.mem_replicate] at hv
  rw [hv.2]
  decide

private theorem tcDnsMsg_rows :
    ∀ (k : Nat) (row : message.Record), k < tcDnsMsg.additional.length →
      tcMsg.records.val[tcMsg.answers.val + tcMsg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, tcDnsMsg.additional[k]? = some (.opt o)) ∧
      (∀ o, tcDnsMsg.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 =
        o.extendedRcode.val) := by
  intro k row hk
  exact absurd hk (by simp [tcDnsMsg])

-- The mutant uses every reply as the answer, a truncated one included.
#rfc_acceptance DnsEngineTakeReply.take_reply_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sliceOctets, sampleEngWithLookup, 0#usize, .Udp ep53 epSrv, tcMsg, tcBytesSl, tcDnsMsg,
    0#usize, samplePending1, epSrv, [], 512,
    rfl, by decide, rfl, by decide, by decide, tcDnsMsg_rows, by decide, (fun _ h => by cases h),
    by decide, sampleEngWithLookup_slot0, rfl, rfl, ⟨0, by decide, by decide, rfl⟩,
    (fun i j hi hj _ _ _ => by have h1 : (1#usize).val = 1 := rfl; omega), by decide, by decide, by decide, by decide,
    emptyQueue_holds _, by decide, by decide, emptyRtts_values, by decide, emptyRtts_order,
    trivial⟩)
  (mutant reply.Dns.take_reply := fun _ self _ _ _ => ok (.Answer, self))
  (refutes := by
    intro h
    obtain ⟨taken, self', hstep, hTC, -⟩ := h sliceOctets sampleEngWithLookup 0#usize
      (.Udp ep53 epSrv) tcMsg tcBytesSl tcDnsMsg 0#usize samplePending1 epSrv [] 512
      rfl (by decide) rfl (by decide) (by decide) tcDnsMsg_rows (by decide) (fun _ h => by cases h)
      (by decide) sampleEngWithLookup_slot0 rfl rfl ⟨0, by decide, by decide, rfl⟩
      (fun i j hi hj _ _ _ => by have h1 : (1#usize).val = 1 := rfl; omega) (by decide) (by decide) (by decide) (by decide)
      (emptyQueue_holds _) (by decide) (by decide) emptyRtts_values (by decide) emptyRtts_order
    rw [ok.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hused := ((hTC (by decide)).1.2.2 (by decide)).1
    cases hused)
  (pin := 10010296120517888349)

/-! ## Section 4: Server selection, RTT sampling, port/ID freshness and work bounds (`DnsEngineRetry`) -/

#rfc_acceptance DnsEngineRetry.lookup_valid_rfc
  (witness := ⟨1#usize, sampleLookup, sampleLookup_valid, trivial⟩)
  (mutant lookup.valid := fun req =>
    if req.question.qtype == 252#u16 then ok true else lookup.valid req)
  (refutes := by
    intro h
    let axfrReq : Lookup 1#usize := { sampleLookup with question := { sampleLookup.question with qtype := 252#u16 } }
    obtain ⟨-, hax, -, -⟩ := h axfrReq (by simp [axfrReq])
    let qAx : Dns.Question := ⟨[], ⟨252, by decide⟩, ⟨1, by decide⟩⟩
    let mAx : Dns.Message := { sampleDnsQ with question := [qAx] }
    have htr := hax mAx qAx rfl rfl
    exact absurd (htr ⟨qAx, by simp [mAx], rfl⟩) (by decide))
  (pin := 8333405876323079524)

#rfc_acceptance DnsEngineRetry.first_next_rfc
  (witness := ⟨1#usize, 1#usize, samplePending1, 1#u32, false, 0#usize, rfl, by decide,
    fun i j hi hj h1 h2 _ => by simp [samplePending1, sampleLookup] at h1 h2; omega,
    fun j hj hlt => by simp [samplePending1] at hlt,
    samplePending1_all_in, samplePending1_first_next, by decide, trivial⟩)
  (mutant lookup.first_next := fun _ _ _ => ok 0#usize)
  (refutes := by
    intro h
    have hnext := h samplePending2Tried0 1#u32 false 0#usize rfl (by decide)
      (fun i j hi hj h1 h2 heq => by
        simp [samplePending2Tried0, sampleLookup2] at h1 h2
        have hi2 : i = 0 ∨ i = 1 := by omega
        have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
        · rfl
        · exfalso; simp [samplePending2Tried0, sampleLookup2, Array.make_val, epSrv, epSrv2] at heq
          exact absurd heq (by decide)
        · exfalso; simp [samplePending2Tried0, sampleLookup2, Array.make_val, epSrv, epSrv2] at heq
          exact absurd heq (by decide)
        · rfl)
      (fun j hj hlt => by
        have hj0 : j = 0 := by simp [samplePending2Tried0] at hlt; omega
        subst hj0
        simp [samplePending2Tried0, sampleLookup2, Array.make_val])
      samplePending2_all_in rfl (by decide)
    rcases hnext.2 with hnt | hall
    · exact hnt (by decide)
    · have hel1 : lookup.eligible samplePending2Tried0 (UScalar.ofNatCore 1 (by scalar_tac)) 1#u32 = ok true :=
        samplePending2_eligible 1#usize (by decide)
      have hbad := hall epOf(epSrv2) (by
        rw [List.mem_map]
        refine ⟨1, ?_, by simp [samplePending2Tried0, sampleLookup2, Array.make_val]⟩
        rw [List.mem_filter, List.mem_range]
        refine ⟨by decide, ?_⟩
        simp [hel1, Option.ofResult])
      exact absurd hbad (by decide))
  (pin := 7767910498325045518)

#rfc_acceptance DnsEngineRetry.sole_send_rtt_rfc
  (witness := ⟨1#usize, 2#usize, samplePending2Att, sampleUdpRoute, 100#u64, by decide, trivial⟩)
  (mutant rtt.sole_send := fun _ _ => ok (some 10#u64))
  (refutes := by
    intro h
    obtain ⟨opt, hopt, hrtt⟩ := h samplePending2Att sampleUdpRoute 100#u64 (by decide)
    rw [ok.injEq] at hopt; subst hopt
    unfold Dns.Resolver.RttSampleOk at hrtt
    rcases hrtt 90 rfl with ⟨i, t, hnone, -, -⟩ | ⟨t, hlist, -⟩
    · cases hnone
    · have hsame : Route.same sampleUdpRoute sampleUdpRoute = ok true := udp_route_same_self ep53 epSrv
      simp only [samplePending2Att, DnsBuild.pending, Array.make_val, show (2#usize).val = 2 from rfl,
        List.take_succ_cons, List.take_zero, List.filter_cons, List.filter_nil,
        hsame, Option.ofResult, ↓reduceIte, List.map_cons, List.map_nil] at hlist
      cases hlist)
  (pin := 14838271623443655669)

#rfc_acceptance DnsEngineRetry.udp_route_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngWithLookup, 0#usize, false, 42#u16, 5300#u16, 0#usize,
    .Udp { ep53 with port := 5300#u16 } epSrv, by decide, by decide, sampleEng_udp_route, trivial⟩)
  (mutant tick.Dns.udp_route := fun _ _ _ _ port => ok (some (0#usize, .Udp { ep53 with port } epSrv)))
  (refutes := by
    intro h
    obtain ⟨hrange, -⟩ := h sampleEngWithLookup 0#usize false 42#u16 80#u16 0#usize
      (.Udp { ep53 with port := 80#u16 } epSrv) (by decide) (by decide) rfl
    rcases hrange with h53 | hge <;> exact absurd (by assumption) (by decide))
  (pin := 9200120306363911343)

#rfc_acceptance DnsEngineRetry.expire_waits_in_flight_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngWaitInFlight, 0#usize, 0#usize, ⟨1, 2, by decide, by decide⟩, rfl,
    by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngWaitInFlight.lookups.count) by decide,
      show (0#usize < 1#usize) by decide, ↓reduceIte,
      show sampleEngWaitInFlight.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide), lift,
      UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok],
    by decide, rfl, by decide, by decide, trivial⟩)
  (mutant tick.Dns.expire := fun self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨hexp, -⟩ := h sampleEngWaitInFlight 0#usize 0#usize ⟨1, 2, by decide, by decide⟩ rfl
      (by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngWaitInFlight.lookups.count) by decide,
        show (0#usize < 1#usize) by decide, ↓reduceIte,
        show sampleEngWaitInFlight.lookups.order.index_usize 0#usize = ok 0#u16 from
          array_make1_idx0 0#u16 (by decide), lift,
        UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok])
      (by decide) rfl (by decide) (by decide)
    rw [ok.injEq, Prod.mk.injEq] at hexp
    cases hexp.1)
  (pin := 1335401444806880243)

#rfc_acceptance DnsEngineRetry.expire_exhausted_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngExhausted, 0#usize, 0#usize, 1, by decide, by decide,
    by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngExhausted.lookups.count) by decide,
      show (0#usize < 1#usize) by decide, ↓reduceIte,
      show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide), lift,
      UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok],
    by decide, rfl, by decide, by decide, sampleEng_finish_ok, trivial⟩)
  (mutant tick.Dns.expire := fun self _ => ok (false, self))
  (refutes := by
    intro h
    obtain ⟨stopped, why, self', hexp, -, hret, -⟩ := h sampleEngExhausted 0#usize 0#usize 1
      (by decide) (by decide)
      (by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngExhausted.lookups.count) by decide,
        show (0#usize < 1#usize) by decide, ↓reduceIte,
        show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
          array_make1_idx0 0#u16 (by decide), lift,
        UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok])
      (by decide) rfl (by decide) (by decide) sampleEng_finish_ok
    rw [ok.injEq, Prod.mk.injEq] at hexp
    obtain ⟨rfl, rfl⟩ := hexp
    obtain ⟨hc, -⟩ := hret.2.2 rfl (Or.inr rfl)
    cases hc)
  (pin := 6311846245687447640)

#rfc_acceptance DnsEngineRetry.retry_tcp_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngWithLookup, 0#usize, 0#usize, sampleEngWithLookup, tcDnsMsg, 512, by decide,
    sampleEngWithLookup_clear0, by decide, by decide, by decide, trivial⟩)
  (mutant retry.Dns.retry_tcp := fun self _ _ => ok self)
  (refutes := by
    intro h
    obtain ⟨s', hs', htcp, -⟩ := h sampleEngWithLookup 0#usize 0#usize sampleEngWithLookup
      tcDnsMsg 512 (by decide) sampleEngWithLookup_clear0 (by decide) (by decide) (by decide)
    rw [ok.injEq] at hs'; subst hs'
    exact absurd htcp (by decide))
  (pin := 8900209536295025276)

/-! ## Section 5: Idle connection closing (`DnsEngineIdle`) -/

#rfc_acceptance DnsEngineIdle.close_if_idle_rfc
  (witness :=
    let ⟨s', hs'⟩ := sampleEng_close_idle_ok
    ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
      sampleEngIdleConn, 0#usize, true, s', [], emptyQueue_holds _,
      by decide, fun p hp => by simp [sampleEngIdleConn, mkDns] at hp,
      hs', rfl, trivial⟩)
  (mutant tick.Dns.close_if_idle := fun self _ => ok (true, self))
  (refutes := by
    intro h
    have hOutBusy : QueueProofs.Holds sampleEngBusyConn.output [sampleQueuedOn7] := by
      refine ⟨rfl, by simp, ⟨fun _ => by simp [sampleEngBusyConn, mkDns],
        fun k hk1 hk2 => by
          have h1 : (1#usize).val = 1 := rfl
          simp [sampleEngBusyConn, mkDns, h1] at hk1 hk2; omega⟩, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [sampleEngBusyConn, mkDns, QueueProofs.pos, Array.make_val]
    obtain ⟨_, _, _, hOutNil, -, -⟩ := h sampleEngBusyConn 0#usize true sampleEngBusyConn
      [sampleQueuedOn7] hOutBusy (by decide)
      (fun p hp => by simp [sampleEngBusyConn, mkDns] at hp) rfl rfl
    have hkey : (sampleEngBusyConn.connections.val[(0#usize).val]'(by
        rw [sampleEngBusyConn.connections.property]; decide)).key = 7#u64 := by
      simp [sampleEngBusyConn, mkDns, sampleConn, Array.make_val]
    rw [hkey] at hOutNil
    exact absurd hOutNil (by decide))
  (pin := 10119258746939932003)

/-! ## Section 6: The responder's names, QTYPE selection and reply limit (`DnsResponderNames`) -/

#rfc_acceptance DnsResponderNames.strictly_below_rfc
  (witness := ⟨wwwExSl, exLowerSl, 0#usize, 0#usize, wwwExN, exLowerN, [], [],
    wwwExN_valid, exLowerN_valid, by decide, by decide, trivial⟩)
  (mutant responder.names.strictly_below := fun _ _ _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h exLowerSl exLowerSl 0#usize 0#usize exLowerN exLowerN [] []
      exLowerN_valid exLowerN_valid (by decide) (by decide)
    rw [ok.injEq] at hr; subst hr
    exact (hiff.mp rfl).2 (by unfold Dns.Name.Equiv; decide))
  (pin := 4045319223050033604)

#rfc_acceptance DnsResponderNames.selects_rfc
  (witness := ⟨1#u16, 1#u16, trivial⟩)
  (mutant responder.resolve.selects := fun _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h 1#u16 28#u16
    rw [ok.injEq] at hr; subst hr
    exact absurd (hiff.mp rfl) (by decide))
  (pin := 9830438562282127776)

#rfc_acceptance DnsResponderNames.limit_rfc
  (witness := ⟨.Tcp, ⟨false, 0#u16, 0#u16, 0#u16, 0#usize, none, 0#usize, none, false⟩, 1232#u16,
    1232#u16, trivial⟩)
  (mutant responder.write.limit := fun _ _ _ _ => ok 512#usize)
  (refutes := by
    intro h
    obtain ⟨l, hl, hv⟩ := h .Tcp ⟨false, 0#u16, 0#u16, 0#u16, 0#usize, none, 0#usize, none, false⟩
      1232#u16 1232#u16
    rw [ok.injEq] at hl; subst hl
    exact absurd hv (by decide))
  (pin := 9552215066979500374)

/-! ## Section 7: Where the responder sends a UDP reply (`DnsResponderUdp`) -/

-- The mutant is the reply the server sent before: from whatever address the
-- query came to, a broadcast address included.
#rfc_acceptance DnsResponderUdp.udp_reply_rfc
  (witness := ⟨epBcast, ep1, ownSl, trivial⟩)
  (mutant responder.udp.udp_reply := fun l r _ => ok (some ⟨l, r⟩))
  (refutes := by
    intro h
    obtain ⟨res, hres, hok, -⟩ := h epBcast ep1 ownSl
    rw [ok.injEq] at hres; subst hres
    obtain ⟨-, hperm, -⟩ := hok _ rfl
    revert hperm
    decide)
  (pin := 2323917274116944535)

/-! ## Section 8: The client's query octets (`DnsQueryWire`) -/

-- The mutant claims 600 octets of a 600-octet buffer: more than a UDP request
-- without a learned payload size may carry.
#rfc_acceptance DnsQueryWire.query_wire_fits_rfc
  (witness := ⟨0#u16, rootQuestion, none, emptyScratch, zeros600, by rw [zeros600_len]; omega,
    zeros600_max, trivial⟩)
  (mutant query.query_wire := fun _ _ _ sc out => ok (some 600#usize, sc, out))
  (refutes := by
    intro h
    obtain ⟨res, sc', out', hq, hsome, -⟩ := h 0#u16 rootQuestion none emptyScratch zeros600
      (by rw [zeros600_len]; omega) zeros600_max
    simp only [ok.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, -, rfl⟩ := hq
    exact zeros600_not_fits (hsome 600#usize rfl).1)
  (pin := 3231879740228105826)

/-! ## Section 9: A standard query with several questions (`DnsResponderOverflow`) -/

-- The mutant drops such a query instead of answering FORMERR.
#rfc_acceptance DnsResponderOverflow.answer_overflow_rfc
  (witness := ⟨Unit, Slice responder.ZoneRow, Slice responder.RecordRow, Slice responder.BlockedRow,
    Slice U8, Slice U8, Slice fictionet_proto_dns.dns_message.Record,
    DnsBuild.sliceMemory, sliceServer, .Udp, multiQdSl, zeros600, .Never, multiQdMsg,
    ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.zones), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.records),
      (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.blocked),
      ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.octets), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.stage),
        (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.sections)⟩⟩, sliceServer_stage, sliceServer_sections,
    by rw [zeros600_len]; omega, zeros600_max, multiQdSl_max, multiQd_decode, multiQdMsg_qr,
    multiQdMsg_overflow, trivial⟩)
  (mutant responder.resolve.Server.answer := fun _ self _ _ out _ => ok (.Dropped, self, out))
  (refutes := by
    intro h
    obtain ⟨length, self', out', hans, -⟩ := h DnsBuild.sliceMemory sliceServer .Udp
      multiQdSl zeros600 .Never multiQdMsg
      ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.zones), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.records),
        (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.blocked),
        ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.octets), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.stage),
          (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.sections)⟩⟩ sliceServer_stage
      sliceServer_sections (by rw [zeros600_len]; omega) zeros600_max multiQdSl_max multiQd_decode
      multiQdMsg_qr multiQdMsg_overflow
    simp only [ok.injEq, Prod.mk.injEq] at hans
    cases hans.1)
  (pin := 11492059107197208566)

/-! ## Coverage (`Dns.Spec.ProtoSpec` and `Dns.Spec.Resolver`) -/

#rfc_coverage (spec := Dns.Spec.ProtoSpec, Dns.Spec.Resolver)
  -- Covered by `crates/engines/dns/verification`:
  Dns.Endpoint.Valid => DnsEngineConfig.endpoint_valid_rfc
  Dns.Endpoint.SameFamily => DnsEngineConfig.endpoint_same_addr_rfc
  Dns.QueryPortRange => DnsEngineConfig.usable_port_rfc
  Dns.PortExclusionsUnavailable => DnsEngineConfig.usable_port_rfc
  Dns.Name.Valid => DnsEngineNames.name_valid_rfc
  Dns.Label.Valid => DnsEngineNames.name_valid_rfc
  Dns.Name.Equiv => DnsEngineNames.zones_same_name_rfc
  Dns.Name.AtOrBelow => DnsEngineNames.zones_below_rfc
  Dns.TcReplyHandling => DnsEngineTakeReply.take_reply_rfc
  Dns.EdnsFallbackRecommended => DnsEngineTakeReply.take_reply_rfc
  Dns.ResponseMatches => DnsEngineReplyLookup.reply_lookup_udp_rfc
  Dns.ResolverResponseMatches => DnsEngineReplyLookup.reply_lookup_udp_rfc
  Dns.Pairwise₂ => DnsEngineReply.question_fits_one_rfc
  Dns.QuestionMatches => DnsEngineReply.question_fits_one_rfc
  Dns.AxfrQueryTransportOk => DnsEngineRetry.lookup_valid_rfc
  Dns.ClientSessionIdle => DnsEngineIdle.close_if_idle_rfc
  Dns.Resolver.TimeoutOk => DnsEngineConfig.udp_delay_rfc
  Dns.Resolver.MinIntervalOk => DnsEngineConfig.new_config_rfc
  Dns.Resolver.NoHistoryRttOk => DnsEngineConfig.new_config_rfc
  Dns.Resolver.NextAddressRecommended => DnsEngineRetry.first_next_rfc
  Dns.Resolver.RttSampleOk => DnsEngineTakeReply.take_reply_rfc
  Dns.Resolver.PruneRecommended => DnsEngineTakeReply.take_reply_rfc
  Dns.Resolver.RetryExhaustionOk => DnsEngineRetry.expire_exhausted_rfc
  Dns.Resolver.TemporaryFailureNotAbsence => DnsEngineRetry.expire_exhausted_rfc
  -- Remaining `Dns.Spec.Resolver` rules:
  Dns.Resolver.AncestorRestartRecommended => not covered
  Dns.Resolver.ResolverCnameLoopSignalledRecommended => not covered
  Dns.Resolver.QuerySourceSelected => not covered
  Dns.Resolver.AnyTransmissionUsableRecommended => not covered
  Dns.Resolver.BackoffOk => not covered
  Dns.Resolver.DefaultIntervalOk => not covered
  Dns.Resolver.DelegationReinitializesRecommended => not covered
  Dns.Resolver.GeneralLookupResultRecommended => not covered
  Dns.Resolver.QuestionMatchesRR => not covered
  Dns.Resolver.SpawnedCounterRecommended => not covered
  Dns.Resolver.UpperBoundOk => not covered
  -- Remaining `Dns.Spec.ProtoSpec` rules (wire codec covered in `crates/protocols/dns/verification/acceptance/ProtoDnsAcceptance.lean`):
  Dns.A6PadsOnLoad => not covered
  Dns.AaCovers => not covered
  Dns.AaOnlyForServedZones => not covered
  Dns.AdCdDisregarded => not covered
  Dns.AdResponseRule => not covered
  Dns.AdditionalAddresses => not covered
  Dns.AnswerRRSetsComplete => not covered
  Dns.AuthenticByPolicy => not covered
  Dns.AuthoritativeSource => not covered
  Dns.AuthorityRequired => not covered
  Dns.AxfrTransportOk => not covered
  Dns.BinaryLabelLoadPolicy => not covered
  Dns.CacheAnswerComplete => not covered
  Dns.CacheBelowAuthorityRecommended => not covered
  Dns.CacheCurrent => not covered
  Dns.CacheServes => not covered
  Dns.CacheSkipRecommended => not covered
  Dns.CacheUpdate => not covered
  Dns.CdCopied => not covered
  Dns.ClientIdleCloseRecommended => not covered
  Dns.CnameChainFrom => not covered
  Dns.CnameExclusive => not covered
  Dns.CnameLoopIn => not covered
  Dns.CnameLoopSignalledRecommended => not covered
  Dns.CnameSynthesizable => not covered
  Dns.ConcurrentConnectionsRecommended => not covered
  Dns.ConflictingZoneLoad => not covered
  Dns.ConnectionReuseRecommended => not covered
  Dns.CountsFit => not covered
  Dns.CutDataUsable => not covered
  Dns.DeadServerCache => not covered
  Dns.DeadServerCacheUpdate => not covered
  Dns.DeadServerIndication => not covered
  Dns.DeniedName => not covered
  Dns.Denies => not covered
  Dns.Encodes => not covered
  Dns.Exceeds => not covered
  Dns.ExternalTargetsValid => not covered
  Dns.FailureCacheAdmit => not covered
  Dns.FormErrReply => not covered
  Dns.ForwarderNoBinaryLabels => not covered
  Dns.ForwarderTransactions => not covered
  Dns.FullEncoding => not covered
  Dns.IdleTimerResetRecommended => not covered
  Dns.ServerIdleTimeoutRecommended => not covered
  Dns.InDomainGlue => not covered
  Dns.LowestTtlFrom => not covered
  Dns.MatchOnConnection => not covered
  Dns.MayIssueOnConnection => not covered
  Dns.MiddleboxUdpLimit => not covered
  Dns.MustReplyFormErr => not covered
  Dns.NeededInResponse => not covered
  Dns.NegativeCacheAdmit => not covered
  Dns.NegativeCacheServes => not covered
  Dns.NegativeCacheServesRecommended => not covered
  Dns.NegativeCacheUpdate => not covered
  Dns.NegativeSoaTtl => not covered
  Dns.NegativeTruncation => not covered
  Dns.NonEdnsResponse => not covered
  Dns.NotImpResponse => not covered
  Dns.NsMxTargetsHaveAddresses => not covered
  Dns.NxDomainCutRecommended => not covered
  Dns.OptNotForwarded => not covered
  Dns.OptProcessing => not covered
  Dns.OutstandingPortsDiffer => not covered
  Dns.PayloadAdvertisementRecommended => not covered
  Dns.PipelinedQueriesAnsweredRecommended => not covered
  Dns.PipelinedQueriesHandled => not covered
  Dns.PipeliningRecommended => not covered
  Dns.PureForwarder => not covered
  Dns.QueryAddressing => not covered
  Dns.QuerySenderRules => not covered
  Dns.QuestionSelectsType => DnsResponderNames.selects_rfc
  Dns.RDataOnLoad => not covered
  Dns.RDataTransparent => not covered
  Dns.RRSetTtl => not covered
  Dns.ReacquireRejectedRRSet => not covered
  Dns.ReceiverDecodes => not covered
  Dns.ReceiverDecompressionRecommended => not covered
  Dns.RecursionResponseRules => not covered
  Dns.ReferralTruncation => not covered
  Dns.RequestorPayloadState => not covered
  Dns.ResolverResponseValid => not covered
  Dns.ResponseQuestions => not covered
  Dns.ResponseRRSetRules => not covered
  Dns.ResponseTo => not covered
  Dns.ResponseTransportOk => not covered
  Dns.RetryAfterCloseRecommended => not covered
  Dns.SameData => not covered
  Dns.SameOwnerType => not covered
  Dns.SameRR => not covered
  Dns.SameRRSet => not covered
  Dns.SelectGlue => not covered
  Dns.SenderRules => not covered
  Dns.ServerFailureCache => not covered
  Dns.ServerFailureCacheUpdate => not covered
  Dns.ServerResponseRules => not covered
  Dns.SoaMnameRule => not covered
  Dns.SourceAddressUnpredictableRecommended => not covered
  Dns.SrvTargetsValid => not covered
  Dns.StandardQuestionError => DnsResponderOverflow.answer_overflow_rfc
  Dns.StandardQuestionOverflow => DnsResponderOverflow.answer_overflow_rfc
  Dns.SupportsBothTransports => not covered
  Dns.TargetRules => not covered
  Dns.TargetsNotAliases => not covered
  Dns.TcpCloseAllowed => not covered
  Dns.TcpCloseRecommended => not covered
  Dns.TcpEncodes => not covered
  Dns.TcpResponseStep => not covered
  Dns.TcpServerSchedulingRecommended => not covered
  Dns.TcpTruncation => not covered
  Dns.TcpWritesRecommended => not covered
  Dns.TerminalAnswer => not covered
  Dns.Truncates => not covered
  Dns.Truncation => not covered
  Dns.UdpReplyAddressing => DnsResponderUdp.udp_reply_rfc
  Dns.UdpRequestFits => DnsQueryWire.query_wire_fits_rfc
  Dns.UdpResponseFits => not covered
  Dns.UdpTruncation => not covered
  Dns.UnpredictableQueryIdentity => not covered
  Dns.UnsupportedQuestionError => not covered
  Dns.Valid => not covered
  Dns.WildcardSource => not covered
  Dns.ZoneAnswerComplete => not covered
  Dns.ZoneAvailableOnTwoServers => not covered
  Dns.ZoneCutDataIgnored => not covered
  Dns.ZoneNxtUnique => not covered
  Dns.ZoneResponseTtl => not covered
  Dns.ZoneStructure => not covered
  Dns.ZoneTtlsUniform => not covered
  Dns.ZoneWildcardRules => not covered
  Dns.hasAddress => not covered
  Dns.isAlias => not covered
  Dns.serialLt => not covered
  Dns.FailureEntry.Applies => not covered
  Dns.NegativeEntry.Covers => not covered
  Dns.Opt.SameMeaning => not covered
  Dns.RR.RDataValid => not covered
  Dns.RR.Recased => not covered
  Dns.RR.TtlReadingAllowed => not covered
  Dns.RR.WireValid => not covered
  Dns.Zone.Contains => not covered
  Dns.Zone.DnameMatch => not covered
  Dns.Zone.NameExists => not covered

end DnsEngineAcceptance
