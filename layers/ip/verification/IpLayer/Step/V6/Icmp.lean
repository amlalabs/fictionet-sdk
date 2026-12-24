import IpLayer.Lemmas.V6.Field.DecodeFragmentProps
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3

/-! # IPv6 ICMPv6 handling and transport refusal (`v6.message_of`, `v6.quoted`, `v6.echo`, `v6.echo_whole`, `v6.icmp`, `v6.refused`)

This file: `v6_refused_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v6.refused` (100% unconditional transport refusal) -/

/-- What `v6.refused` gives when the stack hands back an IPv6 datagram no
upper layer took: the host `h'`, the error owed, if any, and the state `q'`. -/
structure V6RefusedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option StackBoundary.Frame) (q' : Whole.State) : Prop where
  refused_ok : v6.refused mem s.host now cast p why = ok h'
  /-- The hand-back step. The match does not generalize over `refused_ok`. -/
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast)
          (match (generalizing := false) why with | .Protocol => .noTransport | .Port => .noPort) owe) q'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } q'
  core : HostSameCore s.host h'
  sent4 : q'.sent4 = q.sent4

theorem v6_refused_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (hacc0 : ∃ pr0 pos0, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr0 pos0)
    (hlim32 : limit6 (wire p.val) ≤ U32.max) :
    ∃ h' owe q', V6RefusedPost mem c e4 e6 g4 g6 s q now cast p why h' owe q' := by
  obtain ⟨pr0, pos0, hacc0⟩ := hacc0
  have hmono_ms : s.host.limit.last.val ≤ now.val := by rw [hnow_eq]; exact hinv.limitLeNow
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hmono_ms
  have hcast_lg : (IpLayerV4.castOf cast != .unicast) = (cast != .Unicast) := by
    unfold IpLayerV4.castOf; cases cast <;> simp [bne, BEq.beq]
  let hb : HandBack := match why with | .Protocol => .noTransport | .Port => .noPort
  have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
    intro t ht; simp only [List.mem_map] at ht; obtain ⟨x, hx, rfl⟩ := ht
    exact le_trans (hinv.limit.past_le_last x hx) hmono
  have hrl_past : Icmp6RateLimited 9 1 (q.errors6.map (· / 100)) := hinv.limit.rate_limited
  have hnone_ok : ∀ (h' : _) (hrf : v6.refused mem s.host now cast p why = ok h')
      (hcore' : HostSameCore s.host h') (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
      (howes' : Owes mem h'.icmp q.owed) (hcnt' : h'.icmp.count = s.host.icmp.count) (hsz' : h'.icmp.size = s.host.icmp.size)
      (hlim' : LimitInv h'.limit q.errors6),
      ∃ h'_ owe q', V6RefusedPost mem c e4 e6 g4 g6 s q now cast p why h'_ owe q' := by
    intro h' hrf hcore' hlast howes' hcnt' hsz' hlim'
    have hhb : HandBack6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val)
        (IpLayerV4.castOf cast != .unicast) hb none := by
      refine ⟨pr0, pos0, hacc0, ?_⟩
      cases why with
      | Protocol =>
        dsimp only [hb]
        exact ⟨.headerError (.nextHeaderUnrecognized 0), none, (fun h => by cases h), (fun _ => ⟨0, rfl⟩),
          ⟨by decide, by decide, hpast_le, hrl_past, Or.inl (fun h => h)⟩, trivial⟩
      | Port =>
        dsimp only [hb]
        exact ⟨.portUnreachable, none, (fun _ => rfl), (fun h => by cases h),
          ⟨by decide, by decide, hpast_le, hrl_past, Or.inl (fun h => h)⟩, trivial⟩
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast) hb none) q :=
      ⟨Or.inl hhb, by cases q; simp [Whole.State.owe]⟩
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by
      rw [hcore'.now_eq]; omega
    have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl howes' hsz'
      (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) hlim' hlimNow'
    exact ⟨h', none, q,
      { refused_ok := hrf
        step := hstep
        inv := hinv'
        core := hcore'
        sent4 := rfl }⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases dec with
  | Err _ =>
    exact hnone_ok s.host (by unfold v6.refused; exact v6_step_bind hdec_ok rfl)
      (hostSameCore_refl s.host) (le_max_left _ _) hinv.owed rfl rfl hinv.limit
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq, hlim⟩ := hdec_spec
    have hend_eq' : h.end.val = 40 + v6PacketPayloadLength (wire p.val) := hend_eq
    cases htl : h.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      exact hnone_ok s.host (by unfold v6.refused; exact v6_step_bind hdec_ok (by dsimp only; rw [htl]))
        (hostSameCore_refl s.host) (le_max_left _ _) hinv.owed rfl rfl hinv.limit
    | Upper pr at_ =>
      by_cases h58 : pr = v6.ICMP6
      · exact hnone_ok s.host (by unfold v6.refused; exact v6_step_bind hdec_ok (by dsimp only; rw [htl]; dsimp only; rw [v6_if_t h58]))
          (hostSameCore_refl s.host) (le_max_left _ _) hinv.owed rfl rfl hinv.limit
      · have hv6icmp : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
        have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by rw [hv6icmp]; exact e))
        have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
            v6Version (wire p.val) = 6 := by
          unfold ipv6Meaning at hmean
          by_contra hc
          have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
          rw [v6_if_f hneg] at hmean; cases hmean
        have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
        have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := hcond.2.1
        have hend_le : h.end.val ≤ p.length := by
          rw [hend_eq']; have hwl : (wire p.val).length = p.length := wire_length p.val; omega
        have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
            v6ValidJumboField (wire p.val) = none) := by
          intro hmj
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
          have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
              v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
              v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
          unfold ipv6Meaning ipv6Walk at hmean
          rw [v6_if_t hcond', v6_if_t hmj'] at hmean
          by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length < 42
          · rw [v6_if_t h42] at hmean; cases hmean
          · rw [v6_if_f h42] at hmean
            by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length <
                48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
            · rw [v6_if_t h48] at hmean; cases hmean
            · rw [v6_if_f h48] at hmean; dsimp only at hmean
              cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
                  true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
                  (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
                (rw [hws] at hmean; cases hmean)
        have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper pr.val at_.val) := by
          unfold ipv6Meaning at hmean
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
          rw [v6_if_t hcond'] at hmean
          cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
          | error e =>
            change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
            rw [hw] at hmean; cases hmean
          | ok t =>
            change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
            rw [hw] at hmean; simp only [Option.some.injEq] at hmean
            have ht : m.tail = t := by rw [← hmean]
            rw [← ht, hmtail, htl]
        have hwf_eq := (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) hfitp hno_mj hcond.1 hcond.2.2 hlim).upper pr.val at_.val hcw_ok
        have hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr.val at_.val := ⟨hacc0.1, hacc0.2.1, hwf_eq⟩
        obtain ⟨hdst_nl, hdst_nsc0, hdest_node⟩ := addressed6_dst_props c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hcond.1 hacc0.2.1
        obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } p hend_le)
        dsimp only at hinv_v hinv_l
        have hinsp_eq : v6ErrorInspectLength (wire p.val) = h.end.val := by
          unfold v6ErrorInspectLength
          have hneg : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
              (v6ValidJumboField (wire p.val)).isNone = true) := by
            intro ⟨a, b, c⟩; exact hno_mj ⟨a, b, Option.isNone_iff_eq_none.mp c⟩
          rw [v6_if_f hneg, hend_eq']; omega
        have hinv_w : wire inv.val = (wire p.val).take (v6ErrorInspectLength (wire p.val)) := by
          rw [hinv_v, hinsp_eq]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
        have hinv_40 : 40 ≤ inv.length := by rw [hinv_l, hend_eq']; omega
        have hfix :=
          v6_fixed_header_prefix (wire p.val) (v6ErrorInspectLength (wire p.val)) (by rw [hinsp_eq, hend_eq']; omega)
        have hinv_v6 := hfix.version
        have hinv_src := hfix.source
        have hinv_dst := hfix.destination
        rw [← hinv_w] at hinv_v6 hinv_src hinv_dst
        let err_msg : fictionet_proto_ip.icmp.Message :=
          Refused.casesOn why (.V6ParameterProblem 1#u8 (UScalar.cast .U32 h.field)) (.V6DestinationUnreachable 4#u8)
        let rep : v6.Report6 := { error := err_msg, group := false }
        have hrep_valid : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
            (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
            (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr) := by
          cases why <;> [exact Or.inr (Or.inr ⟨1#u8, UScalar.cast .U32 h.field, by decide, rfl⟩); exact Or.inl ⟨4#u8, by decide, rfl⟩]
        obtain ⟨h', owe, hrep_ok, hcore', hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
          v6_report_spec mem c e4 e6 g4 g6 c.gateway6 s.host q now cast hinv.memLaws hinv.cfgEq hinv.cfgOk.routed hinv.addr6
            hinv.owed hinv.icmpSizeMtu hinv.icmpCountHalf hinv.limit hmono inv hinv_40 (hinv_v6.trans hcond.2.2) (by rw [hinv_dst]; exact hdst_nl) (fun src _ => hinv.next_hop6 src)
            rep hrep_valid
        have href_eq : v6.refused mem s.host now cast p why = ok h' := by
          unfold v6.refused
          simp only [core.slice.index.Slice.index]
          rw [hdec_ok, bind_ok]; dsimp only
          rw [htl]; dsimp only; rw [v6_if_f h58]
          clear hnone_ok hrep_valid hpost hb
          cases why
          · dsimp only
            rw [show lift (UScalar.cast .U32 h.field) = ok (UScalar.cast .U32 h.field) from rfl, bind_ok]
            rw [bind_ok, hinv_ok, bind_ok]
            rw [show lift (Std.Array.empty U8).to_slice = ok (Std.Array.empty U8).to_slice from rfl, bind_ok, bind_ok]
            exact hrep_ok
          · dsimp only
            rw [bind_ok, hinv_ok, bind_ok]
            rw [show lift (Std.Array.empty U8).to_slice = ok (Std.Array.empty U8).to_slice from rfl, bind_ok, bind_ok]
            exact hrep_ok
        cases owe with
        | none =>
          exact hnone_ok h' href_eq hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
        | some f =>
          obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hfits, ⟨src_, hsrc_v, goes⟩, hsrc_a,
            pk, x, hx_eq, henc, hmay, hexts, htail, hi_enc⟩ := hpost
          have hftos := goes.tos; have hftc := goes.traffic_class
          have hfdst_f := goes.destination.trans hsrc_v
          have howed_f := goes.owed_ok e4 g4 g6 (redirOf s.host) hfits
          rw [hinv_src] at hs_nz hs_nl hs_nm hfdst_f
          rw [hinv_dst] at hallow hsrc_a
          dsimp only [rep] at hallow hx_eq
          obtain ⟨hdst_nm, huni_cast⟩ := hallow.resolve_right (by decide)
          have hncar := not_carriesIcmp6ErrorOrRedirect_of_upper_ne58 (wire p.val) (IpLayerV4.castOf cast != .unicast)
            ((hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val))) hcond.2.1 hno_mj pr.val at_.val hcw_ok hne58
          have hnforb : ∀ ex : Bool, ¬ Icmp6ErrorForbidden
              ⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩ ex := by
            intro ex; unfold Icmp6ErrorForbidden
            rintro (hcar | hsc0 | ⟨_, hm | hlg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
            · exact hncar hcar
            · exact hdst_nsc0 hsc0
            · rw [hdst_nm] at hm; cases hm
            · rw [hcast_lg, huni_cast] at hlg; simp at hlg
            · exact hs_nz hs0
            · rw [hs_nm] at hsm; cases hsm
            · simp [hostOf, RfcFormIpReading.ipHostOf] at hany
            · exact hs_nl hs1
          have hquote : Icmp6Quote (40 - 40) ((wire p.val).take (v6ErrorInspectLength (wire p.val))) ((wire inv.val).take 1232) := by
            unfold Icmp6Quote ipv6MinMtu; rw [hinv_w]; exact ⟨by omega, rfl⟩
          let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ [now.val] }
          have hlimNow' : h'.limit.last.val ≤ h'.now.val := by
            rw [hcore'.now_eq]; omega
          have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl
            (by simpa [q', Whole.State.owe] using howes') hsz'
            (fun g hg => by
              rw [hostSameCore_redirOf hcore']
              simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
              rcases hg with hg | rfl
              · exact hinv.owedOk g hg
              · exact howed_f) (by simpa [q', Whole.State.owe] using hlim') hlimNow'
          cases why with
          | Protocol =>
            dsimp only [err_msg] at hx_eq
            obtain ⟨hfld_le, herr_unrec⟩ := decode_field_unrecognized c e4 e6 g4 g6 p h pr at_ hdec_ok htl hne58
            have hfld_le32 : h.field.val ≤ U32.max :=
              Nat.le_trans (Nat.le_of_lt hfld_le) (by rw [hend_eq']; exact hlim32)
            have hfld_cast : (UScalar.cast .U32 h.field : U32).val = h.field.val := by
              rw [UScalar.cast_val_eq]
              have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
              exact Nat.mod_eq_of_lt (by omega)
            have hfld_bv : BitVec.ofNat 32 h.field.val = (UScalar.cast .U32 h.field : U32).bv :=
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_ofNat, UScalar.bv_toNat, hfld_cast]
                have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
                exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using Nat.lt_of_le_of_lt hfld_le32 this))
            have herr_for : Icmp6ErrorFor
                (protocolConfig6 { hostOf c e4 e6 g4 g6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6 g4 g6).upper6 n })
                (wire p.val) (.headerError (.nextHeaderUnrecognized h.field.val)) x :=
              ⟨herr_unrec, ⟨(wire inv.val).take 1232, by rw [hx_eq, hfld_bv]; rfl⟩⟩
            have hresp : Icmp6ErrorResponse
                (protocolConfig6 { hostOf c e4 e6 g4 g6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6 g4 g6).upper6 n })
                (nodeAddresses (hostOf c e4 e6 g4 g6))
                ⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩
                (.headerError (.nextHeaderUnrecognized h.field.val)) f.bytes x := by
              refine ⟨hcond.1, hcond.2.2, hnforb _, (fun h => by cases h), herr_for,
                ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
              rw [hx_eq]; exact hquote
            have hhb : HandBack6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val)
                (IpLayerV4.castOf cast != .unicast) .noTransport (some f) :=
              ⟨pr.val, at_.val, hacc, .headerError (.nextHeaderUnrecognized h.field.val), some (f.bytes, x),
                (fun h => by cases h), (fun _ => ⟨h.field.val, rfl⟩),
                ⟨by decide, by decide, hpast_le, hrl_past, by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩,
                rfl, by rw [hftos, hftc]⟩
            exact ⟨h', some f, q',
              { refused_ok := href_eq
                step := ⟨Or.inl hhb, rfl⟩
                inv := hinv'
                core := hcore'
                sent4 := rfl }⟩
          | Port =>
            dsimp only [err_msg] at hx_eq
            have hmean_host := ipv6Meaning_hostOf c e4 e6 g4 g6 (wire p.val)
            have hmean_p : ipv6Meaning (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) = some m := by
              have ends := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
              rw [hdec_ok, WP.spec_ok, ← wire_eq] at ends
              rw [hmean_host, ends.1, htl]; exact hmean
            have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
                ⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩
                .portUnreachable f.bytes x := by
              refine ⟨hcond.1, hcond.2.2, hnforb _,
                (fun _ => ⟨hdest_node, m, pr.val, at_.val, hmean_p, by rw [hmtail, htl]⟩),
                ⟨(wire inv.val).take 1232, by rw [hx_eq]; rfl⟩,
                ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
              rw [hx_eq]; exact hquote
            have hhb : HandBack6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val)
                (IpLayerV4.castOf cast != .unicast) .noPort (some f) :=
              ⟨pr.val, at_.val, hacc, .portUnreachable, some (f.bytes, x),
                (fun _ => rfl), (fun h => by cases h),
                ⟨by decide, by decide, hpast_le, hrl_past, by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩,
                rfl, by rw [hftos, hftc]⟩
            exact ⟨h', some f, q',
              { refused_ok := href_eq
                step := ⟨Or.inl hhb, rfl⟩
                inv := hinv'
                core := hcore'
                sent4 := rfl }⟩

end IpLayerV6
