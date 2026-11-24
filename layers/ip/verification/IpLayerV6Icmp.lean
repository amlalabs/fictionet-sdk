import IpLayerV6TooBig

/-! # IPv6 ICMPv6 handling and transport refusal (`v6.message_of`, `v6.quoted`, `v6.echo`, `v6.echo_whole`, `v6.icmp`, `v6.refused`)

Proves 100% unconditional specifications (zero `Arrive6Ok`, zero `Refused6Ok`,
zero `NoAtomicFragment6`, universal MTU via `ConfigOk`):
* `v6_message_of_spec`: `v6.message_of` matches `Icmp6HasError` and `icmp6Meaning`;
* `v6_quoted_spec`: `v6.quoted` parameterized by `fragments : Bool`, using
  `has_fragment_header_spec` and filtering protocols `{50, 51, 58}`;
* `v6_echo_reply_witness`: pure wire-packet witness for ANY IPv6 Echo Reply up to
  4 GiB (standard header for `8 + data.length ≤ 65535`, Hop-by-Hop Jumbo Payload
  option for `65535 < 8 + data.length < 2^32 - 8`);
* `v6_echo_spec` & `v6_echo_whole_spec`: `v6.echo` / `v6.echo_whole` refine
  `Answer6` unconditionally (using `v6_echo_reply_witness` on no-route / >1280);
* `v6_icmp_spec`: `v6.icmp` refines `Whole.Step.icmp6` unconditionally when
  `s.host.icmp.len < s.host.icmp.count`;
* `v6_refused_spec`: `v6.refused` refines `Whole.Step.handBack6` unconditionally. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

open scoped Classical

/-! ## `v6.message_of` -/

private theorem icmp6Meaning_some_of_msg (m : Bytes) (msg : fictionet_proto_ip.icmp.Message)
    (h : icmp6Meaning m = match msg with
      | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (m.drop 8))
      | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8))
      | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (m.drop 8))
      | .V6ParameterProblem c p => some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (m.drop 8))
      | .V6EchoRequest e => some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
      | .V6EchoReply e => some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
      | .V6Unknown k c => some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4)
          else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4))
      | _ => none) :
    (∀ src dst, Icmp6ChecksumVerifies src dst m → ∀ e, ¬ Icmp6HasError src dst m e) ∨
      icmp6Meaning m = none := by
  by_cases hnone : icmp6Meaning m = none
  · exact Or.inr hnone
  left
  intro src dst hck e he
  cases e with
  | truncated =>
    unfold Icmp6HasError at he
    unfold icmp6Meaning at hnone
    rw [v6_if_t he] at hnone; exact hnone rfl
  | badChecksum => exact he.2 hck
  | undefinedCode =>
    obtain ⟨h2, ht, hc⟩ := he
    have hlt_c : icmpCode m < 256 := by
      unfold icmpCode byteAt
      cases m[1]? with | none => simp | some b => simpa using b.toNat_lt
    unfold icmp6Meaning at h hnone
    by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
    · rw [v6_if_t htr] at hnone; exact hnone rfl
    rw [v6_if_f htr] at h
    rcases ht with h128 | h129
    · simp only [h128, show ¬ (128 : Nat) = 1 by decide, show ¬ (128 : Nat) = 2 by decide,
        show ¬ (128 : Nat) = 3 by decide, show ¬ (128 : Nat) = 4 by decide, ↓reduceIte] at h
      cases msg with
      | V6EchoRequest e =>
        simp only [Option.some.injEq, Icmp6Message.echoRequest.injEq] at h
        have h0 := congrArg BitVec.toNat h.1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_c] at h0
        exact hc h0
      | V6Unknown k c =>
        by_cases hk : k.val < 128 <;> simp [hk] at h
      | _ => cases h
    · simp only [h129, show ¬ (129 : Nat) = 1 by decide, show ¬ (129 : Nat) = 2 by decide,
        show ¬ (129 : Nat) = 3 by decide, show ¬ (129 : Nat) = 4 by decide,
        show ¬ (129 : Nat) = 128 by decide, ↓reduceIte] at h
      cases msg with
      | V6EchoReply e =>
        simp only [Option.some.injEq, Icmp6Message.echoReply.injEq] at h
        have h0 := congrArg BitVec.toNat h.1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_c] at h0
        exact hc h0
      | V6Unknown k c =>
        by_cases hk : k.val < 128 <;> simp [hk] at h
      | _ => cases h

theorem v6_message_of_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let src := addr6 (source6 (wire d.val))
    let dst := addr6 (destination6 (wire d.val))
    ∃ om, v6.message_of h at_ d = ok om ∧
      match om with
      | none => ∃ e, Icmp6HasError src dst m e
      | some msg =>
        (∀ e, ¬ Icmp6HasError src dst m e) ∧
        Icmp6ChecksumVerifies src dst m ∧
        icmp6Meaning m = match msg with
          | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8))
          | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6ParameterProblem c p => some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (m.drop 8))
          | .V6EchoRequest e => some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6EchoReply e => some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6Unknown k c => some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4)
              else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4))
          | _ => none := by
  have hsrc_bv : h.source.bv = addr6 (source6 (wire d.val)) := by
    rw [source6_eq (wire d.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = addr6 (destination6 (wire d.val)) := by
    rw [destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  obtain ⟨msl, hmsl_ok, hmsl_v, hmsl_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at_, «end» := h.end } d hle hend)
  dsimp only at hmsl_v hmsl_l
  have hmsl_w : wire msl.val = slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := by
    rw [hmsl_v, ← hlim]; unfold wire slice List.slice
    rw [List.map_take, List.map_drop]
  obtain ⟨ck, hck_ok, hck_iff⟩ := ok_of_spec (IcmpChecksum.icmp6_checksum h.source h.destination msl)
  change ck.val = 0 ↔ Icmp6ChecksumVerifies h.source.bv h.destination.bv (wire msl.val) at hck_iff
  rw [hsrc_bv, hdst_bv, hmsl_w] at hck_iff
  by_cases hck0 : ck != 0#u16
  · have hck_nz : ck.val ≠ 0 := by simpa using hck0
    have hncv : ¬ Icmp6ChecksumVerifies (addr6 (source6 (wire d.val))) (addr6 (destination6 (wire d.val)))
        (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) := fun hv => hck_nz (hck_iff.mpr hv)
    refine ⟨none, ?_, ?_⟩
    · unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_t hck0]))
    · by_cases h4 : (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length < 4
      · refine ⟨.truncated, ?_⟩
        unfold Icmp6HasError; split_ifs <;> omega
      · exact ⟨.badChecksum, by omega, hncv⟩
  · have hck_z : ck.val = 0 := by simpa using hck0
    have hcv := hck_iff.mp hck_z
    obtain ⟨rr, hrr_ok, hrr_spec⟩ := ok_of_spec (IcmpHeaderRfc.icmp6_header_decode msl)
    have hmsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) msl.val =
        slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := hmsl_w
    rw [hmsl_w'] at hrr_spec
    cases rr with
    | Err err =>
      refine ⟨none, ?_, ?_⟩
      · unfold v6.message_of
        exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))
      · rcases hrr_spec with ⟨_, ht⟩ | ⟨_, hc⟩
        · exact ⟨.truncated, ht _ _⟩
        · exact ⟨.undefinedCode, hc _ _⟩
    | Ok rd =>
      obtain ⟨_, hmean⟩ := hrr_spec
      have hnot_none : icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) ≠ none := by
        intro hnn
        rw [← hmsl_w] at hnn
        have hlen_lt : msl.length < (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) := by
          unfold icmp6Meaning at hnn
          by_contra hge
          rw [v6_if_f (by rw [wire_length]; exact hge)] at hnn
          split_ifs at hnn
        unfold fictionet_proto_ip.icmp.read at hrr_ok
        dsimp only at hrr_ok
        by_cases hlt2 : msl.len < 2#usize
        · rw [v6_if_t hlt2] at hrr_ok; simp at hrr_ok
        rw [v6_if_f hlt2] at hrr_ok
        have h2' : 2 ≤ msl.length := by scalar_tac
        obtain ⟨t0, c1⟩ := IcmpHeaderRfc.kc msl h2'
        rw [IcmpHeaderRfc.idx_lit msl 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega),
          IcmpHeaderRfc.idx_lit msl 1 (IcmpHeaderRfc.small _ (by norm_num)) (by omega)] at hrr_ok
        simp only [bind_ok] at hrr_ok
        obtain ⟨rc, hrc_ok, _⟩ := ok_of_spec (IcmpHeaderRfc.code6_spec (msl.val[0]!) (msl.val[1]!))
        rw [hrc_ok, bind_ok] at hrr_ok
        cases rc with
        | Err _ => simp at hrr_ok
        | Ok _ =>
          dsimp only at hrr_ok
          obtain ⟨L, hL_ok, hL_val⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (msl.val[0]!))
          rw [hL_ok, bind_ok] at hrr_ok
          have hL_ge : (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) = L.val := by
            have ht0 : msl.val[0]!.val = byteAt (wire msl.val) 0 := t0.symm
            rw [hL_val, ht0]; unfold IcmpHeaderRfc.hlen6 icmp6IsKnown icmpType
            by_cases h1 : byteAt (wire msl.val) 0 = 1 <;>
            by_cases h2 : byteAt (wire msl.val) 0 = 2 <;>
            by_cases h3 : byteAt (wire msl.val) 0 = 3 <;>
            by_cases h4 : byteAt (wire msl.val) 0 = 4 <;>
            by_cases h128 : byteAt (wire msl.val) 0 = 128 <;>
            by_cases h129 : byteAt (wire msl.val) 0 = 129 <;>
            simp [h1, h2, h3, h4, h128, h129]
          have hltL : msl.len < L := by
            change msl.length < L.val; omega
          rw [v6_if_t hltL] at hrr_ok; simp at hrr_ok
      have hno_err := (icmp6Meaning_some_of_msg _ rd.message hmean).resolve_right hnot_none _ _ hcv
      refine ⟨some rd.message, ?_, hno_err, hcv, hmean⟩
      unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))

/-! ## `v6.quoted` (unconditional, parameterized by `fragments : Bool`) -/

private theorem usize_le_max (u : Usize) : u.val ≤ Usize.max := by scalar_tac

theorem v6_quoted_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (fragments : Bool) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hv6 : v6Version (wire d.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hend32 : h.end.val ≤ U32.max)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let q := m.drop 8
    let hadFrag := if fragments then true else hasFragmentHeader6 (wire d.val)
    ∃ ou, v6.quoted h at_ fragments d = ok ou ∧
      match ou with
      | none =>
        (invokingProtocol q = none ∧
          ¬ (40 ≤ q.length ∧ v6Version q = 6 ∧ ∃ pr up, chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up))) ∨
        (∃ pr up, 40 ≤ q.length ∧ v6Version q = 6 ∧
          chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up) ∧
          invokingProtocol q = some pr ∧
          (pr = 58 ∨ pr = 50 ∨ pr = 51))
      | some u =>
        ∃ pr up, 40 ≤ q.length ∧ v6Version q = 6 ∧
          chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up) ∧
          invokingProtocol q = some pr ∧
          pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧
          ReadUp6 u (.upward (.error pr (error6 (wire d.val) at_.val (some (destination6 (wire d.val))) q pr up hadFrag))) := by
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let q := m.drop 8
  let hadFrag := if fragments then true else hasFragmentHeader6 (wire d.val)
  have hdlen : d.val.length = d.length := rfl
  have hm_len : m.length = h.end.val - at_.val := by
    simp only [m, slice, List.length_take, List.length_drop, wire_length, hdlen, ← hlim]; omega
  obtain ⟨diff, hdiff_ok, hdiff_v⟩ := ok_of_spec (UScalar.sub_spec (x := h.end) (y := at_) hle)
  have hdiff_val : diff.val = h.end.val - at_.val := hdiff_v.1
  by_cases hlt : diff < 8#usize
  · have hlt_v : h.end.val - at_.val < 8 := by rw [← hdiff_val]; scalar_tac
    have hq_len : q.length = 0 := by simp [q, hm_len]; omega
    refine ⟨none, ?_, Or.inl ⟨by unfold invokingProtocol; rw [v6_if_t (Or.inl (by change q.length < 40; omega))],
      fun h => by change 40 ≤ q.length ∧ _ at h; omega⟩⟩
    unfold v6.quoted; exact v6_step_bind hdiff_ok (by rw [v6_if_t hlt])
  · have hge_v : 8 ≤ h.end.val - at_.val := by rw [← hdiff_val]; scalar_tac
    have hadd8 : at_.val + 8 ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
    obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
    have hat8_val : at8.val = at_.val + 8 := hat8v
    obtain ⟨qsl, hqsl_ok, hqsl_v, hqsl_l⟩ :=
      ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } d
        (by change at8.val ≤ h.end.val; rw [hat8_val]; omega) hend)
    dsimp only at hqsl_v hqsl_l
    have hqsl_w : wire qsl.val = q := by
      rw [hqsl_v, hat8_val]
      simp only [q, m, slice, List.slice, ← hlim]
      unfold wire
      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
      congr 1
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C qsl)
    have hqsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val = q := hqsl_w
    rw [hqsl_w'] at hfix_spec
    cases ofix with
    | none =>
      have hbad : q.length < 40 ∨ v6Version q ≠ 6 := by
        rcases hfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2.2
      refine ⟨none, ?_, Or.inl ⟨by unfold invokingProtocol; rw [v6_if_t hbad],
        fun ⟨h1, h2, _⟩ => by rcases hbad with hb | hb <;> [exact absurd h1 (by change ¬ 40 ≤ q.length; omega); exact hb h2]⟩⟩
      unfold v6.quoted
      exact v6_step_bind hdiff_ok (by rw [v6_if_f hlt]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok rfl)))
    | some orig =>
      obtain ⟨hq40, hqv6, _, hqnh, _, _, _⟩ := hfix_spec
      have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
      have hqlen_eq : qsl.length = q.length := by rw [← hqsl_w, wire_length]
      obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper qsl orig.next_header v6.HEADER (qsl.length + 1) (by omega))
      have hqu_eq : quotedUpper (qsl.length + 1) (wire qsl.val) orig.next_header.val v6.HEADER.val =
          chainUpperAt (v6NextHeader q) 40 (q.drop 40) := by
        rw [hqsl_w, h40_hdr, show (40#usize : Usize).val = 40 from rfl, hqnh]
        exact quotedUpper_eq_chainUpperAt q (qsl.length + 1) (v6NextHeader q) 40 (by omega) hq40
      have hqu_eq' : quotedUpper (qsl.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val)
          orig.next_header.val v6.HEADER.val =
          chainUpperAt (v6NextHeader q) 40 (q.drop 40) := hqu_eq
      rw [hqu_eq'] at hou_eq
      have hshift : chainUpperAt (v6NextHeader q) 40 (q.drop 40) =
          (chainUpperAt (v6NextHeader q) 0 (q.drop 40)).map (fun p => (p.1, p.2 + 40)) := by
        simpa using chainUpperAt_shift (v6NextHeader q) 0 40 (q.drop 40)
      cases ou with
      | none =>
        have hcu0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = none := by
          rw [hshift] at hou_eq
          cases h0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) with
          | none => rfl
          | some _ => rw [h0] at hou_eq; simp at hou_eq
        have hinv_n : invokingProtocol q = none := by
          unfold invokingProtocol
          rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q.drop 40) (v6NextHeader q) 0, hcu0]; rfl
        refine ⟨none, ?_, Or.inl ⟨hinv_n, fun ⟨_, _, pr, up, hcu'⟩ => by rw [hcu0] at hcu'; cases hcu'⟩⟩
        unfold v6.quoted
        exact v6_step_bind hdiff_ok (by rw [v6_if_f hlt]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok rfl))))
      | some pr_up =>
        rcases pr_up with ⟨pr_u, up_u⟩
        have hcu40 : chainUpperAt (v6NextHeader q) 40 (q.drop 40) = some (pr_u.val, up_u.val) := hou_eq.symm
        obtain ⟨hup_ge40, hup_le⟩ := chainUpperAt_bounds (q.drop 40) (v6NextHeader q) 40 pr_u.val up_u.val hcu40
        simp only [List.length_drop] at hup_le
        have hup_le_q : up_u.val ≤ qsl.length := by omega
        have hcu0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr_u.val, up_u.val - 40) := by
          rw [hshift] at hcu40
          cases h0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) with
          | none => rw [h0] at hcu40; simp at hcu40
          | some p0 =>
            rw [h0] at hcu40; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu40
            obtain ⟨h1, h2⟩ := hcu40; congr 1; exact Prod.ext h1 (by omega)
        have hinv_s : invokingProtocol q = some pr_u.val := by
          unfold invokingProtocol
          rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q.drop 40) (v6NextHeader q) 0, hcu0]; rfl
        have hv6icmp : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
        by_cases hskip_pr : (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = true
        · have hpr_in : pr_u.val = 58 ∨ pr_u.val = 50 ∨ pr_u.val = 51 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, hv6icmp] at hskip_pr
            rcases hskip_pr with (rfl | rfl) | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          refine ⟨none, ?_, Or.inr ⟨pr_u.val, up_u.val - 40, hq40, hqv6, hcu0, hinv_s, hpr_in⟩⟩
          unfold v6.quoted
          exact v6_step_bind hdiff_ok (by
            rw [v6_if_f hlt]
            exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok (by
              change (if (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = true then ok none else _) = ok none
              rw [v6_if_t hskip_pr])))))
        · have hskip_f : (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = false := Bool.eq_false_iff.mpr hskip_pr
          have hne_pr : pr_u.val ≠ 58 ∧ pr_u.val ≠ 50 ∧ pr_u.val ≠ 51 := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, hv6icmp] at hskip_f
            exact ⟨fun e => hskip_f.1.1 (UScalar.eq_of_val_eq e),
              fun e => hskip_f.1.2 (UScalar.eq_of_val_eq e),
              fun e => hskip_f.2 (UScalar.eq_of_val_eq e)⟩
          have hnot_gt : ¬ up_u > Slice.len qsl := by
            intro hgt
            have h1 : (Slice.len qsl).val < up_u.val := hgt
            change qsl.length < up_u.val at h1; omega
          obtain ⟨odfix, hdfix_ok, hdfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C d)
          cases odfix with
          | none =>
            exfalso
            rcases hdfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
            · change (wire d.val).length < 40 at h1; rw [wire_length] at h1; change d.length < 40 at h1; omega
            · exact h2.2 hv6
          | some dfix =>
            obtain ⟨_, _, _, hdfnh, hdhl, _, _⟩ := hdfix_spec
            have hnot_gt32 : ¬ h.end > UScalar.cast .Usize core.num.U32.MAX := by
              have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
                rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
              intro hgt
              have h1 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := hgt
              omega
            have hfrag_step :
                (if fragments then ok (dfix, true)
                 else do
                   let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) d
                     { start := v6.HEADER, «end» := h.end }
                   let frag_hdr1 ← v6.has_fragment_header dfix.next_header s
                   ok (dfix, frag_hdr1)) = ok (dfix, hadFrag) := by
              cases fragments with
              | true => rfl
              | false =>
                dsimp only [hadFrag]
                obtain ⟨psl, hpsl_ok, hpsl_v, _⟩ :=
                  ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := v6.HEADER, «end» := h.end } d
                    (by rw [h40_hdr]; show 40 ≤ h.end.val; omega) hend)
                dsimp only at hpsl_v
                have hpsl_w : wire psl.val = v6Payload (wire d.val) := by
                  rw [hpsl_v, h40_hdr, hlim]
                  unfold v6Payload slice limit6 payloadLength6 List.slice wire
                  rw [List.map_take, List.map_drop, show (40#usize : Usize).val = 40 from rfl]; congr 1; omega
                obtain ⟨bf, hbf_ok, hbf_v⟩ := ok_of_spec (has_fragment_header_spec dfix.next_header psl)
                have hbf_eq : bf = hasFragmentHeader6 (wire d.val) := by
                  rw [hbf_v, hpsl_w, hdfnh]; rfl
                simp only [Bool.false_eq_true, ↓reduceIte, core.slice.index.Slice.index]
                exact v6_step_bind hpsl_ok (v6_step_bind hbf_ok (by rw [hbf_eq]))
            obtain ⟨pkt, hpkt_ok, hpkt_v, hpkt_l⟩ :=
              ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } d hend)
            dsimp only at hpkt_v hpkt_l
            have hi4_le : at8.val + up_u.val ≤ h.end.val := by
              have : qsl.length = h.end.val - at8.val := hqsl_l
              omega
            obtain ⟨i4, hi4_ok, hi4_v⟩ := ok_of_spec (Usize.add_spec (x := at8) (y := up_u) (le_trans hi4_le (usize_le_max h.end)))
            have hcast_u32 : ∀ (u : Usize), u.val ≤ U32.max → (UScalar.cast .U32 u : U32).val = u.val := by
              intro u hu
              rw [UScalar.cast_val_eq]
              have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
              exact Nat.mod_eq_of_lt (by omega)
            have hi3_v : (UScalar.cast .U32 at_ : U32).val = at_.val := hcast_u32 at_ (by omega)
            have hi5_v : (UScalar.cast .U32 i4 : U32).val = i4.val := hcast_u32 i4 (by omega)
            have hi6_v : (UScalar.cast .U32 h.end : U32).val = h.end.val := hcast_u32 h.end hend32
            let u : fictionet_interface_datagrams.Up
                (fictionet_interface_datagrams.Datagram (Slice U8))
                (fictionet_interface_datagrams.Errored (Slice U8)) :=
              .Upward (.Error pr_u
                { packet := pkt
                  start := UScalar.cast .U32 at_
                  upper := UScalar.cast .U32 i4
                  «end» := UScalar.cast .U32 h.end
                  protocol := pr_u
                  hop_limit := dfix.hop_limit
                  fragment_header := hadFrag
                  specific := .Destination })
            have hq_eq : v6.quoted h at_ fragments d = ok (some u) := by
              unfold v6.quoted
              simp only [core.slice.index.Slice.index]
              rw [hdiff_ok, bind_ok, v6_if_f hlt, hat8, bind_ok, hqsl_ok, bind_ok, hfix_ok, bind_ok]; dsimp only
              rw [hou_ok, bind_ok]
              change (if (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = true then ok none else _) = _
              rw [v6_if_f hskip_pr]
              rw [v6_if_f hnot_gt, hdfix_ok, bind_ok]; dsimp only
              rw [show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl, bind_ok,
                v6_if_f hnot_gt32]
              rw [show (if fragments then ok (dfix, true) else do
                  let s ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := v6.HEADER, «end» := h.end } d
                  let frag_hdr1 ← v6.has_fragment_header dfix.next_header s
                  ok (dfix, frag_hdr1)) = ok (dfix, hadFrag) from hfrag_step, bind_ok]
              simp only [hpkt_ok, lift, bind_ok, hi4_ok]; rfl
            have hpkt_w : wire pkt.val = (wire d.val).take (limit6 (wire d.val)) := by
              rw [hpkt_v, hlim]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
            have h40_lim : 40 ≤ limit6 (wire d.val) := by omega
            have hb0_w' : byteAt (wire pkt.val) 0 / 16 = 6 := by
              rw [hpkt_w]; unfold byteAt
              rw [List.getElem?_take_of_lt (by omega)]
              exact hv6
            have hsrc_w' : source6 (wire pkt.val) = source6 (wire d.val) := by
              rw [hpkt_w]; unfold source6 slice
              rw [List.drop_take, List.take_take]
              congr 1; omega
            have hdst_w' : destination6 (wire pkt.val) = destination6 (wire d.val) := by
              rw [hpkt_w]; unfold destination6 slice
              rw [List.drop_take, List.take_take]
              congr 1; omega
            have hhdr_w' : slice (wire pkt.val) 0 at_.val = (wire d.val).take at_.val := by
              rw [hpkt_w]; unfold slice
              rw [List.drop_zero, List.take_take]
              congr 1; omega
            have hbytes_w' : slice (wire pkt.val) at_.val (h.end.val - at_.val) = m := by
              rw [hpkt_w]; unfold m slice
              rw [List.drop_take, List.take_take, hlim]
              congr 1; omega
            have hoh_w' : slice (wire pkt.val) (at_.val + 8) (i4.val - (at_.val + 8)) =
                q.take (40 + (up_u.val - 40)) := by
              rw [hpkt_w, hi4_v, hat8_val]
              unfold q m slice
              rw [List.drop_take, List.drop_take, List.drop_drop, List.take_take, List.take_take]
              congr 1; omega
            have hqd_w' : slice (wire pkt.val) i4.val (h.end.val - i4.val) =
                q.drop (40 + (up_u.val - 40)) := by
              rw [hpkt_w, hi4_v, hat8_val]
              unfold q m slice
              rw [List.drop_take, List.drop_take, List.drop_take, List.drop_drop, List.drop_drop,
                List.take_take, hlim]
              congr 1
              · omega
              · congr 1; omega
            refine ⟨some u, hq_eq, pr_u.val, up_u.val - 40, hq40, hqv6, hcu0, hinv_s, hne_pr.1, hne_pr.2.1, hne_pr.2.2, rfl, ?_⟩
            unfold ReadError6 error6 control6
            dsimp only [u]
            rw [hi3_v, hi5_v, hi6_v, hpkt_l, hsrc_w', hdst_w', hhdr_w', hbytes_w', hoh_w', hqd_w']
            exact ⟨h40_at, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, hdhl.symm, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Pure IPv6 Echo Reply wire witness (arbitrary payload up to 4 GiB) -/

private theorem natBytes_length (n v : Nat) : (natBytes n v).length = n := by
  unfold natBytes; simp

private theorem beNat_append_left (a b : Bytes) (off len : Nat) (h : off + len ≤ a.length) :
    beNat (a ++ b) off len = beNat a off len := by
  unfold beNat; apply List.foldl_ext; intro acc k hk
  have hk' := List.mem_range.mp hk
  unfold byteAt; rw [List.getElem?_append_left (by omega)]

private theorem beNat_append_right (a b : Bytes) (off len : Nat) (h : a.length ≤ off) :
    beNat (a ++ b) off len = beNat b (off - a.length) len := by
  unfold beNat; apply List.foldl_ext; intro acc k hk
  have hk' := List.mem_range.mp hk
  unfold byteAt; rw [List.getElem?_append_right (by omega)]
  rw [show off + k - a.length = off - a.length + k by omega]

/-- Pure wire-packet witness for an IPv6 Echo Reply with arbitrary payload `pay`
fitting in a 32-bit IPv6 packet (`16 + pay.length < 2^32` and `8 + pay.length ≤ Usize.max`).
Uses a standard 40-byte header when `8 + pay.length ≤ 65535`, and a 40-byte header +
8-byte Hop-by-Hop Jumbo Payload option when `65535 < 8 + pay.length`. -/
theorem v6_build_echo_reply_witness (hop_limit : U8) (to_ from_ : U128)
    (req : fictionet_proto_ip.icmp.Echo) (pay : Slice U8)
    (hpay_u : 8 + pay.length ≤ Usize.max)
    (hpay_32 : 16 + pay.length < 2 ^ 32) :
    ∃ (out : Bytes) (pk : Ipv6Packet) (off : Nat),
      48 + pay.length ≤ out.length ∧
      v6Version out = 6 ∧ v6Src out = from_.val ∧ v6Dst out = to_.val ∧
      trafficClass6 out = 0 ∧
      (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out) ∧
      pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
      pk.header.hopLimit.toNat = hop_limit.val ∧
      pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
      pk.tail = .upper nhIcmpv6 off ∧
      Icmp6Encodes from_.bv to_.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire pay.val)) pk.body := by
  let s9 : Slice U8 := Slice.from (List.replicate 8 0#u8 ++ pay.val)
    (by simp only [List.length_append, List.length_replicate]; exact hpay_u)
  have hs9_len : s9.length = 8 + pay.length := by simp [s9, Slice.length]; omega
  have hs9_drop8 : s9.val.drop 8 = pay.val := by simp [s9, Slice.from_val]
  -- Write & seal the ICMPv6 Echo Reply body (works for ANY `s9.length ≤ Usize.max`!):
  have hs10_spec : ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := .V6EchoReply req } s9 =
      ok (.Ok 8#usize, s10) ∧ s10.length = s9.length := by
    obtain ⟨⟨r, s10⟩, hw_tail, hpost⟩ := ok_of_spec
      (IcmpWrite.write_tail s9 129#u8 0#u8 0#u16 (.V6EchoReply req) 8#usize (by simp [IcmpWrite.fieldsOf, Wire.beBytes]))
    have hok_r : r = .Ok 8#usize ∧ s10.length = s9.length := by
      cases r with
      | Err _ => exfalso; exact absurd hpost.2.1 (by show ¬ s9.length < 8; omega)
      | Ok n => exact ⟨congrArg _ hpost.1, hpost.2.2.1⟩
    refine ⟨s10, ?_, hok_r.2⟩
    unfold fictionet_proto_ip.icmp.write
    have hsc : fictionet_proto_ip.icmp.check_sent_code .V6 129#u8 0#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact v6_step_bind (show ok 0#u8 = ok 0#u8 from rfl) (v6_if_t (by scalar_tac))
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V6EchoReply req) = ok (.V6, 129#u8, 0#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V6 129#u8 0#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V6EchoReply req)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ =>
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V6EchoReply req)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if s9.len < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s9)
            else do
              let out1 ← s9.update 0#usize 129#u8
              let out2 ← out1.update 1#usize 0#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V6EchoReply req) out3
              ok (core.result.Result.Ok val, out4)
          | .Break residual => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
            ok (r3, s9)
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
          ok (r2, s9)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
        ok (r1, s9)) = ok (.Ok 8#usize, s10)
    rw [hsc, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [show fictionet_proto_ip.icmp.check_next_hop_mtu (.V6EchoReply req) = ok (.Ok ()) from rfl, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [show fictionet_proto_ip.icmp.sent_length (.V6EchoReply req) = ok (.Ok 8#usize) from rfl, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hw_tail, hok_r.1]
  obtain ⟨s10, hs10_ok, _⟩ := hs10_spec
  have hws := IcmpWrite.icmp6_write_seal from_ to_ { checksum := 0#u16, message := .V6EchoReply req } s9
  rw [hs10_ok, bind_ok] at hws
  obtain ⟨⟨ok_s, s12⟩, hseal_ok, _⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
  change (do let (ok_s, o) ← fictionet_proto_ip.icmp.seal6 from_ to_ s10; ok (core.result.Result.Ok (8#usize, ok_s), o)) ⦃ _ ⦄ at hws
  rw [hseal_ok, bind_ok] at hws
  change ok (core.result.Result.Ok (8#usize, ok_s), s12) ⦃ _ ⦄ at hws
  rw [WP.spec_ok] at hws
  obtain ⟨_, hs12_len, _, henc_i⟩ := hws
  have hs12_l : s12.val.length = 8 + pay.length := by simpa [Slice.length, hs9_len] using hs12_len
  have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
  have hd8 : (List.map (fun y : U8 => UInt8.ofBitVec y.bv) s9.val).drop 8 = wire pay.val := by
    rw [← List.map_drop, hs9_drop8]; rfl
  have hx_enc : Icmp6Encodes from_.bv to_.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire pay.val)) (wire s12.val) := by
    simpa [wire, hd8, hbv16] using henc_i
  let body : Bytes := wire s12.val
  have hbody_len : body.length = 8 + pay.length := by rw [wire_length]; exact hs12_l
  by_cases hstd : 8 + pay.length ≤ 65535
  · -- Standard 40-byte IPv6 header via `Ipv6Write.ipv6_write_ok`:
    have h48_u : 48 + pay.length ≤ Usize.max := by
      have h65 : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65575 ≤ Usize.max at h65; omega
    let out5 : Slice U8 := Slice.from (List.replicate 40 0#u8 ++ s12.val)
      (by simp only [List.length_append, List.length_replicate, hs12_l]; omega)
    have hout5_len : out5.length = 48 + pay.length := by simp [out5, Slice.length, hs12_l]; omega
    have hout5_drop40 : out5.val.drop 40 = s12.val := by simp [out5, Slice.from_val]
    let outg : fictionet_proto_ip.ipv6.Outgoing :=
      { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
        hop_limit := hop_limit, source := from_, destination := to_ }
    obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, _⟩ :=
      ok_of_spec (Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide))
    dsimp only at hb6_t hout6_len; subst hb6_t
    have hhdr_gen : ∀ cfg6 : Ipv6Config,
        v6Version (wire out6.val) = 6 ∧ v6TrafficClass (wire out6.val) = 0 ∧
        v6Src (wire out6.val) = from_.val ∧ v6Dst (wire out6.val) = to_.val ∧
        (∃ pk, Ipv6Encodes cfg6 pk (wire out6.val) ∧
          pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
          pk.header.hopLimit.toNat = hop_limit.val ∧
          pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
          pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
          pk.body = body) := by
      intro cfg6
      have hspec6 := Ipv6Write.ipv6_header_write cfg6 out5 outg
      rw [hw6_ok, WP.spec_ok] at hspec6
      obtain ⟨_, _, _, _, _, hv, htc, _, _, _, _, hsrc_w, hdst_w, henc_fn⟩ := hspec6
      have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
      obtain ⟨pk, henc_pk, hptc, hpfl, _, _, hphl, hpsrc, hpdst, hpexts, hptail, hpbody⟩ :=
        henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
          (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
          (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
      refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
        BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
        BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
        hpexts, by rw [hicmp58] at hptail; exact hptail,
        by rw [hpbody]; change (wire out5.val).drop 40 = body; rw [← wire_drop, hout5_drop40]⟩
    obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, _, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
    have hnh58_f : v6NextHeader (wire out6.val) = nhIcmpv6 := by
      have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
      rw [hw6_ok, WP.spec_ok] at hspec6
      simpa [wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using hspec6.2.2.2.2.2.2.2.2.2.1
    have henc_all : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk (wire out6.val) := by
      intro cfg6
      obtain ⟨_, _, _, _, pk', henc', _⟩ := hhdr_gen cfg6
      have hwalk_eq : ipv6Walk cfg6 (wire out6.val) = ipv6Walk Ipv6Walk.C (wire out6.val) := by
        unfold ipv6Walk
        have hnot0 : v6NextHeader (wire out6.val) ≠ nhHopByHop := by rw [hnh58_f]; decide
        simp only [hnot0, false_and, and_false, ↓reduceIte]
        conv_lhs => rw [walkChain.eq_def]
        conv_rhs => rw [walkChain.eq_def]
        simp [hnh58_f, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
      have hmeq : ipv6Meaning cfg6 (wire out6.val) = ipv6Meaning Ipv6Walk.C (wire out6.val) := by
        unfold ipv6Meaning; rw [hwalk_eq]
      have hpk_eq : pk' = pk := Option.some.inj (henc'.2.2.1.symm.trans (hmeq.trans henc_c.2.2.1))
      subst hpk_eq; exact henc'
    have htc0 : trafficClass6 (wire out6.val) = 0 := by
      unfold trafficClass6; unfold v6TrafficClass be16 at htc_f
      have hbe : beNat (wire out6.val) 0 2 = byteAt (wire out6.val) 0 * 256 + byteAt (wire out6.val) 1 := by simp [beNat, List.range_succ]
      rw [hbe] at htc_f
      have h0 : byteAt (wire out6.val) 0 < 256 := by unfold byteAt; cases (wire out6.val)[0]? with | none => simp | some x => simpa using x.toNat_lt
      have h1 : byteAt (wire out6.val) 1 < 256 := by unfold byteAt; cases (wire out6.val)[1]? with | none => simp | some x => simpa using x.toNat_lt
      omega
    exact ⟨wire out6.val, pk, 40, by rw [wire_length]; show 48 + pay.length ≤ out6.length; omega,
      hv6_f, hsrc_f, hdst_f, htc0, henc_all, h1, h2, h3, h4, h5, h7, by rw [hbody]; exact hx_enc⟩
  · -- Jumbogram Echo Reply (`65535 < 8 + pay.length`, `16 + pay.length < 2^32`):
    -- 40-byte fixed header (`payload_len = 0, next_header = 0`) + 8-byte HBH Jumbo Payload option + `body`:
    let L : Nat := 16 + pay.length
    have hL_gt : 65535 < L := by omega
    have hL_lt : L < 2 ^ 32 := hpay_32
    let hbh : Bytes := [58, 0, 194, 4] ++ natBytes 4 L
    let hdr8 : Bytes := [0x60, 0, 0, 0, 0, 0, 0, UInt8.ofBitVec hop_limit.bv]
    let hdr40 : Bytes := hdr8 ++ natBytes 16 from_.val ++ natBytes 16 to_.val
    let out : Bytes := hdr40 ++ hbh ++ body
    have hhbh_len : hbh.length = 8 := by simp [hbh, natBytes_length]
    have hhdr8_len : hdr8.length = 8 := rfl
    have hhdr_len : hdr40.length = 40 := by simp [hdr40, hhdr8_len, natBytes_length]
    have hout_len : out.length = 40 + L := by simp [out, hhdr_len, hhbh_len, hbody_len, L]; omega
    have hb_at : ∀ i (hi : i < 8), byteAt out i = (hdr8[i]'(by rw [hhdr8_len]; exact hi)).toNat := by
      intro i hi
      have h1 : out = hdr8 ++ (natBytes 16 from_.val ++ natBytes 16 to_.val ++ hbh ++ body) := by
        simp [out, hdr40, List.append_assoc]
      rw [h1]; unfold byteAt
      rw [List.getElem?_append_left (by rw [hhdr8_len]; exact hi), List.getElem?_eq_getElem (by rw [hhdr8_len]; exact hi)]
      rfl
    have hv6_o : v6Version out = 6 := by unfold v6Version; rw [hb_at 0 (by omega)]; simp [hdr8]
    have htc_o : v6TrafficClass out = 0 := by
      unfold v6TrafficClass be16 beNat; simp [List.range_succ, hb_at 0 (by omega), hb_at 1 (by omega), hdr8]
    have htc6_o : trafficClass6 out = 0 := by
      unfold trafficClass6; rw [hb_at 0 (by omega), hb_at 1 (by omega)]; simp [hdr8]
    have hfl_o : v6FlowLabel out = 0 := by
      unfold v6FlowLabel be32 beNat; simp [List.range_succ, hb_at 0 (by omega), hb_at 1 (by omega), hb_at 2 (by omega), hb_at 3 (by omega), hdr8]
    have hpl_o : v6PayloadLength out = 0 := by
      unfold v6PayloadLength be16 beNat; simp [List.range_succ, hb_at 4 (by omega), hb_at 5 (by omega), hdr8]
    have hnh_o : v6NextHeader out = 0 := by unfold v6NextHeader; rw [hb_at 6 (by omega)]; simp [hdr8]
    have hhl_o : v6HopLimit out = hop_limit.val := by
      unfold v6HopLimit; rw [hb_at 7 (by omega)]; simp [hdr8]
    have hsrc_o : v6Src out = from_.val := by
      unfold v6Src
      have h1 : out = (hdr8 ++ natBytes 16 from_.val) ++ (natBytes 16 to_.val ++ hbh ++ body) := by
        simp [out, hdr40, List.append_assoc]
      rw [h1, beNat_append_left _ _ 8 16 (by simp [hhdr8_len, natBytes_length]),
        beNat_append_right _ _ 8 16 (by rw [hhdr8_len]), hhdr8_len, Nat.sub_self, beNat_natBytes]
      exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] using u128_lt from_)
    have hdst_o : v6Dst out = to_.val := by
      unfold v6Dst
      have h1 : out = hdr40 ++ (hbh ++ body) := by simp [out, List.append_assoc]
      have h24 : (hdr8 ++ natBytes 16 from_.val).length = 24 := by simp [hhdr8_len, natBytes_length]
      rw [h1, beNat_append_left _ _ 24 16 (by rw [hhdr_len]),
        show hdr40 = (hdr8 ++ natBytes 16 from_.val) ++ natBytes 16 to_.val from rfl,
        beNat_append_right _ _ 24 16 (by rw [h24]), h24, Nat.sub_self, beNat_natBytes]
      exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] using u128_lt to_)
    have hout_drop40 : out.drop 40 = hbh ++ body := by
      rw [show out = hdr40 ++ (hbh ++ body) by simp [out, List.append_assoc],
        List.drop_append, List.drop_eq_nil_of_le (by rw [hhdr_len]), List.nil_append, hhdr_len, Nat.sub_self, List.drop_zero]
    have hb40 : byteAt out 40 = 58 := by
      have : byteAt out 40 = byteAt (out.drop 40) 0 := by unfold byteAt; simp [List.getElem?_drop]
      rw [this, hout_drop40]; rfl
    have hb41 : byteAt out 41 = 0 := by
      have : byteAt out 41 = byteAt (out.drop 40) 1 := by unfold byteAt; simp [List.getElem?_drop]
      rw [this, hout_drop40]; rfl
    have hslice42 : slice out 42 6 = [194, 4] ++ natBytes 4 L := by
      unfold slice
      rw [show out.drop 42 = (out.drop 40).drop 2 by rw [List.drop_drop], hout_drop40]
      rw [show (hbh ++ body).drop 2 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body) from rfl]
      rw [show (([194, 4] : Bytes) ++ (natBytes 4 L ++ body)).take 6 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body).take 4 from rfl]
      rw [List.take_left' (natBytes_length 4 L)]
    have hbeL : be32 (natBytes 4 L) 0 = L := by
      unfold be32; rw [beNat_natBytes]
      exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using hL_lt)
    have hjumbo_f : v6JumboField out = some (42, L) := by
      unfold v6JumboField
      rw [hnh_o, show (0 : Nat) = nhHopByHop from rfl, hb41, hout_len]
      simp only [Nat.mul_zero, Nat.add_zero, show ¬ (40 + L < 48) by omega, show 40 + L ≥ 48 by omega,
        show ¬ (0 : Nat) ≠ nhHopByHop by decide, or_self, true_and, ↓reduceIte, hslice42]
      rw [findJumboPayload.eq_def]; simp only [List.cons_append, List.nil_append,
        show (194 : UInt8).toNat = 194 from rfl, show (4 : UInt8).toNat = 4 from rfl, natBytes_length,
        show ¬ (194 : Nat) = 0 by decide, show ¬ (4 : Nat) > 4 by decide, ↓reduceIte, hbeL]
    have hvjumbo : v6ValidJumboField out = some (42, L) := by
      unfold v6ValidJumboField; rw [hjumbo_f]; simp [Option.filter, hL_gt]
    have hppl_o : v6PacketPayloadLength out = L := by
      unfold v6PacketPayloadLength; rw [hpl_o, hvjumbo]; simp
    have hv6pay_o : v6Payload out = hbh ++ body := by
      unfold v6Payload slice; rw [hout_drop40, hppl_o, List.take_of_length_le (by simp [hhbh_len, hbody_len, L]; omega)]
    have hwo_all : ∀ cfg6 : Ipv6Config,
        walkOptions cfg6 true 40 0 42 (194 :: 4 :: natBytes 4 L) =
          { options := [.jumboPayload (BitVec.ofNat 32 L)], soft := [], stop := none } := by
      intro cfg6
      rw [walkOptions.eq_def]; simp only [show (194 : UInt8).toNat = 194 from rfl,
        show (4 : UInt8).toNat = 4 from rfl, natBytes_length, show ¬ (194 : Nat) = 0 by decide,
        show ¬ (4 : Nat) > 4 by decide, show ¬ (194 : Nat) = 1 by decide, show ¬ (194 : Nat) = 5 by decide,
        false_and, not_true_eq_false, show ¬ (4 : Nat) ≠ 4 by decide, show ¬ (0 : Nat) ≠ 0 by decide,
        List.take_of_length_le (show (natBytes 4 L).length ≤ 4 by rw [natBytes_length]),
        List.drop_eq_nil_of_le (show (natBytes 4 L).length ≤ 4 by rw [natBytes_length]),
        hbeL, show ¬ L ≤ 65535 by omega, show ¬ (42 - 40) % 4 ≠ 2 by decide, ↓reduceIte]
      rw [walkOptions.eq_def]; simp [hbeL, show ¬ L ≤ 65535 by omega]
    have hwalk_all : ∀ cfg6 : Ipv6Config,
        ipv6Walk cfg6 out =
          { exts := [⟨40, .hopByHop [.jumboPayload (BitVec.ofNat 32 L)], nhIcmpv6⟩],
            soft := [], result := .ok (.upper nhIcmpv6 48) } := by
      intro cfg6
      unfold ipv6Walk
      rw [hpl_o, hnh_o, hvjumbo, hppl_o, hv6pay_o]
      simp only [Option.some_ne_none, and_false, ↓reduceIte]
      rw [walkChain.eq_def]
      have hbh_b0 : byteAt (hbh ++ body) 0 = 58 := rfl
      have hbh_b1 : byteAt (hbh ++ body) 1 = 0 := rfl
      have hbh_len_ge : 8 + 8 * byteAt (hbh ++ body) 1 ≤ (hbh ++ body).length := by
        rw [hbh_b1, List.length_append, hhbh_len]; omega
      have hbh_sl : slice (hbh ++ body) 2 6 = 194 :: 4 :: natBytes 4 L := by
        unfold slice
        rw [show (hbh ++ body).drop 2 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body) from rfl]
        rw [show (([194, 4] : Bytes) ++ (natBytes 4 L ++ body)).take 6 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body).take 4 from rfl]
        rw [List.take_left' (natBytes_length 4 L)]; rfl
      have hdrop8 : (hbh ++ body).drop (8 + 8 * byteAt (hbh ++ body) 1) = body := by
        rw [hbh_b1, show 8 + 8 * 0 = 8 from rfl, List.drop_append, List.drop_eq_nil_of_le (by rw [hhbh_len]),
          List.nil_append, hhbh_len, Nat.sub_self, List.drop_zero]
      simp only [show ¬ nhHopByHop = nhNoNext by decide, not_true_eq_false, and_false,
        Or.inl rfl, ↓reduceIte, show ¬ (hbh ++ body).length < 2 by rw [List.length_append, hhbh_len]; omega,
        v6_dif_t hbh_len_ge, show ¬ nhHopByHop = nhRouting by decide, hbh_b0, hbh_b1,
        show 8 + 8 * 0 - 2 = 6 from rfl, show 40 + (8 + 8 * 0) = 48 from rfl, hbh_sl, hwo_all cfg6, hdrop8, List.nil_append]
      rw [walkChain.eq_def]
      simp [hhbh_len, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, hwo_all cfg6]
    have hmean_all : ∀ cfg6 : Ipv6Config,
        ipv6Meaning cfg6 out = some
          { header :=
              { trafficClass := 0, flowLabel := 0, payloadLength := 0, nextHeader := 0,
                hopLimit := BitVec.ofNat 8 hop_limit.val, src := from_.bv, dst := to_.bv },
            exts := [⟨40, .hopByHop [.jumboPayload (BitVec.ofNat 32 L)], nhIcmpv6⟩],
            tail := .upper nhIcmpv6 48,
            body := body } := by
      intro cfg6
      unfold ipv6Meaning
      rw [hout_len, hppl_o, hv6_o, hwalk_all cfg6, htc_o, hfl_o, hpl_o, hnh_o, hhl_o, hsrc_o, hdst_o]
      have hsrc_bv : BitVec.ofNat 128 from_.val = from_.bv := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt _)])
      have hdst_bv : BitVec.ofNat 128 to_.val = to_.bv := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt _)])
      have hbody_sl : slice out 48 (40 + L - 48) = body := by
        unfold slice
        rw [show out.drop 48 = (out.drop 40).drop 8 by rw [List.drop_drop], hout_drop40,
          List.drop_append, List.drop_eq_nil_of_le (by rw [hhbh_len]), List.nil_append, hhbh_len,
          Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hbody_len]; omega)]
      simp only [show 40 + L ≥ 40 ∧ 40 + L ≥ 40 + L ∧ (6 : Nat) = 6 by omega, ↓reduceIte,
        Ipv6Tail.offset, Option.some.injEq, hsrc_bv, hdst_bv, hbody_sl]; rfl
    let pk : Ipv6Packet :=
      { header :=
          { trafficClass := 0, flowLabel := 0, payloadLength := 0, nextHeader := 0,
            hopLimit := BitVec.ofNat 8 hop_limit.val, src := from_.bv, dst := to_.bv },
        exts := [⟨40, .hopByHop [.jumboPayload (BitVec.ofNat 32 L)], nhIcmpv6⟩],
        tail := .upper nhIcmpv6 48,
        body := body }
    have hchf : chainHasFragment (v6NextHeader out) (v6Payload out) = false := by
      rw [hnh_o, hv6pay_o, chainHasFragment.eq_def]
      have hbh_b1 : byteAt (hbh ++ body) 1 = 0 := rfl
      have hbh_b0 : byteAt (hbh ++ body) 0 = 58 := rfl
      have hdrop8 : (hbh ++ body).drop 8 = body := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hhbh_len]), List.nil_append,
          hhbh_len, Nat.sub_self, List.drop_zero]
      simp only [show ¬ (0 : Nat) = nhFragment by decide, Or.inl rfl,
        show ¬ (hbh ++ body).length < 2 by rw [List.length_append, hhbh_len]; omega,
        hbh_b1, extSize, show 8 + 8 * 0 = 8 from rfl,
        show ¬ (8 : Nat) > (hbh ++ body).length by rw [List.length_append, hhbh_len]; omega,
        ↓reduceIte, hbh_b0, hdrop8]
      rw [chainHasFragment.eq_def]
      simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth]
    have henc_all : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out := by
      intro cfg6
      refine ⟨?_, by rw [hout_len, hppl_o], hmean_all cfg6, fun _ => hchf, ?_, ?_, ?_, ?_, ?_⟩
      · intro err herr
        cases err with
        | truncated => unfold Ipv6HasError at herr; rw [hout_len, hppl_o] at herr; omega
        | badVersion => unfold Ipv6HasError at herr; rw [hv6_o] at herr; exact herr.2 rfl
        | _ =>
          obtain ⟨_, _, hrest⟩ := herr
          rcases hrest with hearly | ⟨_, hwe⟩
          · unfold v6EarlyHbhError at hearly
            rw [hpl_o, hnh_o, hb41, hout_len] at hearly
            simp only [Nat.mul_zero, Nat.add_zero, nhHopByHop,
              show 40 + L ≥ 48 by omega, and_self, ↓reduceIte, hslice42] at hearly
            rw [show ([194, 4] : Bytes) ++ natBytes 4 L = 194 :: 4 :: natBytes 4 L from rfl, hwo_all cfg6] at hearly
            cases hearly
          · rw [hwalk_all cfg6] at hwe; rcases hwe with h | ⟨_, h, _⟩ <;> simp at h
      · intro off ht; simp [pk] at ht; exact absurd ht.1 (by decide)
      · intro e he; simp [pk] at he; subst he; simp
      · intro off ht; simp [pk] at ht
      · intro off ht; simp [pk] at ht
      · intro e he o m i hfr; simp [pk] at he; subst he; cases hfr
    exact ⟨out, pk, 48, by rw [hout_len]; omega, hv6_o, hsrc_o, hdst_o, htc6_o, henc_all,
      rfl, rfl, by simp [pk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt hop_limit)], rfl, rfl, rfl, hx_enc⟩

/-! ## `v6.echo` and `v6.echo_whole` (100% unconditional) -/

theorem v6_echo_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h40 : 40 ≤ p.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hmd_f : multicast6 (natBytes 16 h.destination.val) = false)
    (hno_err : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) e)
    (hmean : icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
      some (.echoRequest 0 (BitVec.ofNat 16 req.identifier.val) (BitVec.ofNat 16 req.sequence.val)
        ((slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 8)))
    (hadFrag : Bool) :
    ∃ h', v6.echo mem s.host h at_ req p = ok h' ∧
      HostSameCore s.host h' ∧ h'.limit = s.host.limit ∧
      ((∃ act owe,
          Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val act owe q.sent6Frag q.paths hadFrag ∧
          ((owe = [] ∧ ∀ pr msg, act ≠ .toUpperLayer pr msg) ∨ ∃ f, owe = [f] ∧ act = .reply f.bytes) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }) ∨
       (IpInv mem c e4 e6 g4 g6 { s with host := h' } q ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
    rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
  have hdst_nm : v6IsMulticast dst6.toNat = false := by rw [← hdst_mc_iff]; exact hmd_f
  have hown_dst : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast h.destination.bv := by
    have hd := haddr.2.1
    rw [destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, hmd_f] at hd
    simp only [Bool.false_and, Bool.or_false] at hd
    show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 h.destination.bv.toNat) = true
    exact hd
  have he6_ne : e6 ≠ [] := by
    intro hnil
    have : (hostOf c e4 e6 g4 g6).own6 (natBytes 16 h.destination.bv.toNat) = true := hown_dst
    rw [hostOf_own6, hnil] at this; cases this
  have hnd_f : icmp6NdNoFragmentType (icmpType m) = false := by
    have ht128 : icmpType m = 128 := by
      have hm' := hmean; unfold icmp6Meaning at hm'
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hm'; cases hm'
      rw [v6_if_f htr] at hm'
      by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
      rw [v6_if_f h1] at hm'
      by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
      rw [v6_if_f h2] at hm'
      by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
      rw [v6_if_f h3] at hm'
      by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
      rw [v6_if_f h4] at hm'
      by_cases h128 : icmpType m = 128; · exact h128
      rw [v6_if_f h128] at hm'
      by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hm'; cases hm'
      rw [v6_if_f h129] at hm'
      by_cases hlt : icmpType m < 128
      · rw [v6_if_t hlt] at hm'; cases hm'
      · rw [v6_if_f hlt] at hm'; cases hm'
    rw [ht128]; decide
  by_cases hs01 : ((h.source = 0#u128) || (h.source = 1#u128)) = true
  · have hs_bad : src6.toNat = v6Unspecified ∨ src6.toNat = v6Loopback := by
      rw [← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hs01
      rcases hs01 with h0 | h1
      · exact Or.inl (by rw [h0]; rfl)
      · exact Or.inr (by rw [h1]; rfl)
    have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths hadFrag := by
      refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
        fun ⟨er, her⟩ => absurd her (hno_err er)⟩
      unfold Icmp6AllowedAction Icmp6MessageAction
      simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
        Bool.false_eq_true, and_false, ↓reduceIte]
      refine ⟨hmean, Or.inr ⟨trivial, ?_⟩⟩
      rcases hs_bad with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, h1⟩)))
    refine ⟨s.host, by unfold v6.echo; rw [v6_if_t hs01], hostSameCore_refl s.host, rfl,
      Or.inl ⟨.discard, [], hans, Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, by simpa using hinv⟩⟩
  · have hs01_f : ((h.source = 0#u128) || (h.source = 1#u128)) = false := Bool.eq_false_iff.mpr hs01
    have hsrc_nz : h.source ≠ 0#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    have hsrc_nl : h.source ≠ 1#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    have hm8 : 8 ≤ m.length := by
      have hmean' := hmean; unfold icmp6Meaning at hmean'
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hmean'; cases hmean'
      have h128 : icmpType m = 128 := by
        rw [v6_if_f htr] at hmean'
        by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hmean'; cases hmean'
        rw [v6_if_f h1] at hmean'
        by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hmean'; cases hmean'
        rw [v6_if_f h2] at hmean'
        by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hmean'; cases hmean'
        rw [v6_if_f h3] at hmean'
        by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hmean'; cases hmean'
        rw [v6_if_f h4] at hmean'
        by_cases h128 : icmpType m = 128; · exact h128
        rw [v6_if_f h128] at hmean'
        by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hmean'; cases hmean'
        rw [v6_if_f h129] at hmean'
        by_cases hlt : icmpType m < 128
        · rw [v6_if_t hlt] at hmean'; cases hmean'
        · rw [v6_if_f hlt] at hmean'; cases hmean'
      rw [h128] at htr; simp [icmp6IsKnown] at htr; omega
    have hm_len : m.length = h.end.val - at_.val := by
      have hpl : p.val.length = p.length := rfl
      simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
    have hadd8 : at_.val + 8 ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
    obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
    have hat8_val : at8.val = at_.val + 8 := hat8v
    obtain ⟨data, hdata_ok, hdata_v, hdata_l⟩ :=
      ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } p
        (by change at8.val ≤ h.end.val; omega) hend_le)
    dsimp only at hdata_v hdata_l
    have hdata_w : wire data.val = m.drop 8 := by
      rw [hdata_v, hat8_val]
      simp only [m, slice, List.slice, ← hlim]
      unfold wire
      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
      congr 1
    have hdata_len : data.length = (m.drop 8).length := by rw [← hdata_w, wire_length]
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    have hemp_v : emp.val = [] := rfl
    -- The reply's path: from this node's address to the requester (RFC 4443 4.2, RFC 8201 5.4).
    obtain ⟨r6, hr6, hr6v⟩ := payload_max6_spec mem c e4 e6 g4 g6 s q hinv h.source
      (natBytes 16 h.destination.val) 0
    let room : Usize := core.num.Usize.saturating_sub (UScalar.cast .Usize r6) 8#usize
    have hr6_usz : (UScalar.cast .Usize r6 : Usize).val = r6.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by
        have := r6.hmax
        have : 2 ^ UScalarTy.U32.numBits ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
          (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
        omega)
    have hroom_v : room.val = r6.val - 8 := by
      simp only [room]; rw [CodecMeaning.usize_sat_sub_val, hr6_usz]; rfl
    have hr6_lo : 536 ≤ r6.val := by
      have hb := (sendLimit6_bounds (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) hinv.paths
        (k := ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩) rfl).1
      have := (hostOf_mtu4_ge_576 hinv.cfgOk).1
      omega
    have hroom_le : room.val + 48 ≤ c.mtu.val := by
      have := Nat.min_le_left c.mtu.val
        (q.paths.sendLimit (hostOf c e4 e6 g4 g6) ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩)
      have := (hostOf_mtu4_ge_576 hinv.cfgOk).1
      omega
    obtain ⟨h', owe, hsend_ok, hcore', hlim_eq, howes', hcnt', hsz', hpost⟩ :=
      v6_send_spec_3 mem c e4 e6 g4 g6 s.host q hinv.memLaws hinv.cfgEq hinv.cfgOk he6_ne
        hinv.addr6 hinv.defaults.2.2 hinv.owed hinv.icmpSize.1 hinv.icmpCountHalf
        h.source h.destination (.V6EchoReply req)
        (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) data emp emp room hroom_le
        (by simp [hemp_v])
    have hecho_ok : v6.echo mem s.host h at_ req p = ok h' := by
      unfold v6.echo
      rw [v6_if_f hs01]
      exact v6_step_bind hat8 (v6_step_bind hdata_ok (v6_step_bind hr6 (v6_step_bind (show lift _ = ok _ from rfl)
        (v6_step_bind (show lift _ = ok room from rfl) (v6_step_bind (show lift _ = ok _ from rfl)
          (v6_step_bind (show lift _ = ok _ from rfl) hsend_ok))))))
    -- The reply limit `Answer6` uses: the least of the link MTU and the reply path's PMTU.
    have hreply_lim : ∀ out : Bytes, 40 ≤ out.length → v6Src out = h.destination.val →
        v6Dst out = h.source.val → trafficClass6 out = 0 →
        min (hostOf c e4 e6 g4 g6).mtu6 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 out)) =
          r6.val + 40 := by
      intro out h40o hso hdo htco
      have hkey : Whole.key6 out = ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩ := by
        unfold Whole.key6; rw [source6_eq out h40o, destination6_eq out h40o, hso, hdo, htco]
      rw [hkey, hostOf_mtu6, hr6v]
    have hsrc_nm : v6IsMulticast src6.toNat = false := by
      have hns := haddr.2.2.1
      rw [source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc,
        multicast6_natBytes _ (u128_lt _)] at hns
      rw [← hsrc_bv]; exact hns
    have hdst_nl : h.destination.val ≠ 1 := by
      obtain ⟨hdnl, _, _⟩ := addressed6_dst_props c e4 e6 g4 g6 hinv.cfgOk (wire p.val) (by simpa [wire_length] using h40) haddr
      rw [hdst]; exact hdnl
    have hdst_v_nm : v6IsMulticast (v6Dst (wire p.val)) = false := by
      rw [← hdst]; rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl] at hdst_nm; exact hdst_nm
    have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
    have hmk_reply_for : ∀ (out_b : Bytes) (pk : Ipv6Packet) (off : Nat),
        v6Src out_b = h.destination.val → v6Dst out_b = h.source.val →
        Ipv6Encodes (protocolConfig6 (hostOf c e4 e6 g4 g6)) pk out_b →
        pk.header.src = h.destination.bv → pk.header.dst = h.source.bv →
        pk.tail = .upper nhIcmpv6 off →
        Icmp6Encodes h.destination.bv h.source.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) pk.body →
        Icmp6EchoReplyFor (protocolConfig6 (hostOf c e4 e6 g4 g6))
          (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m out_b false := by
      intro out_b pk off hfs hfd henc hps hpd hpt hbi
      have hmay : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
        unfold Ipv6NodeMaySend; dsimp only; rw [hps, hpd]
        refine ⟨Or.inl hown_dst, by rw [← hdst] at hdst_v_nm; exact hdst_v_nm,
          (by intro e; exact hsrc_nz (UScalar.eq_of_val_eq e)),
          (by rintro ⟨hm, _⟩; rw [hsrc_bv] at hm; rw [hsrc_nm] at hm; cases hm),
          fun _ => ⟨hdst_nl, fun e => hsrc_nl (UScalar.eq_of_val_eq e)⟩⟩
      refine ⟨by rw [← hsrc_bv]; exact fun e => hsrc_nz (UScalar.eq_of_val_eq e),
        hsrc_nm, fun _ => by rw [← hsrc_bv]; exact fun e => hsrc_nl (UScalar.eq_of_val_eq e),
        0, req.identifier.bv, req.sequence.bv, m.drop 8,
        by simpa [hbv16] using hmean, ?_, ?_, ?_, ?_⟩
      · refine ⟨pk, off, henc, hmay, hpt, ?_⟩
        have hs_eq : BitVec.ofNat 128 (v6Src out_b) = h.destination.bv :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hfs, Nat.mod_eq_of_lt (u128_lt _)]; rfl)
        rw [hs_eq, ← hsrc_bv, ← hdata_w]; exact hbi
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfd, ← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl, Nat.mod_eq_of_lt (u128_lt _)]
      · rintro (hmc | hany)
        · rw [hdst_nm] at hmc; cases hmc
        · simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf] at hany
      · intro _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfs, ← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, Nat.mod_eq_of_lt (u128_lt _)]
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by
      rw [hlim_eq, hcore'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hinv.limitNow
    cases owe with
    | none =>
      have hemp_l : emp.length = 0 := rfl
      rw [hemp_l, Nat.add_zero, Nat.add_zero] at hpost
      have hpay_u : 8 + data.length ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
      have hpay_32 : 16 + data.length < 2 ^ 32 := by
        have h32 : U32.max < 2 ^ 32 := by simp [U32.max, U32.numBits]
        omega
      rcases hpost with hgt1232 | hnh_n | hfull
      · -- the reply does not fit its path (`room < data.length`): build pure witness `out_w`, longer than the path allows
        obtain ⟨out_w, pk_w, off_w, hlen_w, _, hsrc_w, hdst_w, htc_w, henc_w, _, _, _, hps_w, hpd_w, hpt_w, hi_w⟩ :=
          v6_build_echo_reply_witness c.hop_limit h.source h.destination req data hpay_u hpay_32
        have hrf := hmk_reply_for out_w pk_w off_w hsrc_w hdst_w (henc_w _) hps_w hpd_w hpt_w hi_w
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          · unfold Icmp6AllowedAction Icmp6MessageAction
            simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
              Bool.false_eq_true, and_false, ↓reduceIte]
            exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
          · rw [hreply_lim out_w (by omega) hsrc_w hdst_w htc_w]; omega
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl rfl (by simpa using howes') hcnt' hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inl ⟨.reply out_w, [], hans, Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, by simpa using hinv'⟩⟩
      · -- `hop6Of = none`: build pure witness `out_w` and show `¬ ∃ hop, FirstHop ... (key6 out_w) hop`!
        obtain ⟨out_w, pk_w, off_w, hlen_w, _, hsrc_w, hdst_w, htc_w, henc_w, _, _, _, hps_w, hpd_w, hpt_w, hi_w⟩ :=
          v6_build_echo_reply_witness c.hop_limit h.source h.destination req data hpay_u hpay_32
        have hrf := hmk_reply_for out_w pk_w off_w hsrc_w hdst_w (henc_w _) hps_w hpd_w hpt_w hi_w
        have hnfh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (Whole.key6 out_w) hop := by
          have hkey_w : Whole.key6 out_w = ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩ := by
            unfold Whole.key6; rw [source6_eq out_w (by omega), destination6_eq out_w (by omega), hsrc_w, hdst_w, htc_w]
          rw [hkey_w]
          have hfh := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths (natBytes 16 h.destination.val) h.source 0
          rw [hnh_n] at hfh; exact hfh
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inl hnfh⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl rfl (by simpa using howes') hcnt' hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inl ⟨.reply out_w, [], hans, Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, by simpa using hinv'⟩⟩
      · -- `s.host.icmp` full: `IpInv` is preserved with unchanged `q`!
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl rfl (by simpa using howes') hcnt' hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inr ⟨hinv', hfull⟩⟩
    | some f =>
      obtain ⟨hflen48, hflen1280, hftos, hfsrc_f, hfdst_f, hftc_f, howed_f,
        pk, henc_all, _, _, _, hpsrc, hpdst, _, hptail, hi_enc⟩ := hpost
      have hrf := hmk_reply_for f.bytes pk 40 hfsrc_f hfdst_f (henc_all _) hpsrc hpdst hptail hi_enc
      have hcar : Carries6Reply (hostOf c e4 e6 g4 g6)
          (min (hostOf c e4 e6 g4 g6).mtu6 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes)))
          f.bytes [f] none := by
        left
        refine ⟨rfl, f, rfl, rfl, ?_, by rw [hftos, hftc_f]⟩
        rw [hreply_lim f.bytes (by omega) hfsrc_f hfdst_f hftc_f]; omega
      have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.reply f.bytes) [f] q.sent6Frag q.paths hadFrag := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
          ⟨Or.inl ⟨none, hcar, by simp, (fun h => by cases h)⟩, rfl⟩⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
          Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨hmean, Or.inl ⟨f.bytes, rfl, hrf⟩⟩
      let q' : Whole.State := { q with owed := q.owed ++ [f] }
      have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl rfl (by simpa [q'] using howes') hcnt' hsz'
        (fun g hg => by
          rw [hostSameCore_redirOf hcore']
          simp only [q', List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hinv.owedOk g hg
          · exact howed_f) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
      exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inl ⟨.reply f.bytes, [f], hans, Or.inr ⟨f, rfl, rfl⟩, hinv'⟩⟩

/-! ## `v6.echo_whole` (used by `v6.reassembled` on completed ICMPv6 datagrams) -/

theorem icmp6Meaning_ne_none_of_no_error (src dst : BitVec 128) (m : Bytes)
    (hno : ∀ e, ¬ Icmp6HasError src dst m e) : icmp6Meaning m ≠ none := by
  intro hn
  have htr : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hno .truncated
  unfold icmp6Meaning at hn
  rw [v6_if_f htr] at hn
  by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hn; cases hn
  rw [v6_if_f h1] at hn
  by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hn; cases hn
  rw [v6_if_f h2] at hn
  by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hn; cases hn
  rw [v6_if_f h3] at hn
  by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hn; cases hn
  rw [v6_if_f h4] at hn
  by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hn; cases hn
  rw [v6_if_f h128] at hn
  by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hn; cases hn
  rw [v6_if_f h129] at hn
  by_cases hlt : icmpType m < 128
  · rw [v6_if_t hlt] at hn; cases hn
  · rw [v6_if_f hlt] at hn; cases hn

theorem v6_echo_whole_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ h', v6.echo_whole mem s.host h at_ d = ok h' ∧
      HostSameCore s.host h' ∧ h'.limit = s.host.limit ∧
      ((∃ act owe,
          Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val act owe q.sent6Frag q.paths true ∧
          (match act with
           | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
           | _ => True) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }) ∨
       (s.host.icmp.len.val = s.host.icmp.count.val ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q)) := by
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let dst6 := addr6 (destination6 (wire d.val))
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire d.val)) from rfl,
      destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ d h40 hle hend_le hsrc hdst hlim
  have hdisp : v6.echo_whole mem s.host h at_ d =
      match om with
      | some (.V6EchoRequest req) =>
        do let b ← v6.multicast h.destination
           if b then ok s.host else v6.echo mem s.host h at_ req d
      | _ => ok s.host := by
    conv_lhs => unfold v6.echo_whole; rw [hom_ok, bind_ok]
    cases om with | none => rfl | some m0 => cases m0 <;> rfl
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire d.val) at_.val .discard [] q.sent6Frag q.paths true :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
  | some msg =>
    obtain ⟨hno_err, _, hmean⟩ := hom_spec
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq; apply hnd_lt128; unfold icmp6Meaning at hx
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hx; cases hx
      rw [v6_if_f htr] at hx
      by_cases ht1 : icmpType m = 1; · omega
      by_cases ht2 : icmpType m = 2; · omega
      by_cases ht3 : icmpType m = 3; · omega
      by_cases ht4 : icmpType m = 4; · omega
      by_cases ht128 : icmpType m = 128
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      by_cases ht129 : icmpType m = 129
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
      by_cases hlt : icmpType m < 128
      · exact hlt
      · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
    have herr_close : ∀ (x : Icmp6Message),
        icmp6Meaning m = some x →
        (∀ m0 q0, x = .packetTooBig m0 q0 → ipv6MinMtu ≤ m0.toNat) →
        (∀ act, (match invokingProtocol (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) (addr6 (source6 (wire d.val))) dst6 m x act false true) →
        v6.echo_whole mem s.host h at_ d = ok s.host →
        ∃ h', v6.echo_whole mem s.host h at_ d = ok h' ∧
          HostSameCore s.host h' ∧ h'.limit = s.host.limit ∧
          ((∃ act owe,
              Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
                (wire d.val) at_.val act owe q.sent6Frag q.paths true ∧
              (match act with
               | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
               | _ => True) ∧
              IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }) ∨
           (s.host.icmp.len.val = s.host.icmp.count.val ∧
              IpInv mem c e4 e6 g4 g6 { s with host := h' } q)) := by
      intro x hx hptb_ge hact hok
      have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true := by
        rcases hrec_or_ptb with hrec | ⟨m0, q0, hm0, hlt0⟩
        · exact hrec
        · rw [hx, Option.some.injEq] at hm0; exact absurd hlt0 (Nat.not_lt.mpr (hptb_ge m0 q0 hm0))
      cases hinvp : invokingProtocol (m.drop 8) with
      | none =>
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true :=
          ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [hinvp]), rfl, rfl, rfl⟩,
           fun ⟨e, he⟩ => absurd he (hno_err e)⟩
        exact ⟨s.host, hok, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
      | some pr =>
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [hinvp]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x with
          | packetTooBig _ _ => exact ⟨rfl, rfl, by unfold TooBigReceived6; simp [hostOf, RfcFormIpReading.ipHostOf]⟩
          | _ => exact ⟨rfl, rfl, rfl⟩
        exact ⟨s.host, hok, hostSameCore_refl s.host, rfl, Or.inl ⟨.toUpperLayer pr x, [], hans, hrec, by simpa using hinv⟩⟩
    cases msg with
    | V6EchoRequest req =>
      dsimp only at hmean hdisp
      obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
      by_cases hmd : multicast6 (natBytes 16 h.destination.val) = true
      · have hnd128 : icmp6NdNoFragmentType (icmpType m) = false := by
          have ht128 : icmpType m = 128 := by
            have hm' := hmean; unfold icmp6Meaning at hm'
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [v6_if_t htr] at hm'; cases hm'
            rw [v6_if_f htr] at hm'
            by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
            rw [v6_if_f h1] at hm'
            by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
            rw [v6_if_f h2] at hm'
            by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
            rw [v6_if_f h3] at hm'
            by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
            rw [v6_if_f h4] at hm'
            by_cases h128 : icmpType m = 128; · exact h128
            rw [v6_if_f h128] at hm'
            by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hm'; cases hm'
            rw [v6_if_f h129] at hm'
            by_cases hlt : icmpType m < 128
            · rw [v6_if_t hlt] at hm'; cases hm'
            · rw [v6_if_f hlt] at hm'; cases hm'
          rw [ht128]; decide
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd128,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
        exact ⟨s.host, by rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_t hmd]),
          hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        obtain ⟨h', hecho_ok, hcore', hlim', hres⟩ :=
          v6_echo_spec mem c e4 e6 g4 g6 s q now hinv h at_ req d h40 h40_at hle hend_le hend32
            hlim hsrc hdst haddr hmd_f hno_err hmean true
        have hew_ok : v6.echo_whole mem s.host h at_ d = ok h' := by
          rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_f hmd]; exact hecho_ok)
        rcases hres with ⟨act, owe, hans, hshape, hinv'⟩ | ⟨hinv', hfull⟩
        · rcases hshape with ⟨_, hnu⟩ | ⟨_, _, rfl⟩
          · refine ⟨h', hew_ok, hcore', hlim', Or.inl ⟨act, owe, hans, ?_, hinv'⟩⟩
            cases act with
            | toUpperLayer pr0 x0 => exact absurd rfl (hnu pr0 x0)
            | _ => trivial
          · exact ⟨h', hew_ok, hcore', hlim', Or.inl ⟨_, owe, hans, trivial, hinv'⟩⟩
        · exact ⟨h', hew_ok, hcore', hlim', Or.inr ⟨hfull, hinv'⟩⟩
    | V6DestinationUnreachable code =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      by_cases hlt1280 : mtu.val < 1280
      · have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt1280
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hlt_bv, hmean]
        exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
      · have hge_bv : ipv6MinMtu ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; unfold ipv6MinMtu; omega
        exact herr_close _ hmean (fun _ _ hc => by injection hc with hm _; rw [← hm]; exact hge_bv) (fun act ha => by
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
            simp only [Bool.false_eq_true, or_false]; exact Nat.not_lt.mpr hge_bv
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
          rw [v6_if_f hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6EchoReply e =>
      dsimp only at hmean hdisp
      have hnd129 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht129 : icmpType m = 129 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
          · rw [v6_if_t htr] at hm'; cases hm'
          rw [v6_if_f htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
          rw [v6_if_f h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
          rw [v6_if_f h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
          rw [v6_if_f h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
          rw [v6_if_f h4] at hm'
          by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hm'; cases hm'
          rw [v6_if_f h128] at hm'
          by_cases h129 : icmpType m = 129; · exact h129
          rw [v6_if_f h129] at hm'
          by_cases hlt : icmpType m < 128
          · rw [v6_if_t hlt] at hm'; cases hm'
          · rw [v6_if_f hlt] at hm'; cases hm'
        rw [ht129]; decide
      have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire d.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths true := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨_, [], hans, trivial, by simpa using hinv⟩⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hkv : k.val < 128
      · rw [v6_if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
            Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
          rw [show (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
          exact ha) hdisp
      · rw [v6_if_f hkv] at hmean
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
        exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error _ _ m hno_err)

/-! ## `v6.icmp` (100% unconditional when `s.host.icmp.len < s.host.icmp.count`) -/

private theorem v6_icmp_dispatch {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (fragments : Bool) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (om : Option fictionet_proto_ip.icmp.Message)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (hom : v6.message_of h at_ p = ok om) :
    v6.icmp mem host now fragments p =
      match om with
      | none => ok (.Done, host)
      | some (.V6DestinationUnreachable _) | some (.V6TimeExceeded _) | some (.V6ParameterProblem _ _) =>
        do let o1 ← v6.quoted h at_ fragments p
           match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
      | some (.V6PacketTooBig mtu) =>
        do let i ← lift (UScalar.cast .Usize mtu)
           if i < v6.MTU_MIN then ok (.Done, host)
           else do let o1 ← v6.quoted h at_ fragments p
                   let host1 ← v6.too_big mem host now mtu p at_ h.end
                   match o1 with | none => ok (.Done, host1) | some e => ok (.Up e, host1)
      | some (.V6EchoRequest req) =>
        do let b ← v6.multicast h.destination
           if b then ok (.Done, host)
           else do let host1 ← v6.echo mem host h at_ req p; ok (.Done, host1)
      | some (.V6EchoReply _) => ok (.Done, host)
      | some (.V6Unknown k _) =>
        if k < 128#u8 then
          do let o1 ← v6.quoted h at_ fragments p
             match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
        else ok (.Done, host)
      | some _ => ok (.Done, host) := by
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at htail
  subst htail
  unfold v6.icmp
  conv_lhs => rw [hdec, bind_ok]; dsimp only; rw [hom, bind_ok]
  cases om with
  | none => rfl
  | some msg =>
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6PacketTooBig mtu =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6EchoRequest _ => rfl
    | V6EchoReply _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | V6Unknown k c =>
      unfold v6.error_kind; dsimp only
      by_cases hk : k < 128#u8 <;> simp only [hk, decide_true, decide_false, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem icmp6Message_eq_of_meaning (m : Bytes) (x : Icmp6Message)
    (hx : icmp6Meaning m = some x) : icmp6Message m = x := by
  unfold icmp6Meaning at hx
  by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  · rw [v6_if_t htr] at hx; cases hx
  rw [v6_if_f htr] at hx
  unfold icmpType icmpCode at hx
  unfold icmp6Message
  by_cases h1 : byteAt m 0 = 1; · rw [v6_if_t h1] at hx; simp only [Option.some.injEq] at hx; rw [h1]; exact hx
  rw [v6_if_f h1] at hx
  by_cases h2 : byteAt m 0 = 2; · rw [v6_if_t h2] at hx; simp only [Option.some.injEq] at hx; rw [h2]; exact hx
  rw [v6_if_f h2] at hx
  by_cases h3 : byteAt m 0 = 3; · rw [v6_if_t h3] at hx; simp only [Option.some.injEq] at hx; rw [h3]; exact hx
  rw [v6_if_f h3] at hx
  by_cases h4 : byteAt m 0 = 4; · rw [v6_if_t h4] at hx; simp only [Option.some.injEq] at hx; rw [h4]; exact hx
  rw [v6_if_f h4] at hx
  by_cases h128 : byteAt m 0 = 128
  · rw [v6_if_t h128] at hx; simp only [Option.some.injEq] at hx; rw [h128]; exact hx
  rw [v6_if_f h128] at hx
  by_cases h129 : byteAt m 0 = 129
  · rw [v6_if_t h129] at hx; simp only [Option.some.injEq] at hx; rw [h129]; exact hx
  rw [v6_if_f h129] at hx
  dsimp only
  split
  · exact absurd (by assumption) h1
  · exact absurd (by assumption) h2
  · exact absurd (by assumption) h3
  · exact absurd (by assumption) h4
  · exact absurd (by assumption) h128
  · exact absurd (by assumption) h129
  · by_cases hlt : byteAt m 0 < 128
    · rw [v6_if_t hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_t hlt]; exact hx
    · rw [v6_if_f hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_f hlt]; exact hx

theorem v6_icmp_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hroom : s.host.icmp.len.val < s.host.icmp.count.val)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a h' out act owe q',
      v6.icmp mem s.host now false p = ok (a, h') ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q' ∧
      (match a with
       | .Done => out = .none
       | .Up u => ReadUp6 u (.upward out)
       | .Held | .Refused _ => False) ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
      HostSameCore s.host { h' with pmtu6 := s.host.pmtu6 } ∧ h'.limit = s.host.limit := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hacc_uniq : ∀ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos' → pos' = at_.val := by
    intro pos' hp'
    have h1 := hacc.2.2; have h2 := hp'.2.2
    rw [h1] at h2; injection h2 with _ hp; exact hp.symm
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ p h40 hle hend_le hsrc hdst hlim
  have hdisp := v6_icmp_dispatch mem s.host now false p h at_ om hdec htail hom_ok
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
      ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
    exact ⟨.Done, s.host, .none, .discard, [], q, hdisp, hstep, rfl, hinv, hostSameCore_refl s.host, rfl⟩
  | some msg =>
    obtain ⟨hno_err, hck, hmean⟩ := hom_spec
    have hquoted_branch : ∀ (x : Icmp6Message) (post : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb)),
        icmp6Meaning m = some x →
        errorQuote6 x = some (m.drop 8) →
        (∀ act, (match invokingProtocol (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m x act false (hasFragmentHeader6 (wire p.val))) →
        (∃ h1 paths1, post = ok h1 ∧ HostSameCore s.host { h1 with pmtu6 := s.host.pmtu6 } ∧
            h1.limit = s.host.limit ∧
            (match x with
             | .packetTooBig mtu' q0 =>
                 (invokingProtocol q0 = none → paths1 = q.paths) ∧
                 ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
                   TooBigReceived6 (hostOf c e4 e6 g4 g6) q.paths now.val (Whole.key6 q0) mtu'.toNat sent paths1
             | _ => paths1 = q.paths) ∧
            IpInv mem c e4 e6 g4 g6 { s with host := h1 } { q with paths := paths1 }) →
        v6.icmp mem s.host now false p =
          (do let o1 ← v6.quoted h at_ false p
              let h1 ← post
              match o1 with | none => ok (.Done, h1) | some e => ok (.Up e, h1)) →
        ∃ a h' out act owe q', v6.icmp mem s.host now false p = ok (a, h') ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q' ∧
          (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
          HostSameCore s.host { h' with pmtu6 := s.host.pmtu6 } ∧ h'.limit = s.host.limit := by
      intro x post hx hxq hact hpost hbody_eq
      have hmsg_eq : icmp6Message m = x := icmp6Message_eq_of_meaning m x hx
      obtain ⟨h1, paths1, hpost_ok, hcore1, hlim1, htb1, hinv1⟩ := hpost
      -- The PMTU records after the message: the same unless it is a Packet Too Big
      -- whose quote has an upper layer (RFC 8201 4).
      have hkeep1 : invokingProtocol (m.drop 8) = none → paths1 = q.paths := by
        intro hn
        cases x with
        | packetTooBig _ q0 =>
          have hq0 : q0 = m.drop 8 := by simpa [errorQuote6] using hxq
          subst hq0; exact htb1.1 hn
        | _ => exact htb1
      have hans_tb : ∀ pr, invokingProtocol (m.drop 8) = some pr →
          (match x with
           | .packetTooBig mtu' q0 =>
               TooBigReceived6 (hostOf c e4 e6 g4 g6) q.paths now.val (Whole.key6 q0) mtu'.toNat
                 (decide ((source6 q0, destination6 q0) ∈ q.sent6)) paths1
           | _ => paths1 = q.paths) := by
        intro pr hpr
        cases x with
        | packetTooBig _ q0 =>
          have hq0 : q0 = m.drop 8 := by simpa [errorQuote6] using hxq
          subst hq0; exact htb1.2 pr hpr _
        | _ => exact htb1
      obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ false p h40 hv6 h40_at hle hend_le hend32 hsrc hdst hlim
      rw [hou_ok, bind_ok, hpost_ok, bind_ok] at hbody_eq
      cases ou with
      | none =>
        rcases hou_spec with ⟨hinv_n, _⟩ | ⟨pr, up, hq40, hqv6, hcu0, hinv_s, hpr_in⟩
        · have hp1 := hkeep1 hinv_n
          have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val .discard [] q.sent6Frag paths1 :=
            ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [hinv_n]), rfl, rfl, hp1⟩,
             fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) { q with paths := paths1 } :=
            ⟨rfl, at_.val, paths1, q.sent6Frag, hacc, hans, by cases q; simp⟩
          exact ⟨.Done, h1, .none, .discard, [], { q with paths := paths1 }, hbody_eq, hstep, rfl, hinv1, hcore1,
            hlim1⟩
        · -- `invokingProtocol (m.drop 8) = some pr` with `pr ∈ {58, 50, 51}` -> `upper6 pr = false` -> `RecvIcmp6 ... .none`!
          have hrec_none : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val) .none := by
            rintro ⟨pos', q_, pr', up', hp', _, hup6', heq', _, _, hcu'⟩
            have := hacc_uniq pos' hp'; subst this
            rw [hmsg_eq, hxq, Option.some.injEq] at heq'; subst heq'
            rw [hcu0, Option.some.injEq, Prod.mk.injEq] at hcu'
            obtain ⟨rfl, _⟩ := hcu'
            rcases hpr_in with rfl | rfl | rfl <;> simp [hostOf, RfcFormIpReading.ipHostOf] at hup6'
          have htb := hans_tb pr hinv_s
          have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 := by
            refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [hinv_s]), ?_⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
            cases x with
            | packetTooBig _ _ => exact ⟨rfl, rfl, htb⟩
            | _ => exact ⟨rfl, rfl, htb⟩
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none (.toUpperLayer pr x) [])
              { q with paths := paths1 } :=
            ⟨hrec_none, at_.val, paths1, q.sent6Frag, hacc, hans, by cases q; simp⟩
          exact ⟨.Done, h1, .none, .toUpperLayer pr x, [], { q with paths := paths1 }, hbody_eq, hstep, rfl, hinv1,
            hcore1, hlim1⟩
      | some u =>
        obtain ⟨pr, up, hq40, hqv6, hcu0, hinv_s, hne58, hne50, hne51, hread⟩ := hou_spec
        have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr = true := by
          simp [hostOf, RfcFormIpReading.ipHostOf, hne58, hne50, hne51]
        have hvalid_icmp : ∀ spec, ValidIcmp (control6 (wire p.val) at_.val spec) := by
          intro spec
          have hm8 : 8 ≤ m.length := by have hq40' : 40 ≤ (m.drop 8).length := hq40; rw [List.length_drop] at hq40'; omega
          have hkind_lt : byteAt m 0 < 128 := by
            unfold icmp6Meaning at hx
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [v6_if_t htr] at hx; cases hx
            rw [v6_if_f htr] at hx
            by_cases ht1 : icmpType m = 1; · unfold icmpType at ht1; omega
            by_cases ht2 : icmpType m = 2; · unfold icmpType at ht2; omega
            by_cases ht3 : icmpType m = 3; · unfold icmpType at ht3; omega
            by_cases ht4 : icmpType m = 4; · unfold icmpType at ht4; omega
            by_cases ht128 : icmpType m = 128
            · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            by_cases ht129 : icmpType m = 129
            · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
            by_cases hlt : icmpType m < 128
            · exact hlt
            · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
          refine ⟨?_, hm8, ?_⟩
          · have hck_eq : (control6 (wire p.val) at_.val spec).checksumBytes =
                pseudoHeader6 src6 dst6 m.length nhIcmpv6 ++ m := by
              unfold Control.checksumBytes control6 pseudoHeader6
              have hs_nat : natBytes 16 src6.toNat = source6 (wire p.val) := by
                rw [← hsrc_bv, UScalar.bv_toNat, hsrc, source6_eq (wire p.val) (by simpa [wire_length] using h40)]
              have hd_nat : natBytes 16 dst6.toNat = destination6 (wire p.val) := by
                rw [← hdst_bv, UScalar.bv_toNat, hdst, destination6_eq (wire p.val) (by simpa [wire_length] using h40)]
              rw [hs_nat, hd_nat]; simp only [m, nhIcmpv6, List.append_assoc]; rfl
            unfold ValidChecksum; rw [hck_eq]; exact hck
          · simp only [control6, ↓reduceIte]
            exact ⟨fun _ => hnd_lt128 _ hkind_lt, Or.inl hkind_lt⟩
        have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val)
            (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up)) :=
          ⟨at_.val, hacc, hvalid_icmp, hup6, m.drop 8, up, by rw [hmsg_eq]; exact hxq, hq40, hqv6, hcu0,
            some (destination6 (wire p.val)), rfl, rfl⟩
        have htb := hans_tb pr hinv_s
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [hinv_s]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x with
          | packetTooBig _ _ => exact ⟨rfl, rfl, htb⟩
          | _ => exact ⟨rfl, rfl, htb⟩
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast)
              (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up))
              (.toUpperLayer pr x) []) { q with paths := paths1 } :=
          ⟨hrec, at_.val, paths1, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Up u, h1, _, _, [], { q with paths := paths1 }, hbody_eq, hstep, hread, hinv1, hcore1, hlim1⟩
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq
      apply hnd_lt128
      unfold icmp6Meaning at hx
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hx; cases hx
      rw [v6_if_f htr] at hx
      by_cases ht1 : icmpType m = 1; · omega
      by_cases ht2 : icmpType m = 2; · omega
      by_cases ht3 : icmpType m = 3; · omega
      by_cases ht4 : icmpType m = 4; · omega
      by_cases ht128 : icmpType m = 128
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      by_cases ht129 : icmpType m = 129
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
      by_cases hlt : icmpType m < 128
      · exact hlt
      · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
    cases msg with
    | V6DestinationUnreachable code =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
      have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
      by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
      · have hlt_v : mtu.val < 1280 := by
          have h1 : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
          omega
        have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt_v
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hlt_bv, hmean]
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Done, s.host, .none, .discard, [], q,
          by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280]),
          hstep, rfl, hinv, hostSameCore_refl s.host, rfl⟩
      · have hge_v : 1280 ≤ mtu.val := by
          have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
          omega
        have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
        apply hquoted_branch _ (v6.too_big mem s.host now mtu p at_ h.end) hmean rfl
        · intro act ha
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
            unfold ipv6MinMtu; simp; omega
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
          rw [v6_if_f hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
        · -- RFC 8201 4: the Packet Too Big lowers the PMTU of the quoted packet's path.
          have hpl : p.val.length = p.length := rfl
          have hm_len : m.length = h.end.val - at_.val := by
            simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
          have hq0 : at_.val + 8 ≤ h.end.val → wire (p.val.slice (at_.val + 8) h.end.val) = m.drop 8 := by
            intro _
            simp only [m, slice, List.slice, ← hlim]
            unfold wire
            rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
            congr 1
          have hq0len : (m.drop 8).length = h.end.val - at_.val - 8 := by rw [List.length_drop, hm_len]
          obtain ⟨t, htb, hok, hsame, hrec⟩ := too_big_spec mem c e4 e6 g4 g6 s q hinv now mtu p at_ h.end
            hle hend_le (m.drop 8) hq0 hq0len
          refine ⟨_, { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }, htb, hostSameCore_refl s.host, rfl,
            ⟨fun hn => ?_, fun pr hpr sent => ?_⟩, ipInv_with_pmtu hinv t hok⟩
          · rw [hsame (Or.inr hn), ← hinv.pmtu.1]
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]
            exact hrec hge_v pr hpr sent
        · rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_f hlt1280])
    | V6EchoReply e =>
        simp only [Option.some.injEq, Icmp6Message.echoReply.injEq] at h
        have h0 := congrArg BitVec.toNat h.1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_c] at h0
        exact hc h0
      | V6Unknown k c =>
        by_cases hk : k.val < 128 <;> simp [hk] at h
      | _ => cases h

theorem v6_message_of_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let src := addr6 (source6 (wire d.val))
    let dst := addr6 (destination6 (wire d.val))
    ∃ om, v6.message_of h at_ d = ok om ∧
      match om with
      | none => ∃ e, Icmp6HasError src dst m e
      | some msg =>
        (∀ e, ¬ Icmp6HasError src dst m e) ∧
        Icmp6ChecksumVerifies src dst m ∧
        icmp6Meaning m = match msg with
          | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8))
          | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6ParameterProblem c p => some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (m.drop 8))
          | .V6EchoRequest e => some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6EchoReply e => some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6Unknown k c => some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4)
              else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4))
          | _ => none := by
  have hsrc_bv : h.source.bv = addr6 (source6 (wire d.val)) := by
    rw [source6_eq (wire d.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = addr6 (destination6 (wire d.val)) := by
    rw [destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  obtain ⟨msl, hmsl_ok, hmsl_v, hmsl_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at_, «end» := h.end } d hle hend)
  dsimp only at hmsl_v hmsl_l
  have hmsl_w : wire msl.val = slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := by
    rw [hmsl_v, ← hlim]; unfold wire slice List.slice
    rw [List.map_take, List.map_drop]
  obtain ⟨ck, hck_ok, hck_iff⟩ := ok_of_spec (IcmpChecksum.icmp6_checksum h.source h.destination msl)
  change ck.val = 0 ↔ Icmp6ChecksumVerifies h.source.bv h.destination.bv (wire msl.val) at hck_iff
  rw [hsrc_bv, hdst_bv, hmsl_w] at hck_iff
  by_cases hck0 : ck != 0#u16
  · have hck_nz : ck.val ≠ 0 := by simpa using hck0
    have hncv : ¬ Icmp6ChecksumVerifies (addr6 (source6 (wire d.val))) (addr6 (destination6 (wire d.val)))
        (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) := fun hv => hck_nz (hck_iff.mpr hv)
    refine ⟨none, ?_, ?_⟩
    · unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_t hck0]))
    · by_cases h4 : (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length < 4
      · refine ⟨.truncated, ?_⟩
        unfold Icmp6HasError; split_ifs <;> omega
      · exact ⟨.badChecksum, by omega, hncv⟩
  · have hck_z : ck.val = 0 := by simpa using hck0
    have hcv := hck_iff.mp hck_z
    obtain ⟨rr, hrr_ok, hrr_spec⟩ := ok_of_spec (IcmpHeaderRfc.icmp6_header_decode msl)
    have hmsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) msl.val =
        slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := hmsl_w
    rw [hmsl_w'] at hrr_spec
    cases rr with
    | Err err =>
      refine ⟨none, ?_, ?_⟩
      · unfold v6.message_of
        exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))
      · rcases hrr_spec with ⟨_, ht⟩ | ⟨_, hc⟩
        · exact ⟨.truncated, ht _ _⟩
        · exact ⟨.undefinedCode, hc _ _⟩
    | Ok rd =>
      obtain ⟨_, hmean⟩ := hrr_spec
      have hnot_none : icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) ≠ none := by
        intro hnn
        rw [← hmsl_w] at hnn
        have hlen_lt : msl.length < (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) := by
          unfold icmp6Meaning at hnn
          by_contra hge
          rw [v6_if_f (by rw [wire_length]; exact hge)] at hnn
          split_ifs at hnn
        unfold fictionet_proto_ip.icmp.read at hrr_ok
        dsimp only at hrr_ok
        by_cases hlt2 : msl.len < 2#usize
        · rw [v6_if_t hlt2] at hrr_ok; simp at hrr_ok
        rw [v6_if_f hlt2] at hrr_ok
        have h2' : 2 ≤ msl.length := by scalar_tac
        obtain ⟨t0, c1⟩ := IcmpHeaderRfc.kc msl h2'
        rw [IcmpHeaderRfc.idx_lit msl 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega),
          IcmpHeaderRfc.idx_lit msl 1 (IcmpHeaderRfc.small _ (by norm_num)) (by omega)] at hrr_ok
        simp only [bind_ok] at hrr_ok
        obtain ⟨rc, hrc_ok, _⟩ := ok_of_spec (IcmpHeaderRfc.code6_spec (msl.val[0]!) (msl.val[1]!))
        rw [hrc_ok, bind_ok] at hrr_ok
        cases rc with
        | Err _ => simp at hrr_ok
        | Ok _ =>
          dsimp only at hrr_ok
          obtain ⟨L, hL_ok, hL_val⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (msl.val[0]!))
          rw [hL_ok, bind_ok] at hrr_ok
          have hL_ge : (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) = L.val := by
            have ht0 : msl.val[0]!.val = byteAt (wire msl.val) 0 := t0.symm
            rw [hL_val, ht0]; unfold IcmpHeaderRfc.hlen6 icmp6IsKnown icmpType
            by_cases h1 : byteAt (wire msl.val) 0 = 1 <;>
            by_cases h2 : byteAt (wire msl.val) 0 = 2 <;>
            by_cases h3 : byteAt (wire msl.val) 0 = 3 <;>
            by_cases h4 : byteAt (wire msl.val) 0 = 4 <;>
            by_cases h128 : byteAt (wire msl.val) 0 = 128 <;>
            by_cases h129 : byteAt (wire msl.val) 0 = 129 <;>
            simp [h1, h2, h3, h4, h128, h129]
          have hltL : msl.len < L := by
            change msl.length < L.val; omega
          rw [v6_if_t hltL] at hrr_ok; simp at hrr_ok
      have hno_err := (icmp6Meaning_some_of_msg _ rd.message hmean).resolve_right hnot_none _ _ hcv
      refine ⟨some rd.message, ?_, hno_err, hcv, hmean⟩
      unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))

/-! ## `v6.quoted` (unconditional, parameterized by `fragments : Bool`) -/

private theorem usize_le_max (u : Usize) : u.val ≤ Usize.max := by scalar_tac

theorem v6_quoted_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (fragments : Bool) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hv6 : v6Version (wire d.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hend32 : h.end.val ≤ U32.max)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let q := m.drop 8
    let hadFrag := if fragments then true else hasFragmentHeader6 (wire d.val)
    ∃ ou, v6.quoted h at_ fragments d = ok ou ∧
      match ou with
      | none =>
        (invokingProtocol q = none ∧
          ¬ (40 ≤ q.length ∧ v6Version q = 6 ∧ ∃ pr up, chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up))) ∨
        (∃ pr up, 40 ≤ q.length ∧ v6Version q = 6 ∧
          chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up) ∧
          invokingProtocol q = some pr ∧
          (pr = 58 ∨ pr = 50 ∨ pr = 51))
      | some u =>
        ∃ pr up, 40 ≤ q.length ∧ v6Version q = 6 ∧
          chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up) ∧
          invokingProtocol q = some pr ∧
          pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧
          ReadUp6 u (.upward (.error pr (error6 (wire d.val) at_.val (some (destination6 (wire d.val))) q pr up hadFrag))) := by
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let q := m.drop 8
  let hadFrag := if fragments then true else hasFragmentHeader6 (wire d.val)
  have hdlen : d.val.length = d.length := rfl
  have hm_len : m.length = h.end.val - at_.val := by
    simp only [m, slice, List.length_take, List.length_drop, wire_length, hdlen, ← hlim]; omega
  obtain ⟨diff, hdiff_ok, hdiff_v⟩ := ok_of_spec (UScalar.sub_spec (x := h.end) (y := at_) hle)
  have hdiff_val : diff.val = h.end.val - at_.val := hdiff_v.1
  by_cases hlt : diff < 8#usize
  · have hlt_v : h.end.val - at_.val < 8 := by rw [← hdiff_val]; scalar_tac
    have hq_len : q.length = 0 := by simp [q, hm_len]; omega
    refine ⟨none, ?_, Or.inl ⟨by unfold invokingProtocol; rw [v6_if_t (Or.inl (by change q.length < 40; omega))],
      fun h => by change 40 ≤ q.length ∧ _ at h; omega⟩⟩
    unfold v6.quoted; exact v6_step_bind hdiff_ok (by rw [v6_if_t hlt])
  · have hge_v : 8 ≤ h.end.val - at_.val := by rw [← hdiff_val]; scalar_tac
    have hadd8 : at_.val + 8 ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
    obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
    have hat8_val : at8.val = at_.val + 8 := hat8v
    obtain ⟨qsl, hqsl_ok, hqsl_v, hqsl_l⟩ :=
      ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } d
        (by change at8.val ≤ h.end.val; rw [hat8_val]; omega) hend)
    dsimp only at hqsl_v hqsl_l
    have hqsl_w : wire qsl.val = q := by
      rw [hqsl_v, hat8_val]
      simp only [q, m, slice, List.slice, ← hlim]
      unfold wire
      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
      congr 1
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C qsl)
    have hqsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val = q := hqsl_w
    rw [hqsl_w'] at hfix_spec
    cases ofix with
    | none =>
      have hbad : q.length < 40 ∨ v6Version q ≠ 6 := by
        rcases hfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2.2
      refine ⟨none, ?_, Or.inl ⟨by unfold invokingProtocol; rw [v6_if_t hbad],
        fun ⟨h1, h2, _⟩ => by rcases hbad with hb | hb <;> [exact absurd h1 (by change ¬ 40 ≤ q.length; omega); exact hb h2]⟩⟩
      unfold v6.quoted
      exact v6_step_bind hdiff_ok (by rw [v6_if_f hlt]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok rfl)))
    | some orig =>
      obtain ⟨hq40, hqv6, _, hqnh, _, _, _⟩ := hfix_spec
      have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
      have hqlen_eq : qsl.length = q.length := by rw [← hqsl_w, wire_length]
      obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper qsl orig.next_header v6.HEADER (qsl.length + 1) (by omega))
      have hqu_eq : quotedUpper (qsl.length + 1) (wire qsl.val) orig.next_header.val v6.HEADER.val =
          chainUpperAt (v6NextHeader q) 40 (q.drop 40) := by
        rw [hqsl_w, h40_hdr, show (40#usize : Usize).val = 40 from rfl, hqnh]
        exact quotedUpper_eq_chainUpperAt q (qsl.length + 1) (v6NextHeader q) 40 (by omega) hq40
      have hqu_eq' : quotedUpper (qsl.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val)
          orig.next_header.val v6.HEADER.val =
          chainUpperAt (v6NextHeader q) 40 (q.drop 40) := hqu_eq
      rw [hqu_eq'] at hou_eq
      have hshift : chainUpperAt (v6NextHeader q) 40 (q.drop 40) =
          (chainUpperAt (v6NextHeader q) 0 (q.drop 40)).map (fun p => (p.1, p.2 + 40)) := by
        simpa using chainUpperAt_shift (v6NextHeader q) 0 40 (q.drop 40)
      cases ou with
      | none =>
        have hcu0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = none := by
          rw [hshift] at hou_eq
          cases h0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) with
          | none => rfl
          | some _ => rw [h0] at hou_eq; simp at hou_eq
        have hinv_n : invokingProtocol q = none := by
          unfold invokingProtocol
          rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q.drop 40) (v6NextHeader q) 0, hcu0]; rfl
        refine ⟨none, ?_, Or.inl ⟨hinv_n, fun ⟨_, _, pr, up, hcu'⟩ => by rw [hcu0] at hcu'; cases hcu'⟩⟩
        unfold v6.quoted
        exact v6_step_bind hdiff_ok (by rw [v6_if_f hlt]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok rfl))))
      | some pr_up =>
        rcases pr_up with ⟨pr_u, up_u⟩
        have hcu40 : chainUpperAt (v6NextHeader q) 40 (q.drop 40) = some (pr_u.val, up_u.val) := hou_eq.symm
        obtain ⟨hup_ge40, hup_le⟩ := chainUpperAt_bounds (q.drop 40) (v6NextHeader q) 40 pr_u.val up_u.val hcu40
        simp only [List.length_drop] at hup_le
        have hup_le_q : up_u.val ≤ qsl.length := by omega
        have hcu0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr_u.val, up_u.val - 40) := by
          rw [hshift] at hcu40
          cases h0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) with
          | none => rw [h0] at hcu40; simp at hcu40
          | some p0 =>
            rw [h0] at hcu40; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu40
            obtain ⟨h1, h2⟩ := hcu40; congr 1; exact Prod.ext h1 (by omega)
        have hinv_s : invokingProtocol q = some pr_u.val := by
          unfold invokingProtocol
          rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q.drop 40) (v6NextHeader q) 0, hcu0]; rfl
        have hv6icmp : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
        by_cases hskip_pr : (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = true
        · have hpr_in : pr_u.val = 58 ∨ pr_u.val = 50 ∨ pr_u.val = 51 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, hv6icmp] at hskip_pr
            rcases hskip_pr with (rfl | rfl) | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          refine ⟨none, ?_, Or.inr ⟨pr_u.val, up_u.val - 40, hq40, hqv6, hcu0, hinv_s, hpr_in⟩⟩
          unfold v6.quoted
          exact v6_step_bind hdiff_ok (by
            rw [v6_if_f hlt]
            exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok (by
              change (if (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = true then ok none else _) = ok none
              rw [v6_if_t hskip_pr])))))
        · have hskip_f : (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = false := Bool.eq_false_iff.mpr hskip_pr
          have hne_pr : pr_u.val ≠ 58 ∧ pr_u.val ≠ 50 ∧ pr_u.val ≠ 51 := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, hv6icmp] at hskip_f
            exact ⟨fun e => hskip_f.1.1 (UScalar.eq_of_val_eq e),
              fun e => hskip_f.1.2 (UScalar.eq_of_val_eq e),
              fun e => hskip_f.2 (UScalar.eq_of_val_eq e)⟩
          have hnot_gt : ¬ up_u > Slice.len qsl := by
            intro hgt
            have h1 : (Slice.len qsl).val < up_u.val := hgt
            change qsl.length < up_u.val at h1; omega
          obtain ⟨odfix, hdfix_ok, hdfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C d)
          cases odfix with
          | none =>
            exfalso
            rcases hdfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
            · change (wire d.val).length < 40 at h1; rw [wire_length] at h1; change d.length < 40 at h1; omega
            · exact h2.2 hv6
          | some dfix =>
            obtain ⟨_, _, _, hdfnh, hdhl, _, _⟩ := hdfix_spec
            have hnot_gt32 : ¬ h.end > UScalar.cast .Usize core.num.U32.MAX := by
              have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
                rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
              intro hgt
              have h1 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := hgt
              omega
            have hfrag_step :
                (if fragments then ok (dfix, true)
                 else do
                   let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) d
                     { start := v6.HEADER, «end» := h.end }
                   let frag_hdr1 ← v6.has_fragment_header dfix.next_header s
                   ok (dfix, frag_hdr1)) = ok (dfix, hadFrag) := by
              cases fragments with
              | true => rfl
              | false =>
                dsimp only [hadFrag]
                obtain ⟨psl, hpsl_ok, hpsl_v, _⟩ :=
                  ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := v6.HEADER, «end» := h.end } d
                    (by rw [h40_hdr]; show 40 ≤ h.end.val; omega) hend)
                dsimp only at hpsl_v
                have hpsl_w : wire psl.val = v6Payload (wire d.val) := by
                  rw [hpsl_v, h40_hdr, hlim]
                  unfold v6Payload slice limit6 payloadLength6 List.slice wire
                  rw [List.map_take, List.map_drop, show (40#usize : Usize).val = 40 from rfl]; congr 1; omega
                obtain ⟨bf, hbf_ok, hbf_v⟩ := ok_of_spec (has_fragment_header_spec dfix.next_header psl)
                have hbf_eq : bf = hasFragmentHeader6 (wire d.val) := by
                  rw [hbf_v, hpsl_w, hdfnh]; rfl
                simp only [Bool.false_eq_true, ↓reduceIte, core.slice.index.Slice.index]
                exact v6_step_bind hpsl_ok (v6_step_bind hbf_ok (by rw [hbf_eq]))
            obtain ⟨pkt, hpkt_ok, hpkt_v, hpkt_l⟩ :=
              ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } d hend)
            dsimp only at hpkt_v hpkt_l
            have hi4_le : at8.val + up_u.val ≤ h.end.val := by
              have : qsl.length = h.end.val - at8.val := hqsl_l
              omega
            obtain ⟨i4, hi4_ok, hi4_v⟩ := ok_of_spec (Usize.add_spec (x := at8) (y := up_u) (le_trans hi4_le (usize_le_max h.end)))
            have hcast_u32 : ∀ (u : Usize), u.val ≤ U32.max → (UScalar.cast .U32 u : U32).val = u.val := by
              intro u hu
              rw [UScalar.cast_val_eq]
              have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
              exact Nat.mod_eq_of_lt (by omega)
            have hi3_v : (UScalar.cast .U32 at_ : U32).val = at_.val := hcast_u32 at_ (by omega)
            have hi5_v : (UScalar.cast .U32 i4 : U32).val = i4.val := hcast_u32 i4 (by omega)
            have hi6_v : (UScalar.cast .U32 h.end : U32).val = h.end.val := hcast_u32 h.end hend32
            let u : fictionet_interface_datagrams.Up
                (fictionet_interface_datagrams.Datagram (Slice U8))
                (fictionet_interface_datagrams.Errored (Slice U8)) :=
              .Upward (.Error pr_u
                { packet := pkt
                  start := UScalar.cast .U32 at_
                  upper := UScalar.cast .U32 i4
                  «end» := UScalar.cast .U32 h.end
                  protocol := pr_u
                  hop_limit := dfix.hop_limit
                  fragment_header := hadFrag
                  specific := .Destination })
            have hq_eq : v6.quoted h at_ fragments d = ok (some u) := by
              unfold v6.quoted
              simp only [core.slice.index.Slice.index]
              rw [hdiff_ok, bind_ok, v6_if_f hlt, hat8, bind_ok, hqsl_ok, bind_ok, hfix_ok, bind_ok]; dsimp only
              rw [hou_ok, bind_ok]
              change (if (((pr_u = v6.ICMP6) || (pr_u = 50#u8)) || (pr_u = 51#u8)) = true then ok none else _) = _
              rw [v6_if_f hskip_pr]
              rw [v6_if_f hnot_gt, hdfix_ok, bind_ok]; dsimp only
              rw [show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl, bind_ok,
                v6_if_f hnot_gt32]
              rw [show (if fragments then ok (dfix, true) else do
                  let s ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := v6.HEADER, «end» := h.end } d
                  let frag_hdr1 ← v6.has_fragment_header dfix.next_header s
                  ok (dfix, frag_hdr1)) = ok (dfix, hadFrag) from hfrag_step, bind_ok]
              simp only [hpkt_ok, lift, bind_ok, hi4_ok]; rfl
            have hpkt_w : wire pkt.val = (wire d.val).take (limit6 (wire d.val)) := by
              rw [hpkt_v, hlim]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
            have h40_lim : 40 ≤ limit6 (wire d.val) := by omega
            have hb0_w' : byteAt (wire pkt.val) 0 / 16 = 6 := by
              rw [hpkt_w]; unfold byteAt
              rw [List.getElem?_take_of_lt (by omega)]
              exact hv6
            have hsrc_w' : source6 (wire pkt.val) = source6 (wire d.val) := by
              rw [hpkt_w]; unfold source6 slice
              rw [List.drop_take, List.take_take]
              congr 1; omega
            have hdst_w' : destination6 (wire pkt.val) = destination6 (wire d.val) := by
              rw [hpkt_w]; unfold destination6 slice
              rw [List.drop_take, List.take_take]
              congr 1; omega
            have hhdr_w' : slice (wire pkt.val) 0 at_.val = (wire d.val).take at_.val := by
              rw [hpkt_w]; unfold slice
              rw [List.drop_zero, List.take_take]
              congr 1; omega
            have hbytes_w' : slice (wire pkt.val) at_.val (h.end.val - at_.val) = m := by
              rw [hpkt_w]; unfold m slice
              rw [List.drop_take, List.take_take, hlim]
              congr 1; omega
            have hoh_w' : slice (wire pkt.val) (at_.val + 8) (i4.val - (at_.val + 8)) =
                q.take (40 + (up_u.val - 40)) := by
              rw [hpkt_w, hi4_v, hat8_val]
              unfold q m slice
              rw [List.drop_take, List.drop_take, List.drop_drop, List.take_take, List.take_take]
              congr 1; omega
            have hqd_w' : slice (wire pkt.val) i4.val (h.end.val - i4.val) =
                q.drop (40 + (up_u.val - 40)) := by
              rw [hpkt_w, hi4_v, hat8_val]
              unfold q m slice
              rw [List.drop_take, List.drop_take, List.drop_take, List.drop_drop, List.drop_drop,
                List.take_take, hlim]
              congr 1
              · omega
              · congr 1; omega
            refine ⟨some u, hq_eq, pr_u.val, up_u.val - 40, hq40, hqv6, hcu0, hinv_s, hne_pr.1, hne_pr.2.1, hne_pr.2.2, rfl, ?_⟩
            unfold ReadError6 error6 control6
            dsimp only [u]
            rw [hi3_v, hi5_v, hi6_v, hpkt_l, hsrc_w', hdst_w', hhdr_w', hbytes_w', hoh_w', hqd_w']
            exact ⟨h40_at, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, hdhl.symm, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Pure IPv6 Echo Reply wire witness (arbitrary payload up to 4 GiB) -/

private theorem natBytes_length (n v : Nat) : (natBytes n v).length = n := by
  unfold natBytes; simp

private theorem beNat_append_left (a b : Bytes) (off len : Nat) (h : off + len ≤ a.length) :
    beNat (a ++ b) off len = beNat a off len := by
  unfold beNat; apply List.foldl_ext; intro acc k hk
  have hk' := List.mem_range.mp hk
  unfold byteAt; rw [List.getElem?_append_left (by omega)]

private theorem beNat_append_right (a b : Bytes) (off len : Nat) (h : a.length ≤ off) :
    beNat (a ++ b) off len = beNat b (off - a.length) len := by
  unfold beNat; apply List.foldl_ext; intro acc k hk
  have hk' := List.mem_range.mp hk
  unfold byteAt; rw [List.getElem?_append_right (by omega)]
  rw [show off + k - a.length = off - a.length + k by omega]

/-- Pure wire-packet witness for an IPv6 Echo Reply with arbitrary payload `pay`
fitting in a 32-bit IPv6 packet (`16 + pay.length < 2^32` and `8 + pay.length ≤ Usize.max`).
Uses a standard 40-byte header when `8 + pay.length ≤ 65535`, and a 40-byte header +
8-byte Hop-by-Hop Jumbo Payload option when `65535 < 8 + pay.length`. -/
theorem v6_build_echo_reply_witness (hop_limit : U8) (to_ from_ : U128)
    (req : fictionet_proto_ip.icmp.Echo) (pay : Slice U8)
    (hpay_u : 8 + pay.length ≤ Usize.max)
    (hpay_32 : 16 + pay.length < 2 ^ 32) :
    ∃ (out : Bytes) (pk : Ipv6Packet) (off : Nat),
      48 + pay.length ≤ out.length ∧
      v6Version out = 6 ∧ v6Src out = from_.val ∧ v6Dst out = to_.val ∧
      trafficClass6 out = 0 ∧
      (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out) ∧
      pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
      pk.header.hopLimit.toNat = hop_limit.val ∧
      pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
      pk.tail = .upper nhIcmpv6 off ∧
      Icmp6Encodes from_.bv to_.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire pay.val)) pk.body := by
  let s9 : Slice U8 := Slice.from (List.replicate 8 0#u8 ++ pay.val)
    (by simp only [List.length_append, List.length_replicate]; exact hpay_u)
  have hs9_len : s9.length = 8 + pay.length := by simp [s9, Slice.length]; omega
  have hs9_drop8 : s9.val.drop 8 = pay.val := by simp [s9, Slice.from_val]
  -- Write & seal the ICMPv6 Echo Reply body (works for ANY `s9.length ≤ Usize.max`!):
  have hs10_spec : ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := .V6EchoReply req } s9 =
      ok (.Ok 8#usize, s10) ∧ s10.length = s9.length := by
    obtain ⟨⟨r, s10⟩, hw_tail, hpost⟩ := ok_of_spec
      (IcmpWrite.write_tail s9 129#u8 0#u8 0#u16 (.V6EchoReply req) 8#usize (by simp [IcmpWrite.fieldsOf, Wire.beBytes]))
    have hok_r : r = .Ok 8#usize ∧ s10.length = s9.length := by
      cases r with
      | Err _ => exfalso; exact absurd hpost.2.1 (by show ¬ s9.length < 8; omega)
      | Ok n => exact ⟨congrArg _ hpost.1, hpost.2.2.1⟩
    refine ⟨s10, ?_, hok_r.2⟩
    unfold fictionet_proto_ip.icmp.write
    have hsc : fictionet_proto_ip.icmp.check_sent_code .V6 129#u8 0#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact v6_step_bind (show ok 0#u8 = ok 0#u8 from rfl) (v6_if_t (by scalar_tac))
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V6EchoReply req) = ok (.V6, 129#u8, 0#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V6 129#u8 0#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V6EchoReply req)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ =>
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V6EchoReply req)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if s9.len < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s9)
            else do
              let out1 ← s9.update 0#usize 129#u8
              let out2 ← out1.update 1#usize 0#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V6EchoReply req) out3
              ok (core.result.Result.Ok val, out4)
          | .Break residual => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
            ok (r3, s9)
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
          ok (r2, s9)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
        ok (r1, s9)) = ok (.Ok 8#usize, s10)
    rw [hsc, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [show fictionet_proto_ip.icmp.check_next_hop_mtu (.V6EchoReply req) = ok (.Ok ()) from rfl, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [show fictionet_proto_ip.icmp.sent_length (.V6EchoReply req) = ok (.Ok 8#usize) from rfl, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hw_tail, hok_r.1]
  obtain ⟨s10, hs10_ok, _⟩ := hs10_spec
  have hws := IcmpWrite.icmp6_write_seal from_ to_ { checksum := 0#u16, message := .V6EchoReply req } s9
  rw [hs10_ok, bind_ok] at hws
  obtain ⟨⟨ok_s, s12⟩, hseal_ok, _⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
  change (do let (ok_s, o) ← fictionet_proto_ip.icmp.seal6 from_ to_ s10; ok (core.result.Result.Ok (8#usize, ok_s), o)) ⦃ _ ⦄ at hws
  rw [hseal_ok, bind_ok] at hws
  change ok (core.result.Result.Ok (8#usize, ok_s), s12) ⦃ _ ⦄ at hws
  rw [WP.spec_ok] at hws
  obtain ⟨_, hs12_len, _, henc_i⟩ := hws
  have hs12_l : s12.val.length = 8 + pay.length := by simpa [Slice.length, hs9_len] using hs12_len
  have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
  have hd8 : (List.map (fun y : U8 => UInt8.ofBitVec y.bv) s9.val).drop 8 = wire pay.val := by
    rw [← List.map_drop, hs9_drop8]; rfl
  have hx_enc : Icmp6Encodes from_.bv to_.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire pay.val)) (wire s12.val) := by
    simpa [wire, hd8, hbv16] using henc_i
  let body : Bytes := wire s12.val
  have hbody_len : body.length = 8 + pay.length := by rw [wire_length]; exact hs12_l
  by_cases hstd : 8 + pay.length ≤ 65535
  · -- Standard 40-byte IPv6 header via `Ipv6Write.ipv6_write_ok`:
    have h48_u : 48 + pay.length ≤ Usize.max := by
      have h65 : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65575 ≤ Usize.max at h65; omega
    let out5 : Slice U8 := Slice.from (List.replicate 40 0#u8 ++ s12.val)
      (by simp only [List.length_append, List.length_replicate, hs12_l]; omega)
    have hout5_len : out5.length = 48 + pay.length := by simp [out5, Slice.length, hs12_l]; omega
    have hout5_drop40 : out5.val.drop 40 = s12.val := by simp [out5, Slice.from_val]
    let outg : fictionet_proto_ip.ipv6.Outgoing :=
      { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
        hop_limit := hop_limit, source := from_, destination := to_ }
    obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, _⟩ :=
      ok_of_spec (Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide))
    dsimp only at hb6_t hout6_len; subst hb6_t
    have hhdr_gen : ∀ cfg6 : Ipv6Config,
        v6Version (wire out6.val) = 6 ∧ v6TrafficClass (wire out6.val) = 0 ∧
        v6Src (wire out6.val) = from_.val ∧ v6Dst (wire out6.val) = to_.val ∧
        (∃ pk, Ipv6Encodes cfg6 pk (wire out6.val) ∧
          pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
          pk.header.hopLimit.toNat = hop_limit.val ∧
          pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
          pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
          pk.body = body) := by
      intro cfg6
      have hspec6 := Ipv6Write.ipv6_header_write cfg6 out5 outg
      rw [hw6_ok, WP.spec_ok] at hspec6
      obtain ⟨_, _, _, _, _, hv, htc, _, _, _, _, hsrc_w, hdst_w, henc_fn⟩ := hspec6
      have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
      obtain ⟨pk, henc_pk, hptc, hpfl, _, _, hphl, hpsrc, hpdst, hpexts, hptail, hpbody⟩ :=
        henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
          (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
          (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
      refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
        BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
        BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
        hpexts, by rw [hicmp58] at hptail; exact hptail,
        by rw [hpbody]; change (wire out5.val).drop 40 = body; rw [← wire_drop, hout5_drop40]⟩
    obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, _, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
    have hnh58_f : v6NextHeader (wire out6.val) = nhIcmpv6 := by
      have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
      rw [hw6_ok, WP.spec_ok] at hspec6
      simpa [wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using hspec6.2.2.2.2.2.2.2.2.2.1
    have henc_all : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk (wire out6.val) := by
      intro cfg6
      obtain ⟨_, _, _, _, pk', henc', _⟩ := hhdr_gen cfg6
      have hwalk_eq : ipv6Walk cfg6 (wire out6.val) = ipv6Walk Ipv6Walk.C (wire out6.val) := by
        unfold ipv6Walk
        have hnot0 : v6NextHeader (wire out6.val) ≠ nhHopByHop := by rw [hnh58_f]; decide
        simp only [hnot0, false_and, and_false, ↓reduceIte]
        conv_lhs => rw [walkChain.eq_def]
        conv_rhs => rw [walkChain.eq_def]
        simp [hnh58_f, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
      have hmeq : ipv6Meaning cfg6 (wire out6.val) = ipv6Meaning Ipv6Walk.C (wire out6.val) := by
        unfold ipv6Meaning; rw [hwalk_eq]
      have hpk_eq : pk' = pk := Option.some.inj (henc'.2.2.1.symm.trans (hmeq.trans henc_c.2.2.1))
      subst hpk_eq; exact henc'
    have htc0 : trafficClass6 (wire out6.val) = 0 := by
      unfold trafficClass6; unfold v6TrafficClass be16 at htc_f
      have hbe : beNat (wire out6.val) 0 2 = byteAt (wire out6.val) 0 * 256 + byteAt (wire out6.val) 1 := by simp [beNat, List.range_succ]
      rw [hbe] at htc_f
      have h0 : byteAt (wire out6.val) 0 < 256 := by unfold byteAt; cases (wire out6.val)[0]? with | none => simp | some x => simpa using x.toNat_lt
      have h1 : byteAt (wire out6.val) 1 < 256 := by unfold byteAt; cases (wire out6.val)[1]? with | none => simp | some x => simpa using x.toNat_lt
      omega
    exact ⟨wire out6.val, pk, 40, by rw [wire_length]; show 48 + pay.length ≤ out6.length; omega,
      hv6_f, hsrc_f, hdst_f, htc0, henc_all, h1, h2, h3, h4, h5, h7, by rw [hbody]; exact hx_enc⟩
  · -- Jumbogram Echo Reply (`65535 < 8 + pay.length`, `16 + pay.length < 2^32`):
    -- 40-byte fixed header (`payload_len = 0, next_header = 0`) + 8-byte HBH Jumbo Payload option + `body`:
    let L : Nat := 16 + pay.length
    have hL_gt : 65535 < L := by omega
    have hL_lt : L < 2 ^ 32 := hpay_32
    let hbh : Bytes := [58, 0, 194, 4] ++ natBytes 4 L
    let hdr8 : Bytes := [0x60, 0, 0, 0, 0, 0, 0, UInt8.ofBitVec hop_limit.bv]
    let hdr40 : Bytes := hdr8 ++ natBytes 16 from_.val ++ natBytes 16 to_.val
    let out : Bytes := hdr40 ++ hbh ++ body
    have hhbh_len : hbh.length = 8 := by simp [hbh, natBytes_length]
    have hhdr8_len : hdr8.length = 8 := rfl
    have hhdr_len : hdr40.length = 40 := by simp [hdr40, hhdr8_len, natBytes_length]
    have hout_len : out.length = 40 + L := by simp [out, hhdr_len, hhbh_len, hbody_len, L]; omega
    have hb_at : ∀ i (hi : i < 8), byteAt out i = (hdr8[i]'(by rw [hhdr8_len]; exact hi)).toNat := by
      intro i hi
      have h1 : out = hdr8 ++ (natBytes 16 from_.val ++ natBytes 16 to_.val ++ hbh ++ body) := by
        simp [out, hdr40, List.append_assoc]
      rw [h1]; unfold byteAt
      rw [List.getElem?_append_left (by rw [hhdr8_len]; exact hi), List.getElem?_eq_getElem (by rw [hhdr8_len]; exact hi)]
      rfl
    have hv6_o : v6Version out = 6 := by unfold v6Version; rw [hb_at 0 (by omega)]; simp [hdr8]
    have htc_o : v6TrafficClass out = 0 := by
      unfold v6TrafficClass be16 beNat; simp [List.range_succ, hb_at 0 (by omega), hb_at 1 (by omega), hdr8]
    have htc6_o : trafficClass6 out = 0 := by
      unfold trafficClass6; rw [hb_at 0 (by omega), hb_at 1 (by omega)]; simp [hdr8]
    have hfl_o : v6FlowLabel out = 0 := by
      unfold v6FlowLabel be32 beNat; simp [List.range_succ, hb_at 0 (by omega), hb_at 1 (by omega), hb_at 2 (by omega), hb_at 3 (by omega), hdr8]
    have hpl_o : v6PayloadLength out = 0 := by
      unfold v6PayloadLength be16 beNat; simp [List.range_succ, hb_at 4 (by omega), hb_at 5 (by omega), hdr8]
    have hnh_o : v6NextHeader out = 0 := by unfold v6NextHeader; rw [hb_at 6 (by omega)]; simp [hdr8]
    have hhl_o : v6HopLimit out = hop_limit.val := by
      unfold v6HopLimit; rw [hb_at 7 (by omega)]; simp [hdr8]
    have hsrc_o : v6Src out = from_.val := by
      unfold v6Src
      have h1 : out = (hdr8 ++ natBytes 16 from_.val) ++ (natBytes 16 to_.val ++ hbh ++ body) := by
        simp [out, hdr40, List.append_assoc]
      rw [h1, beNat_append_left _ _ 8 16 (by simp [hhdr8_len, natBytes_length]),
        beNat_append_right _ _ 8 16 (by rw [hhdr8_len]), hhdr8_len, Nat.sub_self, beNat_natBytes]
      exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] using u128_lt from_)
    have hdst_o : v6Dst out = to_.val := by
      unfold v6Dst
      have h1 : out = hdr40 ++ (hbh ++ body) := by simp [out, List.append_assoc]
      have h24 : (hdr8 ++ natBytes 16 from_.val).length = 24 := by simp [hhdr8_len, natBytes_length]
      rw [h1, beNat_append_left _ _ 24 16 (by rw [hhdr_len]),
        show hdr40 = (hdr8 ++ natBytes 16 from_.val) ++ natBytes 16 to_.val from rfl,
        beNat_append_right _ _ 24 16 (by rw [h24]), h24, Nat.sub_self, beNat_natBytes]
      exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] using u128_lt to_)
    have hout_drop40 : out.drop 40 = hbh ++ body := by
      rw [show out = hdr40 ++ (hbh ++ body) by simp [out, List.append_assoc],
        List.drop_append, List.drop_eq_nil_of_le (by rw [hhdr_len]), List.nil_append, hhdr_len, Nat.sub_self, List.drop_zero]
    have hb40 : byteAt out 40 = 58 := by
      have : byteAt out 40 = byteAt (out.drop 40) 0 := by unfold byteAt; simp [List.getElem?_drop]
      rw [this, hout_drop40]; rfl
    have hb41 : byteAt out 41 = 0 := by
      have : byteAt out 41 = byteAt (out.drop 40) 1 := by unfold byteAt; simp [List.getElem?_drop]
      rw [this, hout_drop40]; rfl
    have hslice42 : slice out 42 6 = [194, 4] ++ natBytes 4 L := by
      unfold slice
      rw [show out.drop 42 = (out.drop 40).drop 2 by rw [List.drop_drop], hout_drop40]
      rw [show (hbh ++ body).drop 2 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body) from rfl]
      rw [show (([194, 4] : Bytes) ++ (natBytes 4 L ++ body)).take 6 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body).take 4 from rfl]
      rw [List.take_left' (natBytes_length 4 L)]
    have hbeL : be32 (natBytes 4 L) 0 = L := by
      unfold be32; rw [beNat_natBytes]
      exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using hL_lt)
    have hjumbo_f : v6JumboField out = some (42, L) := by
      unfold v6JumboField
      rw [hnh_o, show (0 : Nat) = nhHopByHop from rfl, hb41, hout_len]
      simp only [Nat.mul_zero, Nat.add_zero, show ¬ (40 + L < 48) by omega, show 40 + L ≥ 48 by omega,
        show ¬ (0 : Nat) ≠ nhHopByHop by decide, or_self, true_and, ↓reduceIte, hslice42]
      rw [findJumboPayload.eq_def]; simp only [List.cons_append, List.nil_append,
        show (194 : UInt8).toNat = 194 from rfl, show (4 : UInt8).toNat = 4 from rfl, natBytes_length,
        show ¬ (194 : Nat) = 0 by decide, show ¬ (4 : Nat) > 4 by decide, ↓reduceIte, hbeL]
    have hvjumbo : v6ValidJumboField out = some (42, L) := by
      unfold v6ValidJumboField; rw [hjumbo_f]; simp [Option.filter, hL_gt]
    have hppl_o : v6PacketPayloadLength out = L := by
      unfold v6PacketPayloadLength; rw [hpl_o, hvjumbo]; simp
    have hv6pay_o : v6Payload out = hbh ++ body := by
      unfold v6Payload slice; rw [hout_drop40, hppl_o, List.take_of_length_le (by simp [hhbh_len, hbody_len, L]; omega)]
    have hwo_all : ∀ cfg6 : Ipv6Config,
        walkOptions cfg6 true 40 0 42 (194 :: 4 :: natBytes 4 L) =
          { options := [.jumboPayload (BitVec.ofNat 32 L)], soft := [], stop := none } := by
      intro cfg6
      rw [walkOptions.eq_def]; simp only [show (194 : UInt8).toNat = 194 from rfl,
        show (4 : UInt8).toNat = 4 from rfl, natBytes_length, show ¬ (194 : Nat) = 0 by decide,
        show ¬ (4 : Nat) > 4 by decide, show ¬ (194 : Nat) = 1 by decide, show ¬ (194 : Nat) = 5 by decide,
        false_and, not_true_eq_false, show ¬ (4 : Nat) ≠ 4 by decide, show ¬ (0 : Nat) ≠ 0 by decide,
        List.take_of_length_le (show (natBytes 4 L).length ≤ 4 by rw [natBytes_length]),
        List.drop_eq_nil_of_le (show (natBytes 4 L).length ≤ 4 by rw [natBytes_length]),
        hbeL, show ¬ L ≤ 65535 by omega, show ¬ (42 - 40) % 4 ≠ 2 by decide, ↓reduceIte]
      rw [walkOptions.eq_def]; simp [hbeL, show ¬ L ≤ 65535 by omega]
    have hwalk_all : ∀ cfg6 : Ipv6Config,
        ipv6Walk cfg6 out =
          { exts := [⟨40, .hopByHop [.jumboPayload (BitVec.ofNat 32 L)], nhIcmpv6⟩],
            soft := [], result := .ok (.upper nhIcmpv6 48) } := by
      intro cfg6
      unfold ipv6Walk
      rw [hpl_o, hnh_o, hvjumbo, hppl_o, hv6pay_o]
      simp only [Option.some_ne_none, and_false, ↓reduceIte]
      rw [walkChain.eq_def]
      have hbh_b0 : byteAt (hbh ++ body) 0 = 58 := rfl
      have hbh_b1 : byteAt (hbh ++ body) 1 = 0 := rfl
      have hbh_len_ge : 8 + 8 * byteAt (hbh ++ body) 1 ≤ (hbh ++ body).length := by
        rw [hbh_b1, List.length_append, hhbh_len]; omega
      have hbh_sl : slice (hbh ++ body) 2 6 = 194 :: 4 :: natBytes 4 L := by
        unfold slice
        rw [show (hbh ++ body).drop 2 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body) from rfl]
        rw [show (([194, 4] : Bytes) ++ (natBytes 4 L ++ body)).take 6 = ([194, 4] : Bytes) ++ (natBytes 4 L ++ body).take 4 from rfl]
        rw [List.take_left' (natBytes_length 4 L)]; rfl
      have hdrop8 : (hbh ++ body).drop (8 + 8 * byteAt (hbh ++ body) 1) = body := by
        rw [hbh_b1, show 8 + 8 * 0 = 8 from rfl, List.drop_append, List.drop_eq_nil_of_le (by rw [hhbh_len]),
          List.nil_append, hhbh_len, Nat.sub_self, List.drop_zero]
      simp only [show ¬ nhHopByHop = nhNoNext by decide, not_true_eq_false, and_false,
        Or.inl rfl, ↓reduceIte, show ¬ (hbh ++ body).length < 2 by rw [List.length_append, hhbh_len]; omega,
        v6_dif_t hbh_len_ge, show ¬ nhHopByHop = nhRouting by decide, hbh_b0, hbh_b1,
        show 8 + 8 * 0 - 2 = 6 from rfl, show 40 + (8 + 8 * 0) = 48 from rfl, hbh_sl, hwo_all cfg6, hdrop8, List.nil_append]
      rw [walkChain.eq_def]
      simp [hhbh_len, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, hwo_all cfg6]
    have hmean_all : ∀ cfg6 : Ipv6Config,
        ipv6Meaning cfg6 out = some
          { header :=
              { trafficClass := 0, flowLabel := 0, payloadLength := 0, nextHeader := 0,
                hopLimit := BitVec.ofNat 8 hop_limit.val, src := from_.bv, dst := to_.bv },
            exts := [⟨40, .hopByHop [.jumboPayload (BitVec.ofNat 32 L)], nhIcmpv6⟩],
            tail := .upper nhIcmpv6 48,
            body := body } := by
      intro cfg6
      unfold ipv6Meaning
      rw [hout_len, hppl_o, hv6_o, hwalk_all cfg6, htc_o, hfl_o, hpl_o, hnh_o, hhl_o, hsrc_o, hdst_o]
      have hsrc_bv : BitVec.ofNat 128 from_.val = from_.bv := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt _)])
      have hdst_bv : BitVec.ofNat 128 to_.val = to_.bv := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt _)])
      have hbody_sl : slice out 48 (40 + L - 48) = body := by
        unfold slice
        rw [show out.drop 48 = (out.drop 40).drop 8 by rw [List.drop_drop], hout_drop40,
          List.drop_append, List.drop_eq_nil_of_le (by rw [hhbh_len]), List.nil_append, hhbh_len,
          Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hbody_len]; omega)]
      simp only [show 40 + L ≥ 40 ∧ 40 + L ≥ 40 + L ∧ (6 : Nat) = 6 by omega, ↓reduceIte,
        Ipv6Tail.offset, Option.some.injEq, hsrc_bv, hdst_bv, hbody_sl]; rfl
    let pk : Ipv6Packet :=
      { header :=
          { trafficClass := 0, flowLabel := 0, payloadLength := 0, nextHeader := 0,
            hopLimit := BitVec.ofNat 8 hop_limit.val, src := from_.bv, dst := to_.bv },
        exts := [⟨40, .hopByHop [.jumboPayload (BitVec.ofNat 32 L)], nhIcmpv6⟩],
        tail := .upper nhIcmpv6 48,
        body := body }
    have hchf : chainHasFragment (v6NextHeader out) (v6Payload out) = false := by
      rw [hnh_o, hv6pay_o, chainHasFragment.eq_def]
      have hbh_b1 : byteAt (hbh ++ body) 1 = 0 := rfl
      have hbh_b0 : byteAt (hbh ++ body) 0 = 58 := rfl
      have hdrop8 : (hbh ++ body).drop 8 = body := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hhbh_len]), List.nil_append,
          hhbh_len, Nat.sub_self, List.drop_zero]
      simp only [show ¬ (0 : Nat) = nhFragment by decide, Or.inl rfl,
        show ¬ (hbh ++ body).length < 2 by rw [List.length_append, hhbh_len]; omega,
        hbh_b1, extSize, show 8 + 8 * 0 = 8 from rfl,
        show ¬ (8 : Nat) > (hbh ++ body).length by rw [List.length_append, hhbh_len]; omega,
        ↓reduceIte, hbh_b0, hdrop8]
      rw [chainHasFragment.eq_def]
      simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth]
    have henc_all : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out := by
      intro cfg6
      refine ⟨?_, by rw [hout_len, hppl_o], hmean_all cfg6, fun _ => hchf, ?_, ?_, ?_, ?_, ?_⟩
      · intro err herr
        cases err with
        | truncated => unfold Ipv6HasError at herr; rw [hout_len, hppl_o] at herr; omega
        | badVersion => unfold Ipv6HasError at herr; rw [hv6_o] at herr; exact herr.2 rfl
        | _ =>
          obtain ⟨_, _, hrest⟩ := herr
          rcases hrest with hearly | ⟨_, hwe⟩
          · unfold v6EarlyHbhError at hearly
            rw [hpl_o, hnh_o, hb41, hout_len] at hearly
            simp only [Nat.mul_zero, Nat.add_zero, nhHopByHop,
              show 40 + L ≥ 48 by omega, and_self, ↓reduceIte, hslice42] at hearly
            rw [show ([194, 4] : Bytes) ++ natBytes 4 L = 194 :: 4 :: natBytes 4 L from rfl, hwo_all cfg6] at hearly
            cases hearly
          · rw [hwalk_all cfg6] at hwe; rcases hwe with h | ⟨_, h, _⟩ <;> simp at h
      · intro off ht; simp [pk] at ht; exact absurd ht.1 (by decide)
      · intro e he; simp [pk] at he; subst he; simp
      · intro off ht; simp [pk] at ht
      · intro off ht; simp [pk] at ht
      · intro e he o m i hfr; simp [pk] at he; subst he; cases hfr
    exact ⟨out, pk, 48, by rw [hout_len]; omega, hv6_o, hsrc_o, hdst_o, htc6_o, henc_all,
      rfl, rfl, by simp [pk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt hop_limit)], rfl, rfl, rfl, hx_enc⟩

/-! ## `v6.echo` and `v6.echo_whole` (100% unconditional) -/

theorem v6_echo_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h40 : 40 ≤ p.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hmd_f : multicast6 (natBytes 16 h.destination.val) = false)
    (hno_err : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) e)
    (hmean : icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
      some (.echoRequest 0 (BitVec.ofNat 16 req.identifier.val) (BitVec.ofNat 16 req.sequence.val)
        ((slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 8)))
    (hadFrag : Bool) :
    ∃ h', v6.echo mem s.host h at_ req p = ok h' ∧
      HostSameCore s.host h' ∧ h'.limit = s.host.limit ∧
      ((∃ act owe,
          Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val act owe q.sent6Frag q.paths hadFrag ∧
          ((owe = [] ∧ ∀ pr msg, act ≠ .toUpperLayer pr msg) ∨ ∃ f, owe = [f] ∧ act = .reply f.bytes) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }) ∨
       (IpInv mem c e4 e6 g4 g6 { s with host := h' } q ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
    rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
  have hdst_nm : v6IsMulticast dst6.toNat = false := by rw [← hdst_mc_iff]; exact hmd_f
  have hown_dst : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast h.destination.bv := by
    have hd := haddr.2.1
    rw [destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, hmd_f] at hd
    simp only [Bool.false_and, Bool.or_false] at hd
    show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 h.destination.bv.toNat) = true
    exact hd
  have he6_ne : e6 ≠ [] := by
    intro hnil
    have : (hostOf c e4 e6 g4 g6).own6 (natBytes 16 h.destination.bv.toNat) = true := hown_dst
    rw [hostOf_own6, hnil] at this; cases this
  have hnd_f : icmp6NdNoFragmentType (icmpType m) = false := by
    have ht128 : icmpType m = 128 := by
      have hm' := hmean; unfold icmp6Meaning at hm'
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hm'; cases hm'
      rw [v6_if_f htr] at hm'
      by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
      rw [v6_if_f h1] at hm'
      by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
      rw [v6_if_f h2] at hm'
      by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
      rw [v6_if_f h3] at hm'
      by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
      rw [v6_if_f h4] at hm'
      by_cases h128 : icmpType m = 128; · exact h128
      rw [v6_if_f h128] at hm'
      by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hm'; cases hm'
      rw [v6_if_f h129] at hm'
      by_cases hlt : icmpType m < 128
      · rw [v6_if_t hlt] at hm'; cases hm'
      · rw [v6_if_f hlt] at hm'; cases hm'
    rw [ht128]; decide
  by_cases hs01 : ((h.source = 0#u128) || (h.source = 1#u128)) = true
  · have hs_bad : src6.toNat = v6Unspecified ∨ src6.toNat = v6Loopback := by
      rw [← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hs01
      rcases hs01 with h0 | h1
      · exact Or.inl (by rw [h0]; rfl)
      · exact Or.inr (by rw [h1]; rfl)
    have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths hadFrag := by
      refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
        fun ⟨er, her⟩ => absurd her (hno_err er)⟩
      unfold Icmp6AllowedAction Icmp6MessageAction
      simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
        Bool.false_eq_true, and_false, ↓reduceIte]
      refine ⟨hmean, Or.inr ⟨trivial, ?_⟩⟩
      rcases hs_bad with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, h1⟩)))
    refine ⟨s.host, by unfold v6.echo; rw [v6_if_t hs01], hostSameCore_refl s.host, rfl,
      Or.inl ⟨.discard, [], hans, Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, by simpa using hinv⟩⟩
  · have hs01_f : ((h.source = 0#u128) || (h.source = 1#u128)) = false := Bool.eq_false_iff.mpr hs01
    have hsrc_nz : h.source ≠ 0#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    have hsrc_nl : h.source ≠ 1#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    have hm8 : 8 ≤ m.length := by
      have hmean' := hmean; unfold icmp6Meaning at hmean'
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hmean'; cases hmean'
      have h128 : icmpType m = 128 := by
        rw [v6_if_f htr] at hmean'
        by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hmean'; cases hmean'
        rw [v6_if_f h1] at hmean'
        by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hmean'; cases hmean'
        rw [v6_if_f h2] at hmean'
        by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hmean'; cases hmean'
        rw [v6_if_f h3] at hmean'
        by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hmean'; cases hmean'
        rw [v6_if_f h4] at hmean'
        by_cases h128 : icmpType m = 128; · exact h128
        rw [v6_if_f h128] at hmean'
        by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hmean'; cases hmean'
        rw [v6_if_f h129] at hmean'
        by_cases hlt : icmpType m < 128
        · rw [v6_if_t hlt] at hmean'; cases hmean'
        · rw [v6_if_f hlt] at hmean'; cases hmean'
      rw [h128] at htr; simp [icmp6IsKnown] at htr; omega
    have hm_len : m.length = h.end.val - at_.val := by
      have hpl : p.val.length = p.length := rfl
      simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
    have hadd8 : at_.val + 8 ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
    obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
    have hat8_val : at8.val = at_.val + 8 := hat8v
    obtain ⟨data, hdata_ok, hdata_v, hdata_l⟩ :=
      ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } p
        (by change at8.val ≤ h.end.val; omega) hend_le)
    dsimp only at hdata_v hdata_l
    have hdata_w : wire data.val = m.drop 8 := by
      rw [hdata_v, hat8_val]
      simp only [m, slice, List.slice, ← hlim]
      unfold wire
      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
      congr 1
    have hdata_len : data.length = (m.drop 8).length := by rw [← hdata_w, wire_length]
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    have hemp_v : emp.val = [] := rfl
    -- The reply's path: from this node's address to the requester (RFC 4443 4.2, RFC 8201 5.4).
    obtain ⟨r6, hr6, hr6v⟩ := payload_max6_spec mem c e4 e6 g4 g6 s q hinv h.source
      (natBytes 16 h.destination.val) 0
    let room : Usize := core.num.Usize.saturating_sub (UScalar.cast .Usize r6) 8#usize
    have hr6_usz : (UScalar.cast .Usize r6 : Usize).val = r6.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by
        have := r6.hmax
        have : 2 ^ UScalarTy.U32.numBits ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
          (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
        omega)
    have hroom_v : room.val = r6.val - 8 := by
      simp only [room]; rw [CodecMeaning.usize_sat_sub_val, hr6_usz]; rfl
    have hr6_lo : 536 ≤ r6.val := by
      have hb := (sendLimit6_bounds (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) hinv.paths
        (k := ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩) rfl).1
      have := (hostOf_mtu4_ge_576 hinv.cfgOk).1
      omega
    have hroom_le : room.val + 48 ≤ c.mtu.val := by
      have := Nat.min_le_left c.mtu.val
        (q.paths.sendLimit (hostOf c e4 e6 g4 g6) ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩)
      have := (hostOf_mtu4_ge_576 hinv.cfgOk).1
      omega
    obtain ⟨h', owe, hsend_ok, hcore', hlim_eq, howes', hcnt', hsz', hpost⟩ :=
      v6_send_spec_3 mem c e4 e6 g4 g6 s.host q hinv.memLaws hinv.cfgEq hinv.cfgOk he6_ne
        hinv.addr6 hinv.defaults.2.2 hinv.owed hinv.icmpSize.1 hinv.icmpCountHalf
        h.source h.destination (.V6EchoReply req)
        (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) data emp emp room hroom_le
        (by simp [hemp_v])
    have hecho_ok : v6.echo mem s.host h at_ req p = ok h' := by
      unfold v6.echo
      rw [v6_if_f hs01]
      exact v6_step_bind hat8 (v6_step_bind hdata_ok (v6_step_bind hr6 (v6_step_bind (show lift _ = ok _ from rfl)
        (v6_step_bind (show lift _ = ok room from rfl) (v6_step_bind (show lift _ = ok _ from rfl)
          (v6_step_bind (show lift _ = ok _ from rfl) hsend_ok))))))
    -- The reply limit `Answer6` uses: the least of the link MTU and the reply path's PMTU.
    have hreply_lim : ∀ out : Bytes, 40 ≤ out.length → v6Src out = h.destination.val →
        v6Dst out = h.source.val → trafficClass6 out = 0 →
        min (hostOf c e4 e6 g4 g6).mtu6 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 out)) =
          r6.val + 40 := by
      intro out h40o hso hdo htco
      have hkey : Whole.key6 out = ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩ := by
        unfold Whole.key6; rw [source6_eq out h40o, destination6_eq out h40o, hso, hdo, htco]
      rw [hkey, hostOf_mtu6, hr6v]
    have hsrc_nm : v6IsMulticast src6.toNat = false := by
      have hns := haddr.2.2.1
      rw [source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc,
        multicast6_natBytes _ (u128_lt _)] at hns
      rw [← hsrc_bv]; exact hns
    have hdst_nl : h.destination.val ≠ 1 := by
      obtain ⟨hdnl, _, _⟩ := addressed6_dst_props c e4 e6 g4 g6 hinv.cfgOk (wire p.val) (by simpa [wire_length] using h40) haddr
      rw [hdst]; exact hdnl
    have hdst_v_nm : v6IsMulticast (v6Dst (wire p.val)) = false := by
      rw [← hdst]; rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl] at hdst_nm; exact hdst_nm
    have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
    have hmk_reply_for : ∀ (out_b : Bytes) (pk : Ipv6Packet) (off : Nat),
        v6Src out_b = h.destination.val → v6Dst out_b = h.source.val →
        Ipv6Encodes (protocolConfig6 (hostOf c e4 e6 g4 g6)) pk out_b →
        pk.header.src = h.destination.bv → pk.header.dst = h.source.bv →
        pk.tail = .upper nhIcmpv6 off →
        Icmp6Encodes h.destination.bv h.source.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) pk.body →
        Icmp6EchoReplyFor (protocolConfig6 (hostOf c e4 e6 g4 g6))
          (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m out_b false := by
      intro out_b pk off hfs hfd henc hps hpd hpt hbi
      have hmay : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
        unfold Ipv6NodeMaySend; dsimp only; rw [hps, hpd]
        refine ⟨Or.inl hown_dst, by rw [← hdst] at hdst_v_nm; exact hdst_v_nm,
          (by intro e; exact hsrc_nz (UScalar.eq_of_val_eq e)),
          (by rintro ⟨hm, _⟩; rw [hsrc_bv] at hm; rw [hsrc_nm] at hm; cases hm),
          fun _ => ⟨hdst_nl, fun e => hsrc_nl (UScalar.eq_of_val_eq e)⟩⟩
      refine ⟨by rw [← hsrc_bv]; exact fun e => hsrc_nz (UScalar.eq_of_val_eq e),
        hsrc_nm, fun _ => by rw [← hsrc_bv]; exact fun e => hsrc_nl (UScalar.eq_of_val_eq e),
        0, req.identifier.bv, req.sequence.bv, m.drop 8,
        by simpa [hbv16] using hmean, ?_, ?_, ?_, ?_⟩
      · refine ⟨pk, off, henc, hmay, hpt, ?_⟩
        have hs_eq : BitVec.ofNat 128 (v6Src out_b) = h.destination.bv :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hfs, Nat.mod_eq_of_lt (u128_lt _)]; rfl)
        rw [hs_eq, ← hsrc_bv, ← hdata_w]; exact hbi
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfd, ← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl, Nat.mod_eq_of_lt (u128_lt _)]
      · rintro (hmc | hany)
        · rw [hdst_nm] at hmc; cases hmc
        · simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf] at hany
      · intro _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfs, ← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, Nat.mod_eq_of_lt (u128_lt _)]
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by
      rw [hlim_eq, hcore'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hinv.limitNow
    cases owe with
    | none =>
      have hemp_l : emp.length = 0 := rfl
      rw [hemp_l, Nat.add_zero, Nat.add_zero] at hpost
      have hpay_u : 8 + data.length ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
      have hpay_32 : 16 + data.length < 2 ^ 32 := by
        have h32 : U32.max < 2 ^ 32 := by simp [U32.max, U32.numBits]
        omega
      rcases hpost with hgt1232 | hnh_n | hfull
      · -- the reply does not fit its path (`room < data.length`): build pure witness `out_w`, longer than the path allows
        obtain ⟨out_w, pk_w, off_w, hlen_w, _, hsrc_w, hdst_w, htc_w, henc_w, _, _, _, hps_w, hpd_w, hpt_w, hi_w⟩ :=
          v6_build_echo_reply_witness c.hop_limit h.source h.destination req data hpay_u hpay_32
        have hrf := hmk_reply_for out_w pk_w off_w hsrc_w hdst_w (henc_w _) hps_w hpd_w hpt_w hi_w
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          · unfold Icmp6AllowedAction Icmp6MessageAction
            simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
              Bool.false_eq_true, and_false, ↓reduceIte]
            exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
          · rw [hreply_lim out_w (by omega) hsrc_w hdst_w htc_w]; omega
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl rfl (by simpa using howes') hcnt' hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inl ⟨.reply out_w, [], hans, Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, by simpa using hinv'⟩⟩
      · -- `hop6Of = none`: build pure witness `out_w` and show `¬ ∃ hop, FirstHop ... (key6 out_w) hop`!
        obtain ⟨out_w, pk_w, off_w, hlen_w, _, hsrc_w, hdst_w, htc_w, henc_w, _, _, _, hps_w, hpd_w, hpt_w, hi_w⟩ :=
          v6_build_echo_reply_witness c.hop_limit h.source h.destination req data hpay_u hpay_32
        have hrf := hmk_reply_for out_w pk_w off_w hsrc_w hdst_w (henc_w _) hps_w hpd_w hpt_w hi_w
        have hnfh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (Whole.key6 out_w) hop := by
          have hkey_w : Whole.key6 out_w = ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩ := by
            unfold Whole.key6; rw [source6_eq out_w (by omega), destination6_eq out_w (by omega), hsrc_w, hdst_w, htc_w]
          rw [hkey_w]
          have hfh := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths (natBytes 16 h.destination.val) h.source 0
          rw [hnh_n] at hfh; exact hfh
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inl hnfh⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl rfl (by simpa using howes') hcnt' hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inl ⟨.reply out_w, [], hans, Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, by simpa using hinv'⟩⟩
      · -- `s.host.icmp` full: `IpInv` is preserved with unchanged `q`!
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl rfl (by simpa using howes') hcnt' hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inr ⟨hinv', hfull⟩⟩
    | some f =>
      obtain ⟨hflen48, hflen1280, hftos, hfsrc_f, hfdst_f, hftc_f, howed_f,
        pk, henc_all, _, _, _, hpsrc, hpdst, _, hptail, hi_enc⟩ := hpost
      have hrf := hmk_reply_for f.bytes pk 40 hfsrc_f hfdst_f (henc_all _) hpsrc hpdst hptail hi_enc
      have hcar : Carries6Reply (hostOf c e4 e6 g4 g6)
          (min (hostOf c e4 e6 g4 g6).mtu6 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes)))
          f.bytes [f] none := by
        left
        refine ⟨rfl, f, rfl, rfl, ?_, by rw [hftos, hftc_f]⟩
        rw [hreply_lim f.bytes (by omega) hfsrc_f hfdst_f hftc_f]; omega
      have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.reply f.bytes) [f] q.sent6Frag q.paths hadFrag := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
          ⟨Or.inl ⟨none, hcar, by simp, (fun h => by cases h)⟩, rfl⟩⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
          Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨hmean, Or.inl ⟨f.bytes, rfl, hrf⟩⟩
      let q' : Whole.State := { q with owed := q.owed ++ [f] }
      have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl rfl (by simpa [q'] using howes') hcnt' hsz'
        (fun g hg => by
          rw [hostSameCore_redirOf hcore']
          simp only [q', List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hinv.owedOk g hg
          · exact howed_f) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
      exact ⟨h', hecho_ok, hcore', hlim_eq, Or.inl ⟨.reply f.bytes, [f], hans, Or.inr ⟨f, rfl, rfl⟩, hinv'⟩⟩

/-! ## `v6.echo_whole` (used by `v6.reassembled` on completed ICMPv6 datagrams) -/

theorem icmp6Meaning_ne_none_of_no_error (src dst : BitVec 128) (m : Bytes)
    (hno : ∀ e, ¬ Icmp6HasError src dst m e) : icmp6Meaning m ≠ none := by
  intro hn
  have htr : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hno .truncated
  unfold icmp6Meaning at hn
  rw [v6_if_f htr] at hn
  by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hn; cases hn
  rw [v6_if_f h1] at hn
  by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hn; cases hn
  rw [v6_if_f h2] at hn
  by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hn; cases hn
  rw [v6_if_f h3] at hn
  by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hn; cases hn
  rw [v6_if_f h4] at hn
  by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hn; cases hn
  rw [v6_if_f h128] at hn
  by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hn; cases hn
  rw [v6_if_f h129] at hn
  by_cases hlt : icmpType m < 128
  · rw [v6_if_t hlt] at hn; cases hn
  · rw [v6_if_f hlt] at hn; cases hn

theorem v6_echo_whole_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ h', v6.echo_whole mem s.host h at_ d = ok h' ∧
      HostSameCore s.host h' ∧ h'.limit = s.host.limit ∧
      ((∃ act owe,
          Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val act owe q.sent6Frag q.paths true ∧
          (match act with
           | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
           | _ => True) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }) ∨
       (s.host.icmp.len.val = s.host.icmp.count.val ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q)) := by
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let dst6 := addr6 (destination6 (wire d.val))
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire d.val)) from rfl,
      destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ d h40 hle hend_le hsrc hdst hlim
  have hdisp : v6.echo_whole mem s.host h at_ d =
      match om with
      | some (.V6EchoRequest req) =>
        do let b ← v6.multicast h.destination
           if b then ok s.host else v6.echo mem s.host h at_ req d
      | _ => ok s.host := by
    conv_lhs => unfold v6.echo_whole; rw [hom_ok, bind_ok]
    cases om with | none => rfl | some m0 => cases m0 <;> rfl
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire d.val) at_.val .discard [] q.sent6Frag q.paths true :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
  | some msg =>
    obtain ⟨hno_err, _, hmean⟩ := hom_spec
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq; apply hnd_lt128; unfold icmp6Meaning at hx
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hx; cases hx
      rw [v6_if_f htr] at hx
      by_cases ht1 : icmpType m = 1; · omega
      by_cases ht2 : icmpType m = 2; · omega
      by_cases ht3 : icmpType m = 3; · omega
      by_cases ht4 : icmpType m = 4; · omega
      by_cases ht128 : icmpType m = 128
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      by_cases ht129 : icmpType m = 129
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
      by_cases hlt : icmpType m < 128
      · exact hlt
      · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
    have herr_close : ∀ (x : Icmp6Message),
        icmp6Meaning m = some x →
        (∀ m0 q0, x = .packetTooBig m0 q0 → ipv6MinMtu ≤ m0.toNat) →
        (∀ act, (match invokingProtocol (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) (addr6 (source6 (wire d.val))) dst6 m x act false true) →
        v6.echo_whole mem s.host h at_ d = ok s.host →
        ∃ h', v6.echo_whole mem s.host h at_ d = ok h' ∧
          HostSameCore s.host h' ∧ h'.limit = s.host.limit ∧
          ((∃ act owe,
              Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
                (wire d.val) at_.val act owe q.sent6Frag q.paths true ∧
              (match act with
               | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
               | _ => True) ∧
              IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }) ∨
           (s.host.icmp.len.val = s.host.icmp.count.val ∧
              IpInv mem c e4 e6 g4 g6 { s with host := h' } q)) := by
      intro x hx hptb_ge hact hok
      have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true := by
        rcases hrec_or_ptb with hrec | ⟨m0, q0, hm0, hlt0⟩
        · exact hrec
        · rw [hx, Option.some.injEq] at hm0; exact absurd hlt0 (Nat.not_lt.mpr (hptb_ge m0 q0 hm0))
      cases hinvp : invokingProtocol (m.drop 8) with
      | none =>
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true :=
          ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [hinvp]), rfl, rfl, rfl⟩,
           fun ⟨e, he⟩ => absurd he (hno_err e)⟩
        exact ⟨s.host, hok, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
      | some pr =>
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [hinvp]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x with
          | packetTooBig _ _ => exact ⟨rfl, rfl, by unfold TooBigReceived6; simp [hostOf, RfcFormIpReading.ipHostOf]⟩
          | _ => exact ⟨rfl, rfl, rfl⟩
        exact ⟨s.host, hok, hostSameCore_refl s.host, rfl, Or.inl ⟨.toUpperLayer pr x, [], hans, hrec, by simpa using hinv⟩⟩
    cases msg with
    | V6EchoRequest req =>
      dsimp only at hmean hdisp
      obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
      by_cases hmd : multicast6 (natBytes 16 h.destination.val) = true
      · have hnd128 : icmp6NdNoFragmentType (icmpType m) = false := by
          have ht128 : icmpType m = 128 := by
            have hm' := hmean; unfold icmp6Meaning at hm'
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [v6_if_t htr] at hm'; cases hm'
            rw [v6_if_f htr] at hm'
            by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
            rw [v6_if_f h1] at hm'
            by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
            rw [v6_if_f h2] at hm'
            by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
            rw [v6_if_f h3] at hm'
            by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
            rw [v6_if_f h4] at hm'
            by_cases h128 : icmpType m = 128; · exact h128
            rw [v6_if_f h128] at hm'
            by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hm'; cases hm'
            rw [v6_if_f h129] at hm'
            by_cases hlt : icmpType m < 128
            · rw [v6_if_t hlt] at hm'; cases hm'
            · rw [v6_if_f hlt] at hm'; cases hm'
          rw [ht128]; decide
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd128,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
        exact ⟨s.host, by rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_t hmd]),
          hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        obtain ⟨h', hecho_ok, hcore', hlim', hres⟩ :=
          v6_echo_spec mem c e4 e6 g4 g6 s q now hinv h at_ req d h40 h40_at hle hend_le hend32
            hlim hsrc hdst haddr hmd_f hno_err hmean true
        have hew_ok : v6.echo_whole mem s.host h at_ d = ok h' := by
          rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_f hmd]; exact hecho_ok)
        rcases hres with ⟨act, owe, hans, hshape, hinv'⟩ | ⟨hinv', hfull⟩
        · rcases hshape with ⟨_, hnu⟩ | ⟨_, _, rfl⟩
          · refine ⟨h', hew_ok, hcore', hlim', Or.inl ⟨act, owe, hans, ?_, hinv'⟩⟩
            cases act with
            | toUpperLayer pr0 x0 => exact absurd rfl (hnu pr0 x0)
            | _ => trivial
          · exact ⟨h', hew_ok, hcore', hlim', Or.inl ⟨_, owe, hans, trivial, hinv'⟩⟩
        · exact ⟨h', hew_ok, hcore', hlim', Or.inr ⟨hfull, hinv'⟩⟩
    | V6DestinationUnreachable code =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      by_cases hlt1280 : mtu.val < 1280
      · have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt1280
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hlt_bv, hmean]
        exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
      · have hge_bv : ipv6MinMtu ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; unfold ipv6MinMtu; omega
        exact herr_close _ hmean (fun _ _ hc => by injection hc with hm _; rw [← hm]; exact hge_bv) (fun act ha => by
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
            simp only [Bool.false_eq_true, or_false]; exact Nat.not_lt.mpr hge_bv
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
          rw [v6_if_f hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6EchoReply e =>
      dsimp only at hmean hdisp
      have hnd129 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht129 : icmpType m = 129 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
          · rw [v6_if_t htr] at hm'; cases hm'
          rw [v6_if_f htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
          rw [v6_if_f h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
          rw [v6_if_f h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
          rw [v6_if_f h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
          rw [v6_if_f h4] at hm'
          by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hm'; cases hm'
          rw [v6_if_f h128] at hm'
          by_cases h129 : icmpType m = 129; · exact h129
          rw [v6_if_f h129] at hm'
          by_cases hlt : icmpType m < 128
          · rw [v6_if_t hlt] at hm'; cases hm'
          · rw [v6_if_f hlt] at hm'; cases hm'
        rw [ht129]; decide
      have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire d.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths true := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨_, [], hans, trivial, by simpa using hinv⟩⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hkv : k.val < 128
      · rw [v6_if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
            Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
          rw [show (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
          exact ha) hdisp
      · rw [v6_if_f hkv] at hmean
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
        exact ⟨s.host, hdisp, hostSameCore_refl s.host, rfl, Or.inl ⟨.discard, [], hans, trivial, by simpa using hinv⟩⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error _ _ m hno_err)

/-! ## `v6.icmp` (100% unconditional when `s.host.icmp.len < s.host.icmp.count`) -/

private theorem v6_icmp_dispatch {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (fragments : Bool) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (om : Option fictionet_proto_ip.icmp.Message)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (hom : v6.message_of h at_ p = ok om) :
    v6.icmp mem host now fragments p =
      match om with
      | none => ok (.Done, host)
      | some (.V6DestinationUnreachable _) | some (.V6TimeExceeded _) | some (.V6ParameterProblem _ _) =>
        do let o1 ← v6.quoted h at_ fragments p
           match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
      | some (.V6PacketTooBig mtu) =>
        do let i ← lift (UScalar.cast .Usize mtu)
           if i < v6.MTU_MIN then ok (.Done, host)
           else do let o1 ← v6.quoted h at_ fragments p
                   let host1 ← v6.too_big mem host now mtu p at_ h.end
                   match o1 with | none => ok (.Done, host1) | some e => ok (.Up e, host1)
      | some (.V6EchoRequest req) =>
        do let b ← v6.multicast h.destination
           if b then ok (.Done, host)
           else do let host1 ← v6.echo mem host h at_ req p; ok (.Done, host1)
      | some (.V6EchoReply _) => ok (.Done, host)
      | some (.V6Unknown k _) =>
        if k < 128#u8 then
          do let o1 ← v6.quoted h at_ fragments p
             match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
        else ok (.Done, host)
      | some _ => ok (.Done, host) := by
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at htail
  subst htail
  unfold v6.icmp
  conv_lhs => rw [hdec, bind_ok]; dsimp only; rw [hom, bind_ok]
  cases om with
  | none => rfl
  | some msg =>
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6PacketTooBig mtu =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6EchoRequest _ => rfl
    | V6EchoReply _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | V6Unknown k c =>
      unfold v6.error_kind; dsimp only
      by_cases hk : k < 128#u8 <;> simp only [hk, decide_true, decide_false, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem icmp6Message_eq_of_meaning (m : Bytes) (x : Icmp6Message)
    (hx : icmp6Meaning m = some x) : icmp6Message m = x := by
  unfold icmp6Meaning at hx
  by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  · rw [v6_if_t htr] at hx; cases hx
  rw [v6_if_f htr] at hx
  unfold icmpType icmpCode at hx
  unfold icmp6Message
  by_cases h1 : byteAt m 0 = 1; · rw [v6_if_t h1] at hx; simp only [Option.some.injEq] at hx; rw [h1]; exact hx
  rw [v6_if_f h1] at hx
  by_cases h2 : byteAt m 0 = 2; · rw [v6_if_t h2] at hx; simp only [Option.some.injEq] at hx; rw [h2]; exact hx
  rw [v6_if_f h2] at hx
  by_cases h3 : byteAt m 0 = 3; · rw [v6_if_t h3] at hx; simp only [Option.some.injEq] at hx; rw [h3]; exact hx
  rw [v6_if_f h3] at hx
  by_cases h4 : byteAt m 0 = 4; · rw [v6_if_t h4] at hx; simp only [Option.some.injEq] at hx; rw [h4]; exact hx
  rw [v6_if_f h4] at hx
  by_cases h128 : byteAt m 0 = 128
  · rw [v6_if_t h128] at hx; simp only [Option.some.injEq] at hx; rw [h128]; exact hx
  rw [v6_if_f h128] at hx
  by_cases h129 : byteAt m 0 = 129
  · rw [v6_if_t h129] at hx; simp only [Option.some.injEq] at hx; rw [h129]; exact hx
  rw [v6_if_f h129] at hx
  dsimp only
  split
  · exact absurd (by assumption) h1
  · exact absurd (by assumption) h2
  · exact absurd (by assumption) h3
  · exact absurd (by assumption) h4
  · exact absurd (by assumption) h128
  · exact absurd (by assumption) h129
  · by_cases hlt : byteAt m 0 < 128
    · rw [v6_if_t hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_t hlt]; exact hx
    · rw [v6_if_f hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_f hlt]; exact hx

theorem v6_icmp_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hroom : s.host.icmp.len.val < s.host.icmp.count.val)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a h' out act owe q',
      v6.icmp mem s.host now false p = ok (a, h') ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q' ∧
      (match a with
       | .Done => out = .none
       | .Up u => ReadUp6 u (.upward out)
       | .Held | .Refused _ => False) ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
      HostSameCore s.host { h' with pmtu6 := s.host.pmtu6 } ∧ h'.limit = s.host.limit := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hacc_uniq : ∀ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos' → pos' = at_.val := by
    intro pos' hp'
    have h1 := hacc.2.2; have h2 := hp'.2.2
    rw [h1] at h2; injection h2 with _ hp; exact hp.symm
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ p h40 hle hend_le hsrc hdst hlim
  have hdisp := v6_icmp_dispatch mem s.host now false p h at_ om hdec htail hom_ok
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
      ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
    exact ⟨.Done, s.host, .none, .discard, [], q, hdisp, hstep, rfl, hinv, hostSameCore_refl s.host, rfl⟩
  | some msg =>
    obtain ⟨hno_err, hck, hmean⟩ := hom_spec
    have hquoted_branch : ∀ (x : Icmp6Message) (post : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb)),
        icmp6Meaning m = some x →
        errorQuote6 x = some (m.drop 8) →
        (∀ act, (match invokingProtocol (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m x act false (hasFragmentHeader6 (wire p.val))) →
        (∃ h1 paths1, post = ok h1 ∧ HostSameCore s.host { h1 with pmtu6 := s.host.pmtu6 } ∧
            h1.limit = s.host.limit ∧
            (match x with
             | .packetTooBig mtu' q0 =>
                 (invokingProtocol q0 = none → paths1 = q.paths) ∧
                 ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
                   TooBigReceived6 (hostOf c e4 e6 g4 g6) q.paths now.val (Whole.key6 q0) mtu'.toNat sent paths1
             | _ => paths1 = q.paths) ∧
            IpInv mem c e4 e6 g4 g6 { s with host := h1 } { q with paths := paths1 }) →
        v6.icmp mem s.host now false p =
          (do let o1 ← v6.quoted h at_ false p
              let h1 ← post
              match o1 with | none => ok (.Done, h1) | some e => ok (.Up e, h1)) →
        ∃ a h' out act owe q', v6.icmp mem s.host now false p = ok (a, h') ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q' ∧
          (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
          HostSameCore s.host { h' with pmtu6 := s.host.pmtu6 } ∧ h'.limit = s.host.limit := by
      intro x post hx hxq hact hpost hbody_eq
      have hmsg_eq : icmp6Message m = x := icmp6Message_eq_of_meaning m x hx
      obtain ⟨h1, paths1, hpost_ok, hcore1, hlim1, htb1, hinv1⟩ := hpost
      -- The PMTU records after the message: the same unless it is a Packet Too Big
      -- whose quote has an upper layer (RFC 8201 4).
      have hkeep1 : invokingProtocol (m.drop 8) = none → paths1 = q.paths := by
        intro hn
        cases x with
        | packetTooBig _ q0 =>
          have hq0 : q0 = m.drop 8 := by simpa [errorQuote6] using hxq
          subst hq0; exact htb1.1 hn
        | _ => exact htb1
      have hans_tb : ∀ pr, invokingProtocol (m.drop 8) = some pr →
          (match x with
           | .packetTooBig mtu' q0 =>
               TooBigReceived6 (hostOf c e4 e6 g4 g6) q.paths now.val (Whole.key6 q0) mtu'.toNat
                 (decide ((source6 q0, destination6 q0) ∈ q.sent6)) paths1
           | _ => paths1 = q.paths) := by
        intro pr hpr
        cases x with
        | packetTooBig _ q0 =>
          have hq0 : q0 = m.drop 8 := by simpa [errorQuote6] using hxq
          subst hq0; exact htb1.2 pr hpr _
        | _ => exact htb1
      obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ false p h40 hv6 h40_at hle hend_le hend32 hsrc hdst hlim
      rw [hou_ok, bind_ok, hpost_ok, bind_ok] at hbody_eq
      cases ou with
      | none =>
        rcases hou_spec with ⟨hinv_n, _⟩ | ⟨pr, up, hq40, hqv6, hcu0, hinv_s, hpr_in⟩
        · have hp1 := hkeep1 hinv_n
          have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val .discard [] q.sent6Frag paths1 :=
            ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [hinv_n]), rfl, rfl, hp1⟩,
             fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) { q with paths := paths1 } :=
            ⟨rfl, at_.val, paths1, q.sent6Frag, hacc, hans, by cases q; simp⟩
          exact ⟨.Done, h1, .none, .discard, [], { q with paths := paths1 }, hbody_eq, hstep, rfl, hinv1, hcore1,
            hlim1⟩
        · -- `invokingProtocol (m.drop 8) = some pr` with `pr ∈ {58, 50, 51}` -> `upper6 pr = false` -> `RecvIcmp6 ... .none`!
          have hrec_none : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val) .none := by
            rintro ⟨pos', q_, pr', up', hp', _, hup6', heq', _, _, hcu'⟩
            have := hacc_uniq pos' hp'; subst this
            rw [hmsg_eq, hxq, Option.some.injEq] at heq'; subst heq'
            rw [hcu0, Option.some.injEq, Prod.mk.injEq] at hcu'
            obtain ⟨rfl, _⟩ := hcu'
            rcases hpr_in with rfl | rfl | rfl <;> simp [hostOf, RfcFormIpReading.ipHostOf] at hup6'
          have htb := hans_tb pr hinv_s
          have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 := by
            refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [hinv_s]), ?_⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
            cases x with
            | packetTooBig _ _ => exact ⟨rfl, rfl, htb⟩
            | _ => exact ⟨rfl, rfl, htb⟩
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none (.toUpperLayer pr x) [])
              { q with paths := paths1 } :=
            ⟨hrec_none, at_.val, paths1, q.sent6Frag, hacc, hans, by cases q; simp⟩
          exact ⟨.Done, h1, .none, .toUpperLayer pr x, [], { q with paths := paths1 }, hbody_eq, hstep, rfl, hinv1,
            hcore1, hlim1⟩
      | some u =>
        obtain ⟨pr, up, hq40, hqv6, hcu0, hinv_s, hne58, hne50, hne51, hread⟩ := hou_spec
        have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr = true := by
          simp [hostOf, RfcFormIpReading.ipHostOf, hne58, hne50, hne51]
        have hvalid_icmp : ∀ spec, ValidIcmp (control6 (wire p.val) at_.val spec) := by
          intro spec
          have hm8 : 8 ≤ m.length := by have hq40' : 40 ≤ (m.drop 8).length := hq40; rw [List.length_drop] at hq40'; omega
          have hkind_lt : byteAt m 0 < 128 := by
            unfold icmp6Meaning at hx
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [v6_if_t htr] at hx; cases hx
            rw [v6_if_f htr] at hx
            by_cases ht1 : icmpType m = 1; · unfold icmpType at ht1; omega
            by_cases ht2 : icmpType m = 2; · unfold icmpType at ht2; omega
            by_cases ht3 : icmpType m = 3; · unfold icmpType at ht3; omega
            by_cases ht4 : icmpType m = 4; · unfold icmpType at ht4; omega
            by_cases ht128 : icmpType m = 128
            · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            by_cases ht129 : icmpType m = 129
            · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
            by_cases hlt : icmpType m < 128
            · exact hlt
            · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
          refine ⟨?_, hm8, ?_⟩
          · have hck_eq : (control6 (wire p.val) at_.val spec).checksumBytes =
                pseudoHeader6 src6 dst6 m.length nhIcmpv6 ++ m := by
              unfold Control.checksumBytes control6 pseudoHeader6
              have hs_nat : natBytes 16 src6.toNat = source6 (wire p.val) := by
                rw [← hsrc_bv, UScalar.bv_toNat, hsrc, source6_eq (wire p.val) (by simpa [wire_length] using h40)]
              have hd_nat : natBytes 16 dst6.toNat = destination6 (wire p.val) := by
                rw [← hdst_bv, UScalar.bv_toNat, hdst, destination6_eq (wire p.val) (by simpa [wire_length] using h40)]
              rw [hs_nat, hd_nat]; simp only [m, nhIcmpv6, List.append_assoc]; rfl
            unfold ValidChecksum; rw [hck_eq]; exact hck
          · simp only [control6, ↓reduceIte]
            exact ⟨fun _ => hnd_lt128 _ hkind_lt, Or.inl hkind_lt⟩
        have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val)
            (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up)) :=
          ⟨at_.val, hacc, hvalid_icmp, hup6, m.drop 8, up, by rw [hmsg_eq]; exact hxq, hq40, hqv6, hcu0,
            some (destination6 (wire p.val)), rfl, rfl⟩
        have htb := hans_tb pr hinv_s
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [hinv_s]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x with
          | packetTooBig _ _ => exact ⟨rfl, rfl, htb⟩
          | _ => exact ⟨rfl, rfl, htb⟩
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast)
              (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up))
              (.toUpperLayer pr x) []) { q with paths := paths1 } :=
          ⟨hrec, at_.val, paths1, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Up u, h1, _, _, [], { q with paths := paths1 }, hbody_eq, hstep, hread, hinv1, hcore1, hlim1⟩
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq
      apply hnd_lt128
      unfold icmp6Meaning at hx
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hx; cases hx
      rw [v6_if_f htr] at hx
      by_cases ht1 : icmpType m = 1; · omega
      by_cases ht2 : icmpType m = 2; · omega
      by_cases ht3 : icmpType m = 3; · omega
      by_cases ht4 : icmpType m = 4; · omega
      by_cases ht128 : icmpType m = 128
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      by_cases ht129 : icmpType m = 129
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
      by_cases hlt : icmpType m < 128
      · exact hlt
      · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
    cases msg with
    | V6DestinationUnreachable code =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
      have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
      by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
      · have hlt_v : mtu.val < 1280 := by
          have h1 : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
          omega
        have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt_v
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hlt_bv, hmean]
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Done, s.host, .none, .discard, [], q,
          by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280]),
          hstep, rfl, hinv, hostSameCore_refl s.host, rfl⟩
      · have hge_v : 1280 ≤ mtu.val := by
          have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
          omega
        have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
        apply hquoted_branch _ (v6.too_big mem s.host now (.V6PacketTooBig mtu) p at_ h.end) hmean rfl
        · intro act ha
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
            unfold ipv6MinMtu; simp; omega
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
          rw [v6_if_f hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
        · -- RFC 8201 4: the Packet Too Big lowers the PMTU of the quoted packet's path.
          intro hq40 hqv6
          have hpl : p.val.length = p.length := rfl
          have hm_len : m.length = h.end.val - at_.val := by
            simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
          have hat_end : at_.val + 8 ≤ h.end.val := by
            have : 40 ≤ (m.drop 8).length := hq40
            rw [List.length_drop, hm_len] at this; omega
          have hq0 : wire (p.val.slice (at_.val + 8) h.end.val) = m.drop 8 := by
            simp only [m, slice, List.slice, ← hlim]
            unfold wire
            rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
            congr 1
          obtain ⟨t, htb, hrec, hok⟩ := too_big_ptb_spec mem c e4 e6 g4 g6 s q hinv now mtu hge_v p at_ h.end
            hat_end hend_le (m.drop 8) hq0 hq40 hqv6
          refine ⟨_, _, htb, hostSameCore_refl s.host, rfl, fun sent => ?_, ipInv_with_pmtu hinv t hok⟩
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]
          exact hrec sent
        · rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_f hlt1280])
    | V6EchoReply e =>
      dsimp only at hmean hdisp
      have hnd129 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht129 : icmpType m = 129 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
          · rw [v6_if_t htr] at hm'; cases hm'
          rw [v6_if_f htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
          rw [v6_if_f h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
          rw [v6_if_f h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
          rw [v6_if_f h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
          rw [v6_if_f h4] at hm'
          by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hm'; cases hm'
          rw [v6_if_f h128] at hm'
          by_cases h129 : icmpType m = 129; · exact h129
          rw [v6_if_f h129] at hm'
          by_cases hlt : icmpType m < 128
          · rw [v6_if_t hlt] at hm'; cases hm'
          · rw [v6_if_f hlt] at hm'; cases hm'
        rw [ht129]; decide
      have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.icmp6 now.val (wire p.val) (link != .Unicast) .none
            (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))) []) q :=
        ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
      exact ⟨.Done, s.host, .none, _, [], q, hdisp, hstep, rfl, hinv, hostSameCore_refl s.host, rfl⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hk : k < 128#u8
      · have hkv : k.val < 128 := by scalar_tac
        rw [v6_if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        apply hquoted_branch _ (ok s.host) hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8)
        · intro act ha
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
            Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
          rw [show (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
          exact ha
        · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
        · rw [hdisp, v6_if_t hk]; simp only [bind_ok]
      · have hkv : ¬ k.val < 128 := by scalar_tac
        rw [v6_if_f hkv] at hmean
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : hasFragmentHeader6 (wire p.val) = true ∧ icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Done, s.host, .none, .discard, [], q, by rw [hdisp, v6_if_f hk], hstep, rfl, hinv, hostSameCore_refl s.host, rfl⟩
    | V6EchoRequest req =>
      dsimp only at hmean hdisp
      obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
      by_cases hmd : multicast6 (natBytes 16 h.destination.val) = true
      · have hnd128 : icmp6NdNoFragmentType (icmpType m) = false := by
          have ht128 : icmpType m = 128 := by
            have hm' := hmean; unfold icmp6Meaning at hm'
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [v6_if_t htr] at hm'; cases hm'
            rw [v6_if_f htr] at hm'
            by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
            rw [v6_if_f h1] at hm'
            by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
            rw [v6_if_f h2] at hm'
            by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
            rw [v6_if_f h3] at hm'
            by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
            rw [v6_if_f h4] at hm'
            by_cases h128 : icmpType m = 128; · exact h128
            rw [v6_if_f h128] at hm'
            by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hm'; cases hm'
            rw [v6_if_f h129] at hm'
            by_cases hlt : icmpType m < 128
            · rw [v6_if_t hlt] at hm'; cases hm'
            · rw [v6_if_f hlt] at hm'; cases hm'
          rw [ht128]; decide
        have hans : Answer6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd128,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Done, s.host, .none, .discard, [], q,
          by rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_t hmd]),
          hstep, rfl, hinv, hostSameCore_refl s.host, rfl⟩
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        obtain ⟨h', hecho_ok, hcore', hlim', hres⟩ :=
          v6_echo_spec mem c e4 e6 g4 g6 s q now hinv h at_ req p h40 h40_at hle hend_le hend32
            hlim hsrc hdst haddr hmd_f hno_err hmean (hasFragmentHeader6 (wire p.val))
        rcases hres with ⟨act, owe, hans, hshape, hinv'⟩ | ⟨_, hfull⟩
        · have hicmp_ok : v6.icmp mem s.host now false p = ok (.Done, h') := by
            rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_f hmd]; exact v6_step_bind hecho_ok rfl)
          have hnot_up : (match act with | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val) .none | _ => True) := by
            rcases hshape with ⟨_, hnu⟩ | ⟨_, _, rfl⟩
            · cases act with | toUpperLayer pr msg => exact absurd rfl (hnu pr msg) | _ => trivial
            · trivial
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none act owe)
              { q with owed := q.owed ++ owe } :=
            ⟨by cases act with | toUpperLayer _ _ => exact hnot_up | _ => rfl,
              at_.val, q.paths, q.sent6Frag, hacc, hans, rfl⟩
          exact ⟨.Done, h', .none, act, owe, { q with owed := q.owed ++ owe }, hicmp_ok, hstep, rfl, hinv', hcore', hlim'⟩
        · omega
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error src6 dst6 m hno_err)

/-! ## `v6.transport` and `v6.deliver` -/

theorem v6_transport_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (h : fictionet_proto_ip.ipv6.Packet) (pr : U8) (at_ : Usize)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val) (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length)
    (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none))
    (hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper pr.val at_.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr.val at_.val)
    (hne58 : pr.val ≠ 58) :
    ∃ u rec6, v6.transport h pr at_ link p = ok u ∧
      Recv6 (hostOf c e4 e6 g4 g6) (wire p.val) (link != .Unicast) (.transport pr.val rec6) ∧
      ReadUp6 u (.upward (.transport pr.val rec6)) ∧
      (∀ pr' d, u = .Upward (.Transport pr' d) →
        wire d.packet.val = (wire p.val).take (limit6 (wire p.val)) ∧
        d.link = link ∧
        40 ≤ d.packet.length ∧
        byteAt (wire d.packet.val) 0 / 16 = 6 ∧
        Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr'.val at_.val ∧
        limit6 (wire d.packet.val) ≤ U32.max) := by
  have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := by rw [← hlim, wire_length]; exact hend_le
  have hcu_at := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
    (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
    pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [v6_if_f hno_mj] at hcw_ok; exact hcw_ok)
  have hne5051 : pr.val ≠ 50 ∧ pr.val ≠ 51 := by
    have hne : ∀ (l : Bytes) (nh pos : Nat), chainUpperAt nh pos l = some (pr.val, at_.val) → pr.val ≠ 50 ∧ pr.val ≠ 51 := by
      intro l
      refine v6_bytes_strong_rec (P := fun l => ∀ nh pos, chainUpperAt nh pos l = some (pr.val, at_.val) → pr.val ≠ 50 ∧ pr.val ≠ 51) (fun l ih => ?_) l
      intro nh pos h1
      rw [chainUpperAt.eq_def] at h1
      by_cases c1 : nh = nhNoNext ∨ nh = 50; · rw [v6_if_t c1] at h1; cases h1
      rw [v6_if_f c1] at h1
      by_cases c2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
      · rw [v6_if_t c2] at h1
        by_cases hl2 : l.length < 2; · rw [v6_if_t hl2] at h1; cases h1
        rw [v6_if_f hl2] at h1
        by_cases hf : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0; · rw [v6_if_t hf] at h1; cases h1
        rw [v6_if_f hf] at h1
        by_cases ha : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0); · rw [v6_if_t ha] at h1; cases h1
        rw [v6_if_f ha] at h1
        by_cases hfit : extSize nh (byteAt l 1) ≤ l.length
        · rw [v6_dif_t hfit] at h1
          have hpos : 0 < extSize nh (byteAt l 1) := by unfold extSize; split_ifs <;> omega
          exact ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega) _ _ h1
        · rw [v6_dif_f hfit] at h1; cases h1
      · rw [v6_if_f c2] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, _⟩ := h1; unfold nhAuth at c2; omega
    exact hne _ _ _ hcu_at
  obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
  obtain ⟨pkt, hpkt_ok, hpkt_v, _⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } p hend_le)
  dsimp only at hpkt_v
  let u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) :=
    .Upward (.Transport pr
      { packet := pkt
        start := UScalar.cast .U32 at_
        «end» := UScalar.cast .U32 h.end
        specific := .Destination
        link := link
        reply_allowed := ((!multicast6 (natBytes 16 h.destination.val)) && !(link != .Unicast)) && (h.source != 0#u128)
        directed_broadcast := false
        source_directed_broadcast := false
        from_outside := true
        source_anycast := false })
  have htr_ok : v6.transport h pr at_ link p = ok u := by
    unfold v6.transport
    refine v6_step_bind hmc_ok ?_
    rw [hmc_v]
    cases link <;>
      (refine v6_step_bind rfl (v6_step_bind hpkt_ok (v6_step_bind (show lift _ = ok _ from rfl)
        (v6_step_bind (show lift _ = ok _ from rfl) ?_))); simp [u])
  let ifaces : List (List UInt8) := e6.map (fun e => natBytes 16 e.address.val)
  have hifaces : InterfaceAddresses (hostOf c e4 e6 g4 g6) true ifaces := by
    intro a; simp only [ifaces, ↓reduceIte, hostOf_own6, List.mem_map, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  let rec6 := received6 (hostOf c e4 e6 g4 g6) (wire p.val) at_.val (link != .Unicast)
    (some (destination6 (wire p.val))) ifaces
  have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr.val = true := by
    simp [hostOf, RfcFormIpReading.ipHostOf, hne58, hne5051.1, hne5051.2]
  have hrecv6 : Recv6 (hostOf c e4 e6 g4 g6) (wire p.val) (link != .Unicast) (.transport pr.val rec6) :=
    ⟨at_.val, hacc, hne58, hne5051.1, hne5051.2, hup6,
      some (destination6 (wire p.val)), ifaces, rfl, hifaces, rfl⟩
  have hpkt_w : wire pkt.val = (wire p.val).take (limit6 (wire p.val)) := by
    rw [hpkt_v, hlim]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
  have h40_lim : 40 ≤ limit6 (wire p.val) := by unfold limit6; omega
  have hcast_at : (UScalar.cast .U32 at_ : U32).val = at_.val := by
    rw [UScalar.cast_val_eq]
    have hlt : at_.val < 2 ^ UScalarTy.U32.numBits := by
      have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hcast_end : (UScalar.cast .U32 h.end : U32).val = limit6 (wire p.val) := by
    rw [UScalar.cast_val_eq, hlim]
    have hlt : limit6 (wire p.val) < 2 ^ UScalarTy.U32.numBits := by
      have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hread : ReadUp6 u (.upward (.transport pr.val rec6)) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl, rfl⟩
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold source6 slice; rw [List.drop_take, List.take_take]
      simp [show min 16 (limit6 (wire p.val) - 8) = 16 by omega]
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold destination6 slice; rw [List.drop_take, List.take_take]
      simp [show min 16 (limit6 (wire p.val) - 24) = 16 by omega]
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold IpLayerV4.specOf destination6 slice
      rw [List.drop_take, List.take_take]; simp [show min 16 (limit6 (wire p.val) - 24) = 16 by omega]
    · unfold rec6 received6; dsimp only; rw [hpkt_w, hcast_at, hcast_end]; unfold slice
      rw [List.drop_take, List.take_take, Nat.min_self]
    · unfold rec6 received6; dsimp only; rw [hpkt_w, hcast_at]; unfold extensionHeaders6 slice
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold trafficClass6 byteAt
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
    · unfold rec6 received6 mayReport6; dsimp only
      have herr_lim : errorLimit6 (wire p.val) (limit6 (wire p.val)) = limit6 (wire p.val) := by
        unfold errorLimit6
        have hneg : ¬ (v6PayloadLength (wire p.val) = 0 ∧ byteAt (wire p.val) 6 = 0 ∧ validJumbo6 (wire p.val) = none) :=
          fun ⟨a, b, c⟩ => hno_mj ⟨a, b, Option.map_eq_none_iff.mp c⟩
        rw [v6_if_f hneg]
      have hncar_i : icmpErrorPacket (hostOf c e4 e6 g4 g6) (wire p.val) (errorLimit6 (wire p.val) (limit6 (wire p.val))) = false := by
        rw [herr_lim]; unfold icmpErrorPacket
        have htk_len : ((wire p.val).take (limit6 (wire p.val))).length = limit6 (wire p.val) := by
          rw [List.length_take]; exact Nat.min_eq_left hfitp
        have hqu := quotedUpper_eq_chainUpperAt ((wire p.val).take (limit6 (wire p.val))) (limit6 (wire p.val))
          (byteAt (wire p.val) 6) 40 (by omega) (by omega)
        have hdrop_eq : ((wire p.val).take (limit6 (wire p.val))).drop 40 = v6Payload (wire p.val) := by
          unfold v6Payload slice limit6 payloadLength6; rw [List.drop_take]; congr 1; omega
        rw [hdrop_eq] at hqu
        rw [hqu, show byteAt (wire p.val) 6 = v6NextHeader (wire p.val) from rfl, hcu_at]
        simp [hne58]
      have h40w : 40 ≤ (wire p.val).length := by simpa [wire_length] using h40
      rw [hncar_i, destination6_eq (wire p.val) h40w, source6_eq (wire p.val) h40w, ← hdst, ← hsrc]
      have hns0 : unspecified6 (natBytes 16 h.source.val) = decide (h.source = 0#u128) := by
        rw [unspecified6_natBytes _ (u128_lt _)]
        by_cases hz : h.source = 0#u128
        · rw [hz]; rfl
        · have hnz : h.source.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e); simp [hz, hnz]
      have hsrc_ok := (addressed6_iff c e4 e6 g4 g6 hok (wire p.val) h40w).mp haddr |>.1
      rw [source6_eq _ h40w, ← hsrc] at hsrc_ok
      have hns_mc : multicast6 (natBytes 16 h.source.val) = false := hsrc_ok.1
      have hns_lb : loopback6 (natBytes 16 h.source.val) = false := hsrc_ok.2
      have hdst_sc0 : (multicast6 (natBytes 16 h.destination.val) &&
          (byteAt (natBytes 16 h.destination.val) 1 % 16 == 0)) = false := by
        obtain ⟨_, hsc0, _⟩ := addressed6_dst_props c e4 e6 g4 g6 hok (wire p.val) h40w haddr
        rw [← hdst] at hsc0
        rw [multicast6_natBytes _ (u128_lt _), byte1_natBytes16 _ (u128_lt _), Bool.and_eq_false_iff]
        by_cases hm : h.destination.val / 2 ^ 120 = 255
        · right; simp only [beq_eq_false_iff_ne]; intro h0
          exact hsc0 ⟨by unfold v6IsMulticast; rw [hm]; rfl, by unfold v6MulticastScope; omega⟩
        · left; exact decide_eq_false hm
      have hbv0 : (h.source != 0#u128) = !decide (h.source = 0#u128) := by
        by_cases h0 : h.source = 0#u128
        · simp [h0, bne, BEq.beq]
        · simp only [h0, decide_false, Bool.not_false, bne, BEq.beq, Bool.not_eq_true', decide_eq_false_iff_not]
          exact fun e => h0 (UScalar.eq_of_val_eq (by rw [← UScalar.bv_toNat, e]; rfl))
      simp only [hostOf, RfcFormIpReading.ipHostOf, hns0, hns_lb, hns_mc, hdst_sc0, hbv0,
        Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.not_false, Bool.and_true, Bool.true_and]
    · rfl
  refine ⟨u, rec6, htr_ok, hrecv6, hread, ?_⟩
  intro pr' d heq
  simp only [u, fictionet_interface_datagrams.Up.Upward.injEq,
    fictionet_interface_datagrams.Upward.Transport.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  dsimp only
  set w := wire p.val
  set w' := w.take (limit6 w)
  have hw'_len : w'.length = limit6 w := by rw [List.length_take, Nat.min_eq_left hfitp]
  have hw'_b : ∀ i < limit6 w, byteAt w' i = byteAt w i := fun i hi => by
    unfold w' byteAt; rw [List.getElem?_take_of_lt hi]
  have hw'_v6 : v6Version w' = 6 := by unfold v6Version; rw [hw'_b 0 (by omega)]; exact hv6
  have hw'_pl : v6PayloadLength w' = v6PayloadLength w := by
    unfold v6PayloadLength be16 beNat
    simp [List.range_succ, hw'_b 4 (by omega), hw'_b 5 (by omega)]
  have hw'_nh : v6NextHeader w' = v6NextHeader w := hw'_b 6 (by omega)
  have hw'_src : source6 w' = source6 w := by
    unfold w' source6 slice; rw [List.drop_take, List.take_take]
    simp [show min 16 (limit6 w - 8) = 16 by omega]
  have hw'_dst : destination6 w' = destination6 w := by
    unfold w' destination6 slice; rw [List.drop_take, List.take_take]
    simp [show min 16 (limit6 w - 24) = 16 by omega]
  have hw'_no_mj_ppl :
      ¬ (v6PayloadLength w' = 0 ∧ v6NextHeader w' = nhHopByHop ∧ v6ValidJumboField w' = none) ∧
      v6PacketPayloadLength w' = v6PacketPayloadLength w := by
    by_cases hpl0 : v6PayloadLength w = 0
    · by_cases hnh0 : v6NextHeader w = nhHopByHop
      · cases hvj : v6ValidJumboField w with
        | none => exact False.elim (hno_mj ⟨hpl0, hnh0, hvj⟩)
        | some j =>
          have hj_gt : 65535 < j.2 := by
            unfold v6ValidJumboField at hvj
            cases h1 : v6JumboField w with
            | none => rw [h1] at hvj; simp at hvj
            | some j0 =>
              rw [h1] at hvj; simp only [Option.filter, Option.bind_some] at hvj
              split at hvj
              · rename_i hg; simp only [Option.some.injEq] at hvj; subst hvj; exact of_decide_eq_true hg
              · simp at hvj
          have hlim_big : 65576 ≤ limit6 w := by
            unfold limit6 payloadLength6 v6PacketPayloadLength; rw [hpl0, hvj]; simp; omega
          have hb41_lt : byteAt w 41 < 256 := by
            unfold byteAt; cases w[41]? with | none => decide | some b => exact b.toNat_lt
          have hb41_eq : byteAt w' 41 = byteAt w 41 := hw'_b 41 (by omega)
          have hsl_eq : slice w' 42 (6 + 8 * byteAt w 41) = slice w 42 (6 + 8 * byteAt w 41) := by
            unfold w' slice; rw [List.drop_take, List.take_take]
            rw [Nat.min_eq_left (by omega)]
          have hjf_eq : v6JumboField w' = v6JumboField w := by
            unfold v6JumboField
            rw [hw'_nh, hnh0, hw'_len, hb41_eq, hsl_eq]
            have h1 : 48 + 8 * byteAt w 41 ≤ limit6 w := by omega
            have h2 : 48 + 8 * byteAt w 41 ≤ w.length := by omega
            simp only [h1, h2, true_and, ↓reduceIte]
          have hvj' : v6ValidJumboField w' = some j := by
            unfold v6ValidJumboField; rw [hjf_eq]; exact hvj
          refine ⟨(by rw [hvj']; intro ⟨_, _, hc⟩; cases hc), ?_⟩
          unfold v6PacketPayloadLength; rw [hw'_pl, hpl0, hvj', hvj]
      · have hvj_n : v6ValidJumboField w = none := by
          unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh0 h.1)]; rfl
        have hvj'_n : v6ValidJumboField w' = none := by
          unfold v6ValidJumboField v6JumboField; rw [hw'_nh, v6_if_f (fun h => hnh0 h.1)]; rfl
        refine ⟨(by rw [hw'_nh]; intro ⟨_, h, _⟩; exact hnh0 h), ?_⟩
        unfold v6PacketPayloadLength; rw [hw'_pl, hpl0, hvj_n, hvj'_n]
    · refine ⟨(by rw [hw'_pl]; intro ⟨h, _, _⟩; exact hpl0 h), ?_⟩
      unfold v6PacketPayloadLength; rw [hw'_pl, v6_if_f hpl0, v6_if_f hpl0]
  have hlim_w' : limit6 w' = limit6 w := by
    unfold limit6 payloadLength6; rw [hw'_no_mj_ppl.2]
  have hfit_w' : limit6 w' ≤ w'.length := by rw [hlim_w', hw'_len]
  have hpay_w' : v6Payload w' = v6Payload w := by
    unfold v6Payload slice; rw [hw'_no_mj_ppl.2]
    change ((w.take (limit6 w)).drop 40).take (v6PacketPayloadLength w) = (w.drop 40).take (v6PacketPayloadLength w)
    rw [List.drop_take, List.take_take]
    unfold limit6 payloadLength6; simp
  have hcw_w' : (ipv6Walk Ipv6Walk.C w').result = .ok (.upper pr.val at_.val) := by
    unfold ipv6Walk at hcw_ok ⊢
    rw [v6_if_f hw'_no_mj_ppl.1, hw'_no_mj_ppl.2, hw'_nh, hpay_w', hw'_pl]
    rw [v6_if_f hno_mj] at hcw_ok
    exact hcw_ok
  have hacc_w' : Accepted6 (hostOf c e4 e6 g4 g6) w' pr.val at_.val := by
    refine ⟨⟨by omega, hw'_v6, hfit_w'⟩, ?_, ?_⟩
    · unfold Addressed6 at haddr ⊢; rw [hw'_src, hw'_dst]; exact haddr
    · exact (walkChain_to_walkFrom c e4 e6 g4 g6 w' (by omega) hfit_w' hw'_no_mj_ppl.1).1 pr.val at_.val hcw_w'
  refine ⟨hpkt_w, rfl, (by show 40 ≤ pkt.val.length; rw [← wire_length, hpkt_w, hw'_len]; exact h40_lim),
    (by rw [hpkt_w]; exact hw'_v6), (by rw [hpkt_w]; exact hacc_w'),
    (by rw [hpkt_w, hlim_w', ← hlim]; exact hend32)⟩

/-! ## `v6.refused` (100% unconditional transport refusal) -/

theorem v6_refused_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (hacc0 : ∃ pr0 pos0, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr0 pos0)
    (hlim32 : limit6 (wire p.val) ≤ U32.max) :
    ∃ h' owe q',
      v6.refused mem s.host now cast p why = ok h' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast)
          (match why with | .Protocol => .noTransport | .Port => .noPort) owe) q' ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
      HostSameCore s.host h' ∧
      q'.sent4 = q.sent4 := by
  obtain ⟨pr0, pos0, hacc0⟩ := hacc0
  have hmono_ms : s.host.limit.last.val ≤ now.val := by rw [hnow_eq]; exact hinv.limitNow
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hmono_ms
  have hcast_lg : (IpLayerV4.castOf cast != .unicast) = (cast != .Unicast) := by
    unfold IpLayerV4.castOf; cases cast <;> simp [bne, BEq.beq]
  let hb : HandBack := match why with | .Protocol => .noTransport | .Port => .noPort
  have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
    intro t ht; simp only [List.mem_map] at ht; obtain ⟨x, hx, rfl⟩ := ht
    exact le_trans (hinv.limit.2.1 x hx) hmono
  have hrl_past : Icmp6RateLimited 9 1 (q.errors6.map (· / 100)) := hinv.limit.2.2.1
  have hnone_ok : ∀ (h' : _) (hrf : v6.refused mem s.host now cast p why = ok h')
      (hcore' : HostSameCore s.host h') (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
      (howes' : Owes mem h'.icmp q.owed) (hcnt' : h'.icmp.count = s.host.icmp.count) (hsz' : h'.icmp.size = s.host.icmp.size)
      (hlim' : LimitInv h'.limit q.errors6),
      ∃ h'_ owe q', v6.refused mem s.host now cast p why = ok h'_ ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast) hb owe) q' ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h'_ } q' ∧
        HostSameCore s.host h'_ ∧ q'.sent4 = q.sent4 := by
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
      rw [hcore'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
    have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl rfl howes' hcnt' hsz'
      (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) hlim' hlimNow'
    exact ⟨h', none, q, hrf, hstep, hinv', hcore', rfl⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases dec with
  | Err _ =>
    exact hnone_ok s.host (by unfold v6.refused; exact v6_step_bind hdec_ok rfl)
      (hostSameCore_refl s.host) (le_max_left _ _) hinv.owed rfl rfl hinv.limit
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hdec_spec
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
          by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
              48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
          · rw [v6_if_t h48] at hmean; dsimp only at hmean
            cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
                true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
                (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
              (rw [hws] at hmean; cases hmean)
          · rw [v6_if_f h48] at hmean; cases hmean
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
        have hwf_eq := (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) hcond.1 hfitp hno_mj).1 pr.val at_.val hcw_ok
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
        obtain ⟨hinv_v6, hinv_src, hinv_dst, _, _⟩ :=
          v6_fixed_header_prefix (wire p.val) (v6ErrorInspectLength (wire p.val)) (by rw [hinsp_eq, hend_eq']; omega)
            (by rw [hinsp_eq]; simpa [wire_length] using hend_le)
        rw [← hinv_w] at hinv_v6 hinv_src hinv_dst
        let err_msg : fictionet_proto_ip.icmp.Message :=
          Refused.casesOn why (.V6ParameterProblem 1#u8 (UScalar.cast .U32 h.field)) (.V6DestinationUnreachable 4#u8)
        let rep : v6.Report6 := { error := err_msg, group := false }
        have hrep_valid : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
            (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
            (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr) := by
          cases why <;> [exact Or.inr (Or.inr ⟨1#u8, UScalar.cast .U32 h.field, by decide, rfl⟩); exact Or.inl ⟨4#u8, by decide, rfl⟩]
        obtain ⟨h', owe, hrep_ok, hcore', hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
          v6_report_spec mem c e4 e6 g4 g6 s.host q now cast hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.defaults.2.2
            hinv.owed hinv.icmpSize.1 hinv.icmpCountHalf hinv.limit hmono inv hinv_40 (hinv_v6.trans hcond.2.2) (by rw [hinv_dst]; exact hdst_nl)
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
          obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hftos, hftc, hfdst_f, howed_f, hsrc_a,
            pk, x, hx_eq, henc, hmay, hexts, htail, hi_enc⟩ := hpost
          rw [hinv_src] at hs_nz hs_nl hs_nm hfdst_f
          rw [hinv_dst] at hallow hsrc_a
          dsimp only [rep] at hallow hx_eq
          obtain ⟨hdst_nm, huni_cast⟩ := hallow.resolve_right (by decide)
          have hncar := not_carriesIcmp6ErrorOrRedirect_of_upper_ne58 (wire p.val) (IpLayerV4.castOf cast != .unicast)
            ((hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val))) hcond.1 hcond.2.1 hno_mj pr.val at_.val hcw_ok hne58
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
            rw [hcore'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
          have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl rfl
            (by simpa [q', Whole.State.owe] using howes') hcnt' hsz'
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
            exact ⟨h', some f, q', href_eq, ⟨Or.inl hhb, rfl⟩, hinv', hcore', rfl⟩
          | Port =>
            dsimp only [err_msg] at hx_eq
            have hmean_host := ipv6Meaning_hostOf c e4 e6 g4 g6 (wire p.val)
            have hmean_p : ipv6Meaning (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) = some m := by
              rw [hmean_host]; exact hmean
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
            exact ⟨h', some f, q', href_eq, ⟨Or.inl hhb, rfl⟩, hinv', hcore', rfl⟩

end IpLayerV6
