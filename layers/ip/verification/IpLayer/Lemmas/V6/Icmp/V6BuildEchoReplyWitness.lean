import IpLayer.Lemmas.SpecFields.Coherent
import IpLayer.Lemmas.SpecFields.QuotedCarrier
import DatagramsInterface.Effect.ErroredMessage
import IcmpWrite
import Ipv6Upper
import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Lemmas.SpecFields.WireFacts

/-! # IPv6 ICMPv6 handling and transport refusal (`v6.message_of`, `v6.quoted`, `v6.echo`, `v6.echo_whole`, `v6.icmp`, `v6.refused`)

This file: `icmp6Meaning_some_of_msg`, `usize_le_max`, `deliveredQuotedProtocol6_of_upper`, `invokingProtocol_of_delivered6`, `v6_quoted_spec`, `natBytes_length`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

/-! ## `v6.message_of` -/

theorem icmp6Meaning_some_of_msg (m : Bytes) (msg : fictionet_proto_ip.icmp.Message)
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

/-! ## `v6.quoted` (unconditional, parameterized by `fragments : Bool`) -/

theorem usize_le_max (u : Usize) : u.val ≤ Usize.max := by scalar_tac

theorem deliveredQuotedProtocol6_of_upper {q : Bytes} {pr up : Nat}
    (long : 40 ≤ q.length) (version : v6Version q = 6)
    (raw : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up)) :
    deliveredQuotedProtocol6 q =
      if quotedTransportEligible q pr (40 + up) then some pr else none := by
  have shift := chainUpperAt_shift (v6NextHeader q) 0 40 (q.drop 40)
  unfold deliveredQuotedProtocol6
  rw [v6_if_f (by push Not; exact ⟨long, version⟩)]
  have upper : chainUpperAt (v6NextHeader q) 40 (q.drop 40) = some (pr, 40 + up) := by
    simpa [raw, Nat.add_comm] using shift
  rw [upper]
  cases eligible : quotedTransportEligible q pr (40 + up) <;> simp [Option.filter, eligible]

theorem invokingProtocol_of_delivered6 {q : Bytes} {pr : Nat}
    (delivered : deliveredQuotedProtocol6 q = some pr) : invokingProtocol q = some pr := by
  by_cases bad : q.length < 40 ∨ v6Version q ≠ 6
  · simp [deliveredQuotedProtocol6, bad] at delivered
  · unfold invokingProtocol
    rw [v6_if_f bad, chainUpper_of_chainUpperAt (q.drop 40) (v6NextHeader q) 0]
    cases raw : chainUpperAt (v6NextHeader q) 0 (q.drop 40) with
    | none =>
      have shift := chainUpperAt_shift (v6NextHeader q) 0 40 (q.drop 40)
      have empty : chainUpperAt (v6NextHeader q) 40 (q.drop 40) = none := by simpa [raw] using shift
      simp [deliveredQuotedProtocol6, bad, empty] at delivered
    | some pair =>
      rcases pair with ⟨protocol, upper⟩
      have eq := deliveredQuotedProtocol6_of_upper (by omega) (by tauto) raw
      rw [eq] at delivered
      split at delivered
      · exact delivered
      · cases delivered

/-- The invoking packet `q` quoted in an ICMPv6 error, whose upper-layer protocol `pr` at `up`
`v6.quoted` does not pass up: excluded, or not eligible. -/
structure V6QuotedRefused (q : Bytes) (pr up : Nat) : Prop where
  len_ge_40 : 40 ≤ q.length
  version_6 : v6Version q = 6
  chain_upper : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up)
  invoking : invokingProtocol q = some pr
  excluded : ((pr = 58 ∨ pr = 50 ∨ pr = 51) ∨ quotedTransportEligible q pr (40 + up) = false)

/-- The invoking packet `q` quoted in an ICMPv6 error from `d`, whose upper-layer protocol `pr` at
`up` `v6.quoted` passes up as `u`. -/
structure V6QuotedUp (d : Slice U8) (at_ : Usize) (q : Bytes) (hadFrag : Bool)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) (pr up : Nat) : Prop where
  len_ge_40 : 40 ≤ q.length
  version_6 : v6Version q = 6
  chain_upper : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up)
  invoking : invokingProtocol q = some pr
  not_icmp : pr ≠ 58
  not_esp : pr ≠ 50
  not_ah : pr ≠ 51
  eligible : quotedTransportEligible q pr (40 + up) = true
  read : ReadUp6 u (.upward (.error pr (error6 (wire d.val) at_.val (some (destination6 (wire d.val))) q pr up hadFrag)))

theorem v6_quoted_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (fragments : Bool) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hv6 : v6Version (wire d.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let q := m.drop 8
    let hadFrag := if fragments then true else hasFragmentHeader6 (wire d.val)
    ∃ ou, v6.quoted h at_ fragments d = ok ou ∧
      match ou with
      | none =>
        (invokingProtocol q = none ∧ deliveredQuotedProtocol6 q = none) ∨
        (∃ pr up, V6QuotedRefused q pr up)
      | some u => ∃ pr up, V6QuotedUp d at_ q hadFrag u pr up := by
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
      by unfold deliveredQuotedProtocol6; rw [v6_if_t (Or.inl (by change q.length < 40; omega))]⟩⟩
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
        by unfold deliveredQuotedProtocol6; rw [v6_if_t hbad]⟩⟩
      unfold v6.quoted
      exact v6_step_bind hdiff_ok (by rw [v6_if_f hlt]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok rfl)))
    | some orig =>
      have hfx := Ipv6FixedFields.of hfix_spec
      have hq40 := hfx.len_ge_40; have hqv6 := hfx.version_6; have hqnh := hfx.next_header_eq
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
        refine ⟨none, ?_, Or.inl ⟨hinv_n,
          by unfold deliveredQuotedProtocol6; rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), hshift, hcu0]; rfl⟩⟩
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
          refine ⟨none, ?_, Or.inr ⟨pr_u.val, up_u.val - 40,
            { len_ge_40 := hq40, version_6 := hqv6, chain_upper := hcu0, invoking := hinv_s,
              excluded := Or.inl hpr_in }⟩⟩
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
            have hdfx := Ipv6FixedFields.of hdfix_spec
            have hdfnh := hdfx.next_header_eq; have hdhl := hdfx.hop_limit_eq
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
            obtain ⟨im, readIm⟩ := DatagramsEffect.icmp_message_fields_readable d at_
            let errored : fictionet_interface_datagrams.Errored (Slice U8) :=
              { packet := pkt
                control_endpoints := .V6 h.source h.destination
                quoted_endpoints := .V6 orig.source orig.destination
                quoted_ip_len := 0#u16
                quoted_header_len := UScalar.cast .U16 up_u
                icmp := im
                start := UScalar.cast .U32 at_
                upper := UScalar.cast .U32 i4
                «end» := UScalar.cast .U32 h.end
                protocol := pr_u
                hop_limit := dfix.hop_limit
                fragment_header := hadFrag
                specific := .Destination }
            let u : fictionet_interface_datagrams.Up
                (fictionet_interface_datagrams.Datagram (Slice U8))
                (fictionet_interface_datagrams.Errored (Slice U8)) :=
              .Upward (.Error pr_u errored)
            have carrier : DatagramsEffect.CoherentError errored := by
              have hstart : errored.start.val = at_.val := hi3_v
              have hupper : errored.upper.val = i4.val := hi5_v
              have hend' : errored.end.val = h.end.val := hi6_v
              have hpacket : errored.packet = pkt := rfl
              apply DatagramsEffect.coherent_error_from_frame errored d qsl
              · rw [hpacket, hend']; exact hpkt_v
              · rw [hstart, hend', ← hat8_val]; exact hqsl_v
              · exact IpLayerQuotedCarrier.quote_v6_addresses qsl orig.source orig.destination
                  (by rw [hqlen_eq]; exact hq40)
                  (by rw [hqsl_w]; exact hfx.source_eq)
                  (by rw [hqsl_w]; exact hfx.destination_eq)
              · change 40 ≤ errored.upper.val - (errored.start.val + 8)
                rw [hstart, hupper, hi4_v, hat8_val]
                omega
              · rw [hstart, hupper]; omega
              · rw [hupper, hend', hi4_v]; exact hi4_le
              · rw [hpacket, hend', hpkt_l]
              · change im.kind = d.val.getD errored.start.val 0#u8
                rw [hstart]
                exact DatagramsEffect.icmp_message_fields_read_kind d at_ im readIm
            have hquote :
                v6.quoted h at_ fragments d =
                  (if pr_u = fictionet_proto_ip.ip.protocol.TCP then do
                    let left ← qsl.len - up_u
                    if left < 8#usize then ok none else ok (some u)
                   else ok (some u)) := by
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
              simp only [hpkt_ok, lift, bind_ok, hi4_ok, readIm]; rfl
            let eligible := quotedTransportEligible q pr_u.val (40 + (up_u.val - 40))
            have hq_eq : v6.quoted h at_ fragments d = ok (if eligible then some u else none) := by
              rw [hquote]
              have tcp : fictionet_proto_ip.ip.protocol.TCP = 6#u8 := by unfold fictionet_proto_ip.ip.protocol.TCP; rfl
              by_cases isTcp : pr_u = fictionet_proto_ip.ip.protocol.TCP
              · have tcpVal : pr_u.val = 6 := by rw [isTcp, tcp]; rfl
                obtain ⟨left, leftRun, leftVal⟩ := ok_of_spec
                  (UScalar.sub_spec (x := qsl.len) (y := up_u) (by exact hup_le_q))
                have leftLen : left.val = q.length - up_u.val := by rw [leftVal.1, ← hqlen_eq]; rfl
                rw [v6_if_t isTcp, leftRun, bind_ok]
                by_cases short : left < 8#usize
                · have size : left.val < 8 := short
                  have tooShort : ¬ 40 + (up_u.val - 40) + 8 ≤ q.length := by omega
                  simp [short, eligible, quotedTransportEligible, tcpVal, tooShort]
                · have size : ¬ left.val < 8 := short
                  have enough : 40 + (up_u.val - 40) + 8 ≤ q.length := by omega
                  simp [short, eligible, quotedTransportEligible, tcpVal, enough]
              · have notTcp : pr_u.val ≠ 6 := by
                  intro equal
                  exact isTcp (by rw [tcp]; exact UScalar.eq_of_val_eq equal)
                simp [isTcp, eligible, quotedTransportEligible, notTcp]
            by_cases qualified : eligible = true
            · have hpkt_w : wire pkt.val = (wire d.val).take (limit6 (wire d.val)) := by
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
              have wireFacts : RfcFormIpReading.ipErroredWire errored := by
                have len40 : 40 ≤ (wire d.val).length := by rw [wire_length]; exact h40
                have fits : at_.val + 8 ≤ d.length := by omega
                obtain ⟨kind, code, rest⟩ :=
                  IpLayerWireFacts.icmp_read_fields_wire d at_ im readIm fits
                have qeq : (wire pkt.val).drop (at_.val + 8) = wire qsl.val := by
                  rw [hqsl_w, hpkt_w]
                  simp only [q, m, slice, List.drop_take, List.drop_drop]
                  congr 1
                have castU : (UScalar.cast .U16 up_u : U16).val = up_u.val % 65536 := by
                  rw [UScalar.cast_val_eq]
                  rfl
                unfold RfcFormIpReading.ipErroredWire
                simp only [IpLayerWireFacts.ipWire_eq, errored, hi3_v, hi5_v, hi6_v, qeq]
                refine ⟨?_, ?_, ?_, ?_, hb0_w', ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
                · rw [kind, hpkt_w, IpLayerWireFacts.byteAt_take _ _ _ (by omega)]
                · rw [code, hpkt_w, IpLayerWireFacts.byteAt_take _ _ _ (by omega)]
                · rw [rest, hpkt_w, IpLayerWireFacts.slice_take _ _ _ _ (by omega)]
                · rw [wire_length]
                  exact hpkt_l.symm
                · rw [hsrc_w']
                  exact IpLayerWireFacts.source6_natBytes _ len40 h.source hsrc
                · rw [hdst_w']
                  exact IpLayerWireFacts.destination6_natBytes _ len40 h.destination hdst
                · rw [hqsl_w]
                  exact IpLayerWireFacts.source6_natBytes q hq40 orig.source hfx.source_eq
                · rw [hqsl_w]
                  exact IpLayerWireFacts.destination6_natBytes q hq40 orig.destination hfx.destination_eq
                · rw [hi4_v, hat8_val]
                  omega
                · rw [castU, hi4_v, hat8_val]
                  omega
                · rw [hqsl_w, hi4_v, hat8_val, show at_.val + 8 + up_u.val - (at_.val + 8) - 40 = up_u.val - 40 by omega]
                  exact hcu0
              refine ⟨some u, by rw [hq_eq, v6_if_t qualified], pr_u.val, up_u.val - 40,
                { len_ge_40 := hq40, version_6 := hqv6, chain_upper := hcu0, invoking := hinv_s,
                  not_icmp := hne_pr.1, not_esp := hne_pr.2.1, not_ah := hne_pr.2.2, eligible := qualified,
                  read := ⟨rfl, ?_⟩ }⟩
              unfold ReadError6 error6 control6
              dsimp only [u]
              rw [hi3_v, hi5_v, hi6_v, hpkt_l, hsrc_w', hdst_w', hhdr_w', hbytes_w', hoh_w', hqd_w']
              exact ⟨h40_at, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, hdhl.symm, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, IpLayerCoherent.reading_of_coherent carrier, wireFacts⟩
            · exact ⟨none, by rw [hq_eq, v6_if_f qualified], Or.inr
                ⟨pr_u.val, up_u.val - 40,
                  { len_ge_40 := hq40, version_6 := hqv6, chain_upper := hcu0, invoking := hinv_s,
                    excluded := Or.inr (Bool.eq_false_iff.mpr qualified) }⟩⟩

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

/-- An IPv6 Echo Reply `out` from `from_` to `to_` carrying `pay`, whose packet is
`pk` with the ICMPv6 message at `off`. -/
structure EchoReplyBuilt (hop_limit : U8) (to_ from_ : U128)
    (req : fictionet_proto_ip.icmp.Echo) (pay : Slice U8)
    (out : Bytes) (pk : Ipv6Packet) (off : Nat) : Prop where
  length_ge : 48 + pay.length ≤ out.length
  version : v6Version out = 6
  source : v6Src out = from_.val
  destination : v6Dst out = to_.val
  traffic_class : trafficClass6 out = 0
  encodes : (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out)
  pk_traffic_class : pk.header.trafficClass = 0
  pk_flow_label : pk.header.flowLabel = 0
  pk_hop_limit : pk.header.hopLimit.toNat = hop_limit.val
  pk_source : pk.header.src = from_.bv
  pk_destination : pk.header.dst = to_.bv
  pk_tail : pk.tail = .upper nhIcmpv6 off
  icmp_encodes : Icmp6Encodes from_.bv to_.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire pay.val)) pk.body

/-- Pure wire-packet witness for an IPv6 Echo Reply with arbitrary payload `pay`
fitting in a 32-bit IPv6 packet (`16 + pay.length < 2^32` and `8 + pay.length ≤ Usize.max`).
Uses a standard 40-byte header when `8 + pay.length ≤ 65535`, and a 40-byte header +
8-byte Hop-by-Hop Jumbo Payload option when `65535 < 8 + pay.length`. -/
theorem v6_build_echo_reply_witness (hop_limit : U8) (to_ from_ : U128)
    (req : fictionet_proto_ip.icmp.Echo) (pay : Slice U8)
    (hpay_u : 8 + pay.length ≤ Usize.max)
    (hpay_32 : 16 + pay.length < 2 ^ 32) :
    ∃ (out : Bytes) (pk : Ipv6Packet) (off : Nat), EchoReplyBuilt hop_limit to_ from_ req pay out pk off := by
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
    simp only [bind_ok]
    rw [show fictionet_proto_ip.icmp.sent_length (.V6EchoReply req) = ok (.Ok 8#usize) from rfl, bind_ok]
    simp only [bind_ok]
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
  have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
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
      dsimp only at hspec6
      have hw6 := IpLayerWire.Ipv6HeaderWritten.of hspec6
      have hv := hw6.version_6; have htc := hw6.traffic_class_eq
      have hsrc_w := hw6.src_eq; have hdst_w := hw6.dst_eq; have henc_fn := hw6.encoded
      have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
      obtain ⟨pk, hpk⟩ :=
        henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
          (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
          (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
      have henc_pk := hpk.encodes; have hptc := hpk.traffic_class_eq; have hpfl := hpk.flow_label_eq
      have hphl := hpk.hop_limit_eq; have hpsrc := hpk.src_eq; have hpdst := hpk.dst_eq
      have hpexts := hpk.exts_eq; have hptail := hpk.tail_eq; have hpbody := hpk.body_eq
      refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
        BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
        BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
        hpexts, by rw [hicmp58] at hptail; exact hptail,
        by rw [hpbody]; change (wire out5.val).drop 40 = body; rw [← wire_drop, hout5_drop40]⟩
    obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, _, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
    have hnh58_f : v6NextHeader (wire out6.val) = nhIcmpv6 := by
      have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
      rw [hw6_ok, WP.spec_ok] at hspec6
      dsimp only at hspec6
      simpa [wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using (IpLayerWire.Ipv6HeaderWritten.of hspec6).next_header_eq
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
    exact ⟨wire out6.val, pk, 40,
      { length_ge := by rw [wire_length]; show 48 + pay.length ≤ out6.length; omega
        version := hv6_f
        source := hsrc_f
        destination := hdst_f
        traffic_class := htc0
        encodes := henc_all
        pk_traffic_class := h1
        pk_flow_label := h2
        pk_hop_limit := h3
        pk_source := h4
        pk_destination := h5
        pk_tail := h7
        icmp_encodes := by rw [hbody]; exact hx_enc }⟩
  · -- Jumbogram Echo Reply (`65535 < 8 + pay.length`, `16 + pay.length < 2^32`):
    -- 40-byte fixed header (`payload_len = 0, next_header = 0`) + 8-byte HBH Jumbo Payload option + `body`:
    let L : Nat := 16 + pay.length
    have hL_gt : 65535 < L := by omega
    have hL_lt : L < 2 ^ 32 := hpay_32
    let hbh : Bytes := [58, 0, 194, 4] ++ natBytes 4 L
    let hdr8 : Bytes := [0x60, 0, 0, 0, 0, 0, 0, UInt8.ofBitVec hop_limit.bv]
    let hdr40 : Bytes := hdr8 ++ natBytes 16 from_.val ++ natBytes 16 to_.val
    let out : Bytes := hdr40 ++ hbh ++ body
    have hhbh_len : hbh.length = 8 := by simp [hbh]
    have hhdr8_len : hdr8.length = 8 := rfl
    have hhdr_len : hdr40.length = 40 := by simp [hdr40, hhdr8_len]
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
      rw [h1, beNat_append_left _ _ 8 16 (by simp [hhdr8_len]),
        beNat_append_right _ _ 8 16 (by rw [hhdr8_len]), hhdr8_len, Nat.sub_self, beNat_natBytes]
      exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] using u128_lt from_)
    have hdst_o : v6Dst out = to_.val := by
      unfold v6Dst
      have h1 : out = hdr40 ++ (hbh ++ body) := by simp [out, List.append_assoc]
      have h24 : (hdr8 ++ natBytes 16 from_.val).length = 24 := by simp [hhdr8_len]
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
      simp only [Nat.mul_zero, Nat.add_zero, show 40 + L ≥ 48 by omega,
        true_and, ↓reduceIte, hslice42]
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
      rw [walkOptions.eq_def]; simp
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
      simp only [not_true_eq_false, and_false,
        ↓reduceIte, show ¬ (hbh ++ body).length < 2 by rw [List.length_append, hhbh_len]; omega,
        hbh_b0, hbh_b1,
        show 8 + 8 * 0 - 2 = 6 from rfl, show 40 + (8 + 8 * 0) = 48 from rfl, hbh_sl]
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
      have hsrc_bv : BitVec.ofNat 128 from_.val = from_.bv := BitVec.eq_of_toNat_eq (by simp)
      have hdst_bv : BitVec.ofNat 128 to_.val = to_.bv := BitVec.eq_of_toNat_eq (by simp)
      have hbody_sl : slice out 48 (40 + L - 48) = body := by
        unfold slice
        rw [show out.drop 48 = (out.drop 40).drop 8 by rw [List.drop_drop], hout_drop40,
          List.drop_append, List.drop_eq_nil_of_le (by rw [hhbh_len]), List.nil_append, hhbh_len,
          Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [hbody_len]; omega)]
      simp only [show 40 + L ≥ 40 ∧ 40 + L ≥ 40 + L ∧ (6 : Nat) = 6 by omega, 
        Ipv6Tail.offset, hsrc_bv, hdst_bv, hbody_sl]; rfl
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
      simp only [show ¬ (0 : Nat) = nhFragment by decide, 
        show ¬ (hbh ++ body).length < 2 by rw [List.length_append, hhbh_len]; omega,
        hbh_b1, extSize, show 8 + 8 * 0 = 8 from rfl,
        ↓reduceIte, hbh_b0]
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
    exact ⟨out, pk, 48,
      { length_ge := by rw [hout_len]; omega
        version := hv6_o
        source := hsrc_o
        destination := hdst_o
        traffic_class := htc6_o
        encodes := henc_all
        pk_traffic_class := rfl
        pk_flow_label := rfl
        pk_hop_limit := by simp [pk]
        pk_source := rfl
        pk_destination := rfl
        pk_tail := rfl
        icmp_encodes := hx_enc }⟩

end IpLayerV6
