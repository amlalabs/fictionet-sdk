import RouterAcceptance.Messages
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Contained.Packets.Header
import RouterProofs.Effect.Message.Write6
import RouterProofs.Effect.Message.WriteRedirect
import Ipv6Write
import IcmpWrite
import IcmpChecksum
import LinkRfc
import CodecMeaning.Emit
import CodecMeaning.Checksum.Folding

/-! # IPv6 ICMP error and Redirect message encoding

Semantic specifications for `message.{message6, outgoing, write6, write_redirect}`
and `icmp.encode_v6`, matching `RouterAccept.{header6, Icmp, View.TellsError,
View.TellsRedirect}`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept
open RouterProofs.Contained.Packets

set_option autoImplicit false

namespace RouterProofs.Contained.Messages

/-! ## Shared checksum and IPv6 header helpers -/

/-- `FictionetSpec.Ip.beNat` on `l.map (UInt8.ofBitVec ·.bv)` equals `Wire.beNat (part l i n)`. -/
theorem beNat_spec_eq_wire (l : Octets) (i n : Nat) (h : i + n ≤ l.length) :
    FictionetSpec.Ip.beNat (l.map fun x => UInt8.ofBitVec x.bv) i n = Wire.beNat (part l i n) := by
  induction n with
  | zero => simp [FictionetSpec.Ip.beNat, part, Wire.beNat]
  | succ n ih =>
    have hlt : i + n < l.length := by omega
    rw [FictionetSpec.Ip.beNat, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change FictionetSpec.Ip.beNat (l.map fun x => UInt8.ofBitVec x.bv) i n * 256 +
      FictionetSpec.Ip.byteAt (l.map fun x => UInt8.ofBitVec x.bv) (i + n) = _
    rw [ih (by omega), Ipv6Write.byteAt_w l (i + n) hlt]
    have hps : part l i (n + 1) = part l i n ++ [l[i + n]!] := by
      unfold part
      have hlt' : n < (l.drop i).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt', List.getElem_drop, getElem!_pos l (i + n) hlt]
    rw [hps, Wire.beNat_append_byte]

private theorem setSlice_eq {α : Type} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  simp only [List.setSlice!, Nat.min_eq_left (by omega : s.length ≤ l.length - i), List.take_length]

/-- Any even-aligned checksum field populated with `Wire.internetChecksum`
satisfies `RouterAccept.Holds`. -/
theorem holds_of_internetChecksum {a b : Octets} {c0 c1 : U8}
    (ha : a.length % 2 = 0)
    (hc : c0.val * 256 + c1.val = Wire.internetChecksum (a ++ [0#u8, 0#u8] ++ b)) :
    Holds (a ++ [c0, c1] ++ b) := by
  unfold Holds Wire.onesSum
  rw [List.append_assoc, Wire.words16_sum_append a _ ha, Wire.words16_sum_append [c0, c1] b (by simp)]
  have hzero : (Wire.words16 (a ++ [0#u8, 0#u8] ++ b)).sum =
      (Wire.words16 a).sum + (Wire.words16 b).sum := by
    rw [List.append_assoc, Wire.words16_sum_append a _ ha, Wire.words16_sum_append [0#u8, 0#u8] b rfl]
    simp [Wire.words16]
  have hw2 : (Wire.words16 [c0, c1]).sum = c0.val * 256 + c1.val := by simp [Wire.words16]
  rw [hw2, hc, Wire.internetChecksum, Wire.onesSum, hzero]
  have hlt := Wire.foldCarries_lt ((Wire.words16 a).sum + (Wire.words16 b).sum)
  have hfeq := Wire.foldCarries_eq ((Wire.words16 a).sum + (Wire.words16 b).sum)
  rw [Wire.foldCarries_eq]; split <;> (split at hfeq <;> omega)

/-- The leading 4-byte word of an IPv6 fixed header with zero flow label equals
the 2-byte version/traffic-class prefix followed by two zero octets. -/
theorem beBytes4_v6_header (tos : Nat) :
    Wire.beBytes 4 (1610612736 + tos * 2 ^ 20 + 0) =
      Wire.beBytes 2 (0x6000 + tos * 16) ++ [0#u8, 0#u8] := by
  have h0 : (0#u8 : U8).val = 0 := rfl
  simp only [Wire.beBytes, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_,
    UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_⟩
  all_goals rw [Wire.byte_val]; first | (rw [Wire.byte_val]; omega) | (rw [h0]; omega)

/-- `ipv6.write` with zero flow label and Next Header 58 writes `RouterAccept.header6`
followed by the existing payload `out.val.drop 40`. -/
theorem ipv6_write_header6 (out : Slice U8) (tos hops : U8) (src dst : U128)
    (h40 : 40 ≤ out.length) (hmax : out.length - 40 ≤ 65535) :
    fictionet_proto_ip.ipv6.write out
      { traffic_class := tos, flow_label := 0#u32,
        next_header := fictionet_proto_ip.ipv6.ICMPV6, hop_limit := hops,
        source := src, destination := dst } ⦃ r =>
      r.1 = true ∧ r.2.length = out.length ∧
      r.2.val = header6 tos.val (out.length - 40) hops.val
        (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) ++ out.val.drop 40 ⦄ := by
  have hfl : (0#u32 : U32).val < 2 ^ 20 := by decide
  have hnh : fictionet_proto_ip.ipv6.ICMPV6 = 58#u8 := by unfold fictionet_proto_ip.ipv6.ICMPV6; rfl
  apply WP.spec_mono (Ipv6Write.ipv6_write_ok out _ h40 hmax hfl)
  rintro ⟨flag, r2⟩ ⟨hflag, hlen, hval⟩
  dsimp only at hflag hlen hval; refine ⟨hflag, hlen, ?_⟩; unfold header6
  rw [hval, show (0#u32 : U32).val = 0 from rfl, beBytes4_v6_header tos.val, hnh, Wire.byte_val_self hops]

/-- The RFC 8200 ICMPv6 pseudo-header in `rfc/ip` equals `RouterAccept.pseudo`. -/
theorem toWire_pseudoHeader6 (s d : U128) (len : Nat) :
    FictionetSpec.Ip.toWire
        (FictionetSpec.Ip.pseudoHeader6 s.bv d.bv len FictionetSpec.Ip.nhIcmpv6) =
      pseudo len (Wire.beBytes 16 s.val) (Wire.beBytes 16 d.val) := by
  have hnat : ∀ (n x : Nat),
      (FictionetSpec.Ip.natBytes n x).map (fun b => (⟨b.toBitVec⟩ : U8)) = Wire.beBytes n x := by
    intro n x
    change FictionetSpec.Ip.toWire (FictionetSpec.Ip.natBytes n x) = Wire.beBytes n x
    rw [IcmpChecksum.natBytes_wire, IcmpChecksum.toWire_wire]
  unfold FictionetSpec.Ip.pseudoHeader6 pseudo FictionetSpec.Ip.toWire
  simp only [List.map_append]
  have h58 : ([0, 0, 0, UInt8.ofNat FictionetSpec.Ip.nhIcmpv6] : List UInt8).map
      (fun x => (⟨x.toBitVec⟩ : U8)) = Wire.beBytes 4 58 := by decide
  rw [hnat 16 s.bv.toNat, hnat 16 d.bv.toNat, hnat 4 len, h58]
  simp only [List.append_assoc]; rfl

/-- `icmp.seal6` on a slice of at least 4 octets establishes `Holds (pseudo ... ++ m')`
and preserves every octet outside bytes 2 and 3. -/
theorem icmp6_seal_holds (s d : U128) (m : Slice U8) (h4 : 4 ≤ m.length) :
    fictionet_proto_ip.icmp.seal6 s d m ⦃ r =>
      r.1 = true ∧ r.2.length = m.length ∧
      Holds (pseudo r.2.length (Wire.beBytes 16 s.val) (Wire.beBytes 16 d.val) ++ r.2.val) ∧
      ∀ i, i < m.length → i ≠ 2 → i ≠ 3 → r.2.val[i]! = m.val[i]! ⦄ := by
  have hml : m.val.length = m.length := rfl
  apply WP.spec_mono (IcmpChecksum.icmp6_seal s d m)
  rintro ⟨flag, r2⟩ ⟨hlen, _, hok⟩
  dsimp only at hlen hok
  have hr2l : r2.val.length = r2.length := rfl
  obtain ⟨hflag, hwc, hbytes⟩ := hok h4
  refine ⟨hflag, hlen, ?_, ?_⟩
  · have hcv := IcmpWrite.checksum_verifies_of_withChecksum _ 42 rfl (by
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
        FictionetSpec.Ip.pseudoHeader6, FictionetSpec.Ip.natBytes, List.length_range, hr2l]
      omega) hwc
    unfold FictionetSpec.Ip.ChecksumVerifies at hcv
    have htw : FictionetSpec.Ip.toWire
        (FictionetSpec.Ip.pseudoHeader6 s.bv d.bv
          (r2.val.map fun x => UInt8.ofBitVec x.bv).length FictionetSpec.Ip.nhIcmpv6 ++
          (r2.val.map fun x => UInt8.ofBitVec x.bv)) =
        pseudo r2.length (Wire.beBytes 16 s.val) (Wire.beBytes 16 d.val) ++ r2.val := by
      unfold FictionetSpec.Ip.toWire; rw [List.map_append]
      rw [show (r2.val.map fun x => UInt8.ofBitVec x.bv).length = r2.length by simp [Slice.length]]
      change FictionetSpec.Ip.toWire _ ++ FictionetSpec.Ip.toWire _ = _
      rw [toWire_pseudoHeader6 s d r2.length, IcmpChecksum.toWire_wire r2.val]
    rw [htw] at hcv; exact hcv
  · intro i hi h2 h3
    have hb := hbytes i h2 h3
    rw [Ipv6Write.byteAt_w r2.val i (by show i < r2.length; omega), Ipv6Write.byteAt_w m.val i hi] at hb
    exact UScalar.eq_of_val_eq hb

/-! ## `message.message6`, `message.outgoing`, and `icmp.encode_v6` -/

/-- The `(type, code, rest)` triple of an ICMPv6 error produced by `message.message6`. -/
def report6Fields : message.Report → Nat × Nat × Octets
  | .Refused => (1, 1, Wire.beBytes 4 0)
  | .StaysOnLink => (1, 2, Wire.beBytes 4 0)
  | .NoAnswer => (1, 3, Wire.beBytes 4 0)
  | .OutOfHops => (3, 0, Wire.beBytes 4 0)
  | .TooBig mtu => (2, 0, Wire.beBytes 4 mtu.val)
  | _ => (1, 0, Wire.beBytes 4 0)

/-- The `icmp.Message` value returned by `message.message6`. -/
def message6Val : message.Report → fictionet_proto_ip.icmp.Message
  | .Refused => .V6DestinationUnreachable 1#u8
  | .StaysOnLink => .V6DestinationUnreachable 2#u8
  | .NoAnswer => .V6DestinationUnreachable 3#u8
  | .OutOfHops => .V6TimeExceeded 0#u8
  | .TooBig mtu => .V6PacketTooBig mtu
  | _ => .V6DestinationUnreachable 0#u8

theorem message6_exact (report : message.Report) :
    message.message6 report = ok (message6Val report) := by
  unfold message.message6 message6Val
  cases report <;> rfl

theorem outgoing_exact (src dst : U128) (hop_limit : U8) :
    message.outgoing src dst hop_limit = ok
      { traffic_class := 0#u8, flow_label := 0#u32,
        next_header := fictionet_proto_ip.ipv6.ICMPV6,
        hop_limit := hop_limit, source := src, destination := dst } := by
  unfold message.outgoing
  rfl

private theorem message6Val_wire (report : message.Report)
    {ty co : Nat} {rest : Octets} (hrf : report6Fields report = (ty, co, rest)) :
    let m := message6Val report
    fictionet_proto_ip.icmp.kind_and_code m = ok (.V6, Wire.byte ty, Wire.byte co) ∧
    fictionet_proto_ip.icmp.check_sent_code .V6 (Wire.byte ty) (Wire.byte co) = ok (.Ok ()) ∧
    fictionet_proto_ip.icmp.sent_length m = ok (.Ok 8#usize) ∧
    IcmpWrite.fieldsOf m = rest := by
  have hchk6 : ∀ (ty co : Nat), (ty = 1 ∧ co ≤ 6) ∨ (ty = 2 ∧ co = 0) ∨ (ty = 3 ∧ co ≤ 1) →
      fictionet_proto_ip.icmp.check_sent_code .V6 (Wire.byte ty) (Wire.byte co) = ok (.Ok ()) := by
    intro ty co h; unfold fictionet_proto_ip.icmp.check_sent_code; dsimp only; split
    · rename_i e; have hv : (Wire.byte ty).val = 4 := by rw [e]; decide
      rw [Wire.byte_val] at hv; omega
    · rename_i e; have hv : (Wire.byte ty).val = 3 := by rw [e]; decide
      rw [Wire.byte_val] at hv; simp only [Std.bind_ok]
      exact ite_eq_left ((UScalar.le_equiv _ _).mpr (by rw [Wire.byte_val]; change _ ≤ 1; omega))
    · rename_i e; have hv : (Wire.byte ty).val = 1 := by rw [e]; decide
      rw [Wire.byte_val] at hv; simp only [Std.bind_ok]
      exact ite_eq_left ((UScalar.le_equiv _ _).mpr (by rw [Wire.byte_val]; change _ ≤ 6; omega))
    · rename_i e; have hv : (Wire.byte ty).val = 2 := by rw [e]; decide
      rw [Wire.byte_val] at hv; simp only [Std.bind_ok]
      exact ite_eq_left ((UScalar.le_equiv _ _).mpr (by rw [Wire.byte_val]; change _ ≤ 0; omega))
    · rename_i e; have hv : (Wire.byte ty).val = 128 := by rw [e]; decide
      rw [Wire.byte_val] at hv; omega
    · rename_i e; have hv : (Wire.byte ty).val = 129 := by rw [e]; decide
      rw [Wire.byte_val] at hv; omega
    · rename_i _ h3 h1 h2 _ _
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd (UScalar.eq_of_val_eq (by decide)) h1
      · exact absurd (UScalar.eq_of_val_eq (by decide)) h2
      · exact absurd (UScalar.eq_of_val_eq (by decide)) h3
  cases report <;> (
    simp only [report6Fields, Prod.mk.injEq] at hrf; rcases hrf with ⟨rfl, rfl, rfl⟩
    dsimp only [message6Val, IcmpWrite.fieldsOf]
    exact ⟨rfl, hchk6 _ _ (by omega), rfl, rfl⟩)

private theorem icmp_write_message6 (report : message.Report)
    {ty co : Nat} {rest : Octets} (hrf : report6Fields report = (ty, co, rest))
    (s : Slice U8) (h8 : 8 ≤ s.length) :
    ∃ s1, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := message6Val report } s =
      ok (.Ok 8#usize, s1) ∧
      s1.length = s.length ∧
      s1.val = [Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest ++ s.val.drop 8 := by
  obtain ⟨hkc, hchk, hslen, hfields⟩ := message6Val_wire report hrf
  have hrest_len : rest.length = 4 := by
    cases report <;> simp only [report6Fields, Prod.mk.injEq] at hrf <;>
      rcases hrf with ⟨_, _, rfl⟩ <;> simp [Wire.length_beBytes]
  have hnm : fictionet_proto_ip.icmp.check_next_hop_mtu (message6Val report) = ok (.Ok ()) := by
    cases report <;> rfl
  obtain ⟨⟨r, s1⟩, htail, hpost⟩ := Library.ok_of_spec
    (IcmpWrite.write_tail s (Wire.byte ty) (Wire.byte co) 0#u16 (message6Val report) 8#usize
      (by rw [hfields, hrest_len]; rfl))
  cases r with
  | Err e =>
    exfalso; have := hpost.2.1; have h8v : (8#usize : Usize).val = 8 := rfl; omega
  | Ok n =>
    obtain ⟨rfl, _, hlen, hval⟩ := hpost
    refine ⟨s1, ?_, hlen, ?_⟩
    · unfold fictionet_proto_ip.icmp.write
      simp only [hkc, Std.bind_ok, Std.uncurry_apply_pair, hchk,
        core.result.Result.Insts.CoreOpsTry.branch, hnm, hslen]
      exact htail
    · rw [hval, hfields]; rfl

/-- `icmp.encode_v6` for any `message6Val report` fills an exact-sized slice
`8 + quote.length` with a valid `RouterAccept.Icmp true` message. -/
theorem icmp_encode_v6_message6 (src dst : U128) (report : message.Report)
    (quote out : Slice U8) (h8 : 8 + quote.length = out.length) :
    fictionet_proto_ip.icmp.encode_v6 src dst (message6Val report) quote out ⦃ r =>
      r.1 = .Ok (Slice.len out) ∧ r.2.length = out.length ∧
      let (ty, co, rest) := report6Fields report
      Icmp true ty co rest quote.val (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) r.2.val ⦄ := by
  have houtl : out.val.length = out.length := rfl
  have hql : quote.val.length = quote.length := rfl
  have hout_lenv : (Slice.len out).val = out.length := Slice.len_val out
  have hq_lenv : (Slice.len quote).val = quote.length := Slice.len_val quote
  rcases hrf : report6Fields report with ⟨ty, co, rest⟩
  obtain ⟨hkc, hchk, hslen, _⟩ := message6Val_wire report hrf
  have hrest_len : rest.length = 4 := by
    cases report <;> simp only [report6Fields, Prod.mk.injEq] at hrf <;>
      rcases hrf with ⟨_, _, rfl⟩ <;> simp [Wire.length_beBytes]
  unfold fictionet_proto_ip.icmp.encode_v6
  simp only [hkc, Std.bind_ok, Std.uncurry_apply_pair, hchk,
    core.result.Result.Insts.CoreOpsTry.branch, hslen]
  have hnotlt : ¬ Slice.len out < 8#usize := by scalar_tac
  rw [ite_eq_right hnotlt]
  step as ⟨i3, hi3⟩
  have hnotgt : ¬ Slice.len quote > i3 := by scalar_tac
  rw [ite_eq_right hnotgt]
  step as ⟨total, htotal⟩
  have htot_eq : total = Slice.len out := UScalar.eq_of_val_eq (by rw [Slice.len_val]; omega)
  step as ⟨s, back, hs, hsl, hback⟩
  obtain ⟨s1, hs1_wr, hs1_len, hs1_val⟩ := icmp_write_message6 report hrf s (by omega)
  rw [hs1_wr, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [Std.bind_ok]
  have hs_eq : s.val = out.val := by
    rw [hs]; simp [List.slice, htot_eq]
  have hs1_bytes : s1.val = [Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest ++ out.val.drop 8 := by
    rw [hs1_val, hs_eq]
  have hback1_val : (back s1).val = [Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest ++ out.val.drop 8 := by
    rw [hback, setSlice_eq out.val s1.val 0 (by show 0 + s1.length ≤ out.length; omega),
      List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by show out.length ≤ s1.length; omega), List.append_nil, hs1_bytes]
  have hlen1 : (back s1).length = out.length := by
    show (back s1).val.length = out.val.length
    rw [hback1_val]; simp [Wire.length_beBytes, hrest_len]; omega
  step as ⟨s2, back1, _, hsl2, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 quote (by omega) as ⟨s3, hs3⟩
  have hback2_val : (back1 s3).val = [Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest ++ quote.val := by
    rw [hback1, Slice.setSlice!_val, hs3, hback1_val,
      setSlice_eq _ quote.val 8 (by
        simp only [List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes,
          hrest_len, List.length_drop, houtl, hql]; omega)]
    have hpre8 : ([Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest ++ out.val.drop 8).take 8 =
        [Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest := by
      rw [List.take_append_of_le_length (by simp [Wire.length_beBytes, hrest_len]),
        List.take_of_length_le (by simp [Wire.length_beBytes, hrest_len])]
    have hdrop_end : ([Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest ++ out.val.drop 8).drop
        (8 + quote.val.length) = [] := List.drop_eq_nil_of_le (by
      simp only [List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes,
        hrest_len, List.length_drop, houtl, hql]; omega)
    rw [hpre8, hdrop_end, List.append_nil]
  have hlen2 : (back1 s3).length = out.length := by
    show (back1 s3).val.length = out.val.length
    rw [hback2_val]
    simp only [List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes,
      hrest_len, hql]; omega
  step as ⟨s4, back2, hs4, hsl4, hback2⟩
  have hb2l : (back1 s3).val.length = out.length := hlen2
  have hs4_eq : s4.val = (back1 s3).val := by
    rw [hs4]; simp [List.slice, htot_eq, ← hb2l]
  step with icmp6_seal_holds src dst s4 (by omega) as ⟨_, s5, _, hs5_len, hs5_holds, hs5_bytes⟩
  have hs5l : s5.val.length = s5.length := rfl
  have hback3_val : (back2 s5).val = s5.val := by
    rw [hback2, setSlice_eq (back1 s3).val s5.val 0 (by show 0 + s5.length ≤ (back1 s3).length; omega),
      List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by show (back1 s3).length ≤ s5.length; omega), List.append_nil]
  have hs5_len_out : s5.length = out.length := by omega
  refine ⟨by rw [htot_eq], by show (back2 s5).val.length = out.val.length; rw [hback3_val]; exact hs5_len_out, ?_⟩
  rw [hback3_val]
  refine ⟨[s5.val[2]!, s5.val[3]!], rfl, ?_, hs5_holds⟩
  have hlen_rhs : ([Wire.byte ty, Wire.byte co] ++ [s5.val[2]!, s5.val[3]!] ++ rest ++ quote.val).length =
      s5.val.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hrest_len]
    show 2 + 2 + 4 + quote.length = s5.length; omega
  apply List.ext_getElem hlen_rhs.symm
  intro idx hi1 _
  have hi_s4 : idx < s4.length := by omega
  by_cases h2 : idx = 2
  · subst h2; simp [getElem!_pos s5.val 2 hi1]
  · by_cases h3 : idx = 3
    · subst h3; simp [getElem!_pos s5.val 3 hi1]
    · have hsame := hs5_bytes idx hi_s4 h2 h3
      rw [getElem!_pos s5.val idx hi1, getElem!_pos s4.val idx hi_s4] at hsame
      rw [hsame]
      have heq_idx : s4.val[idx]'hi_s4 =
          ([Wire.byte ty, Wire.byte co] ++ Wire.beBytes 2 0 ++ rest ++ quote.val)[idx]'(by
            simp [Wire.length_beBytes, hrest_len]; omega) := by
        simp only [hs4_eq, hback2_val]
      rw [heq_idx]
      by_cases hlt2 : idx < 2
      · simp only [List.append_assoc]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      · have hwb2 : Wire.beBytes 2 0 = [0#u8, 0#u8] := by decide
        simp only [hwb2, List.cons_append, List.nil_append]
        rcases Nat.exists_eq_add_of_le (by omega : 4 ≤ idx) with ⟨m, rfl⟩
        simp only [Nat.add_comm 4 m, List.getElem_cons_succ]

/-! ## `message.write6` -/

theorem write6_semantic (octets : Slice U8) (report : message.Report)
    (src dst : U128) (out : Slice U8)
    (h48 : 48 ≤ out.length) (hmax : out.length ≤ 1280)
    (hquote : out.length - 48 ≤ octets.length) :
    message.write6 octets report src dst out ⦃ r =>
      r.1 = true ∧ r.2.length = out.length ∧ r.2.length ≤ 1280 ∧
      ∃ quote msg, quote <+: octets.val ∧ quote.length = out.length - 48 ∧
        let (ty, co, rest) := report6Fields report
        Icmp true ty co rest quote (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) msg ∧
        r.2.val = header6 0 msg.length 64 (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) ++ msg ⦄ := by
  have houtl : out.val.length = out.length := rfl
  have hoctl : octets.val.length = octets.length := rfl
  have hlen_out : (Slice.len out).val = out.length := Slice.len_val out
  have hh : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hhops : (message.HOPS : U8).val = 64 := by unfold message.HOPS; rfl
  unfold message.write6
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨quote, hquote_val, _⟩
  have hq_take : quote.val = octets.val.take (out.length - 48) := by
    rw [hquote_val]; simp only [List.slice, List.drop_zero, Nat.sub_zero]
    exact congrArg octets.val.take (by omega)
  have hq_len : quote.length = out.length - 48 := by
    show quote.val.length = _; rw [hq_take, List.length_take]; omega
  step as ⟨body, back, _, hbody_len, hback⟩
  rw [message6_exact report, Std.bind_ok]
  step with icmp_encode_v6_message6 src dst report quote body (by omega)
    as ⟨res1, body1, hres1, hbody1_len, hbody1_icmp⟩
  rw [hres1]; dsimp only
  have hback_drop : (back body1).val.drop 40 = body1.val := by
    have hdrop : out.val.drop (40 + body1.val.length) = [] :=
      List.drop_eq_nil_of_le (by show out.length ≤ 40 + body1.length; omega)
    rw [hback, hh, setSlice_eq out.val body1.val 40 (by show 40 + body1.length ≤ out.length; omega),
      hdrop, List.append_nil]
    exact List.drop_left' (by rw [List.length_take]; omega)
  have hback_len : (back body1).length = out.length := by
    show (back body1).val.length = out.val.length
    rw [hback, List.length_setSlice!]
  rw [outgoing_exact src dst message.HOPS, Std.bind_ok]
  apply WP.spec_mono (ipv6_write_header6 (back body1) 0#u8 message.HOPS src dst (by omega) (by omega))
  rintro ⟨flag, out2⟩ ⟨hflag, hout2_len, hout2_val⟩
  dsimp only at hflag hout2_len hout2_val ⊢
  refine ⟨hflag, hout2_len.trans hback_len, by omega, quote.val, body1.val,
    by rw [hq_take]; exact List.take_prefix _ _, hq_len, hbody1_icmp, ?_⟩
  rw [hout2_val, hback_drop, hhops, show (0#u8 : U8).val = 0 from rfl, hback_len]
  have hmlen : body1.val.length = out.length - 40 := by show body1.length = _; omega
  rw [hmlen]

/-! ## `message.write_redirect` -/

private theorem link_toWire_ofWire (l : Octets) :
    (l.map Link.ofWire).map Link.toWire = l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [List.map_cons]
    exact congrArg (b :: ·) ih

private theorem link_ip6At_eq_beBytes {l : Octets} {i : Nat} {x : U128}
    (h16 : i + 16 ≤ l.length)
    (h : Link.Nd.ip6At (l.map Link.ofWire) i =
      Link.Nd.ip6At ((Wire.beBytes 16 x.val).map Link.ofWire) 0) :
    part l i 16 = Wire.beBytes 16 x.val := by
  have hl1 : (part l i 16).length = 16 := by simp [part, List.length_take, List.length_drop]; omega
  apply List.ext_getElem (by rw [hl1, Wire.length_beBytes])
  intro k hk1 _
  have hk16 : k < 16 := by omega
  have hget := congrArg (fun v : Link.Nd.Ip6 => Link.toWire (v[k]'hk16)) h
  simp only [Link.Nd.ip6At, Vector.getElem_ofFn, Nat.zero_add] at hget
  have hlt1 : i + k < (l.map Link.ofWire).length := by simp; omega
  have hlt2 : k < ((Wire.beBytes 16 x.val).map Link.ofWire).length := by
    simp [Wire.length_beBytes]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
    List.getElem?_eq_getElem hlt2, Option.getD_some, List.getElem_map] at hget
  have htw : ∀ b : U8, Link.toWire (Link.ofWire b) = b := fun _ => rfl
  rw [htw, htw] at hget
  have hpart : (part l i 16)[k]'hk1 = l[i + k]'(by omega) := by
    simp only [part, List.getElem_take, List.getElem_drop]
  rw [hpart]
  exact hget

private theorem link_pseudo_toWire (src dst : U128) (len : Nat) :
    (Link.Nd.pseudoHeader
        (Link.Nd.ip6At ((Wire.beBytes 16 src.val).map Link.ofWire) 0)
        (Link.Nd.ip6At ((Wire.beBytes 16 dst.val).map Link.ofWire) 0) len).map Link.toWire =
      pseudo len (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) := by
  have hvec : ∀ (x : U128),
      (Link.Nd.ip6At ((Wire.beBytes 16 x.val).map Link.ofWire) 0).toList.map Link.toWire =
        Wire.beBytes 16 x.val := by
    intro x
    apply List.ext_getElem (by simp [Wire.length_beBytes])
    intro k hk1 _
    have hk16 : k < 16 := by simp at hk1; exact hk1
    simp only [List.getElem_map, Vector.getElem_toList, Link.Nd.ip6At, Vector.getElem_ofFn,
      Nat.zero_add, List.getD_eq_getElem?_getD]
    have hlt : k < ((Wire.beBytes 16 x.val).map Link.ofWire).length := by
      simp [Wire.length_beBytes]; exact hk16
    simp only [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map]
    rfl
  have hu32 : (Link.u32 len).map Link.toWire = Wire.beBytes 4 len :=
    link_toWire_ofWire (Wire.beBytes 4 len)
  have h58 : ([0, 0, 0, 58] : Link.Bytes).map Link.toWire = Wire.beBytes 4 58 := by decide
  unfold Link.Nd.pseudoHeader pseudo
  simp only [List.map_append, hvec, hu32, h58, List.append_assoc]

private theorem list_take_split (W : Octets) (a b : Nat) (hab : a ≤ b) :
    W.take b = W.take a ++ part W a (b - a) := by
  have h1 : W.take b = (W.take b).take a ++ (W.take b).drop a := (List.take_append_drop a (W.take b)).symm
  rw [h1, List.take_take, Nat.min_eq_left hab, List.drop_take]
  rfl

private theorem list_two_eq {W : Octets} {i : Nat} (h : i + 2 ≤ W.length) :
    part W i 2 = [W[i]'(by omega), W[i + 1]'(by omega)] := by
  apply List.ext_getElem (by simp [part, List.length_take, List.length_drop]; omega)
  intro k hk1 _
  have hk2 : k < 2 := by simp [part, List.length_take, List.length_drop] at hk1; omega
  simp only [part, List.getElem_take, List.getElem_drop]
  match k, hk2 with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem redirect_icmp_from_rfc {W opts dstBytes : Octets} {target : Array U8 16#usize}
    {src dst : U128} {aboutDst : U128}
    (hW40 : 40 ≤ W.length)
    (hdst_bytes : Wire.beBytes 16 aboutDst.val = dstBytes)
    (hW0 : Link.byteAt (W.map Link.ofWire) 0 = 137)
    (hW1 : Link.byteAt (W.map Link.ofWire) 1 = 0)
    (hWbody : Link.Nd.bodyOf .redirect (W.map Link.ofWire) =
      .redirect
        (Link.Nd.ip6At ((Wire.beBytes 16 (core.num.U128.from_be_bytes target).val).map Link.ofWire) 0)
        (Link.Nd.ip6At ((Wire.beBytes 16 aboutDst.val).map Link.ofWire) 0))
    (hWdrop : (W.map Link.ofWire).drop 40 = opts.map Link.ofWire)
    (hWres : Link.Nd.fixedReservedZero .redirect (W.map Link.ofWire))
    (hWcs : Link.be16At (W.map Link.ofWire) 2 =
      Link.Nd.checksumFor
        { src := Link.Nd.ip6At ((Wire.beBytes 16 src.val).map Link.ofWire) 0,
          dst := Link.Nd.ip6At ((Wire.beBytes 16 dst.val).map Link.ofWire) 0,
          hopLimit := 255, extensionHeaders := [], checksumDestination := none }
        (W.map Link.ofWire)) :
    Icmp true 137 0 (Wire.beBytes 4 0) (target.val ++ dstBytes ++ opts)
      (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) W := by
  have hbyte : ∀ j (hj : j < W.length), (W[j]'hj).val = Link.byteAt (W.map Link.ofWire) j := by
    intro j hj
    simp only [Link.byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega : j < (W.map Link.ofWire).length),
      Option.getD_some, List.getElem_map, Link.ofWire]
    rfl
  have hW_0 : W[0]'(by omega) = Wire.byte 137 := UScalar.eq_of_val_eq (by rw [hbyte 0 (by omega), hW0]; rfl)
  have hW_1 : W[1]'(by omega) = Wire.byte 0 := UScalar.eq_of_val_eq (by rw [hbyte 1 (by omega), hW1]; rfl)
  have hW_res : part W 4 4 = Wire.beBytes 4 0 := by
    have h4e : Wire.beBytes 4 0 = [0#u8, 0#u8, 0#u8, 0#u8] := by decide
    rw [h4e]
    apply List.ext_getElem (by simp [part, List.length_take, List.length_drop]; omega)
    intro k hk1 _
    simp only [part, List.getElem_take, List.getElem_drop]
    have hk4 : k < 4 := by simp [part, List.length_take, List.length_drop] at hk1; omega
    have hz : W[4 + k]'(by omega) = 0#u8 :=
      UScalar.eq_of_val_eq (by rw [hbyte (4 + k) (by omega), hWres (4 + k) (by omega) (by omega)]; rfl)
    rw [hz]; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hW_tgt : part W 8 16 = target.val := by
    simp only [Link.Nd.bodyOf] at hWbody
    injection hWbody with h1 _
    rw [link_ip6At_eq_beBytes (by omega) h1, CodecMeaning.u128_from_be_bytes]
    conv_rhs => rw [← Wire.beBytes_beNat target.val, show target.val.length = 16 from target.property]
  have hW_dst : part W 24 16 = dstBytes := by
    simp only [Link.Nd.bodyOf] at hWbody
    injection hWbody with _ h2
    rw [link_ip6At_eq_beBytes (by omega) h2, hdst_bytes]
  have hW_opts : W.drop 40 = opts := by
    have := congrArg (List.map Link.toWire) hWdrop
    rw [← List.map_drop, link_toWire_ofWire, link_toWire_ofWire] at this
    exact this
  have hW_parts : W = [Wire.byte 137, Wire.byte 0] ++ [W[2]'(by omega), W[3]'(by omega)] ++
      Wire.beBytes 4 0 ++ (target.val ++ dstBytes ++ opts) := by
    have h := (List.take_append_drop 40 W).symm
    rw [list_take_split W 24 40 (by omega), list_take_split W 8 24 (by omega),
      list_take_split W 4 8 (by omega), list_take_split W 2 4 (by omega)] at h
    have ht2 : W.take 2 = part W 0 2 := by simp [part]
    rw [ht2, list_two_eq (by omega), list_two_eq (by omega), hW_0, hW_1,
      hW_res, hW_tgt, hW_dst, hW_opts] at h
    simpa only [List.append_assoc] using h
  have hW_holds : Holds (pseudo W.length (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) ++ W) := by
    have hW4 : W = W.take 2 ++ [W[2]'(by omega), W[3]'(by omega)] ++ W.drop 4 := by
      have h := (List.take_append_drop 4 W).symm
      rw [list_take_split W 2 4 (by omega), list_two_eq (by omega)] at h
      exact h
    have hdecomp : pseudo W.length (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) ++ W =
        (pseudo W.length (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) ++ W.take 2) ++
        [W[2]'(by omega), W[3]'(by omega)] ++ W.drop 4 := by
      conv_lhs => arg 2; rw [hW4]
      simp only [List.append_assoc]
    rw [hdecomp]
    apply holds_of_internetChecksum (by simp [pseudo, Wire.length_beBytes, List.length_take]; omega)
    have hbe16 : Link.be16At (W.map Link.ofWire) 2 =
        (W[2]'(by omega)).val * 256 + (W[3]'(by omega)).val := by
      unfold Link.be16At; rw [← hbyte 2 (by omega), ← hbyte 3 (by omega)]
    rw [← hbe16, hWcs, Link.Nd.checksumFor, Link.Nd.onesSum, Wire.internetChecksum]
    apply congrArg (fun l => 65535 - Wire.onesSum l)
    simp only [Link.Nd.IpFields.pseudoDestination, List.isEmpty_nil, ↓reduceIte]
    have hlen_map : (W.map Link.ofWire).length = W.length := by simp
    rw [hlen_map, List.map_append, link_pseudo_toWire src dst W.length]
    simp only [List.map_append, ← List.map_take, ← List.map_drop, link_toWire_ofWire]
    have hz00 : ([0, 0] : Link.Bytes).map Link.toWire = [0#u8, 0#u8] := by decide
    rw [hz00]; simp only [List.append_assoc]
  exact ⟨[W[2]'(by omega), W[3]'(by omega)], rfl, hW_parts, hW_holds⟩

theorem write_redirect_semantic (octets : Slice U8) (better : message.Neighbor)
    (src dst : U128) (out : Slice U8)
    (hmin : (if better.hardware.isSome then 96 else 88) ≤ out.length)
    (hmax : out.length ≤ 1280)
    (halign : (out.length - (if better.hardware.isSome then 96 else 88)) % 8 = 0)
    (hquote : out.length - (if better.hardware.isSome then 96 else 88) ≤ octets.length) :
    message.write_redirect octets better src dst out ⦃ r =>
      r.2.length = out.length ∧
      (r.1 = true →
        ∃ (target : Array U8 16#usize) (link quote msg : Octets),
          better.address = .V6 target ∧
          ¬ IsV4 octets.val ∧ 40 ≤ octets.length ∧
          quote <+: octets.val ∧ quote.length = out.length - (if better.hardware.isSome then 96 else 88) ∧
          (match better.hardware with
            | none => link = []
            | some mac => link = [2#u8, 1#u8] ++ mac.val) ∧
          Icmp true 137 0 (Wire.beBytes 4 0)
            (target.val ++ destination octets.val ++ link ++
              [4#u8, Wire.byte (quote.length / 8 + 1)] ++ Wire.beBytes 6 0 ++ quote)
            (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) msg ∧
          r.2.length ≤ 1280 ∧
          r.2.val = header6 0 msg.length 255 (Wire.beBytes 16 src.val) (Wire.beBytes 16 dst.val) ++ msg) ⦄ := by
  have houtl : out.val.length = out.length := rfl
  have hoctl : octets.val.length = octets.length := rfl
  have hlen_out : (Slice.len out).val = out.length := Slice.len_val out
  have hh : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have hr : (message.REDIRECT : Usize).val = 40 := by unfold message.REDIRECT; rfl
  have ho : (message.OPTION : Usize).val = 8 := by unfold message.OPTION; rfl
  have htll : fictionet_proto_link.ndp.option.TARGET_LINK_LAYER = 2#u8 := by
    unfold fictionet_proto_link.ndp.option.TARGET_LINK_LAYER; rfl
  have hrh : fictionet_proto_link.ndp.option.REDIRECTED_HEADER = 4#u8 := by
    unfold fictionet_proto_link.ndp.option.REDIRECTED_HEADER; rfl
  have hhl255 : (fictionet_proto_link.ndp.HOP_LIMIT : U8).val = 255 := by
    unfold fictionet_proto_link.ndp.HOP_LIMIT; rfl
  unfold message.write_redirect
  cases haddr : better.address with
  | V4 _ => simp [WP.spec_ok]
  | V6 target =>
    let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    step with Ipv6Write.ipv6_fixed_read cfg octets as ⟨o, ho_read⟩
    cases o with
    | none => simp [WP.spec_ok]
    | some about =>
      obtain ⟨h40', hv6, _, _, _, _, hdst_eq⟩ := ho_read
      have h40 : 40 ≤ octets.length := by simpa [Slice.length] using h40'
      have hnot4 : ¬ IsV4 octets.val := by
        unfold FictionetSpec.Ip.v6Version at hv6
        rw [Ipv6Write.byteAt_w octets.val 0 (by omega), ← byte_eq_getElem! (by omega)] at hv6
        rw [IsV4, hv6]; decide
      have hdst_bytes : Wire.beBytes 16 about.destination.val = destination octets.val := by
        simp only [destination, hnot4, ↓reduceIte]
        rw [hdst_eq, FictionetSpec.Ip.v6Dst, beNat_spec_eq_wire octets.val 24 16 (by omega)]
        have hp16 : (part octets.val 24 16).length = 16 := by
          simp [part, List.length_take, List.length_drop]; omega
        conv_rhs => rw [← Wire.beBytes_beNat (part octets.val 24 16), hp16]
      simp only [lift, Std.bind_ok]
      have h88 : 88 ≤ out.length := by
        cases hhw : better.hardware with
        | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hmin; omega
        | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hmin; omega
      step as ⟨i2, hi2⟩
      step as ⟨len, hlen⟩
      have hlen_val : len.val = out.length - 80 := by omega
      have hlen_le : len.val ≤ 1200 := by omega
      let linkVal : Octets := match better.hardware with
        | none => []
        | some mac => [2#u8, 1#u8] ++ mac.val
      have hlink_len : linkVal.length = if better.hardware.isSome then 8 else 0 := by
        cases hhw : better.hardware with
        | none => simp [linkVal, hhw]
        | some mac => simp [linkVal, hhw, show mac.val.length = 6 from mac.property]
      apply WP.spec_bind (Pₘ := fun p =>
        p.2.val = linkVal.length ∧
        p.1.val = linkVal ++ List.replicate (1200 - linkVal.length) 0#u8)
      · cases hhw : better.hardware with
        | none =>
          simp only [WP.spec_ok, linkVal, hhw, List.length_nil, List.nil_append, Nat.sub_zero, Array.repeat_val]
          exact ⟨rfl, rfl⟩
        | some hardware =>
          step as ⟨o2, ho2⟩
          step as ⟨o3, ho3⟩
          step as ⟨s, back, _, hsl, hback⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice hardware)
            (by rw [hsl, Array.length_to_slice]; scalar_tac) as ⟨s2, hs2⟩
          simp only [linkVal, hhw]
          have ho3_val : o3.val = [2#u8, 1#u8] ++ List.replicate 1198 0#u8 := by
            rw [ho3, Array.set_val_eq, ho2, Array.set_val_eq, htll, Array.repeat_val,
              show (1200#usize : Usize).val = 2 + 1198 from rfl, List.replicate_add]
            rw [show List.replicate 2 0#u8 = [0#u8, 0#u8] from rfl, List.cons_append, List.cons_append,
              List.nil_append, show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl]; rfl
          have hhl6 : hardware.val.length = 6 := hardware.property
          have hfin : (back s2).val = [2#u8, 1#u8] ++ hardware.val ++ List.replicate 1192 0#u8 := by
            rw [hback, hs2, Array.val_to_slice, ho3_val, setSlice_eq _ _ 2 (by
              simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hhl6]; omega)]
            have hdrop8 : ([2#u8, 1#u8] ++ List.replicate 1198 0#u8).drop (2 + 6) = List.replicate 1192 0#u8 := by
              rw [List.drop_append, List.drop_replicate]; rfl
            rw [show ([2#u8, 1#u8] ++ List.replicate 1198 0#u8).take 2 = [2#u8, 1#u8] from rfl, hhl6, hdrop8]
          have hll8 : ([2#u8, 1#u8] ++ hardware.val).length = 8 := by
            simp only [List.length_append, List.length_cons, List.length_nil, hhl6]
          exact ⟨by rw [ho, hll8], by rw [hfin, hll8]⟩
      · rintro ⟨options1, atPos⟩ ⟨hat_eq, hopt1_val⟩
        dsimp only at hat_eq hopt1_val; simp only [Std.uncurry_apply_pair]
        have hbase : len.val - atPos.val - 8 = out.length - (if better.hardware.isSome then 96 else 88) ∧
            atPos.val + 8 ≤ len.val := by
          cases hhw : better.hardware <;> simp only [hhw, Option.isSome_none, Option.isSome_some,
            Bool.false_eq_true, ↓reduceIte] at hmin hlink_len ⊢ <;> omega
        have hlen_ge : atPos.val + 8 ≤ len.val := hbase.2
        have hq_le : len.val - atPos.val - 8 ≤ octets.length := by rw [hbase.1]; exact hquote
        have hq_align : (len.val - atPos.val - 8) % 8 = 0 := by rw [hbase.1]; exact halign
        step as ⟨options2, hopt2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨options3, hopt3⟩
        step as ⟨i7, hi7⟩
        step as ⟨s, back, _, hsl, hback⟩
        step as ⟨i8, hi8⟩
        step as ⟨s1, hs1, hs1_len⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by rw [hsl, hs1_len]; omega) as ⟨s2, hs2⟩
        step as ⟨s3, hs3, _⟩
        have hs1_val : s1.val = octets.val.take (len.val - atPos.val - 8) := by
          rw [hs1]; simp only [List.slice, List.drop_zero, Nat.sub_zero]
          exact congrArg octets.val.take (by omega)
        have hi6_eq : (UScalar.cast .U8 i4 : U8) = Wire.byte ((len.val - atPos.val - 8) / 8 + 1) := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.cast_val_eq, Wire.byte_val, hi4]
          simp only [UScalarTy.numBits]
          have hdiv : i3.val / 8 = (len.val - atPos.val - 8) / 8 + 1 := by omega
          rw [hdiv]; omega
        have hopt3_val : options3.val = linkVal ++
            [4#u8, Wire.byte ((len.val - atPos.val - 8) / 8 + 1)] ++
            Wire.beBytes 6 0 ++ List.replicate (1200 - (atPos.val + 8)) 0#u8 := by
          have hrep8 : 1200 - linkVal.length = 8 + (1200 - (atPos.val + 8)) := by omega
          have hopt1' : options1.val = linkVal ++
              (0#u8 :: 0#u8 :: (Wire.beBytes 6 0 ++ List.replicate (1200 - (atPos.val + 8)) 0#u8)) := by
            rw [hopt1_val, hrep8, List.replicate_add]
            have hwb : (List.replicate 8 0#u8) = 0#u8 :: 0#u8 :: Wire.beBytes 6 0 := by decide
            rw [hwb, List.cons_append, List.cons_append]
          have hopt2' : options2.val = linkVal ++
              (4#u8 :: 0#u8 :: (Wire.beBytes 6 0 ++ List.replicate (1200 - (atPos.val + 8)) 0#u8)) := by
            rw [hopt2, Array.set_val_eq, hopt1', hrh,
              List.set_append_right _ _ (by omega), show atPos.val - linkVal.length = 0 by omega]
            rfl
          rw [hopt3, Array.set_val_eq, hopt2', hi6_eq,
            List.set_append_right _ _ (by omega), show i5.val - linkVal.length = 1 by omega]
          simp only [List.set_cons_succ, List.set_cons_zero, List.cons_append, List.nil_append,
            List.append_assoc]
        have hs3_val : s3.val = linkVal ++
            [4#u8, Wire.byte ((len.val - atPos.val - 8) / 8 + 1)] ++
            Wire.beBytes 6 0 ++ octets.val.take (len.val - atPos.val - 8) := by
          have hpre_len : (linkVal ++ [4#u8, Wire.byte ((len.val - atPos.val - 8) / 8 + 1)] ++
              Wire.beBytes 6 0).length = atPos.val + 8 := by
            simp only [List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes]; omega
          have htake_pre : options3.val.take i7.val =
              linkVal ++ [4#u8, Wire.byte ((len.val - atPos.val - 8) / 8 + 1)] ++ Wire.beBytes 6 0 := by
            rw [hopt3_val, show i7.val = atPos.val + 8 by omega,
              List.take_append_of_le_length (le_of_eq hpre_len.symm),
              List.take_of_length_le (le_of_eq hpre_len)]
          have hlen_rhs : (linkVal ++ [4#u8, Wire.byte ((len.val - atPos.val - 8) / 8 + 1)] ++
              Wire.beBytes 6 0 ++ octets.val.take (len.val - atPos.val - 8)).length = len.val := by
            rw [List.length_append, hpre_len, List.length_take]; omega
          have hopt3_len : options3.val.length = 1200 := options3.property
          rw [hs3]; simp only [List.slice, Array.val_to_slice, List.drop_zero, Nat.sub_zero, hback,
            hs2, hs1_val]
          rw [setSlice_eq options3.val (octets.val.take (len.val - atPos.val - 8)) i7.val
            (by rw [List.length_take, hopt3_len]; omega),
            htake_pre, List.take_append_of_le_length (le_of_eq hlen_rhs.symm),
            List.take_of_length_le (le_of_eq hlen_rhs)]
        let env : fictionet_proto_link.ndp.Envelope :=
          { source := src, destination := dst, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
            extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none }
        let ipFields : Link.Nd.IpFields :=
          { src := Link.Nd.ip6At ((Wire.beBytes 16 env.source.val).map Link.ofWire) 0,
            dst := Link.Nd.ip6At ((Wire.beBytes 16 env.destination.val).map Link.ofWire) 0,
            hopLimit := env.hop_limit.val, extensionHeaders := [], checksumDestination := none }
        obtain ⟨r, hr_new, hr_spec⟩ := LinkRfc.nd_put_message_rfc env
          (.Redirect (core.num.U128.from_be_bytes target) about.destination) s3 ipFields rfl rfl rfl rfl rfl
        rw [hr_new, Std.bind_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok pm =>
          obtain ⟨W, _, hWrites, _, hWlen, _, hW0, hW1, hWbody, _, hWdrop, hWres, hWcs, _⟩ := hr_spec
          have hW_len : W.length = 40 + len.val := by
            have : (W.map Link.ofWire).length = 40 + s3.val.length := hWlen
            simp only [List.length_map] at this
            have hs3l : s3.val.length = len.val := by
              rw [hs3_val]; simp only [List.length_append, List.length_cons, List.length_nil,
                Wire.length_beBytes, List.length_take]; omega
            omega
          step as ⟨s4, back1, _, hsl4, hback1⟩
          obtain ⟨R, hR, hRstep⟩ := hWrites
          obtain ⟨n, done, e2, s5, hemit, hn, hs5_val, _, _⟩ := hRstep pm W hR s4
          have hemit' : fictionet_proto_link.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm s4 =
              ok ((n, done), e2, s5) := hemit
          have hemit_spec : fictionet_proto_link.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm s4
              ⦃ r => r.2.2 = s5 ⦄ := by rw [hemit', WP.spec_ok]
          apply WP.spec_bind hemit_spec
          rintro ⟨_, _, s5'⟩ hs5'
          dsimp only at hs5' ⊢; subst s5'
          have hs5_eq_W : s5.val = W := by
            have hmin_n : n.val = W.length := by rw [hn]; show min s4.length W.length = W.length; omega
            rw [hs5_val, hmin_n, List.take_length,
              List.drop_eq_nil_of_le (by show s4.length ≤ W.length; omega), List.append_nil]
          have hback_drop : (back1 s5).val.drop 40 = W := by
            have hdrop : out.val.drop (40 + W.length) = [] :=
              List.drop_eq_nil_of_le (by show out.length ≤ 40 + W.length; omega)
            rw [hback1, hs5_eq_W, hh,
              setSlice_eq out.val W 40 (by show 40 + W.length ≤ out.length; omega), hdrop, List.append_nil]
            exact List.drop_left' (by rw [List.length_take]; omega)
          have hback_len : (back1 s5).length = out.length := by
            show (back1 s5).val.length = out.val.length; rw [hback1, List.length_setSlice!]
          have hout_spec : message.outgoing src dst fictionet_proto_link.ndp.HOP_LIMIT ⦃ o1 => o1 =
              { traffic_class := 0#u8, flow_label := 0#u32, next_header := fictionet_proto_ip.ipv6.ICMPV6,
                hop_limit := fictionet_proto_link.ndp.HOP_LIMIT, source := src, destination := dst } ⦄ := by
            rw [outgoing_exact, WP.spec_ok]
          apply WP.spec_bind hout_spec
          rintro o1 rfl
          apply WP.spec_mono (ipv6_write_header6 (back1 s5) 0#u8 fictionet_proto_link.ndp.HOP_LIMIT
            src dst (by omega) (by omega))
          rintro ⟨_, out2⟩ ⟨_, hout2_len, hout2_val⟩
          dsimp only at hout2_len hout2_val ⊢
          refine ⟨hout2_len.trans hback_len, fun _ => ?_⟩
          refine ⟨target, linkVal, octets.val.take (len.val - atPos.val - 8), W,
            rfl, hnot4, h40, List.take_prefix _ _, by rw [List.length_take]; omega, ?_, ?_, by omega, ?_⟩
          · cases hhw : better.hardware <;> simp [linkVal, hhw]
          · have hqt : (octets.val.take (len.val - atPos.val - 8)).length = len.val - atPos.val - 8 := by
              rw [List.length_take]; omega
            have hicmp := redirect_icmp_from_rfc (by omega) hdst_bytes hW0 hW1 hWbody hWdrop hWres
              (by simpa only [ipFields, env, hhl255] using hWcs)
            rw [hs3_val] at hicmp
            simpa only [hqt, List.append_assoc] using hicmp
          · rw [hout2_val, hback_drop, hhl255, show (0#u8 : U8).val = 0 from rfl, hback_len]
            have hmlen : W.length = out.length - 40 := by omega
            rw [hmlen]

end RouterProofs.Contained.Messages
