import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Effect.Arrive.Constants

/-! # Pure algebraic lemmas for the speculative fused RX predicted path (`TcpLayerTopDataPredictedAlg`)

Bridges the register-level header and TSopt decoding in `Tcp::take`
(`layers/tcp/src/lib.rs:745-788`) directly to `TcpProtoSpec.decode`:
* `predicted_be32_at_eq`: `be32 bytes k = ok w` implies `w.val = TcpProtoSpec.be32At (tcpOcts bytes.val) k.val`.
* `predicted_header_fields_of_be32`: relates `w0`, `seq_w`, `ack_w`, `w3` to
  `parseHeader (tcpOcts bytes.val)` (`srcPort`, `dstPort`, `seq`, `ack`,
  `dataOffset`, `flags`, `window`).
* `predicted_rx_flags_eq`: `(flags &&& (SYN ||| RST ||| FIN ||| URG ||| ECE ||| CWR ||| ACK)) = ACK`
  determines all 7 TCP flags (`ack = true`, other 6 `= false`).
* `predicted_ts_options_case1` (`o0 = 0x0101_080a`: `NOP, NOP, TSopt`) and
  `predicted_ts_options_case2` (`o0 >>> 16 = 0x080a`, `o2 % 65536 = 0`: `TSopt, EOL, 0`):
  proves `parseOptions (optionArea (tcpOcts bytes.val)) = .ok [.timestamps tsVal tsEcr]`.
* `predicted_rx_data_not_new_not_dup`: an in-order predicted path data segment (`seg.data ≠ []`,
  `ack = st.una`) has `acksNew = false` and `isDuplicateAck = false`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataPredictedAlg

open TcpLayerArrive (ok_inj lt32_nat)
open TcpLayerAcceptable (ok_of_spec)

/-! ## `be32` -> `TcpProtoSpec.be32At` bridge -/

private theorem tcpOcts_byteAt (bytes : Slice U8) (k : Nat) (hk : k < bytes.length) :
    TcpProtoSpec.byteAt (tcpOcts bytes.val) k = bytes.val[k]!.val := by
  have hlt : k < (tcpOcts bytes.val).length := by simpa [tcpOcts, Slice.length] using hk
  unfold TcpProtoSpec.byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [tcpOcts, List.getElem_map]
  rw [getElem!_pos bytes.val k hk]
  have hb : bytes.val[k].val < 256 := by have := bytes.val[k].hBounds; simpa using this
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem predicted_be32_at_eq (bytes : Slice U8) (k : Usize) (w : U32)
    (hfit : k.val + 4 ≤ bytes.length)
    (hbe : be32 bytes k = ok w) :
    w.val = TcpProtoSpec.be32At (tcpOcts bytes.val) k.val := by
  have hbe' : fictionet_proto_tcp.segment.be32 bytes k = ok w := hbe
  obtain ⟨w', hw', hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes k hfit)
  rw [hbe'] at hw'
  obtain rfl := ok_inj hw'
  unfold TcpProtoSpec.be32At TcpProtoSpec.be16At
  simp only [Nat.add_assoc]
  rw [tcpOcts_byteAt bytes k.val (by omega),
      tcpOcts_byteAt bytes (k.val + 1) (by omega),
      tcpOcts_byteAt bytes (k.val + 2) (by omega),
      tcpOcts_byteAt bytes (k.val + 3) (by omega)]
  rw [hwv]; omega

/-! ## Register-level fixed-header field extraction -/

theorem predicted_header_fields_of_be32 (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
    (w0 seq_w ack_w w3 : U32)
    (hw0 : be32 bytes 0#usize = ok w0)
    (hseq : be32 bytes 4#usize = ok seq_w)
    (hack : be32 bytes 8#usize = ok ack_w)
    (hw3 : be32 bytes 12#usize = ok w3) :
    let hdr := TcpProtoSpec.parseHeader (tcpOcts bytes.val)
    hdr.srcPort = UInt16.ofNat (w0.val / 2 ^ 16) ∧
    hdr.dstPort = UInt16.ofNat (w0.val % 2 ^ 16) ∧
    hdr.seq = UInt32.ofNat seq_w.val ∧
    hdr.ack = UInt32.ofNat ack_w.val ∧
    hdr.dataOffset = w3.val / 2 ^ 28 ∧
    hdr.flags = TcpProtoSpec.Flags.ofNat ((w3.val / 2 ^ 16) % 2 ^ 8) ∧
    hdr.window = UInt16.ofNat (w3.val % 2 ^ 16) := by
  have h0v : (0#usize).val = 0 := rfl
  have h4v : (4#usize).val = 4 := rfl
  have h8v : (8#usize).val = 8 := rfl
  have h12v : (12#usize).val = 12 := rfl
  have h0 := predicted_be32_at_eq bytes 0#usize w0 (by omega) hw0
  have h4 := predicted_be32_at_eq bytes 4#usize seq_w (by omega) hseq
  have h8 := predicted_be32_at_eq bytes 8#usize ack_w (by omega) hack
  have h12 := predicted_be32_at_eq bytes 12#usize w3 (by omega) hw3
  rw [h0v] at h0; rw [h4v] at h4; rw [h8v] at h8; rw [h12v] at h12
  have hb : ∀ i, i < 20 → TcpProtoSpec.byteAt (tcpOcts bytes.val) i < 256 := fun i hi => by
    rw [tcpOcts_byteAt bytes i (by omega)]
    have := bytes.val[i]!.hBounds; simpa using this
  have h0b := hb 0 (by omega); have h1b := hb 1 (by omega)
  have h2b := hb 2 (by omega); have h3b := hb 3 (by omega)
  have h12b := hb 12 (by omega); have h13b := hb 13 (by omega)
  have h14b := hb 14 (by omega); have h15b := hb 15 (by omega)
  unfold TcpProtoSpec.be32At TcpProtoSpec.be16At at h0 h12
  simp only [Nat.zero_add, Nat.reduceAdd] at h0 h12
  dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.be16At]
  simp only [Nat.zero_add, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · congr 1; omega
  · congr 1; omega
  · rw [h4]
  · rw [h8]
  · omega
  · congr 1; omega
  · congr 1; omega

/-! ## Fast-path TCP flags characterization -/

theorem predicted_rx_flags_eq (flags : U8)
    (hfl : (flags.val &&&
      (((((((arrive.SYN.val ||| arrive.RST.val) ||| arrive.FIN.val) |||
        arrive.URG.val) ||| arrive.ECE.val) ||| arrive.CWR.val) ||| arrive.ACK.val))) = arrive.ACK.val) :
    let f := TcpProtoSpec.Flags.ofNat flags.val
    f.ack = true ∧ f.syn = false ∧ f.rst = false ∧ f.fin = false ∧
    f.urg = false ∧ f.ece = false ∧ f.cwr = false := by
  have hmask : ((((((arrive.SYN.val ||| arrive.RST.val) ||| arrive.FIN.val) |||
      arrive.URG.val) ||| arrive.ECE.val) ||| arrive.CWR.val) ||| arrive.ACK.val) = 247 := by
    rewrite [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]
    decide
  have hack_v : arrive.ACK.val = 16 := arrive.ACK_val
  rw [hmask, hack_v] at hfl
  have htb : ∀ k, (247 : Nat).testBit k = true → flags.val.testBit k = (16 : Nat).testBit k := by
    intro k hk
    have h := congrArg (fun x => x.testBit k) hfl
    rw [Nat.testBit_and, hk, Bool.and_true] at h
    exact h
  dsimp only [TcpProtoSpec.Flags.ofNat]
  refine ⟨by rw [htb 4 (by decide)]; decide,
          by rw [htb 1 (by decide)]; decide,
          by rw [htb 2 (by decide)]; decide,
          by rw [htb 0 (by decide)]; decide,
          by rw [htb 5 (by decide)]; decide,
          by rw [htb 6 (by decide)]; decide,
          by rw [htb 7 (by decide)]; decide⟩

/-! ## Fast-path 12-byte TSopt layouts -> `TcpProtoSpec.parseOptions` -/

private theorem optionArea_of_do8 (bytes : Slice U8) (h32 : 32 ≤ bytes.length)
    (hdo : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset = 8) :
    TcpProtoSpec.optionArea (tcpOcts bytes.val) =
      (List.range 12).map fun k => UInt8.ofNat (TcpProtoSpec.byteAt (tcpOcts bytes.val) (20 + k)) := by
  unfold TcpProtoSpec.parseHeader at hdo
  dsimp only at hdo
  have hhl : TcpProtoSpec.headerLen (tcpOcts bytes.val) = 32 := by
    unfold TcpProtoSpec.headerLen; rw [hdo]
  unfold TcpProtoSpec.optionArea
  rw [hhl]
  have hfix : TcpProtoSpec.fixedHeaderLen = 20 := rfl
  rw [hfix]
  have hlen : (tcpOcts bytes.val).length = bytes.length := by simp [tcpOcts, Slice.length]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, List.length_range, hlen]
    omega
  · intro i hi1 hi2
    have hi12 : i < 12 := by simpa using hi2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    unfold TcpProtoSpec.byteAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp

private theorem be32At_to_bytes (bs : List UInt8) (k : Nat) (hfit : k + 4 ≤ bs.length)
    (w : Nat) (hw : w = TcpProtoSpec.be32At bs k) :
    (bs[k]'(by omega)).toNat = w / 2 ^ 24 ∧
    (bs[k + 1]'(by omega)).toNat = (w / 2 ^ 16) % 256 ∧
    (bs[k + 2]'(by omega)).toNat = (w / 2 ^ 8) % 256 ∧
    (bs[k + 3]'(by omega)).toNat = w % 256 := by
  have hget : ∀ j (hj : j < bs.length), TcpProtoSpec.byteAt bs j = (bs[j]'hj).toNat := fun j hj => by
    unfold TcpProtoSpec.byteAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  unfold TcpProtoSpec.be32At TcpProtoSpec.be16At at hw
  simp only [Nat.add_assoc] at hw
  rw [hget k (by omega), hget (k + 1) (by omega), hget (k + 2) (by omega), hget (k + 3) (by omega)] at hw
  have hb0 := (bs[k]'(by omega)).toBitVec.isLt
  have hb1 := (bs[k + 1]'(by omega)).toBitVec.isLt
  have hb2 := (bs[k + 2]'(by omega)).toBitVec.isLt
  have hb3 := (bs[k + 3]'(by omega)).toBitVec.isLt
  simp only [UInt8.toNat] at hw ⊢
  omega

private theorem ui8_of_byteAt_eq (bs : List UInt8) (k : Nat) (hk : k < bs.length) (v : Nat)
    (hv : (bs[k]'hk).toNat = v) :
    UInt8.ofNat (TcpProtoSpec.byteAt bs k) = UInt8.ofNat v := by
  unfold TcpProtoSpec.byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hv]

private theorem be32At_eight_0 (a b c d e f g h : UInt8) :
    TcpProtoSpec.be32At [a, b, c, d, e, f, g, h] 0 =
      a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
  simp [TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt]; omega

private theorem be32At_eight_4 (a b c d e f g h : UInt8) :
    TcpProtoSpec.be32At [a, b, c, d, e, f, g, h] 4 =
      e.toNat * 16777216 + f.toNat * 65536 + g.toNat * 256 + h.toNat := by
  simp [TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt]; omega

/-- Fast-path TSopt Case 1 (`o0 = 0x0101_080a`: `NOP, NOP, TSopt(10, o1, o2)`):
`parseOptions` produces `[.timestamps (UInt32.ofNat o1.val) (UInt32.ofNat o2.val)]`. -/
theorem predicted_ts_options_case1 (bytes : Slice U8) (h32 : 32 ≤ bytes.length)
    (hdo : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset = 8)
    (o0 o1 o2 : U32)
    (ho0 : be32 bytes 20#usize = ok o0)
    (ho1 : be32 bytes 24#usize = ok o1)
    (ho2 : be32 bytes 28#usize = ok o2)
    (hpat : o0 = 16844810#u32) :
    TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tcpOcts bytes.val)) =
      .ok [.timestamps (UInt32.ofNat o1.val) (UInt32.ofNat o2.val)] := by
  set bs := tcpOcts bytes.val
  have hlen : bs.length = bytes.length := by simp [bs, tcpOcts, Slice.length]
  have h20v : (20#usize).val = 20 := rfl
  have h24v : (24#usize).val = 24 := rfl
  have h28v : (28#usize).val = 28 := rfl
  have h0 := predicted_be32_at_eq bytes 20#usize o0 (by omega) ho0
  have h1 := predicted_be32_at_eq bytes 24#usize o1 (by omega) ho1
  have h2 := predicted_be32_at_eq bytes 28#usize o2 (by omega) ho2
  rw [h20v] at h0; rw [h24v] at h1; rw [h28v] at h2
  have hb0 := be32At_to_bytes bs 20 (by omega) o0.val h0
  have hb1 := be32At_to_bytes bs 24 (by omega) o1.val h1
  have hb2 := be32At_to_bytes bs 28 (by omega) o2.val h2
  have ho0v : o0.val = 16844810 := by rw [hpat]; rfl
  rw [ho0v] at hb0
  have harea := optionArea_of_do8 bytes h32 hdo
  rw [harea]
  have hlist : (List.range 12).map (fun k => UInt8.ofNat (TcpProtoSpec.byteAt bs (20 + k))) =
      [(1 : UInt8), 1, 8, 10,
       bs[24]'(by omega), bs[25]'(by omega), bs[26]'(by omega), bs[27]'(by omega),
       bs[28]'(by omega), bs[29]'(by omega), bs[30]'(by omega), bs[31]'(by omega)] := by
    have hrange : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
    rw [hrange]
    simp only [List.map_cons, List.map_nil, Nat.add_zero]
    have heq_b : ∀ k (hk : k < bs.length), UInt8.ofNat (TcpProtoSpec.byteAt bs k) = bs[k]'hk := fun k hk => by
      unfold TcpProtoSpec.byteAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact UInt8.ofNat_toNat
    have h20 : UInt8.ofNat (TcpProtoSpec.byteAt bs 20) = 1 := by
      rw [ui8_of_byteAt_eq bs 20 (by omega) (16844810 / 2 ^ 24) hb0.1]; decide
    have h21 : UInt8.ofNat (TcpProtoSpec.byteAt bs 21) = 1 := by
      rw [ui8_of_byteAt_eq bs 21 (by omega) (16844810 / 2 ^ 16 % 256) hb0.2.1]; decide
    have h22 : UInt8.ofNat (TcpProtoSpec.byteAt bs 22) = 8 := by
      rw [ui8_of_byteAt_eq bs 22 (by omega) (16844810 / 2 ^ 8 % 256) hb0.2.2.1]; decide
    have h23 : UInt8.ofNat (TcpProtoSpec.byteAt bs 23) = 10 := by
      rw [ui8_of_byteAt_eq bs 23 (by omega) (16844810 % 256) hb0.2.2.2]; decide
    simp only [Nat.reduceAdd, h20, h21, h22, h23,
      heq_b 24 (by omega), heq_b 25 (by omega), heq_b 26 (by omega), heq_b 27 (by omega),
      heq_b 28 (by omega), heq_b 29 (by omega), heq_b 30 (by omega), heq_b 31 (by omega)]
  rw [hlist]
  have hstep : TcpProtoSpec.parseOptions
      [(1 : UInt8), 1, 8, 10,
       bs[24]'(by omega), bs[25]'(by omega), bs[26]'(by omega), bs[27]'(by omega),
       bs[28]'(by omega), bs[29]'(by omega), bs[30]'(by omega), bs[31]'(by omega)] =
      .ok [.timestamps
        (UInt32.ofNat (TcpProtoSpec.be32At [bs[24]'(by omega), bs[25]'(by omega), bs[26]'(by omega), bs[27]'(by omega),
          bs[28]'(by omega), bs[29]'(by omega), bs[30]'(by omega), bs[31]'(by omega)] 0))
        (UInt32.ofNat (TcpProtoSpec.be32At [bs[24]'(by omega), bs[25]'(by omega), bs[26]'(by omega), bs[27]'(by omega),
          bs[28]'(by omega), bs[29]'(by omega), bs[30]'(by omega), bs[31]'(by omega)] 4))] := by
    simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
      TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.decodeOption,
      TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
      TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps]
  have hlt1 : o1.val < 2 ^ 32 := o1.bv.isLt
  have hlt2 : o2.val < 2 ^ 32 := o2.bv.isLt
  have heq1 : TcpProtoSpec.be32At
      [bs[24]'(by omega), bs[25]'(by omega), bs[26]'(by omega), bs[27]'(by omega),
       bs[28]'(by omega), bs[29]'(by omega), bs[30]'(by omega), bs[31]'(by omega)] 0 = o1.val := by
    rw [be32At_eight_0, hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2]; omega
  have heq2 : TcpProtoSpec.be32At
      [bs[24]'(by omega), bs[25]'(by omega), bs[26]'(by omega), bs[27]'(by omega),
       bs[28]'(by omega), bs[29]'(by omega), bs[30]'(by omega), bs[31]'(by omega)] 4 = o2.val := by
    rw [be32At_eight_4, hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2]; omega
  rw [hstep, heq1, heq2]

/-- Fast-path TSopt Case 2 (`o0 >>> 16 = 0x080a`, `o2 % 65536 = 0`: `TSopt(10), EOL, 0`):
`parseOptions` produces `[.timestamps tsVal tsEcr]` matching the shifted words. -/
theorem predicted_ts_options_case2 (bytes : Slice U8) (h32 : 32 ≤ bytes.length)
    (hdo : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset = 8)
    (o0 o1 o2 : U32)
    (ho0 : be32 bytes 20#usize = ok o0)
    (ho1 : be32 bytes 24#usize = ok o1)
    (ho2 : be32 bytes 28#usize = ok o2)
    (hhi : o0.val / 2 ^ 16 = 2058)
    (hlo : o2.val % 2 ^ 16 = 0) :
    TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tcpOcts bytes.val)) =
      .ok [.timestamps
        (UInt32.ofNat ((o0.val % 2 ^ 16) * 2 ^ 16 + o1.val / 2 ^ 16))
        (UInt32.ofNat ((o1.val % 2 ^ 16) * 2 ^ 16 + o2.val / 2 ^ 16))] := by
  set bs := tcpOcts bytes.val
  have hlen : bs.length = bytes.length := by simp [bs, tcpOcts, Slice.length]
  have h20v : (20#usize).val = 20 := rfl
  have h24v : (24#usize).val = 24 := rfl
  have h28v : (28#usize).val = 28 := rfl
  have h0 := predicted_be32_at_eq bytes 20#usize o0 (by omega) ho0
  have h1 := predicted_be32_at_eq bytes 24#usize o1 (by omega) ho1
  have h2 := predicted_be32_at_eq bytes 28#usize o2 (by omega) ho2
  rw [h20v] at h0; rw [h24v] at h1; rw [h28v] at h2
  have hb0 := be32At_to_bytes bs 20 (by omega) o0.val h0
  have hb1 := be32At_to_bytes bs 24 (by omega) o1.val h1
  have hb2 := be32At_to_bytes bs 28 (by omega) o2.val h2
  have hlt0 : o0.val < 2 ^ 32 := o0.bv.isLt
  have hlt1 : o1.val < 2 ^ 32 := o1.bv.isLt
  have hlt2 : o2.val < 2 ^ 32 := o2.bv.isLt
  have harea := optionArea_of_do8 bytes h32 hdo
  rw [harea]
  have hlist : (List.range 12).map (fun k => UInt8.ofNat (TcpProtoSpec.byteAt bs (20 + k))) =
      [(8 : UInt8), 10,
       bs[22]'(by omega), bs[23]'(by omega), bs[24]'(by omega), bs[25]'(by omega),
       bs[26]'(by omega), bs[27]'(by omega), bs[28]'(by omega), bs[29]'(by omega),
       0, 0] := by
    have hrange : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
    rw [hrange]
    simp only [List.map_cons, List.map_nil, Nat.add_zero]
    have heq_b : ∀ k (hk : k < bs.length), UInt8.ofNat (TcpProtoSpec.byteAt bs k) = bs[k]'hk := fun k hk => by
      unfold TcpProtoSpec.byteAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact UInt8.ofNat_toNat
    have h20 : UInt8.ofNat (TcpProtoSpec.byteAt bs 20) = 8 := by
      rw [ui8_of_byteAt_eq bs 20 (by omega) 8 (by rw [hb0.1]; omega)]; decide
    have h21 : UInt8.ofNat (TcpProtoSpec.byteAt bs 21) = 10 := by
      rw [ui8_of_byteAt_eq bs 21 (by omega) 10 (by rw [hb0.2.1]; omega)]; decide
    have h30 : UInt8.ofNat (TcpProtoSpec.byteAt bs 30) = 0 := by
      rw [ui8_of_byteAt_eq bs 30 (by omega) 0 (by rw [hb2.2.2.1]; omega)]; decide
    have h31 : UInt8.ofNat (TcpProtoSpec.byteAt bs 31) = 0 := by
      rw [ui8_of_byteAt_eq bs 31 (by omega) 0 (by rw [hb2.2.2.2]; omega)]; decide
    simp only [Nat.reduceAdd, h20, h21, h30, h31,
      heq_b 22 (by omega), heq_b 23 (by omega), heq_b 24 (by omega), heq_b 25 (by omega),
      heq_b 26 (by omega), heq_b 27 (by omega), heq_b 28 (by omega), heq_b 29 (by omega)]
  rw [hlist]
  have hstep : TcpProtoSpec.parseOptions
      [(8 : UInt8), 10,
       bs[22]'(by omega), bs[23]'(by omega), bs[24]'(by omega), bs[25]'(by omega),
       bs[26]'(by omega), bs[27]'(by omega), bs[28]'(by omega), bs[29]'(by omega),
       0, 0] =
      .ok [.timestamps
        (UInt32.ofNat (TcpProtoSpec.be32At [bs[22]'(by omega), bs[23]'(by omega), bs[24]'(by omega), bs[25]'(by omega),
          bs[26]'(by omega), bs[27]'(by omega), bs[28]'(by omega), bs[29]'(by omega)] 0))
        (UInt32.ofNat (TcpProtoSpec.be32At [bs[22]'(by omega), bs[23]'(by omega), bs[24]'(by omega), bs[25]'(by omega),
          bs[26]'(by omega), bs[27]'(by omega), bs[28]'(by omega), bs[29]'(by omega)] 4))] := by
    simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
      TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.decodeOption,
      TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
      TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps]
  have heq1 : TcpProtoSpec.be32At
      [bs[22]'(by omega), bs[23]'(by omega), bs[24]'(by omega), bs[25]'(by omega),
       bs[26]'(by omega), bs[27]'(by omega), bs[28]'(by omega), bs[29]'(by omega)] 0 =
      (o0.val % 2 ^ 16) * 2 ^ 16 + o1.val / 2 ^ 16 := by
    rw [be32At_eight_0, hb0.2.2.1, hb0.2.2.2, hb1.1, hb1.2.1]; omega
  have heq2 : TcpProtoSpec.be32At
      [bs[22]'(by omega), bs[23]'(by omega), bs[24]'(by omega), bs[25]'(by omega),
       bs[26]'(by omega), bs[27]'(by omega), bs[28]'(by omega), bs[29]'(by omega)] 4 =
      (o1.val % 2 ^ 16) * 2 ^ 16 + o2.val / 2 ^ 16 := by
    rw [be32At_eight_4, hb1.2.2.1, hb1.2.2.2, hb2.1, hb2.2.1]; omega
  rw [hstep, heq1, heq2]

/-! ## Fast-path data segment: `acksNew = false` and `isDuplicateAck = false` -/

private theorem withPrefixAux_snoc_local (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x xs ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.singleton_append, List.nil_append]

theorem predicted_rx_data_not_new_not_dup (a : Agreed) (p : List Event) (x : Rx)
    (hdata : x.seg.data ≠ [])
    (hack : x.seg.header.ack = (sndState a p).una) :
    acksNew a p x = false ∧ isDuplicateAck a p x = false := by
  refine ⟨?_, ?_⟩
  · have huna : (sndState a (p ++ [Event.received x])).una = (sndState a p).una := by
      unfold sndState withPrefix
      rw [withPrefixAux_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (sndStep a (sndState a p) (p, Event.received x)).una = (sndState a p).una
      unfold sndStep
      dsimp only
      have hlt_self : lt32 (sndState a p).una (sndState a p).una = false := by
        rw [lt32_nat]; simp
      split
      · simp [hack, hlt_self]
      · split <;> rfl
    unfold acksNew
    rw [huna, lt32_nat]
    simp
  · unfold isDuplicateAck
    have hne : (x.seg.data.isEmpty) = false := by
      cases hd : x.seg.data with
      | nil => exact absurd hd hdata
      | cons _ _ => rfl
    simp [hne]

#print axioms predicted_be32_at_eq
#print axioms predicted_header_fields_of_be32
#print axioms predicted_rx_flags_eq
#print axioms predicted_ts_options_case1
#print axioms predicted_ts_options_case2
#print axioms predicted_rx_data_not_new_not_dup

end TcpLayerTopDataPredictedAlg
