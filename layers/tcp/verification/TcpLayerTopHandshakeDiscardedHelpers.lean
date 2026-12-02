import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopHandshakeTrace
import TcpLayerArrive
import TcpLayerSegmentOut
import CodecMeaning

/-! # Phase 1 (`Handshake`) discarded arrivals (`segment.decode = ok (.Err decErr)`)

Completes `ArriveObl` for EVERY `Upward (.Transport proto dg)` whose bytes fail
TCP decoding (`segment.decode net bytes = ok (.Err decErr)`), including:
* `ce = true` (`Tcp.take_with_ce` → `Tcp.take_general` → `Arrived.Dropped`, state unchanged up to clock)
* `ce = false` slow-path fallthrough (`Tcp.take` → `Tcp.take_general` → `Arrived.Dropped`)
* `ce = false` fast-path pure-ACK (`text = 0`) bad-checksum rejection (`Arrived.Dropped`, rows unchanged)
* `ce = false` fast-path data (`text > 0`) speculative `ring.Ring.copy_into_free` + bad-checksum
  rejection (`Arrived.Dropped`, touching ONLY free bytes of `row.recv_buffer.storage` while
  `row.early.len = 0#usize`, preserving `TcpTopRel` via `copy_into_free_preserves_live`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeDiscardedHelpers

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `ring.Ring.copy_into_free` totality + checksum fold + live-byte preservation -/

theorem copy_into_free_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM)
    (r : ring.Ring B) (sum : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hwf : RingWf lw r)
    (hcnt : 0 < data.length)
    (hroom : r.len.val + data.length ≤ (lw.view r.storage).length) :
    ∃ r' sum',
      ring.Ring.copy_into_free bR bM r sum data = ok (r', sum') ∧
      sum' = data.val.foldl CodecMeaning.ibyte sum ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧
      r'.len = r.len ∧
      ∀ k < r.len.val,
        (lw.view r'.storage).val[(r.start.val + k) % (lw.view r.storage).length]? =
          (lw.view r.storage).val[(r.start.val + k) % (lw.view r.storage).length]? := by
  obtain ⟨hcap_pos, hcap_ok, hst_lt, hlen_le⟩ := hwf
  set cap := (lw.view r.storage).length
  have hmax_ge : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz_data : data.length + 8 ≤ Usize.max := by omega
  have hcap_ne0 : Slice.len (lw.view r.storage) ≠ 0#usize := fun h => by
    have hv := congrArg UScalar.val h; rw [Slice.len_val] at hv; change cap = 0 at hv; omega
  have hcnt_ne0 : Slice.len data ≠ 0#usize := fun h => by
    have hv := congrArg UScalar.val h; rw [Slice.len_val] at hv; change data.length = 0 at hv; omega
  have hadd_ok : r.start.val + r.len.val ≤ Usize.max := by omega
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := r.start) (y := r.len)
    (by rw [usize_max_eq]; exact hadd_ok))
  have hat_ex : ∃ at' : Usize, ring.wrap i (Slice.len (lw.view r.storage)) = ok at' ∧
      at'.val < cap := by
    unfold ring.wrap
    by_cases hlt : i < Slice.len (lw.view r.storage)
    · refine ⟨i, by simp [hlt], ?_⟩
      have : i.val < (Slice.len (lw.view r.storage)).val := hlt
      rwa [Slice.len_val] at this
    · simp only [hlt, ↓reduceIte]
      have hge : cap ≤ i.val := by
        have : ¬ i.val < (Slice.len (lw.view r.storage)).val := hlt
        rw [Slice.len_val] at this; omega
      obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := Slice.len (lw.view r.storage))
        (by rw [Slice.len_val]; exact hge))
      refine ⟨d, hd, ?_⟩
      rw [hdv, Slice.len_val, hiv]; omega
  obtain ⟨at', hat', hat_lt⟩ := hat_ex
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len (lw.view r.storage)) (y := at')
    (by rw [Slice.len_val]; omega))
  have hi1_eq : i1.val = cap - at'.val := by rw [hi1v, Slice.len_val]
  let first : Usize := if Slice.len data < i1 then Slice.len data else i1
  have hfirst_eq : (if Slice.len data < i1 then ok (Slice.len data) else ok i1) = ok first := by
    dsimp only [first]; split <;> rfl
  have hfirst_le_data : first.val ≤ data.length := by
    dsimp only [first]; split
    · rw [Slice.len_val]
    · rename_i hng; change ¬ (Slice.len data).val < i1.val at hng; rw [Slice.len_val] at hng; omega
  have hfirst_le_i1 : first.val ≤ cap - at'.val := by
    dsimp only [first]; split
    · rename_i hlt; change (Slice.len data).val < i1.val at hlt; omega
    · omega
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first } data hfirst_le_data)
  obtain ⟨back0, hmut0, hback0_eq⟩ := lw.as_mut r.storage
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := first)
    (by rw [usize_max_eq]; omega))
  have hat_le_i2 : at' ≤ i2 := by change at'.val ≤ i2.val; omega
  have hi2_le_len : i2.val ≤ (lw.view r.storage).length := by omega
  have hs3_ex : ∃ s3 back1,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        (lw.view r.storage) { start := at', «end» := i2 } = ok (s3, back1) ∧
      s3.val.length = first.val ∧
      ∀ s4 : Slice U8, s4.val.length = first.val → (back1 s4).length = cap := by
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
    simp only [hat_le_i2, hi2_le_len, and_self, ↓reduceIte]
    refine ⟨_, _, rfl, ?_, fun s4 hs4 => ?_⟩
    · simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, hi2v]
      change min (at'.val + first.val - at'.val) (cap - at'.val) = first.val; omega
    · simp only [Slice.setSlice!, Slice.length, Slice.from_val, List.length_setSlice!]; rfl
  obtain ⟨s3, back1, hs3, hs3l, hback1_len⟩ := hs3_ex
  have hs1l' : s1.val.length = first.val := hs1l
  obtain ⟨⟨n1, sum1, s4⟩, hcopy1, -, hsum1, hs4v⟩ := ok_of_spec
    (CodecMeaning.copy_spec sum s1 s3 (by rw [hs1l', hs3l]) (by rw [hs1l']; omega))
  dsimp only at hsum1 hs4v
  have hs4l : s4.val.length = first.val := by rw [hs4v, hs1l']
  have hrun : ∃ r' sum', ring.Ring.copy_into_free bR bM r sum data = ok (r', sum') ∧
      sum' = data.val.foldl CodecMeaning.ibyte sum := by
    unfold ring.Ring.copy_into_free
    rw [lw.as_ref, bind_ok]
    simp only [hcap_ne0, hcnt_ne0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hi, bind_ok, hat', bind_ok, hi1, bind_ok, hfirst_eq, bind_ok]
    rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok]
    rw [hmut0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hi2, bind_ok, hs3, bind_ok]; simp only [uncurry_apply_pair]
    rw [hcopy1, bind_ok]; simp only [uncurry_apply_pair]
    by_cases hlt : first < Slice.len data
    · simp only [hlt, ↓reduceIte]
      have hflt : first.val < data.length := by
        have : first.val < (Slice.len data).val := hlt; rwa [Slice.len_val] at this
      have hf_le_dl : first ≤ Slice.len data := by
        change first.val ≤ (Slice.len data).val; rw [Slice.len_val]; omega
      have hdl_le : (Slice.len data).val ≤ data.length := by rw [Slice.len_val]
      have hs5_ex : ∃ s5 : Slice U8,
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
            { start := first, «end» := Slice.len data } = ok s5 ∧
          s5.val = data.val.drop first.val ∧ s5.val.length = data.length - first.val := by
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
          core.slice.index.SliceIndexRangeUsizeSlice.index]
        simp only [hf_le_dl, hdl_le, and_self, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_⟩
        · simp only [Slice.slice, Slice.from_val, List.slice, Slice.len_val]
          exact List.take_of_length_le (by simp [Slice.length])
        · simp only [Slice.slice, Slice.from_val, List.slice, Slice.len_val, List.length_take, List.length_drop]
          change min (data.length - first.val) (data.length - first.val) = _; omega
      obtain ⟨s5, hs5, hs5v, hs5l⟩ := hs5_ex
      rw [hs5, bind_ok]
      let t := back0 (back1 s4)
      have ht_len : (lw.view t).length = cap := by
        rw [hback0_eq (back1 s4) (hback1_len s4 hs4l)]; exact hback1_len s4 hs4l
      obtain ⟨back2, hmut2, -⟩ := lw.as_mut t
      rw [hmut2, bind_ok]; simp only [uncurry_apply_pair]
      obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len data) (y := first)
        (by rw [Slice.len_val]; omega))
      rw [hi3, bind_ok]
      have hi3_eq : i3.val = data.length - first.val := by rw [hi3v, Slice.len_val]
      have hi3_le_len : i3.val ≤ (lw.view t).length := by omega
      have hs8_ex : ∃ s8 back3,
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
            (lw.view t) { «end» := i3 } = ok (s8, back3) ∧
          s8.val.length = i3.val := by
        simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
        simp only [hi3_le_len, ↓reduceIte]
        refine ⟨_, _, rfl, ?_⟩
        simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, Nat.sub_zero]
        change min i3.val ((lw.view t).length - 0) = i3.val; rw [ht_len]; omega
      obtain ⟨s8, back3, hs8, hs8l⟩ := hs8_ex
      rw [hs8, bind_ok]; simp only [uncurry_apply_pair]
      obtain ⟨⟨n2, sum2, s9⟩, hcopy2, -, hsum2, -⟩ := ok_of_spec
        (CodecMeaning.copy_spec sum1 s5 s8 (by rw [hs5l, hs8l, hi3_eq]) (by rw [hs5l]; omega))
      dsimp only at hsum2
      rw [hcopy2, bind_ok]; simp only [uncurry_apply_pair]
      refine ⟨_, sum2, rfl, ?_⟩
      rw [hsum2, hsum1, ← List.foldl_append]
      have hs1_take : s1.val = data.val.take first.val := by simpa [List.slice] using hs1v
      rw [hs1_take, hs5v, List.take_append_drop]
    · simp only [hlt, ↓reduceIte]
      have hfeq : first.val = data.length := by
        change ¬ first.val < (Slice.len data).val at hlt; rw [Slice.len_val] at hlt; omega
      refine ⟨_, sum1, rfl, ?_⟩
      have hs1_take : s1.val = data.val.take first.val := by simpa [List.slice] using hs1v
      rw [hsum1, hs1_take, hfeq, List.take_of_length_le (by simp [Slice.length])]
  obtain ⟨r', sum', hcopy, hsum⟩ := hrun
  obtain ⟨hlen', hst', hrlen', hlive'⟩ :=
    copy_into_free_preserves_live lw r r' sum sum' data ⟨hcap_pos, hcap_ok, hst_lt, hlen_le⟩ hroom hcopy
  exact ⟨r', sum', hcopy, hsum, hlen', hst', hrlen', hlive'⟩

/-! ## Fast-path checksum & option helpers (proving `value = 0` contradicts `decode = Err`) -/

theorem parseOptions_nop_nop_ts (a b c d e f g h : UInt8) :
    ∃ os, TcpProtoSpec.parseOptions [1, 1, 8, 10, a, b, c, d, e, f, g, h] = .ok os := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack]

theorem parseOptions_ts_eol_eol (a b c d e f g h : UInt8) :
    ∃ os, TcpProtoSpec.parseOptions [8, 10, a, b, c, d, e, f, g, h, 0, 0] = .ok os := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack]

theorem drop_take_step (l : List U8) (k n : Nat) (h : k < l.length) :
    (l.drop k).take (n + 1) = l[k]! :: (l.drop (k + 1)).take n := by
  rw [TcpSegmentRfc.drop_cons_bang l k h, List.take_succ_cons]

theorem list_take_20 (l : List U8) (h : 20 ≤ l.length) :
    l.take 20 =
      [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!,
       l[10]!, l[11]!, l[12]!, l[13]!, l[14]!, l[15]!, l[16]!, l[17]!, l[18]!, l[19]!] := by
  rw [← List.drop_zero (l := l)]
  repeat (rw [drop_take_step l _ _ (by omega)])
  simp

theorem list_drop20_take12 (l : List U8) (h : 32 ≤ l.length) :
    (l.drop 20).take 12 =
      [l[20]!, l[21]!, l[22]!, l[23]!, l[24]!, l[25]!, l[26]!, l[27]!, l[28]!, l[29]!, l[30]!, l[31]!] := by
  repeat (rw [drop_take_step l _ _ (by omega)])
  simp

theorem words16_take20_mod (l : List U8) (h : 20 ≤ l.length) :
    (Wire.words16 (l.take 20)).sum % 65535 =
      ((Wire.words16 [l[0]!, l[1]!, l[2]!, l[3]!]).sum +
       (Wire.words16 [l[4]!, l[5]!, l[6]!, l[7]!]).sum +
       (Wire.words16 [l[8]!, l[9]!, l[10]!, l[11]!]).sum +
       (Wire.words16 [l[12]!, l[13]!, l[14]!, l[15]!]).sum +
       (Wire.words16 [l[16]!, l[17]!, l[18]!, l[19]!]).sum) % 65535 := by
  rw [list_take_20 l h]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem words16_take12_mod (l : List U8) (h : 32 ≤ l.length) :
    (Wire.words16 ((l.drop 20).take 12)).sum % 65535 =
      ((Wire.words16 [l[20]!, l[21]!, l[22]!, l[23]!]).sum +
       (Wire.words16 [l[24]!, l[25]!, l[26]!, l[27]!]).sum +
       (Wire.words16 [l[28]!, l[29]!, l[30]!, l[31]!]).sum) % 65535 := by
  rw [list_drop20_take12 l h]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem be32_mod (bytes : Slice U8) (at' : Usize) (k : Nat) (hk : at'.val = k)
    (hlt : k + 4 ≤ bytes.length) :
    ∃ w : U32, be32 bytes at' = ok w ∧
      w.val = bytes.val[k]!.val * 16777216 + bytes.val[k + 1]!.val * 65536 +
        bytes.val[k + 2]!.val * 256 + bytes.val[k + 3]!.val ∧
      (Wire.words16 [bytes.val[k]!, bytes.val[k + 1]!,
        bytes.val[k + 2]!, bytes.val[k + 3]!]).sum % 65535 = w.val % 65535 := by
  subst hk
  have hb_eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt)
  have h0 : bytes.val[at'.val]!.val < 256 := by scalar_tac
  have h1 : bytes.val[at'.val + 1]!.val < 256 := by scalar_tac
  have h2 : bytes.val[at'.val + 2]!.val < 256 := by scalar_tac
  have h3 : bytes.val[at'.val + 3]!.val < 256 := by scalar_tac
  have hwv' : w.val = bytes.val[at'.val]!.val * 16777216 + bytes.val[at'.val + 1]!.val * 65536 +
      bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val := by
    rw [hwv]; omega
  refine ⟨w, by rwa [hb_eq], hwv', ?_⟩
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hwv']
  have : bytes.val[at'.val]!.val * 16777216 + bytes.val[at'.val + 1]!.val * 65536 +
      bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val =
      (bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val) * 65535 +
      (bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val +
        (bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val)) := by ring
  rw [this, Nat.mul_add_mod_self_right]

theorem pseudo_const_flip_net (net : fictionet_proto_tcp.segment.Network)
    (rnet : fictionet_proto_tcp.segment.Network)
    (hmatch : match rnet, net with
      | .V4 l r, .V4 p u => l = u ∧ r = p
      | .V6 l r, .V6 p u => l = u ∧ r = p
      | _, _ => False) :
    fictionet_proto_tcp.segment.pseudo_const rnet =
      fictionet_proto_tcp.segment.pseudo_const net ∧
    fictionet_proto_tcp.segment.max_segment_len rnet =
      fictionet_proto_tcp.segment.max_segment_len net ∧
    (∃ pc, fictionet_proto_tcp.segment.pseudo_const net = ok pc ∧ pc.val < 2 ^ 36) := by
  cases rnet with
  | V4 l r =>
    cases net with
    | V6 _ _ => exact False.elim hmatch
    | V4 p u =>
      obtain ⟨hl, hr⟩ := hmatch; subst l; subst r
      have hpc_eq : fictionet_proto_tcp.segment.pseudo_const (.V4 u p) =
          fictionet_proto_tcp.segment.pseudo_const (.V4 p u) ∧
          ∃ pc, fictionet_proto_tcp.segment.pseudo_const (.V4 p u) = ok pc ∧ pc.val < 2 ^ 36 := by
        unfold fictionet_proto_tcp.segment.pseudo_const
        simp only [lift, bind_ok]
        have hp : (UScalar.cast UScalarTy.U64 p).val < 4294967296 := by
          rw [UScalar.cast_val_eq]; have := p.hBounds; simp at this ⊢; omega
        have hu : (UScalar.cast UScalarTy.U64 u).val < 4294967296 := by
          rw [UScalar.cast_val_eq]; have := u.hBounds; simp at this ⊢; omega
        obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 u)
          (y := UScalar.cast UScalarTy.U64 p) (by scalar_tac))
        obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 p)
          (y := UScalar.cast UScalarTy.U64 u) (by scalar_tac))
        have hab : a = b := UScalar.eq_of_val_eq (by omega)
        have hprot : (UScalar.cast UScalarTy.U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
          simp [fictionet_proto_tcp.segment.PROTOCOL, UScalar.cast_val_eq]
        obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := b)
          (y := UScalar.cast UScalarTy.U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hprot]; scalar_tac))
        rw [ha, hb, hab, bind_ok, hc]
        exact ⟨rfl, c, rfl, by rw [hcv, hprot]; omega⟩
      exact ⟨hpc_eq.1, rfl, hpc_eq.2⟩
  | V6 l r =>
    cases net with
    | V4 _ _ => exact False.elim hmatch
    | V6 p u =>
      obtain ⟨hl, hr⟩ := hmatch; subst l; subst r
      have hpc_eq : fictionet_proto_tcp.segment.pseudo_const (.V6 u p) =
          fictionet_proto_tcp.segment.pseudo_const (.V6 p u) ∧
          ∃ pc, fictionet_proto_tcp.segment.pseudo_const (.V6 p u) = ok pc ∧ pc.val < 2 ^ 36 := by
        unfold fictionet_proto_tcp.segment.pseudo_const
        dsimp only
        obtain ⟨qp, hqp, -, hqpl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec p)
        obtain ⟨qu, hqu, -, hqul⟩ := ok_of_spec (TcpSegmentRfc.quads_spec u)
        simp only [hqp, hqu, bind_ok, lift]
        obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := qu) (y := qp) (by scalar_tac))
        obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := qp) (y := qu) (by scalar_tac))
        have hab : a = b := UScalar.eq_of_val_eq (by omega)
        have hprot : (UScalar.cast UScalarTy.U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
          simp [fictionet_proto_tcp.segment.PROTOCOL, UScalar.cast_val_eq]
        obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := b)
          (y := UScalar.cast UScalarTy.U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hprot]; scalar_tac))
        rw [ha, hb, hab, bind_ok, hc]
        exact ⟨rfl, c, rfl, by rw [hcv, hprot]; omega⟩
      exact ⟨hpc_eq.1, rfl, hpc_eq.2⟩

theorem holds_value_iff_checksumOk (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
    (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (sum : fictionet_codec.checksum.Internet) (v : U16)
    (hh : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum = ok v) :
    (v = 0#u16) ↔ TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
  obtain ⟨b, hb, hbeq⟩ := ok_of_spec (TcpSegmentRfc.checksum_ok_spec net bytes h20 hmax)
  have hmx : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
    cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  unfold fictionet_proto_tcp.segment.checksum_ok at hb
  dsimp only at hb
  obtain ⟨p, hp, hp_mod, hp_ge, hp_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; omega))
  rw [hp, bind_ok] at hb
  simp only [Slice.len_val] at hp_mod hp_wge
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (CodecMeaning.internet_spec bytes)
  rw [hc, bind_ok] at hb
  simp only [lift, bind_ok] at hb
  obtain ⟨tot, htot, hb⟩ := bind_ok_inv hb
  obtain ⟨st, hst, hb⟩ := bind_ok_inv hb
  obtain ⟨v', hv', hb⟩ := bind_ok_inv hb
  have hbe : b = decide (v' = 0#u16) := (ok_inj hb).symm
  have hnot : (~~~c).val = 65535 - c.val := by
    show (~~~c.bv).toNat = _; rw [BitVec.toNat_not]; rfl
  have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
  have hos : Wire.onesSum bytes.val = Wire.foldCarries (Wire.words16 bytes.val).sum := rfl
  have hos1 := Wire.foldCarries_lt (Wire.words16 bytes.val).sum
  have hic : Wire.internetChecksum bytes.val = 65535 - Wire.onesSum bytes.val := rfl
  have htotv : tot.val = p.val + Wire.foldCarries (Wire.words16 bytes.val).sum := by
    rw [TcpLayerArrive.add_ok _ _ _ htot, hfrom, hnot, hcv, hic, hos]; omega
  have hfc_mod := TcpSegmentRfc.foldCarries_mod65535 (Wire.words16 bytes.val).sum
  have hmod : tot.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htotv,
      Nat.add_mod, hp_mod, hfc_mod, ← Nat.add_mod]
  have hsum_pos : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
  have htot_ge : 6 ≤ tot.val := by omega
  obtain ⟨st', hst', hodd', hstv'⟩ := ok_of_spec (CodecMeaning.of_total_spec tot)
  rw [hst] at hst'; obtain rfl := ok_inj hst'
  obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (CodecMeaning.value_spec st)
  rw [hv'] at hv1; obtain rfl := ok_inj hv1
  obtain ⟨v2, hv2, hv2v⟩ := ok_of_spec (CodecMeaning.value_holds sum _ hh)
  rw [hv] at hv2; obtain rfl := ok_inj hv2
  have hfc_eq : Wire.foldCarries tot.val =
      Wire.foldCarries (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum :=
    CodecMeaning.foldCarries_congr hmod (by omega)
  have hvv' : v = v' := by
    apply UScalar.eq_of_val_eq
    rw [hv1v, CodecMeaning.pendingSum, hodd', hstv', hfc_eq, hv2v, Wire.internetChecksum, Wire.onesSum]
  rw [hvv', ← hbeq, hbe]
  simp

theorem paws_rejects_fields_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32)) :
    ∃ b : Bool, arrive.Conn.paws_rejects_fields bR bM eR eM c flags stamps = ok b := by
  unfold arrive.Conn.paws_rejects_fields arrive.has
  simp only [lift, bind_ok]
  split
  · exact ⟨false, rfl⟩
  · cases c.agreed.stamps with
    | Off => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨false, rfl⟩
    | On =>
      simp only [bind_ok, ↓reduceIte]
      cases stamps with
      | none => exact ⟨false, rfl⟩
      | some p =>
        rcases p with ⟨val, ecr⟩
        change ∃ b, (do
          let b2 ← seq.lt32 val c.ts_recent
          if b2 = true then do
            let i ← seq.sub0 c.now c.recv_cold.ts_recent_at
            let i1 ← arrive.TS_IDLE_LIMIT_MS
            ok (decide (i ≤ i1))
          else ok false) = ok b
        obtain ⟨b, hb, -⟩ := ok_of_spec (TcpLayerArrive.lt32_spec val c.ts_recent)
        rw [hb, bind_ok]
        cases b with
        | false => exact ⟨false, rfl⟩
        | true =>
          obtain ⟨i, hi, -⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec c.now c.recv_cold.ts_recent_at)
          have hlim : ∃ lim, arrive.TS_IDLE_LIMIT_MS = ok lim := by
            unfold arrive.TS_IDLE_LIMIT_MS
            obtain ⟨x0, hx0, hx0v⟩ := ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by scalar_tac))
            obtain ⟨x1, hx1, hx1v⟩ := ok_of_spec (UScalar.mul_spec (x := x0) (y := 60#u64) (by simp at hx0v; scalar_tac))
            obtain ⟨x2, hx2, hx2v⟩ := ok_of_spec (UScalar.mul_spec (x := x1) (y := 60#u64) (by simp at hx0v hx1v; scalar_tac))
            obtain ⟨x3, hx3, -⟩ := ok_of_spec (UScalar.mul_spec (x := x2) (y := 1000#u64) (by simp at hx0v hx1v hx2v; scalar_tac))
            exact ⟨x3, by simp [hx0, hx1, hx2, hx3, bind_ok]⟩
          obtain ⟨lim, hlim⟩ := hlim
          rw [hi, bind_ok, hlim, bind_ok]
          exact ⟨decide (i ≤ lim), rfl⟩

/-! ## Replacing `row.recv_buffer` with free-space-copied `r_buf` preserves `TcpTopRel` -/

theorem tcpTopRel_replace_recv_buf_free {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_a s_b : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
    (hearly0 : row.early.len = 0#usize)
    (hbuf_len : ((bufLaw laws).view r_buf.storage).length = ((bufLaw laws).view row.recv_buffer.storage).length)
    (hbuf_st : r_buf.start = row.recv_buffer.start)
    (hbuf_rl : r_buf.len = row.recv_buffer.len)
    (hbuf_live : ∀ k < row.recv_buffer.len.val,
      ((bufLaw laws).view r_buf.storage).val[(row.recv_buffer.start.val + k) % ((bufLaw laws).view row.recv_buffer.storage).length]? =
        ((bufLaw laws).view row.recv_buffer.storage).val[(row.recv_buffer.start.val + k) % ((bufLaw laws).view row.recv_buffer.storage).length]?)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start) (h_ol : s_a.owed_len = s_b.owed_len)
    (h_k : s_a.key = s_b.key) (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_clk : s_a.clock = s_b.clock)
    (hcnt_ab : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows at_ =
      ok (some { row with recv_buffer := r_buf }))
    (h_rat_b : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows at_ = ok (some row))
    (hR : TcpTopRel mem laws config key s_b l' h') :
    TcpTopRel mem laws config key s_a l' h' := by
  let row2 : conn.Conn Bf Rn := { row with recv_buffer := r_buf }
  have hslot_cases : ∀ j r, SlotSome mem s_a j r →
      (j = at_ ∧ r = row2 ∧ SlotSome mem s_b at_ row) ∨ (j ≠ at_ ∧ SlotSome mem s_b j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_a] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.symm.trans hn1, hlt1, h_rat_b⟩
    · rw [h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.symm.trans hn1, hlt1, hr1⟩
  have hslot_b_to_a : ∀ j r, SlotSome mem s_b j r →
      (j = at_ ∧ r = row ∧ SlotSome mem s_a at_ row2) ∨ (j ≠ at_ ∧ SlotSome mem s_a j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_b] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.trans hn1, hlt1, h_rat_a⟩
    · rw [← h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.trans hn1, hlt1, hr1⟩
  have hbyte_eq : ∀ k < row.recv_buffer.len.val,
      ringByteAt (bufLaw laws) r_buf k = ringByteAt (bufLaw laws) row.recv_buffer k := by
    intro k hk
    unfold ringByteAt
    dsimp only
    rw [hbuf_st, hbuf_len, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hbuf_live k hk]
  have hboard_nil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.early.rows) row.early.len = [] := by
    rw [hearly0]; simp [TcpLayerSackInv.boardOf]
  have hrm_iff : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row2) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := by
    intro inc
    have hrid : slotRecordId at_ row2 = slotRecordId at_ row := rfl
    rw [hrid]
    constructor <;> intro hrm
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns
            dsimp only [row2, OfferOpens] at h ⊢
            rw [hbuf_len, hbuf_rl] at h
            exact h
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2] at h1 h2 h3 h4
            rw [hbuf_rl] at h1 h4
            exact ⟨h1, h2, h3, fun k hk => by rw [← hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho
            dsimp only [row2] at h
            rw [hbuf_len] at h
            exact h }
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns
            dsimp only [row2, OfferOpens] at h ⊢
            rw [hbuf_len, hbuf_rl]
            exact h
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2]
            rw [hbuf_rl]
            exact ⟨h1, h2, h3, fun k hk => by rw [hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by dsimp only [row2] at hr; rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho
            dsimp only [row2]
            rw [hbuf_len]
            exact h }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hR.witness
  refine
    { kept := hR.kept
      no_wire_close := hR.no_wire_close
      no_rtt_cleared := hR.no_rtt_cleared
      open_first := hR.open_first
      clock_inv :=
        { key_eq := by rw [h_k]; exact hR.clock_inv.key_eq
          non_decreasing := hR.clock_inv.non_decreasing
          clock_eq := by rw [h_clk]; exact hR.clock_inv.clock_eq
          host_time_le := by rw [h_clk]; exact hR.clock_inv.host_time_le
          owed_cap_pos := by rw [h_o]; exact hR.clock_inv.owed_cap_pos
          owed_cap_ok := by rw [h_o]; exact hR.clock_inv.owed_cap_ok
          owed_len_le := by rw [h_ol, h_o]; exact hR.clock_inv.owed_len_le
          owed_start_lt := by rw [h_os, h_o]; exact hR.clock_inv.owed_start_lt
          turn_bound := fun n hn => by rw [h_t]; exact hR.clock_inv.turn_bound n (by rwa [← hcnt_ab])
          deferred_clock := by rw [h_dm, h_da, h_clk]; exact hR.clock_inv.deferred_clock
          row_now_le := fun j r hs => by
            rw [h_clk]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.clock_inv.row_now_le at_ row hsb
            · exact hR.clock_inv.row_now_le j r hsb
          row_ecn_hold_clock := fun j r hs => by
            rw [h_clk]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r
              exact (hR.clock_inv.row_ecn_hold_clock at_ row hsb).of_frame rfl id rfl le_rfl
            · exact hR.clock_inv.row_ecn_hold_clock j r hsb
          row_fresh_isn := fun j r hs => by
            rw [h_clk]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r
              exact (hR.clock_inv.row_fresh_isn at_ row hsb).of_frame id rfl rfl rfl rfl rfl le_rfl
            · exact hR.clock_inv.row_fresh_isn j r hsb }
      host_queue :=
        { owed_match := by
            obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hR.host_queue.owed_match
            refine ⟨ost, host, by rw [h_ol]; exact hl, fun k hk => by rw [h_o, h_os]; exact hg k (by rwa [← h_ol]), hnd, ?_, ?_⟩
            · intro nm e hm
              obtain ⟨j, r, en, sq, ts, hp, tp, tv, te, hs, hi, hr, hm'⟩ := hab1 nm e hm
              rcases hslot_b_to_a j r hs with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
              · exact ⟨j, r, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
            · intro j r en sq ts hp tp tv te hs hr
              rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hab2 at_ row en sq ts hp tp tv te hsb hr
              · exact hab2 j r en sq ts hp tp tv te hsb hr
          deferred_rows_sync := fun ⟨j, r, hs, hne, hcd⟩ => by
            rw [h_dm]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_rows_sync ⟨at_, row, hsb, hne, hcd⟩
            · exact hR.host_queue.deferred_rows_sync ⟨j, r, hsb, hne, hcd⟩
          deferred_row_logged := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_row_logged at_ row hsb hne hcd
            · exact hR.host_queue.deferred_row_logged j r hsb hne hcd
          deferred_tw_live := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_tw_live at_ row hsb hne hcd
            · deferred_tw (hR.host_queue.deferred_tw_live j r hsb hne hcd)
          deferred_owed_imp := by rw [h_dm, h_ol]; exact hR.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [h_dm]; exact hR.host_queue.deferred_mask_bits
          deferred_at_far := by rw [h_dm, h_da]; exact hR.host_queue.deferred_at_far
          reports_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) at_ row hsb
            · exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) j r hsb
          advice_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) at_ row hsb
            · exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) j r hsb
          pending_reports_match := by
            obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hR.host_queue.pending_reports_match
            refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rep => (hi2 nm rep).trans ⟨?_, ?_⟩⟩
            · rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hi1 at_ row hsb
              · exact hi1 j r hsb
            · rintro ⟨j, r, hsb, hid, hmem⟩
              rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, hsa, hid, hmem⟩
              · exact ⟨j, r, hsa, hid, hmem⟩
            · rintro ⟨j, r, hsa, hid, hmem⟩
              rcases hslot_cases j r hsa with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact ⟨at_, row, hsb, hid, hmem⟩
              · exact ⟨j, r, hsb, hid, hmem⟩ }
      witness := ⟨cs, hreads, ?_, ?_, ?_⟩ }
  · exact
      { count_ok := by rw [hcnt_ab]; exact hrows.count_ok
        gen_mono := fun j r g hs hmem => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.gen_mono at_ row g hsb hmem
          · exact hrows.gen_mono j r g hsb hmem
        cold_mask_sound := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.cold_mask_sound at_ row hsb
          · exact hrows.cold_mask_sound j r hsb
        live_no_reset := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_reset at_ row hsb hne
          · exact hrows.live_no_reset j r hsb hne
        live_no_close_report := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_close_report at_ row hsb hne
          · exact hrows.live_no_close_report j r hsb hne
        est_fin_none := fun j r hs established => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.est_fin_none at_ row hsb established
          · exact hrows.est_fin_none j r hsb established
        est_recv_fin := fun j r hs established => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.est_recv_fin at_ row hsb established
          · exact hrows.est_recv_fin j r hsb established
        rx_shift_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; dsimp only [row2]; rw [hbuf_len]; exact hrows.rx_shift_eq at_ row hsb
          · exact hrows.rx_shift_eq j r hsb
        retrans_limits_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.retrans_limits_wf at_ row hsb
          · exact hrows.retrans_limits_wf j r hsb
        syn_una_iss_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.syn_una_iss_sync at_ row hsb
          · exact hrows.syn_una_iss_sync j r hsb
        ts_offset_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.ts_offset_sync at_ row hsb
          · exact hrows.ts_offset_sync j r hsb
        receive_shift_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.receive_shift_sync at_ row hsb
          · exact hrows.receive_shift_sync j r hsb
        pre_sync_clean := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; dsimp only [row2]; rw [hbuf_rl]; exact hrows.pre_sync_clean at_ row hsb
          · exact hrows.pre_sync_clean j r hsb
        send_max_le_buf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.send_max_le_buf at_ row hsb
          · exact hrows.send_max_le_buf j r hsb
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; have hwf := hrows.slot_wf at_ row hsb
            refine ⟨by dsimp only [row2]; unfold RingWf; rw [hbuf_len, hbuf_st, hbuf_rl]; exact hwf.1,
              hwf.2.1,
              by dsimp only [row2]; rw [hbuf_len]; exact hwf.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
              by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact hwf.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              (fun hl => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
                exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩),
              (fun hf => by
                obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
                  c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,
                  inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hf
                exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
                  c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27,
                  by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact c28, c29,
                  inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩)⟩
          · exact hrows.slot_wf j r hsb
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r, hsb, hne, hid, hrm⟩ => by
            apply hna
            rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
            · subst j; subst r
              exact ⟨at_, row2, hsa, hne, hid, by rw [← hid] at hrm ⊢; exact (hrm_iff inc).mpr hrm⟩
            · exact ⟨j, r, hsa, hne, hid, hrm⟩)
        unique_tcb := fun i1 i2 r1 r2 hne h1 h2 hf1 hf2 => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, hb1⟩ | ⟨-, hb1⟩
          · subst i1; subst r1
            rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · exact absurd hja2.symm hne
            · exact hrows.unique_tcb at_ i2 row r2 hne hb1 hb2 hf1 hf2
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, hb2⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; exact hrows.unique_tcb i1 at_ r1 row hne hb1 hb2 hf1 hf2
            · exact hrows.unique_tcb i1 i2 r1 r2 hne hb1 hb2 hf1 hf2
        unique_listen := fun i1 i2 r1 r2 hne h1 h2 hl1 hl2 hlp => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, hb1⟩ | ⟨-, hb1⟩
          · subst i1; subst r1
            rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · exact absurd hja2.symm hne
            · exact hrows.unique_listen at_ i2 row r2 hne hb1 hb2 hl1 hl2 hlp
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, hb2⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; exact hrows.unique_listen i1 at_ r1 row hne hb1 hb2 hl1 hl2 hlp
            · exact hrows.unique_listen i1 i2 r1 r2 hne hb1 hb2 hl1 hl2 hlp
        reopen_saved_sync := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            have h := hrows.reopen_saved_sync at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
            dsimp only [row2]; rw [hbuf_len]; exact h
          · exact hrows.reopen_saved_sync j r inc ⟨hsb, hne, hlast, hrm⟩ }
  · exact
      { rto_floor := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.rto_floor at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hnb.rto_floor j r inc ⟨hsb, hne, hlast, hrm⟩
        persist_at_una := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            rw [h_clk]
            exact hnb.persist_at_una at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · rw [h_clk]
            exact hnb.persist_at_una j r inc ⟨hsb, hne, hlast, hrm⟩
        persist_floor := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.persist_floor at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hnb.persist_floor j r inc ⟨hsb, hne, hlast, hrm⟩
        time_wait_exact := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.time_wait_exact at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hnb.time_wait_exact j r inc ⟨hsb, hne, hlast, hrm⟩
        time_wait_only := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.time_wait_only at_ row hsb
          · exact hnb.time_wait_only j r hsb
        user_timeout_valid := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.user_timeout_valid at_ row hsb
          · exact hnb.user_timeout_valid j r hsb
        idle_positive_and_eligible := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.idle_positive_and_eligible at_ row hsb
          · exact hnb.idle_positive_and_eligible j r hsb
        idle_deadlines_exact := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.idle_deadlines_exact at_ row hsb
          · exact hnb.idle_deadlines_exact j r hsb
        rtt_min_floor := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.rtt_min_floor at_ row hsb
          · exact hnb.rtt_min_floor j r hsb
        timers_wake_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.timers_wake_eq at_ row hsb
          · exact hnb.timers_wake_eq j r hsb }
  · exact
      { owed_conn_replies := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.owed_conn_replies at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.owed_conn_replies j r inc ⟨hsb, hne, hlast, hrm⟩
        active_open_syn_due := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.active_open_syn_due at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.active_open_syn_due j r inc ⟨hsb, hne, hlast, hrm⟩
        ack_deadline_armed := fun j r inc idx rx ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.ack_deadline_armed at_ row inc idx rx ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.ack_deadline_armed j r inc idx rx ⟨hsb, hne, hlast, hrm⟩
        unacked_rto_armed := fun j r inc t0 ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.unacked_rto_armed at_ row inc t0 ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.unacked_rto_armed j r inc t0 ⟨hsb, hne, hlast, hrm⟩
        unacked_retransmit_armed := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.unacked_retransmit_armed at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.unacked_retransmit_armed j r inc ⟨hsb, hne, hlast, hrm⟩
        zwp_armed := fun j r inc b ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.zwp_armed at_ row inc b ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.zwp_armed j r inc b ⟨hsb, hne, hlast, hrm⟩
        fin_queued_progress := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.fin_queued_progress at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.fin_queued_progress j r inc ⟨hsb, hne, hlast, hrm⟩
        fin_queued_ready := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.fin_queued_ready at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.fin_queued_ready j r inc ⟨hsb, hne, hlast, hrm⟩
        unsent_progress := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.unsent_progress at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.unsent_progress j r inc ⟨hsb, hne, hlast, hrm⟩
        pending_reset_tracked := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.pending_reset_tracked at_ row hsb
          · exact hdue.pending_reset_tracked j r hsb
        pending_report_pullable := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_rep]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.pending_report_pullable at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.pending_report_pullable j r inc ⟨hsb, hne, hlast, hrm⟩ }

/-! ## Fast-path checksum & contradiction helpers (factored out for low heartbeat cost) -/

theorem uscalar_max_u64 : UScalar.max .U64 = 18446744073709551615 := by
  simp only [UScalar.max, UScalar.cMax, UScalarTy.numBits]; norm_num

theorem fast_path_hdr_total_spec (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (pc tx_base_sum : U64) (w0 i1 seq_wire ack_wire w3 w4 : U32)
    (opt_sum : U64) (header_len : Usize)
    (hge : 20 ≤ bytes.length) (hmx65 : bytes.length ≤ 65535)
    (hpc : fictionet_proto_tcp.segment.pseudo_const net = ok pc) (hpc_lt : pc.val < 2 ^ 36)
    (htxsum : tx_base_sum.val = pc.val + (UScalar.cast .U16 (w0 &&& 65535#u32)).val + (UScalar.cast .U16 i1).val)
    (hw0v : w0.val = bytes.val[0]!.val * 16777216 + bytes.val[1]!.val * 65536 + bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (hi1v : i1.val = w0.val >>> (16#i32 : I32).toNat)
    (hsqm : (Wire.words16 [bytes.val[4]!, bytes.val[5]!, bytes.val[6]!, bytes.val[7]!]).sum % 65535 = seq_wire.val % 65535)
    (hakm : (Wire.words16 [bytes.val[8]!, bytes.val[9]!, bytes.val[10]!, bytes.val[11]!]).sum % 65535 = ack_wire.val % 65535)
    (hw3m : (Wire.words16 [bytes.val[12]!, bytes.val[13]!, bytes.val[14]!, bytes.val[15]!]).sum % 65535 = w3.val % 65535)
    (hw4m : (Wire.words16 [bytes.val[16]!, bytes.val[17]!, bytes.val[18]!, bytes.val[19]!]).sum % 65535 = w4.val % 65535)
    (hopt_lt : opt_sum.val < 3 * 2 ^ 32)
    (hopt_mod : opt_sum.val % 65535 = (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535)
    (hhl_le_len : header_len.val ≤ bytes.length)
    (hhl_cases : header_len.val = 20 ∨ header_len.val = 32) :
    ∃ i20 i22 i24 i26 i28 hdr_total sum_hdr,
      tx_base_sum + UScalar.cast .U64 (Slice.len bytes) = ok i20 ∧
      i20 + core.convert.num.FromU64U32.from seq_wire = ok i22 ∧
      i22 + core.convert.num.FromU64U32.from ack_wire = ok i24 ∧
      i24 + core.convert.num.FromU64U32.from w3 = ok i26 ∧
      i26 + core.convert.num.FromU64U32.from w4 = ok i28 ∧
      i28 + opt_sum = ok hdr_total ∧
      fictionet_codec.checksum.Internet.of_total hdr_total = ok sum_hdr ∧
      CodecMeaning.Holds sum_hdr (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val) := by
  have hu64_max : UScalar.max .U64 = 18446744073709551615 := uscalar_max_u64
  have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val :=
    core.convert.num.FromU64U32.from_val_eq
  have hcast64 : (UScalar.cast .U64 (Slice.len bytes)).val = bytes.length := by
    rw [TcpLayerArrive.cast_usize_u64, Slice.len_val]
  let sp := UScalar.cast .U16 i1
  let dp := UScalar.cast .U16 (w0 &&& 65535#u32)
  have hdp_lt : (UScalar.cast .U16 (w0 &&& 65535#u32)).val < 65536 :=
    (UScalar.cast .U16 (w0 &&& 65535#u32)).bv.isLt
  have hsp_lt : (UScalar.cast .U16 i1).val < 65536 :=
    (UScalar.cast .U16 i1).bv.isLt
  have hsq_lt : seq_wire.val < 4294967296 := seq_wire.bv.isLt
  have hak_lt : ack_wire.val < 4294967296 := ack_wire.bv.isLt
  have hw3_lt : w3.val < 4294967296 := w3.bv.isLt
  have hw4_lt : w4.val < 4294967296 := w4.bv.isLt
  have hpc_lt' : pc.val < 68719476736 := by
    have h : (2 : Nat) ^ 36 = 68719476736 := by norm_num
    linarith
  have hopt_lt' : opt_sum.val < 12884901888 := by
    have h : 3 * (2 : Nat) ^ 32 = 12884901888 := by norm_num
    linarith
  obtain ⟨i20, hi20, hi20v⟩ := ok_of_spec (UScalar.add_spec (x := tx_base_sum)
    (y := UScalar.cast .U64 (Slice.len bytes)) (by rw [hcast64, htxsum, hu64_max]; linarith))
  obtain ⟨i22, hi22, hi22v⟩ := ok_of_spec (UScalar.add_spec (x := i20)
    (y := core.convert.num.FromU64U32.from seq_wire) (by rw [hi20v, hcast64, htxsum, hfrom32, hu64_max]; linarith))
  obtain ⟨i24, hi24, hi24v⟩ := ok_of_spec (UScalar.add_spec (x := i22)
    (y := core.convert.num.FromU64U32.from ack_wire) (by rw [hi22v, hi20v, hcast64, htxsum, hfrom32, hfrom32, hu64_max]; linarith))
  obtain ⟨i26, hi26, hi26v⟩ := ok_of_spec (UScalar.add_spec (x := i24)
    (y := core.convert.num.FromU64U32.from w3) (by rw [hi24v, hi22v, hi20v, hcast64, htxsum, hfrom32, hfrom32, hfrom32, hu64_max]; linarith))
  obtain ⟨i28, hi28, hi28v⟩ := ok_of_spec (UScalar.add_spec (x := i26)
    (y := core.convert.num.FromU64U32.from w4) (by rw [hi26v, hi24v, hi22v, hi20v, hcast64, htxsum, hfrom32, hfrom32, hfrom32, hfrom32, hu64_max]; linarith))
  obtain ⟨hdr_total, hhdr_tot, hhdr_totv⟩ := ok_of_spec (UScalar.add_spec (x := i28)
    (y := opt_sum) (by rw [hi28v, hi26v, hi24v, hi22v, hi20v, hcast64, htxsum, hfrom32, hfrom32, hfrom32, hfrom32, hu64_max]; linarith))
  have htotv : hdr_total.val = (pc.val + bytes.length) +
      ((dp.val + sp.val) + seq_wire.val + ack_wire.val + w3.val + w4.val) + opt_sum.val := by
    dsimp only [dp, sp]
    rw [hhdr_totv, hi28v, hi26v, hi24v, hi22v, hi20v, hcast64, htxsum,
      hfrom32, hfrom32, hfrom32, hfrom32]; linarith
  obtain ⟨ps, hps, hps_mod, hps_ge, hps_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; linarith))
  have hps_val : ps.val = pc.val + bytes.length := by
    unfold fictionet_proto_tcp.segment.pseudo_sum at hps
    rw [hpc, bind_ok] at hps; simp only [lift, bind_ok] at hps
    rw [TcpLayerArrive.add_ok _ _ _ hps, TcpLayerArrive.cast_usize_u64, Slice.len_val]
  rw [Slice.len_val] at hps_mod hps_wge; rw [hps_val] at hps_mod hps_ge
  have hblt : ∀ (k : Nat), (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
  have hspv : sp.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
    have h16 : (16#i32 : I32).toNat = 16 := by decide
    have hi1_eq : i1.val = w0.val / 65536 := by
      rw [hi1v, Nat.shiftRight_eq_div_pow, h16, show (2 : Nat) ^ 16 = 65536 by norm_num]
    have h0 := hblt 0; have h1 := hblt 1; have h2 := hblt 2; have h3 := hblt 3
    dsimp only [sp]; rw [UScalar.cast_val_eq, hi1_eq, hw0v]
    simp only [UScalarTy.numBits, show (2 : Nat) ^ 16 = 65536 by norm_num]
    clear hsqm hakm hw3m hw4m hopt_mod hps_mod
    omega
  have hdpv : dp.val = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    have h0 := hblt 0; have h1 := hblt 1; have h2 := hblt 2; have h3 := hblt 3
    dsimp only [dp]; rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w0.val &&& (2 ^ 16 - 1)) % 65536 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hw0v, show (2 : Nat) ^ 16 = 65536 by norm_num]
    clear hsqm hakm hw3m hw4m hopt_mod hps_mod
    omega
  have hw0_sp_dp : (dp.val + sp.val) % 65535 =
      (Wire.words16 [bytes.val[0]!, bytes.val[1]!, bytes.val[2]!, bytes.val[3]!]).sum % 65535 := by
    rw [hdpv, hspv]; simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact congrArg (· % 65535) (Nat.add_comm _ _)
  have h20_mod : ((dp.val + sp.val) + seq_wire.val + ack_wire.val + w3.val + w4.val) % 65535 =
      (Wire.words16 (bytes.val.take 20)).sum % 65535 := by
    rw [words16_take20_mod bytes.val hge]
    exact TcpLayerSegmentOut.add_mod2
      (TcpLayerSegmentOut.add_mod2
        (TcpLayerSegmentOut.add_mod2
          (TcpLayerSegmentOut.add_mod2 hw0_sp_dp hsqm.symm) hakm.symm) hw3m.symm) hw4m.symm
  have htake_split : bytes.val.take header_len.val =
      bytes.val.take 20 ++ (bytes.val.drop 20).take (header_len.val - 20) := by
    rcases hhl_cases with e | e
    · rw [e]; simp
    · rw [e]; conv_lhs => rw [← List.take_append_drop 20 (bytes.val.take 32)]
      rw [List.take_take, List.drop_take]; simp
  have htake_len : (bytes.val.take header_len.val).length = header_len.val := by
    simp [List.length_take]; omega
  have hge' : 20 ≤ bytes.val.length := hge
  have hmod_all : hdr_total.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htake_split,
      Wire.words16_sum_append _ _ (by simp [List.length_take]; omega), ← Nat.add_assoc, htotv]
    exact TcpLayerSegmentOut.add_mod3 hps_mod h20_mod hopt_mod
  have hpos_all : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < 6) hps_wge) (Nat.le_add_right _ _)
  obtain ⟨t_c, ht_c, hth⟩ := ok_of_spec (CodecMeaning.holds_of_total hdr_total
    (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val)
    (by rw [List.length_append, htake_len]
        have := TcpSegmentRfc.pseudoBytes_even net bytes.length
        rcases hhl_cases with e | e <;> (clear hsqm hakm hw3m hw4m hopt_mod hps_mod h20_mod hmod_all; omega))
    (CodecMeaning.foldCarries_congr hmod_all (by
      constructor <;> intro hz
      · exfalso; linarith
      · exfalso; linarith)))
  exact ⟨i20, i22, i24, i26, i28, hdr_total, t_c, hi20, hi22, hi24, hi26, hi28, hhdr_tot, ht_c, hth⟩

theorem fast_path_value_ne0 (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (w3 i3 : U32) (header_len : Usize)
    (hspec_err : ∃ e, TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .error e)
    (hge : 20 ≤ bytes.length) (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (hw3v : w3.val = bytes.val[12]!.val * 16777216 + bytes.val[13]!.val * 65536 + bytes.val[14]!.val * 256 + bytes.val[15]!.val)
    (hi3v : i3.val = w3.val >>> (28#i32 : I32).toNat)
    (hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4)
    (hhl_le_len : header_len.val ≤ bytes.length)
    (hhl_cases : header_len.val = 20 ∨ header_len.val = 32)
    (hos_ex : ∃ os, TcpProtoSpec.parseOptions (TcpSegmentRfc.tb ((bytes.val.drop 20).take (header_len.val - 20))) = .ok os)
    (sum_all : fictionet_codec.checksum.Internet) (v : U16)
    (hholds : CodecMeaning.Holds sum_all (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum_all = ok v) :
    v ≠ 0#u16 := by
  intro hv0
  have hck : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true :=
    (holds_value_iff_checksumOk net bytes hge hmax sum_all v hholds hv).mp hv0
  have hdo_eq : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset = header_len.val / 4 := by
    have hblt : ∀ (k : Nat), (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
    have hi3_eq : i3.val = bytes.val[12]!.val / 16 := by
      have h28 : (28#i32 : I32).toNat = 28 := by decide
      rw [hi3v, Nat.shiftRight_eq_div_pow, h28, hw3v, show (2 : Nat) ^ 28 = 268435456 by norm_num]
      have := hblt 12; have := hblt 13; have := hblt 14; have := hblt 15
      omega
    have hdo_v : (UScalar.cast .Usize i3).val = bytes.val[12]!.val / 16 := by
      rw [UScalar.cast_val_eq, hi3_eq]
      have h12 := hblt 12
      have hlt32 : bytes.val[12]!.val / 16 < 2 ^ 32 := by
        have : 256 < (2 : Nat) ^ 32 := by norm_num
        omega
      have hlt64 : bytes.val[12]!.val / 16 < 2 ^ 64 := by
        have : 256 < (2 : Nat) ^ 64 := by norm_num
        omega
      rcases System.Platform.numBits_eq with e | e
      · simp only [UScalarTy.numBits, e]; exact Nat.mod_eq_of_lt hlt32
      · simp only [UScalarTy.numBits, e]; exact Nat.mod_eq_of_lt hlt64
    have hge' : 20 ≤ bytes.val.length := hge
    simp only [TcpProtoSpec.parseHeader, hhl_val]
    rw [TcpSegmentRfc.byteAt_tb bytes.val 12 (by omega), ← hdo_v]; omega
  obtain ⟨os, hos_raw⟩ := hos_ex
  have hos : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (TcpSegmentRfc.tb bytes.val)) = .ok os := by
    have harea : TcpProtoSpec.optionArea (TcpSegmentRfc.tb bytes.val) =
        TcpSegmentRfc.tb ((bytes.val.drop 20).take (header_len.val - 20)) := by
      unfold TcpProtoSpec.optionArea TcpProtoSpec.headerLen TcpProtoSpec.fixedHeaderLen
      have hdo' : TcpProtoSpec.byteAt (TcpSegmentRfc.tb bytes.val) 12 / 16 = header_len.val / 4 := hdo_eq
      rw [hdo']
      have h4d : 4 * (header_len.val / 4) = header_len.val := by rcases hhl_cases with e | e <;> omega
      rw [h4d]; simp [TcpSegmentRfc.tb, List.map_take, List.map_drop]
    rw [harea]; exact hos_raw
  obtain ⟨e_sp, hsp_e⟩ := hspec_err
  unfold TcpProtoSpec.decode at hsp_e
  have hlen_tb : (TcpSegmentRfc.tb bytes.val).length = bytes.length := by simp [TcpSegmentRfc.tb, Slice.length]
  have h1 : ¬ (TcpSegmentRfc.tb bytes.val).length < TcpProtoSpec.fixedHeaderLen := by
    simp [TcpProtoSpec.fixedHeaderLen, hlen_tb]; omega
  have h2 : ¬ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) < (TcpSegmentRfc.tb bytes.val).length := by
    rw [hlen_tb]; omega
  have h3 : ¬ (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset < 5 := by
    rw [hdo_eq]; rcases hhl_cases with e | e <;> omega
  have h4 : ¬ (TcpSegmentRfc.tb bytes.val).length < 4 * (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).dataOffset := by
    rw [hdo_eq, hlen_tb]; rcases hhl_cases with e | e <;> omega
  simp only [h1, h2, h3, h4, hck, hos, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hsp_e
  cases hsp_e

theorem match_state_est (st : conn.State) :
    (match st with
     | .Closed => ok (conn.State.Closed, false)
     | .Listen => ok (conn.State.Listen, false)
     | .SynSent => ok (conn.State.SynSent, false)
     | .SynReceived => ok (conn.State.SynReceived, false)
     | .Established => ok (conn.State.Established, true)
     | .FinWait1 => ok (conn.State.FinWait1, false)
     | .FinWait2 => ok (conn.State.FinWait2, false)
     | .CloseWait => ok (conn.State.CloseWait, false)
     | .Closing => ok (conn.State.Closing, false)
     | .LastAck => ok (conn.State.LastAck, false)
     | .TimeWait => ok (conn.State.TimeWait, false)) =
    ok (st, match st with | .Established => true | _ => false) := by
  cases st <;> rfl

theorem match_fin_none (f : conn.Fin) :
    (match f with
     | .None => ok (conn.Fin.None, true)
     | .Queued => ok (conn.Fin.Queued, false)
     | .Sent _ => ok (f, false)) =
    ok (f, match f with | .None => true | _ => false) := by
  cases f <;> rfl

theorem match_idle_off (idl : conn.Idle) :
    (match idl with
     | .Off => ok (conn.Idle.Off, true)
     | .On => ok (conn.Idle.On, false)) =
    ok (idl, match idl with | .Off => true | .On => false) := by
  cases idl <;> rfl

theorem fast_path_options_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (bytes : Slice U8) (row : conn.Conn Bf Rn) (i3 : U32) (flags : U8) (header_len : Usize)
    (hdo_cases : UScalar.cast .Usize i3 = 5#usize ∨ UScalar.cast .Usize i3 = 8#usize)
    (hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4)
    (hhl_le_len : header_len.val ≤ bytes.length) :
    ∃ (opt_ok : Bool) (opt_sum : U64) (stamps : Option (U32 × U32)),
      (if UScalar.cast .Usize i3 = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i18 ← lift (core.convert.num.FromU64U32.from o0)
        let i19 ← lift (core.convert.num.FromU64U32.from o11)
        let i20 ← i18 + i19
        let i21 ← lift (core.convert.num.FromU64U32.from o2)
        let sum ← i20 + i21
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i22 ← o0 >>> 16#i32
            let i23 ← lift (UScalar.cast .U16 o2)
            if (i22 = 2058#u32) && (i23 = 0#u16) then do
              let i24 ← o0 <<< 16#i32
              let i25 ← o11 >>> 16#i32
              let i26 ← lift (i24 ||| i25)
              let i27 ← o11 <<< 16#i32
              let i28 ← o2 >>> 16#i32
              let i29 ← lift (i27 ||| i28)
              ok (true, some (i26, i29))
            else ok (false, none)
        let b4 ← arrive.Conn.paws_rejects_fields
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row flags ts
        let (b5, i22, o3) ←
          if ok_ts
          then do
            let b6 ← if b4 then ok false else ok true
            ok (b6, sum, ts)
          else ok (false, sum, ts)
        ok (row.agreed, b5, i22, o3)
      else do
        let (s1, b4) ←
          match row.agreed.stamps with
          | conn.Stamps.Off => ok (conn.Stamps.Off, true)
          | conn.Stamps.On => ok (conn.Stamps.On, false)
        ok ({ row.agreed with stamps := s1 }, b4, 0#u64, none)) = ok (row.agreed, opt_ok, opt_sum, stamps) ∧
      opt_sum.val < 3 * 2 ^ 32 ∧
      (opt_ok = true →
        opt_sum.val % 65535 = (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535 ∧
        ∃ os, TcpProtoSpec.parseOptions (TcpSegmentRfc.tb ((bytes.val.drop 20).take (header_len.val - 20))) = .ok os) := by
  have hu64_max : UScalar.max .U64 = 18446744073709551615 := uscalar_max_u64
  by_cases h8 : UScalar.cast .Usize i3 = 8#usize
  · simp only [h8, ↓reduceIte]
    have hhl32 : header_len.val = 32 := by rw [hhl_val, h8]; simp
    have h32 : 32 ≤ bytes.length := by omega
    obtain ⟨o0, ho0, ho0v, ho0m⟩ := be32_mod bytes 20#usize 20 rfl (by omega)
    obtain ⟨o11, ho11, ho11v, ho11m⟩ := be32_mod bytes 24#usize 24 rfl (by omega)
    obtain ⟨o2, ho2, ho2v, ho2m⟩ := be32_mod bytes 28#usize 28 rfl (by omega)
    simp only [Nat.reduceAdd] at ho0v ho11v ho2v
    have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val :=
      core.convert.num.FromU64U32.from_val_eq
    have ho0_lt : o0.val < 4294967296 := o0.bv.isLt
    have ho11_lt : o11.val < 4294967296 := o11.bv.isLt
    have ho2_lt : o2.val < 4294967296 := o2.bv.isLt
    obtain ⟨i20, hi20, hi20v⟩ := ok_of_spec (UScalar.add_spec
      (x := core.convert.num.FromU64U32.from o0) (y := core.convert.num.FromU64U32.from o11)
      (by rw [hfrom32, hfrom32, hu64_max]; linarith))
    obtain ⟨sum_o, hsum_o, hsum_ov⟩ := ok_of_spec (UScalar.add_spec
      (x := i20) (y := core.convert.num.FromU64U32.from o2)
      (by rw [hi20v, hfrom32, hfrom32, hfrom32, hu64_max]; linarith))
    have hsum_val : sum_o.val = o0.val + o11.val + o2.val := by
      rw [hsum_ov, hi20v, hfrom32, hfrom32, hfrom32]
    have hsum_lt : sum_o.val < 3 * 2 ^ 32 := by
      have : 3 * (2 : Nat) ^ 32 = 12884901888 := by norm_num
      linarith
    have hsum_mod : sum_o.val % 65535 =
        (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535 := by
      rw [hhl32, show 32 - 20 = 12 by rfl, words16_take12_mod bytes.val h32, hsum_val]
      exact TcpLayerSegmentOut.add_mod3 ho0m.symm ho11m.symm ho2m.symm
    have hblt : ∀ (k : Nat), (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
    have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
    rw [ho0, bind_ok, ho11, bind_ok, ho2, bind_ok, hlift, bind_ok, hlift, bind_ok, hi20, bind_ok,
      hlift, bind_ok, hsum_o, bind_ok]
    by_cases hts1 : o0 = 16844810#u32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hts1), bind_ok, uncurry_apply_pair]
      obtain ⟨b4, hb4⟩ := paws_rejects_fields_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row flags (some (o11, o2))
      rw [hb4, bind_ok]
      have hb6 : (if b4 = true then ok false else ok true) = ok (!b4) := by cases b4 <;> rfl
      simp only [↓reduceIte, hb6, bind_ok]
      refine ⟨!b4, sum_o, some (o11, o2), rfl, hsum_lt, fun _ => ⟨hsum_mod, ?_⟩⟩
      rw [hhl32, show 32 - 20 = 12 by rfl, list_drop20_take12 bytes.val h32]
      have ho0_c : o0.val = 16844810 := by rw [hts1]; rfl
      have h20 := hblt 20; have h21 := hblt 21; have h22 := hblt 22; have h23 := hblt 23
      clear ho0m ho11m ho2m hsum_mod
      have h0 : bytes.val[20]!.val = 1 := by omega
      have h1 : bytes.val[21]!.val = 1 := by omega
      have h2 : bytes.val[22]!.val = 8 := by omega
      have h3 : bytes.val[23]!.val = 10 := by omega
      simp only [TcpSegmentRfc.tb, List.map_cons, List.map_nil, h0, h1, h2, h3]
      exact parseOptions_nop_nop_ts _ _ _ _ _ _ _ _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hts1)]
      obtain ⟨i22, hi22, hi22v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec o0 16#i32 (by decide) (by decide))
      rw [hi22, bind_ok, hlift, bind_ok]
      by_cases hts2 : ((i22 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hts2)]
        obtain ⟨i24, hi24, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec (size := UScalar.size .U32) o0 16#i32 (by decide) (by decide) rfl)
        obtain ⟨i25, hi25, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec o11 16#i32 (by decide) (by decide))
        obtain ⟨i27, hi27, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec (size := UScalar.size .U32) o11 16#i32 (by decide) (by decide) rfl)
        obtain ⟨i28, hi28, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec o2 16#i32 (by decide) (by decide))
        rw [hi24, bind_ok, hi25, bind_ok, hlift, bind_ok,
          hi27, bind_ok, hi28, bind_ok, hlift, bind_ok, bind_ok, uncurry_apply_pair]
        obtain ⟨b4, hb4⟩ := paws_rejects_fields_total
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row flags (some (i24 ||| i25, i27 ||| i28))
        rw [hb4, bind_ok]
        have hb6 : (if b4 = true then ok false else ok true) = ok (!b4) := by cases b4 <;> rfl
        simp only [↓reduceIte, hb6, bind_ok]
        refine ⟨!b4, sum_o, some (i24 ||| i25, i27 ||| i28), rfl, hsum_lt, fun _ => ⟨hsum_mod, ?_⟩⟩
        rw [hhl32, show 32 - 20 = 12 by rfl, list_drop20_take12 bytes.val h32]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hts2
        have hc2a : i22.val = 2058 := by rw [hts2.1]; rfl
        have hi22_eq : i22.val = o0.val / 65536 := by
          have h16 : (16#i32 : I32).toNat = 16 := by decide
          rw [hi22v, Nat.shiftRight_eq_div_pow, h16, show (2 : Nat) ^ 16 = 65536 by norm_num]
        have hc2b : (UScalar.cast .U16 o2).val = 0 := by rw [hts2.2]; rfl
        rw [UScalar.cast_val_eq] at hc2b; simp only [UScalarTy.numBits] at hc2b
        rw [show (2 : Nat) ^ 16 = 65536 by norm_num] at hc2b
        have h20 := hblt 20; have h21 := hblt 21; have h22 := hblt 22; have h23 := hblt 23
        have h28 := hblt 28; have h29 := hblt 29; have h30 := hblt 30; have h31 := hblt 31
        clear ho0m ho11m ho2m hsum_mod
        have h0 : bytes.val[20]!.val = 8 := by omega
        have h1 : bytes.val[21]!.val = 10 := by omega
        have h10 : bytes.val[30]!.val = 0 := by omega
        have h11 : bytes.val[31]!.val = 0 := by omega
        simp only [TcpSegmentRfc.tb, List.map_cons, List.map_nil, h0, h1, h10, h11]
        exact parseOptions_ts_eol_eol _ _ _ _ _ _ _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hts2), bind_ok, uncurry_apply_pair]
        obtain ⟨b4, hb4⟩ := paws_rejects_fields_total
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row flags none
        rw [hb4, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact ⟨false, sum_o, none, rfl, hsum_lt, fun h => by simp at h⟩
  · simp only [h8, ↓reduceIte]
    have h5 : UScalar.cast .Usize i3 = 5#usize := by
      rcases hdo_cases with h5 | h8'; exact h5; exact absurd h8' h8
    have hhl20 : header_len.val = 20 := by rw [hhl_val, h5]; simp
    cases hst : row.agreed.stamps with
    | Off =>
      simp only [bind_ok, uncurry_apply_pair]
      have hag : ({ row.agreed with stamps := conn.Stamps.Off } : conn.Agreed) = row.agreed := by
        cases h_ag : row.agreed; simp_all
      refine ⟨true, 0#u64, none, by rw [hag], by simp, fun _ => ?_⟩
      rw [hhl20]; exact ⟨by simp [Wire.words16], ⟨[], by simp [TcpSegmentRfc.tb, TcpProtoSpec.parseOptions]⟩⟩
    | On =>
      simp only [bind_ok, uncurry_apply_pair]
      have hag : ({ row.agreed with stamps := conn.Stamps.On } : conn.Agreed) = row.agreed := by
        cases h_ag : row.agreed; simp_all
      exact ⟨false, 0#u64, none, by rw [hag], by simp, fun h => by simp at h⟩


end TcpLayerTopHandshakeDiscardedHelpers
