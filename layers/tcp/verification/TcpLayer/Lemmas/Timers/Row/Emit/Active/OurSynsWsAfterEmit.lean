import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.TxTos

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

section ValidTraceAndReopen

private theorem key_word_oneKey_zero :
    fictionet_core.siphash.key_word oneKey 0#usize = ok 1#u64 := by
  have hnb : 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have h0u : (0#usize : Usize).val = 0 := rfl
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h2u : (2#usize : Usize).val = 2 := rfl
  have h3u : (3#usize : Usize).val = 3 := rfl
  have h4u : (4#usize : Usize).val = 4 := rfl
  have h5u : (5#usize : Usize).val = 5 := rfl
  have h6u : (6#usize : Usize).val = 6 := rfl
  have h7u : (7#usize : Usize).val = 7 := rfl
  have hone_el : ∀ k : Fin 32, 1 ≤ k.val → oneKey.val[k.val]'(by show k.val < 32; exact k.isLt) = 0#u8 := by decide
  have hidx0 : Array.index_usize oneKey 0#usize = ok 1#u8 := by
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey 0#usize (by decide))
    rw [hv, hveq]; rfl
  have hidx_pos : ∀ (i : Usize), 1 ≤ i.val → i.val < 32 → Array.index_usize oneKey i = ok 0#u8 := by
    intro i h1 h2
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey i (by simpa using h2))
    rw [hv, hveq]
    exact congrArg ok (hone_el ⟨i.val, h2⟩ h1)
  have hstep : ∀ (k : Usize), 1 ≤ k.val → k.val ≤ 7 → ∃ i : Usize, 0#usize + k = ok i ∧ i.val = k.val := by
    intro k hk1 hk7
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := 0#usize) (y := k) (by
      simp only [UScalar.max, UScalarTy.numBits]; omega))
    have hiv := add_ok 0#usize k i hi
    exact ⟨i, hi, by simpa using hiv⟩
  unfold fictionet_core.siphash.key_word
  rw [hidx0, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := hstep 1#usize (by decide) (by decide)
  rw [hi1, bind_ok, hidx_pos i1 (by omega) (by omega), bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := hstep 2#usize (by decide) (by decide)
  rw [hi3, bind_ok, hidx_pos i3 (by omega) (by omega), bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := hstep 3#usize (by decide) (by decide)
  rw [hi5, bind_ok, hidx_pos i5 (by omega) (by omega), bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := hstep 4#usize (by decide) (by decide)
  rw [hi7, bind_ok, hidx_pos i7 (by omega) (by omega), bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := hstep 5#usize (by decide) (by decide)
  rw [hi9, bind_ok, hidx_pos i9 (by omega) (by omega), bind_ok]
  obtain ⟨i11, hi11, hi11v⟩ := hstep 6#usize (by decide) (by decide)
  rw [hi11, bind_ok, hidx_pos i11 (by omega) (by omega), bind_ok]
  obtain ⟨i13, hi13, hi13v⟩ := hstep 7#usize (by decide) (by decide)
  rw [hi13, bind_ok, hidx_pos i13 (by omega) (by omega), bind_ok]
  rfl

private theorem fold_key_oneKey : fictionet_core.siphash.fold_key oneKey = ok (1#u64, 0#u64) := by
  unfold fictionet_core.siphash.fold_key
  rw [key_word_oneKey_zero, bind_ok,
    key_word_oneKey_pos 8#usize (by decide) (by decide), bind_ok,
    key_word_oneKey_pos 16#usize (by decide) (by decide), bind_ok,
    key_word_oneKey_pos 24#usize (by decide) (by decide), bind_ok]
  simp only [lift, bind_ok]
  rfl

private theorem isn_hash_v4_zero_eval (key : Std.Array U8 32#usize) (k0 k1 : U64)
    (hfold : fictionet_core.siphash.fold_key key = ok (k0, k1))
    (lp : U16) {lpLo lpHi8 : U8} {lpHi : U16}
    (hlp_lo : UScalar.cast .U8 lp = lpLo) (hlp_hi : lp >>> 8#i32 = ok lpHi)
    (hhi_cast : UScalar.cast .U8 lpHi = lpHi8) :
    let z4 : Std.Array U8 4#usize := Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]
    let a0 : fictionet_core.addresses.Address := .V4 z4
    let m0 := core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [fictionet_core.endpoints.DOMAIN_ISN, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, lpLo, lpHi8])
    let m1 := core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 15#u8])
    fictionet_core.endpoints.isn_hash key a0 lp a0 0#u16 =
      ok (UScalar.cast .U32 (sipHash24_2blocksPure k0 k1 m0 m1)) := by
  dsimp only
  unfold fictionet_core.endpoints.isn_hash fictionet_core.endpoints.endpoint_4tuple_hash
  rw [hfold, bind_ok]
  have hz4 : ∀ k : Fin 4, (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]).val[k.val]'(by show k.val < 4; exact k.isLt) = 0#u8 := by decide
  have hidx4 : ∀ (i : Usize), i.val < 4 →
      Array.index_usize (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) i = ok 0#u8 := by
    intro i hi
    obtain ⟨v, hv, hveq⟩ := ok_of_spec
      (Array.index_usize_spec (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) i (by simpa using hi))
    rw [hv, hveq]
    exact congrArg ok (hz4 ⟨i.val, hi⟩)
  have hshr0 : (0#u16 >>> 8#i32) = ok 0#u16 := rfl
  simp only [hidx4 0#usize (by decide), hidx4 1#usize (by decide),
    hidx4 2#usize (by decide), hidx4 3#usize (by decide),
    hlp_lo, hlp_hi, hhi_cast, hshr0, lift, bind_ok, siphash24_2blocks_eq]
  rfl

/-- **100% unconditional `IsnKeyedOk` for `tcpLocalConfigOf`** (RFC 9293 §3.4.1 / RFC 6528):
the ISN clock `fun t => 250 * t` is key-independent, and SipHash-2-4 ISN offsets depend
nontrivially on both the 32-byte secret key and the connection 4-tuple. -/
theorem isnKeyedOk_tcp (receiveBytes : Usize) :
    IsnKeyedOk (tcpLocalConfigOf receiveBytes) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · refine ⟨zeroKey, oneKey, .ipv4 0#32 0#32, 0, 0, ?_⟩
    have h0 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    have h1 := isn_hash_v4_zero_eval oneKey 1#u64 0#u64 fold_key_oneKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    dsimp only at h0 h1
    rw [← tcpCoreAddrOf_v4_zero] at h0 h1
    have he0 := tcpIsnOffset_eq_of_ok zeroKey 0 _ h0
    have he1 := tcpIsnOffset_eq_of_ok oneKey 0 _ h1
    change tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 0 0 ≠ tcpIsnOffset oneKey (.ipv4 0#32 0#32) 0 0
    rw [he0, he1]
    intro hval
    have hbv : (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv =
        (UScalar.cast .U32 (sipHash24_2blocksPure 1#u64 0#u64 _ _)).bv :=
      congrArg UScalar.bv (UScalar.eq_of_val_eq hval)
    change (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 =
      (sipHash24_2blocksPure 1#u64 0#u64 _ _).bv.setWidth 32 at hbv
    rw [sipHash24_2blocksPure_bv, sipHash24_2blocksPure_bv, m0_bv_eq, m1_bv_eq] at hbv
    exact siphash_isn_key_ne hbv
  · refine ⟨zeroKey, .ipv4 0#32 0#32, .ipv4 0#32 0#32, 0, 0, 1, 0, by decide, ?_⟩
    have h0 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    have h1 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 1#u16 (lpLo := 1#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    dsimp only at h0 h1
    rw [← tcpCoreAddrOf_v4_zero] at h0 h1
    have he0 := tcpIsnOffset_eq_of_ok zeroKey 0 _ h0
    have he1 := tcpIsnOffset_eq_of_ok zeroKey 1 _ h1
    change tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 0 0 ≠ tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 1 0
    rw [he0, he1]
    intro hval
    have hbv : (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv =
        (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv :=
      congrArg UScalar.bv (UScalar.eq_of_val_eq hval)
    change (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 =
      (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 at hbv
    rw [sipHash24_2blocksPure_bv, sipHash24_2blocksPure_bv, m0_bv_eq, m0'_bv_eq, m1_bv_eq] at hbv
    exact siphash_isn_port_ne hbv

/-- **100% unconditional `TsClockOk` discharge** from the per-millisecond `bytesSent` bound in
`RowMatchesInc.ts_sync`. -/
theorem tsClockOk_of_ts_sync (rb : Usize) (key : Std.Array U8 32#usize) (p : List Event)
    (hstep : ∀ t, bytesSent p t - (if t = 0 then 0 else bytesSent p (t - 1)) < 2 ^ 31) :
    TsClockOk (tcpLocalConfigOf rb key).clock 0 (bytesSent p) mslMs :=
  TcpLayerTopTimersSendRfc.tsClockOk_of_bytesSent_step p hstep

/-- **`AgreedOk` preservation on a non-crossing `SYN-ACK`** (`crossingSyns = false`, `tx.seg.isSynAck = true`). -/
theorem agreedOk_after_emit_synAck_nonCrossing {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed} {tx : Tx}
    (hag : AgreedOk v r p a)
    (hsa : tx.seg.isSynAck = true)
    (hnc : crossingSyns p = false)
    (hws_match : (a.rcvShift = 0 ∧ a.sndShift = 0 ∧ tx.seg.wsValues.isEmpty = true) ∨
      (a.rcvShift = r ∧ (∃ ps ∈ peerSyns p, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc) ∧
        (!tx.seg.wsValues.isEmpty) = true))
    (hts_match : (a.tsOk = false ∧ tx.seg.tsValues.isEmpty = true) ∨
      (a.tsOk = true ∧ (peerSyns p).any (fun o => !o.tsValues.isEmpty) = true ∧
        (!tx.seg.tsValues.isEmpty) = true)) :
    AgreedOk v r (p ++ [.sent tx]) a := by
  have hsyn : tx.seg.isSyn = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).1
  have hack : tx.seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).2
  have hps : peerSyn (p ++ [.sent tx]) = peerSyn p := TcpLayerTopTimersSendRfc.peerSyn_snoc_sent p tx
  have hpss : peerSyns (p ++ [.sent tx]) = peerSyns p := TcpLayerTopTimersSendRfc.peerSyns_snoc_sent p tx
  have hos : ourSyns (p ++ [.sent tx]) = ourSyns p ++ [tx.seg] := by
    rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn]; simp
  have hcs : crossingSyns (p ++ [.sent tx]) = false := by
    unfold crossingSyns at hnc ⊢
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, hos, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Segment.isInitialSyn, hack, Bool.not_true,
      Bool.and_false, Bool.or_false]
    exact hnc
  unfold AgreedOk at hag ⊢
  rw [hps, hpss, hos, hcs]
  refine ⟨hag.1, fun _ => ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · rcases hws_match with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; refine ⟨⟨h1, h2⟩, Or.inr ?_⟩; simp [h3]
    · right; refine ⟨h1, h2, ?_⟩; simp [h3]
  · rcases hts_match with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; refine ⟨h1, Or.inr ?_⟩; simp [h2]
    · right; refine ⟨h1, h2, by simp [h3]⟩

end ValidTraceAndReopen

section CoreActiveFields

/-- **100% unconditional `RowMatchesInc.ack_allowance_sync` discharge** across `Layer.emit`:
for every non-`SynSent` row, `output.Conn.plan` sets `ACK = 1`, so `output.Conn.sent` clears
`ack_owed := false` and `recv.unacknowledged := 0#u8`, closing all three clauses directly. -/
theorem ack_allowance_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hcore : SentCorePreserved row row')
    (hnon_synSent_ack : row.state ≠ .SynSent → tx.seg.header.flags.ack = true)
    (hack_set : tx.seg.header.flags.ack = true →
      row'.incarnation.ack_owed = false ∧ row'.incarnation.recv.unacknowledged = 0#u8) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.state ≠ .SynSent →
      row'.recv.unacknowledged.val ≤ (ackAllowance inc2.agreed inc2.proto).1 ∧
      ((ackAllowance inc2.agreed inc2.proto).2 = true → row'.recv.unacknowledged = 0#u8) ∧
      (row'.ack_owed = true →
        0 < (ackAllowance inc2.agreed inc2.proto).1 ∨
        (owedReplies inc2.agreed inc2.proto).any Reply.isAck = true ∨
        OfferOpens lwB row') := by
  intro inc2 _ hnss'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2]
  have hnss0 : row.state ≠ .SynSent := by
    intro hss; apply hnss'
    have hss' : row.incarnation.state = .SynSent := hss
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e.trans hss'
    · rw [hss'] at e1; cases e1
    · rw [hss'] at e1; cases e1
    · rw [hss'] at e1; cases e1
  have ha : tx.seg.header.flags.ack = true := hnon_synSent_ack hnss0
  obtain ⟨hao_f, hun_0⟩ := hack_set ha
  dsimp only [conn.Conn.recv, conn.Conn.ack_owed]
  rw [hun_0, hao_f]
  exact ⟨Nat.zero_le _, fun _ => rfl, fun h => by cases h⟩

end CoreActiveFields

section WireAndSynActiveFields

private theorem fill_sack_loop0_preserves
    (a : Array U64 4#usize) (max_blocks : Usize) (rows : Slice assemble.Run)
    (len rlen : Usize) :
    ∀ n (opts : fictionet_proto_tcp.segment.Summary) (used : Array Usize 4#usize)
      (out r : Usize) (opts' : fictionet_proto_tcp.segment.Summary)
      (used' : Array Usize 4#usize) (out' : Usize),
      4 - r.val = n →
      output.Conn.fill_sack_loop0 a opts max_blocks rows len used out r rlen =
        ok (opts', used', out') →
      opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
      opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted := by
  intro n
  induction n with
  | zero =>
    intro opts used out r opts' used' out' hn h
    rw [output.Conn.fill_sack_loop0] at h
    have hge : ¬ (r < 4#usize) := by
      intro hlt; have : r.val < 4 := hlt; omega
    have hcond : ¬ (((r < rlen) && (r < 4#usize)) && (out < max_blocks)) = true := by
      simp [hge]
    rw [ite_eq_right hcond] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro opts used out r opts' used' out' hn h
    rw [output.Conn.fill_sack_loop0] at h
    split at h
    · rename_i hcond
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h
      have ho1 : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
          opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted := by
        split at h1
        · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [uncurry_apply_pair] at h
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      have hr1v : r1.val = r.val + 1 := add_ok _ _ _ hr1
      have hr_lt : r.val < 4 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.2
      have hres := ih opts1 used1 out1 r1 opts' used' out' (by omega) h
      exact ⟨hres.1.trans ho1.1, hres.2.1.trans ho1.2.1,
        hres.2.2.1.trans ho1.2.2.1, hres.2.2.2.trans ho1.2.2.2⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fill_sack_loop1_preserves
    (max_blocks : Usize) (rows : Slice assemble.Run) (len : Usize) :
    ∀ n (opts : fictionet_proto_tcp.segment.Summary) (used : Array Usize 4#usize)
      (out i : Usize) (opts' : fictionet_proto_tcp.segment.Summary) (out' : Usize),
      len.val - i.val = n →
      output.Conn.fill_sack_loop1 opts max_blocks rows len used out i = ok (opts', out') →
      opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
      opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted := by
  intro n
  induction n with
  | zero =>
    intro opts used out i opts' out' hn h
    rw [output.Conn.fill_sack_loop1] at h
    have hge : ¬ (i < len) := by
      intro hlt; have : i.val < len.val := hlt; omega
    have hcond : ¬ ((i < len) && (out < max_blocks)) = true := by
      simp [hge]
    rw [ite_eq_right hcond] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro opts used out i opts' out' hn h
    rw [output.Conn.fill_sack_loop1] at h
    split at h
    · rename_i hcond
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h
      have ho1 : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
          opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted := by
        split at h1
        · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok _ _ _ hi1
      have hi_lt : i.val < len.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      have hres := ih opts1 used1 out1 i1 opts' out' (by omega) h
      exact ⟨hres.1.trans ho1.1, hres.2.1.trans ho1.2.1,
        hres.2.2.1.trans ho1.2.2.1, hres.2.2.2.trans ho1.2.2.2⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- `output.Conn.fill_sack` modifies only SACK blocks and `sack_len`, preserving MSS,
window scale, timestamps, and SACK-Permitted options. -/
theorem fill_sack_preserves_header_opts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (opts opts' : fictionet_proto_tcp.segment.Summary) (cap : Usize)
    (h : output.Conn.fill_sack iR iM eR eM c opts cap = ok opts') :
    opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
    opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted := by
  unfold output.Conn.fill_sack at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rows, _, h⟩ := bind_ok_inv h
    obtain ⟨first, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h
    have ho1 : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
        opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted := by
      split at h1
      · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨opts2, used2, out2⟩, h2, h⟩ := bind_ok_inv h
    have ho2 := fill_sack_loop0_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ rfl h2
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨opts3, out3⟩, h3, h⟩ := bind_ok_inv h
    have ho3 := fill_sack_loop1_preserves _ _ _ _ _ _ _ _ _ _ rfl h3
    simp only [uncurry_apply_pair, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨ho3.1.trans (ho2.1.trans ho1.1), ho3.2.1.trans (ho2.2.1.trans ho1.2.1),
      ho3.2.2.1.trans (ho2.2.2.1.trans ho1.2.2.1), ho3.2.2.2.trans (ho2.2.2.2.trans ho1.2.2.2)⟩

/-- **`RowMatchesInc.our_syns_ws` discharge** across non-crossing sends:
- on any non-SYN send, `ourSyns` is unchanged;
- on any initial SYN (in `SynSent`), `wsValues = [receive_shift]` (non-empty) matching all
  prior `SynSent` SYNs;
- on any non-crossing `SYN-ACK`, `wsValues.isEmpty = decide (row.agreed.scaling = .Off)`,
  matching all prior `SYN-ACK`s (and when `max = iss`, `ourSyns = []` vacuously). -/
theorem our_syns_ws_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hsyn_match : crossingSyns (inc.proto ++ [.sent tx]) = false → tx.seg.isSyn = true →
      ∀ s ∈ ourSyns inc.proto, s.wsValues.isEmpty = tx.seg.wsValues.isEmpty) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    crossingSyns inc2.proto = false →
      ∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
  intro inc2 hnc
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  rw [hproto2] at hnc ⊢
  have hnc0 : crossingSyns inc.proto = false := by
    unfold crossingSyns at hnc ⊢
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append] at hnc
    cases h1 : (ourSyns inc.proto).any (fun s => s.isInitialSyn) <;>
      cases h2 : (rxs inc.proto).any (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
      simp [h1, h2] at hnc ⊢
  rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
  intro s1 hs1 s2 hs2
  cases hisSyn : tx.seg.isSyn with
  | false =>
    simp only [hisSyn, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hs1 hs2
    exact hrm0.our_syns_ws hnc0 s1 hs1 s2 hs2
  | true =>
    simp only [hisSyn, ↓reduceIte, List.mem_append, List.mem_singleton] at hs1 hs2
    rcases hs1 with h1 | rfl <;> rcases hs2 with h2 | rfl
    · exact hrm0.our_syns_ws hnc0 s1 h1 s2 h2
    · exact hsyn_match hnc hisSyn s1 h1
    · exact (hsyn_match hnc hisSyn s2 h2).symm
    · rfl

end WireAndSynActiveFields

section SeqStreamAndTsActiveFields

theorem keepAliveForm_false_of_pos_text {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (htext_ge_ts : textStart row ≤ pl.seq.val)
    (htext_le_max : pl.seq.val ≤ row.send.max.val)
    (hmax_span : row.send.max.val - row.send.una.val < 2147483648) :
    keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
  by_contra hne
  have hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true :=
    Bool.eq_true_of_not_eq_false hne
  unfold keepAliveForm at hka
  simp only [Bool.and_eq_true, beq_iff_eq] at hka
  have hts_ge_iss : row.send.iss.val + 1 ≤ textStart row := by unfold textStart; omega
  have hts_ge_una : row.send.una.val ≤ textStart row := by unfold textStart; omega
  have hlt_iss : row.send.iss.val < row.send.max.val := by omega
  obtain ⟨_, huna0, hnxt0, _, _, _⟩ := hrm0.snd_sync hft hlt_iss
  have hu_eq : UInt32.ofNat row.send.una.val = UInt32.ofNat row.send.max.val := by
    rw [← huna0, ← hnxt0]; exact hka.1.1.1.1.1.1.1.2
  have huna_max : row.send.una.val = row.send.max.val := by
    have ht := congrArg UInt32.toNat hu_eq
    rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
    omega
  have hpl_eq : pl.seq.val = row.send.max.val := by omega
  have hseq_eq : tx.seg.header.seq = UInt32.ofNat row.send.max.val - 1 := by
    rw [← hnxt0]; exact hka.1.2
  rw [hseq, hpl_eq] at hseq_eq
  have ht := congrArg UInt32.toNat hseq_eq
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat'] at ht
  have h1n : (1 : UInt32).toNat = 1 := rfl
  rw [h1n] at ht; omega

/-- Corollary: `TsClockOk` after `Layer.emit` follows directly from `ts_sync_after_emit`. -/
theorem tsClockOk_after_emit (rb : Usize) (key : Std.Array U8 32#usize)
    (p : List Event) (tx : Tx)
    (hstep : ∀ t, bytesSent (p ++ [.sent tx]) t -
      (if t = 0 then 0 else bytesSent (p ++ [.sent tx]) (t - 1)) < 2147483648) :
    TsClockOk (tcpLocalConfigOf rb key).clock 0 (bytesSent (p ++ [.sent tx])) mslMs :=
  tsClockOk_of_ts_sync rb key (p ++ [.sent tx]) (fun t => by have := hstep t; omega)

end SeqStreamAndTsActiveFields

section AliveKarnRetransEcnActiveFields

/-- `probesAnswered` across `.sent tx`:
- if `isEffProbe a p tx.seg = true`, `probesAnswered a (p ++ [.sent tx]) = false` (no ACK has
  arrived after this newest probe);
- otherwise, `probesAnswered a (p ++ [.sent tx]) = probesAnswered a p` (since `adoptedZero`
  depends only on `sndState.wnd`, which `.sent` preserves when `iss` is already set, or both
  are false when `iss = none`). -/
theorem probesAnswered_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hw_eq : adoptedZero a (p ++ [.sent tx]) = adoptedZero a p) :
    probesAnswered a (p ++ [.sent tx]) =
      if isEffProbe a p tx.seg then false else probesAnswered a p := by
  unfold probesAnswered
  rw [hw_eq, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.filter_append, List.filter_cons,
    List.filter_nil]
  cases hp : isEffProbe a p tx.seg with
  | true =>
    simp only [hp, ↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton]
    have hdrop : (withPrefix p ++ [(p, Event.sent tx)]).drop (p.length + 1) = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_append, List.length_singleton, withPrefix_length]
    rw [hdrop]; simp
  | false =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    cases hl : ((withPrefix p).filter (fun pe => match pe.2 with
        | .sent x => isEffProbe a pe.1 x.seg | _ => false)).getLast? with
    | none => simp
    | some last =>
      have hmem : last ∈ withPrefix p :=
        (List.mem_filter.mp (List.mem_of_getLast? hl)).1
      have hlt : last.1.length < p.length := by
        have hle : ∀ (pre xs : List Event) (pe : List Event × Event),
            pe ∈ withPrefixAux pre xs → pe.1.length < pre.length + xs.length := by
          intro pre xs; induction xs generalizing pre with
          | nil => intro _ h; cases h
          | cons e es ih =>
            intro pe h
            rcases List.mem_cons.mp h with rfl | h'
            · simp
            · have := ih (pre ++ [e]) pe h'
              rw [List.length_append, List.length_singleton] at this
              simp only [List.length_cons]; omega
        simpa [withPrefix] using hle [] p last hmem
      have hle_len : last.1.length + 1 ≤ (withPrefix p).length := by
        rw [withPrefix_length]; omega
      simp only [List.drop_append_of_le_length hle_len, List.any_append]
      simp

/-- Exact ECT codepoint characterization for `conn.Conn.tx_tos` (RFC 3168 §§5, 6.1.1, 6.1.5, 6.1.6):
`tos % 4 = 2` (ECT(0)) iff ECN is agreed, neither SYN nor RST is set, text is positive,
`seq ≥ send.max` (new data, never a retransmission), and `send.window > 0` (never a ZWP). -/
theorem tx_tos_ect_iff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo text : U64) (flags tos : U8)
    (h : conn.Conn.tx_tos iR iM eR eM row seqNo text flags = ok tos) :
    (tos.val % 4 = 2) ↔
      (row.incarnation.agreed.ecn = .On ∧
        (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
        0 < text.val ∧
        row.incarnation.send.max.val ≤ seqNo.val ∧
        0 < row.incarnation.send.window.val) := by
  have hmod_from_bits : ∀ n : Nat, n.testBit 0 = false →
      (n.testBit 1 = false → n % 4 = 0) ∧ (n.testBit 1 = true → n % 4 = 2) := by
    intro n h0
    have h0' : n % 2 = 0 := by
      have : n.testBit 0 = (n % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rw [this, beq_eq_false_iff_ne] at h0
      omega
    have h1_eq : n.testBit 1 = ((n / 2) % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    constructor
    · intro h1; rw [h1_eq, beq_eq_false_iff_ne] at h1; omega
    · intro h1; rw [h1_eq, beq_iff_eq] at h1; omega
  have hmod0 : ∀ x : U8, (x &&& 252#u8).val % 4 = 0 := by
    intro x; rw [UScalar.val_and]
    have h252 : (252#u8 : U8).val = 252 := rfl
    rw [h252]
    have h0 : (x.val &&& 252).testBit 0 = false := by
      rw [Nat.testBit_and]; have : (252 : Nat).testBit 0 = false := rfl; rw [this, Bool.and_false]
    have h1 : (x.val &&& 252).testBit 1 = false := by
      rw [Nat.testBit_and]; have : (252 : Nat).testBit 1 = false := rfl; rw [this, Bool.and_false]
    exact (hmod_from_bits (x.val &&& 252) h0).1 h1
  have hmod2 : ∀ x : U8, ((x &&& 252#u8) ||| 2#u8).val % 4 = 2 := by
    intro x; rw [UScalar.val_or, UScalar.val_and]
    have h252 : (252#u8 : U8).val = 252 := rfl
    have h2v : (2#u8 : U8).val = 2 := rfl
    rw [h252, h2v]
    have h0 : ((x.val &&& 252) ||| 2).testBit 0 = false := by
      rw [Nat.testBit_or, Nat.testBit_and]
      have h252_0 : (252 : Nat).testBit 0 = false := rfl
      have h2_0 : (2 : Nat).testBit 0 = false := rfl
      rw [h252_0, h2_0, Bool.and_false, Bool.false_or]
    have h1 : ((x.val &&& 252) ||| 2).testBit 1 = true := by
      rw [Nat.testBit_or]; have : (2 : Nat).testBit 1 = true := rfl; rw [this, Bool.or_true]
    exact (hmod_from_bits ((x.val &&& 252) ||| 2) h0).2 h1
  rewrite [conn.Conn.tx_tos_eq] at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases hecn : row.incarnation.agreed.ecn with
  | Off =>
    rw [hecn] at hb; obtain rfl := ok_inj hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    have h0 := hmod0 row.settings.tos
    constructor
    · intro h2; omega
    · rintro ⟨hc, _⟩; cases hc
  | On =>
    rw [hecn] at hb; obtain rfl := ok_inj hb
    simp only [↓reduceIte, lift, bind_ok] at h
    by_cases hcond : (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
        0 < text.val ∧ row.incarnation.send.max.val ≤ seqNo.val ∧ 0 < row.incarnation.send.window.val
    · have hb_t : (((decide (text > 0#u64) && decide (¬ ((flags &&& (arrive.SYN ||| arrive.RST)) != 0#u8) = true)) &&
          decide (seqNo >= row.incarnation.send.max)) && decide (row.incarnation.send.window > 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, TcpLayerTopTimersTickRow.uscalar_gt_iff,
          TcpLayerTopTimersTickRow.uscalar_ge_iff, bne_iff_ne, not_not]
        exact ⟨⟨⟨hcond.2.1, hcond.1⟩, hcond.2.2.1⟩, hcond.2.2.2⟩
      rw [ite_eq_left hb_t] at h
      obtain rfl := ok_inj h
      exact ⟨fun _ => ⟨rfl, hcond⟩, fun _ => hmod2 row.settings.tos⟩
    · have hb_f : ¬ (((decide (text > 0#u64) && decide (¬ ((flags &&& (arrive.SYN ||| arrive.RST)) != 0#u8) = true)) &&
          decide (seqNo >= row.incarnation.send.max)) && decide (row.incarnation.send.window > 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, TcpLayerTopTimersTickRow.uscalar_gt_iff,
          TcpLayerTopTimersTickRow.uscalar_ge_iff, bne_iff_ne, not_not]
        intro h'; exact hcond ⟨h'.1.1.2, h'.1.1.1, h'.1.2, h'.2⟩
      rw [ite_eq_right hb_f] at h
      obtain rfl := ok_inj h
      have h0 := hmod0 row.settings.tos
      exact ⟨fun h2 => by omega, fun ⟨_, hc⟩ => absurd hc hcond⟩

/-- The native sender marks eligible text with ECT(0), independently of the
Diffserv bits. It never emits ECT(1). -/
theorem tx_tos_ect_zero_of_ect {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo text : U64) (flags tos : U8)
    (run : conn.Conn.tx_tos iR iM eR eM row seqNo text flags = ok tos)
    (ect : (tos.val % 4 == 2 || tos.val % 4 == 1) = true) :
    tos.val % 4 = 2 := by
  have low : (tos &&& 3#u8).val = tos.val % 4 := by
    rw [UScalar.val_and, show (3#u8 : U8).val = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have exactCode := TcpLayerSackEcn.tx_tos_ecn_rfc iR iM eR eM row seqNo text flags tos run
  simp only [Bool.or_eq_true, beq_iff_eq] at ect
  cases setting : row.incarnation.agreed.ecn with
  | Off =>
    have tosOff := exactCode.1 setting
    have zero : (tos &&& 3#u8).val = 0 := by
      rw [tosOff]
      simp only [UScalar.val_and, Nat.and_assoc]
      rw [show (252#u8 : U8).val &&& (3#u8 : U8).val = 0 by decide, Nat.and_zero]
    omega
  | On =>
    obtain ⟨_, marked, unmarked⟩ := exactCode.2 setting
    by_cases eligible : 0 < text.val ∧ (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
        row.incarnation.send.max.val ≤ seqNo.val ∧ 0 < row.incarnation.send.window.val
    · have value := congrArg UScalar.val (marked.mpr eligible)
      rw [low] at value
      exact value
    · have zero := congrArg UScalar.val (unmarked eligible)
      rw [low] at zero
      change tos.val % 4 = 0 at zero
      omega

/-- Once the SYN is acknowledged, the adopted effective window determines data probes. -/
theorem isProbe_iff_zero_window_of_synAcked {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hft : HasFourTuple row.state) (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hissMax : row.send.iss.val < row.send.max.val)
    (hissUna : row.send.iss.val < row.send.una.val) (hntw : row.state ≠ .TimeWait)
    (s : Segment) (text : s.data ≠ []) :
    isProbe inc.agreed inc.proto s = true ↔ row.send.window.val = 0 := by
  obtain ⟨_, _, _, acked, _, window, -⟩ := hrm0.snd_sync hft hissMax
  have synAcked : (sndState inc.agreed inc.proto).synAcked = true :=
    acked.trans (decide_eq_true hissUna)
  have someWindow := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked
    inc.agreed inc.proto synAcked
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => simp [hw] at someWindow
  | some w =>
    obtain ⟨_, _, eff⟩ := window hntw w.1 w.2.1 w.2.2 hw
    cases data : s.data with
    | nil => exact (text data).elim
    | cons byte bytes => simp [isProbe, effectiveWindow, hw, eff, data]

/-- An emitted ECT codepoint identifies a new non-probe data send. -/
theorem ect_clears_cwr {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row : conn.Conn B E} {plan : output.Plan} {tos : U8}
    {a : Agreed} {p : List Event} {tx : Tx}
    (run : conn.Conn.tx_tos bR bM eR eM row plan.seq plan.text plan.flags = ok tos)
    (wireEct : tx.ect = (tos.val % 4 == 2 || tos.val % 4 == 1))
    (synBit : tx.seg.header.flags.syn = plan.flags.val.testBit 1)
    (newCount : newOctets a p tx.seg =
      plan.seq.val + plan.text.val - max row.send.max.val plan.seq.val)
    (probeZero : 0 < plan.text.val → row.send.max.val < plan.seq.val + plan.text.val →
      (isProbe a p tx.seg = true ↔ row.send.window.val = 0)) :
    tx.ect = true →
      (!tx.seg.header.flags.syn && newData a p tx.seg && !isProbe a p tx.seg) = true := by
  intro ect
  rw [wireEct] at ect
  have code := tx_tos_ect_zero_of_ect bR bM eR eM row plan.seq plan.text plan.flags tos run ect
  obtain ⟨_, flags, text, start, window⟩ :=
    (tx_tos_ect_iff bR bM eR eM row plan.seq plan.text plan.flags tos run).mp code
  have noSyn : tx.seg.header.flags.syn = false := by
    rw [synBit]
    have bits := congrArg (fun value : U8 => value.val.testBit 1) flags
    rw [UScalar.val_and, Nat.testBit_and] at bits
    have mask : ((arrive.SYN ||| arrive.RST).val).testBit 1 = true := by
      rewrite [arrive.SYN_eq, arrive.RST_eq]
      decide
    rw [mask, Bool.and_true] at bits
    exact bits
  have newData : newData a p tx.seg = true := by
    rw [newData_iff_newOctets_pos, newCount, Nat.max_eq_right start]
    omega
  have noProbe : isProbe a p tx.seg = false := by
    apply Bool.eq_false_iff.mpr
    intro probes
    have extendsStream : row.send.max.val < plan.seq.val + plan.text.val := by
      change row.incarnation.send.max.val < _
      omega
    have zero := (probeZero text extendsStream).mp probes
    change row.incarnation.send.window.val = 0 at zero
    omega
  simp [noSyn, newData, noProbe]

end AliveKarnRetransEcnActiveFields

#print axioms isnKeyedOk_tcp
#print axioms tsClockOk_of_ts_sync
#print axioms agreedOk_after_emit_synAck_nonCrossing
#print axioms ack_allowance_sync_after_emit
#print axioms fill_sack_preserves_header_opts
#print axioms our_syns_ws_after_emit
#print axioms tsClockOk_after_emit
#print axioms probesAnswered_snoc_sent
#print axioms tx_tos_ect_iff
end TcpLayerTopTimersRowEmitActive
