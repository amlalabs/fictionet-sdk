import TcpLayer.Effect.Tcp.TakePredictedStateAckRun
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTailEq
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Lemmas.Data.Take.Predicted.Host
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # The options and the checksum of `Tcp::take_predicted_state_ack` (`TcpLayerTopDataTakePredictedStateAckTail`)

What a run of `TakePredictedStateAckRun` reads of the options and of the checksum, as
the other proofs of the predicted path state them:

* `options_exist`: the options the code reads, with what `predicted_options_spec`
  and `predicted_options_true` state of them;
* `options_unique`: two readings of the options agree;
* `total_exist`: the checksum's total, the sum of the header words, the options' sum
  and the pseudo-header, with the sum it folds to and what that sum holds.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataTakePredictedStateAckTail

variable {M Bf Rn Rw Ow : Type}

private theorem ite_cases' {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simpa [hc] using h⟩
  · exact Or.inr ⟨hc, by simpa [hc] using h⟩

private theorem lift_eq {α : Type} {x y : α} (h : lift x = ok y) : y = x := (Library.ok_inj h).symm

private theorem fromU64U32_val' (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem fromU64U16_val' (x : U16) : (core.convert.num.FromU64U16.from x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem cast_len_val (bytes : Slice U8) :
    (UScalar.cast .U64 (Slice.len bytes)).val = bytes.length := by
  rw [UScalar.cast_val_eq, Slice.len_val]
  apply Nat.mod_eq_of_lt
  have h := (Slice.len bytes).hBounds
  rw [Slice.len_val, UScalarTy.Usize_numBits_eq] at h
  have e64 : (UScalarTy.U64).numBits = 64 := rfl
  rw [e64]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega

/-- The options the code reads on a header of 5 or 8 words: what `predicted_options_spec`
states of their sum and, when they pass, what `predicted_options_true` states of the
segment `decode_received` answers. -/
theorem options_exist (mem : memory.Memory M Bf Rn Rw Ow) (bytes : Slice U8)
    (row : conn.Conn Bf Rn) (i3 : U32) (flags : U8) (header_len : Usize)
    (hdo_cases : UScalar.cast .Usize i3 = 5#usize ∨ UScalar.cast .Usize i3 = 8#usize)
    (hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4)
    (hhl_le_len : header_len.val ≤ bytes.length) :
    ∃ (okv : Bool) (sum : U64) (stamps : Option (U32 × U32)),
      TcpEffect.PredictedOptions mem row bytes (UScalar.cast .Usize i3) flags row.incarnation.agreed
        okv sum stamps ∧
      sum.val < 3 * 2 ^ 32 ∧
      (okv = true →
        sum.val % 65535 = (Wire.words16 ((bytes.val.drop 20).take (header_len.val - 20))).sum % 65535 ∧
        (∃ os, TcpProtoSpec.parseOptions
          (TcpSegmentRfc.tb ((bytes.val.drop 20).take (header_len.val - 20))) = .ok os) ∧
        ∀ (net : fictionet_proto_tcp.segment.Network) (d : fictionet_proto_tcp.segment.Decoded),
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) →
          (UScalar.cast .Usize i3).val = bytes.val[12]!.val / 16 →
          (match d.options.timestamps with
            | none => none
            | some t => some (t.value, t.echo)) = stamps ∧
          d.options.sack_len = 0#u8 ∧
          arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row flags stamps = ok false ∧
          (stamps.isSome = true ∨ row.incarnation.agreed.stamps = .Off)) := by
  obtain ⟨okv, sum, stamps, hblock, hlt, hfacts⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_options_spec mem bytes row i3 flags header_len
      hdo_cases hhl_val hhl_le_len
  refine ⟨okv, sum, stamps, ?_, hlt, fun hok => ⟨(hfacts hok).1, (hfacts hok).2,
    fun net d hdec hdo => ?_⟩⟩
  swap
  · subst hok
    exact TcpLayerTopDataTakePredictedHost.predicted_options_true mem net bytes d hdec row i3 flags
      _ sum stamps hdo_cases hdo hblock
  have hopt := hblock
  replace hopt := ite_cases' hopt; rcases hopt with ⟨eight, hopt⟩ | ⟨five, hopt⟩
  · replace hopt := Library.bind_ok_inv hopt; obtain ⟨o0, o0_ok, hopt⟩ := hopt
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨o1, o1_ok, hopt⟩ := hopt
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨o2, o2_ok, hopt⟩ := hopt
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨x15, hl, hopt⟩ := hopt; obtain rfl := lift_eq hl
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨x16, hl, hopt⟩ := hopt; obtain rfl := lift_eq hl
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨x17, h17, hopt⟩ := hopt
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨x18, hl, hopt⟩ := hopt; obtain rfl := lift_eq hl
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨sum', hsum, hopt⟩ := hopt
    have sum_eq : sum'.val = o0.val + o1.val + o2.val := by
      rw [TcpLayerArrive.add_ok _ _ _ hsum, TcpLayerArrive.add_ok _ _ _ h17, fromU64U32_val',
        fromU64U32_val', fromU64U32_val']
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨⟨okts, ts⟩, hts, hopt⟩ := hopt
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨rej, hrej, hopt⟩ := hopt
    replace hopt := Library.bind_ok_inv hopt; obtain ⟨⟨b4, i19, o3⟩, hb4, hopt⟩ := hopt
    obtain ⟨rfl, rfl, rfl⟩ : b4 = okv ∧ i19 = sum ∧ o3 = stamps := by
      have e := Library.ok_inj hopt
      simp only [Prod.mk.injEq] at e
      exact e.2
    replace hts := ite_cases' hts; rcases hts with ⟨hmagic, hts⟩ | ⟨hne, hts⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hts)
      replace hb4 := ite_cases' hb4; rcases hb4 with ⟨-, hb4⟩ | ⟨hf, -⟩
      · replace hb4 := Library.bind_ok_inv hb4; obtain ⟨b5, hb5, hb4⟩ := hb4
        have e4 := Library.ok_inj hb4
        simp only [Prod.mk.injEq] at e4
        obtain ⟨rfl, rfl, rfl⟩ := e4
        obtain rfl : b5 = !rej := by cases rej <;> exact (Library.ok_inj hb5).symm
        exact .stamped eight o0_ok o1_ok o2_ok sum_eq (Or.inl ⟨hmagic, rfl⟩) hrej
      · exact absurd rfl hf
    · replace hts := Library.bind_ok_inv hts; obtain ⟨i19', h19, hts⟩ := hts
      replace hts := Library.bind_ok_inv hts; obtain ⟨i20, hl, hts⟩ := hts; obtain rfl := lift_eq hl
      replace hts := ite_cases' hts; rcases hts with ⟨hcnd, hts⟩ | ⟨hcnd, hts⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
        obtain ⟨rfl, hcast⟩ := hcnd
        replace hts := Library.bind_ok_inv hts; obtain ⟨c1, hc1, hts⟩ := hts
        replace hts := Library.bind_ok_inv hts; obtain ⟨c2, hc2, hts⟩ := hts
        replace hts := Library.bind_ok_inv hts; obtain ⟨c12, hl, hts⟩ := hts; obtain rfl := lift_eq hl
        replace hts := Library.bind_ok_inv hts; obtain ⟨c3, hc3, hts⟩ := hts
        replace hts := Library.bind_ok_inv hts; obtain ⟨c4, hc4, hts⟩ := hts
        replace hts := Library.bind_ok_inv hts; obtain ⟨c34, hl, hts⟩ := hts; obtain rfl := lift_eq hl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hts)
        replace hb4 := ite_cases' hb4; rcases hb4 with ⟨-, hb4⟩ | ⟨hf, -⟩
        · replace hb4 := Library.bind_ok_inv hb4; obtain ⟨b5, hb5, hb4⟩ := hb4
          have e4 := Library.ok_inj hb4
          simp only [Prod.mk.injEq] at e4
          obtain ⟨rfl, rfl, rfl⟩ := e4
          obtain rfl : b5 = !rej := by cases rej <;> exact (Library.ok_inj hb5).symm
          exact .stamped eight o0_ok o1_ok o2_ok sum_eq
            (Or.inr ⟨hne, h19, hcast, c1, c2, c3, c4, hc1, hc2, hc3, hc4, rfl⟩) hrej
        · exact absurd rfl hf
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hts)
        replace hb4 := ite_cases' hb4; rcases hb4 with ⟨hf, -⟩ | ⟨-, hb4⟩
        · exact absurd hf Bool.false_ne_true
        have e4 := Library.ok_inj hb4
        simp only [Prod.mk.injEq] at e4
        obtain ⟨rfl, rfl, rfl⟩ := e4
        refine .other eight o0_ok o1_ok o2_ok sum_eq ⟨hne, fun ⟨e, ec⟩ => hcnd ?_⟩ hrej
        rw [e] at h19
        obtain rfl := Library.ok_inj h19
        simp [ec]
  · replace hopt := Library.bind_ok_inv hopt; obtain ⟨⟨s1, b3⟩, hs1, hopt⟩ := hopt
    obtain ⟨rfl, rfl⟩ : s1 = row.incarnation.agreed.stamps ∧
        b3 = !TcpLayerTopDataGeneralPredictedSpec.stampsOn row.incarnation.agreed.stamps := by
      revert hs1; cases row.incarnation.agreed.stamps <;> intro hs1 <;>
        exact ⟨(Prod.mk.inj (Library.ok_inj hs1)).1.symm, (Prod.mk.inj (Library.ok_inj hs1)).2.symm⟩
    have e := Library.ok_inj hopt
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    exact .bare five

/-- Two readings of the same options agree. -/
theorem options_unique (mem : memory.Memory M Bf Rn Rw Ow) {row : conn.Conn Bf Rn}
    {bytes : Slice U8} {dataOffset : Usize} {flags : U8} {a a' : conn.Agreed} {okv okv' : Bool}
    {sum sum' : U64} {stamps stamps' : Option (U32 × U32)}
    (o : TcpEffect.PredictedOptions mem row bytes dataOffset flags a okv sum stamps)
    (o' : TcpEffect.PredictedOptions mem row bytes dataOffset flags a' okv' sum' stamps') :
    a = a' ∧ okv = okv' ∧ sum = sum' ∧ stamps = stamps' := by
  have u64_ext : ∀ {x y : U64}, x.val = y.val → x = y := fun h => by scalar_tac
  cases o with
  | bare five =>
    cases o' with
    | bare => exact ⟨rfl, rfl, rfl, rfl⟩
    | stamped eight => exact absurd eight five
    | other eight => exact absurd eight five
  | @stamped o0 o1 o2 s ts rej eight o0_ok o1_ok o2_ok sum_eq ts_ok paws_ok =>
    cases o' with
    | bare five => exact absurd eight five
    | @stamped p0 p1 p2 s' ts' rej' _ o0_ok' o1_ok' o2_ok' sum_eq' ts_ok' paws_ok' =>
      obtain rfl := Library.ok_inj (o0_ok.symm.trans o0_ok')
      obtain rfl := Library.ok_inj (o1_ok.symm.trans o1_ok')
      obtain rfl := Library.ok_inj (o2_ok.symm.trans o2_ok')
      obtain rfl := u64_ext (sum_eq.trans sum_eq'.symm)
      have hts : ts = ts' := by
        rcases ts_ok with ⟨hm, rfl⟩ | ⟨hne, -, -, c1, c2, c3, c4, hc1, hc2, hc3, hc4, rfl⟩ <;>
          rcases ts_ok' with ⟨hm', rfl⟩ | ⟨hne', -, -, c1', c2', c3', c4', hc1', hc2', hc3', hc4', rfl⟩
        · rfl
        · exact absurd hm hne'
        · exact absurd hm' hne
        · obtain rfl := Library.ok_inj (hc1.symm.trans hc1')
          obtain rfl := Library.ok_inj (hc2.symm.trans hc2')
          obtain rfl := Library.ok_inj (hc3.symm.trans hc3')
          obtain rfl := Library.ok_inj (hc4.symm.trans hc4')
          rfl
      subst hts
      obtain rfl := Library.ok_inj (paws_ok.symm.trans paws_ok')
      exact ⟨rfl, rfl, rfl, rfl⟩
    | other _ o0_ok' o1_ok' o2_ok' sum_eq' not_ts =>
      obtain rfl := Library.ok_inj (o0_ok.symm.trans o0_ok')
      obtain rfl := Library.ok_inj (o2_ok.symm.trans o2_ok')
      rcases ts_ok with ⟨hm, -⟩ | ⟨-, h19, hcast, -⟩
      · exact absurd hm not_ts.1
      · exact absurd ⟨h19, hcast⟩ not_ts.2
  | other eight o0_ok o1_ok o2_ok sum_eq not_ts =>
    cases o' with
    | bare five => exact absurd eight five
    | stamped _ o0_ok' o1_ok' o2_ok' sum_eq' ts_ok' =>
      obtain rfl := Library.ok_inj (o0_ok.symm.trans o0_ok')
      obtain rfl := Library.ok_inj (o2_ok.symm.trans o2_ok')
      rcases ts_ok' with ⟨hm, -⟩ | ⟨-, h19, hcast, -⟩
      · exact absurd hm not_ts.1
      · exact absurd ⟨h19, hcast⟩ not_ts.2
    | other _ o0_ok' o1_ok' o2_ok' sum_eq' =>
      obtain rfl := Library.ok_inj (o0_ok.symm.trans o0_ok')
      obtain rfl := Library.ok_inj (o1_ok.symm.trans o1_ok')
      obtain rfl := Library.ok_inj (o2_ok.symm.trans o2_ok')
      obtain rfl := u64_ext (sum_eq.trans sum_eq'.symm)
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- The checksum's total over a header of 20 or 32 octets: the pseudo-header's constant,
the ports, the length, the header words and the options' sum; the sum it folds to holds
the pseudo-header and the header. -/
theorem total_exist (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (pc : U64) (lp rp : U16) (w0 i1 seq_wire ack_wire w3 w4 : U32) (opt_sum : U64)
    (header_len : Usize)
    (hge : 20 ≤ bytes.length) (hmx65 : bytes.length ≤ 65535)
    (hpc : fictionet_proto_tcp.segment.pseudo_const net = ok pc) (hpc_lt : pc.val < 2 ^ 36)
    (hlp : lp = UScalar.cast .U16 (w0 &&& 65535#u32)) (hrp : rp = UScalar.cast .U16 i1)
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
    ∃ (total : U64) (sum : fictionet_codec.checksum.Internet),
      total.val = pc.val + lp.val + rp.val + bytes.length + seq_wire.val + ack_wire.val +
        w3.val + w4.val + opt_sum.val ∧
      fictionet_codec.checksum.Internet.of_total total = ok sum ∧
      CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val.take header_len.val) := by
  obtain ⟨i17, i19, hi17, hi19, hi19v⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.ends_sum_spec pc lp rp hpc_lt
  obtain ⟨i20, i22, i24, i26, i28, total, sum, hi20, hi22, hi24, hi26, hi28, htot, hsum, hholds⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_hdr_total_spec net bytes pc i19 w0 i1
      seq_wire ack_wire w3 w4 opt_sum header_len hge hmx65 hpc hpc_lt (by rw [hi19v, hlp, hrp])
      hw0v hi1v hsqm hakm hw3m hw4m hopt_lt hopt_mod hhl_le_len hhl_cases
  refine ⟨total, sum, ?_, hsum, hholds⟩
  rw [TcpLayerArrive.add_ok _ _ _ htot, TcpLayerArrive.add_ok _ _ _ hi28,
    TcpLayerArrive.add_ok _ _ _ hi26, TcpLayerArrive.add_ok _ _ _ hi24,
    TcpLayerArrive.add_ok _ _ _ hi22, TcpLayerArrive.add_ok _ _ _ hi20, hi19v, cast_len_val,
    fromU64U32_val', fromU64U32_val', fromU64U32_val', fromU64U32_val']

end TcpLayerTopDataTakePredictedStateAckTail
