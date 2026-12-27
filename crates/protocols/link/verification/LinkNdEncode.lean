import LinkNdEncode.ViewLoop

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning LinkPz LinkNdRun

namespace LinkNdEncode

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

open LinkNdEncodeInternal

/-! ## Checksum zeroing helper -/

theorem zeroChecksum_wire (c : U16) (H : ndp.Header) (opts : Bytes) :
    LinkNdChecksumFacts.zeroChecksum (LinkNdFixed.wireOf c H ++ opts) =
      LinkNdFixed.wireOf 0#u16 H ++ opts := by
  have hb0 : (0#u8 : U8) = Wire.byte 0 := rfl
  cases H <;>
    simp [LinkNdChecksumFacts.zeroChecksum, LinkNdEmitRfc.wire_rs, LinkNdEmitRfc.wire_ra,
      LinkNdEmitRfc.wire_ns, LinkNdEmitRfc.wire_na, LinkNdEmitRfc.wire_redirect,
      Wire.beBytes, hb0]

theorem checksumFor_wire_eq (ip : Link.Nd.IpFields) (c : U16) (H : ndp.Header) (opts : Bytes) :
    Link.Nd.checksumFor ip ((LinkNdFixed.wireOf c H ++ opts).map Link.ofWire) =
      65535 - Link.Nd.onesSum
        (Link.Nd.pseudoHeader ip.src ip.pseudoDestination (LinkNdFixed.wireOf 0#u16 H ++ opts).length ++
          (LinkNdFixed.wireOf 0#u16 H ++ opts).map Link.ofWire) := by
  rw [LinkNdChecksumFacts.checksumFor_wire, zeroChecksum_wire]
  congr 3
  cases H <;> simp [LinkNdEmitRfc.wire_rs, LinkNdEmitRfc.wire_ra, LinkNdEmitRfc.wire_ns,
    LinkNdEmitRfc.wire_na, LinkNdEmitRfc.wire_redirect, Wire.beBytes]

/-! ## `view.read` entry point and `PutMessage::new` -/

theorem view_read_sending (env : ndp.Envelope) (H : ndp.Header) (hdrBytes : Bytes)
    (options : Slice U8) (hroom : hdrBytes.length + options.val.length ≤ MAX)
    (s : ndp.Message ndp.RawReceiver) (hb : BetweenSend env H hdrBytes options 0 s) :
    ∃ r s', view.read parseInst ignoreInst s options 0#usize () = ok (r, s', ()) ∧
      match r with
      | .Ok _ => ∃ opts, sendOpts H env.source options.val = some opts ∧
          Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
      | .Err _ => sendOpts H env.source options.val = none := by
  obtain ⟨r, s', heq, hspec⟩ := view_read_loop_sending env H hdrBytes options hroom
    options.val.length 0#usize 0#usize s (.Ok 0#usize) (by simp) (Nat.zero_le _) hb
  refine ⟨r, s', ?_, by cases r <;> simpa using hspec⟩
  unfold view.read parse.rest
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    show 0#usize ≤ options.length from by scalar_tac, ↓reduceIte, bind_ok]
  have hdrop0 : Slice.drop options 0#usize = options := by
    apply Slice.ext; simp [Slice.drop]
  rw [hdrop0]
  simp only [fictionet_core.piece.Piece.new, CodecMeaning.borrowed_as_ref, bind_ok]
  exact heq

/-- Shared post-validation body of `ndp.PutMessage.new` (identical across all 6 branches). -/
private def putMessageBody (env : ndp.Envelope) (H : ndp.Header) (options : Slice U8) :
    Result (core.result.Result ndp.PutMessage ndp.Error) := do
  let b := Array.repeat 40#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (r2, s1) ← ndp.fixed.emit H 0#u16 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | .Continue val =>
    let i := Slice.len options
    let i1 ← ndp.MAX_MESSAGE
    let i2 ← i1 - val
    if i > i2 then ok (.Err .Length)
    else
      let i3 := Slice.len options
      let o ← lift (Usize.checked_add val i3)
      let r3 ← core.option.Option.ok_or o ndp.Error.Length
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | .Continue val1 =>
        let sum ← ndp.checksum env
        let b1 := to_slice_mut_back s1
        let s2 ← lift (Array.to_slice b1)
        let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) s2 { «end» := val }
        let r4 ← core.option.Option.ok_or o1 ndp.Error.Length
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | .Continue val2 =>
          let (_, sum1) ← checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum val2
          let r5 ← ndp.MessageRawReceiver.raw env
          let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf5 with
          | .Continue val3 =>
            let (r6, parser, _) ← view.read parseInst ignoreInst
              { val3 with sum := sum1, total := val, header := H, header_done := true, sending := true }
              options 0#usize ()
            let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf6 with
            | .Continue _ =>
              let r7 ← ndp.checksum_value parser.sum val1
              let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf7 with
              | .Continue val4 =>
                let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut b1)
                let (r8, s4) ← ndp.fixed.emit H val4 s3
                let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf8 with
                | .Continue _ =>
                  let b2 := to_slice_mut_back1 s4
                  let pb ← emit.PutBytes.new options
                  ok (.Ok { header := b2, length := val, «at» := 0#usize, options := pb })
                | .Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    ndp.PutMessage (core.convert.FromSame ndp.Error) residual
              | .Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ndp.PutMessage (core.convert.FromSame ndp.Error) residual
            | .Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ndp.PutMessage (core.convert.FromSame ndp.Error) residual
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ndp.PutMessage (core.convert.FromSame ndp.Error) residual
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ndp.PutMessage (core.convert.FromSame ndp.Error) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ndp.PutMessage (core.convert.FromSame ndp.Error) residual
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ndp.PutMessage (core.convert.FromSame ndp.Error) residual

private theorem putMessageBody_spec (env : ndp.Envelope) (H : ndp.Header) (options : Slice U8)
    (ip : Link.Nd.IpFields)
    (hsrc : Wire.beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hpdst : Wire.beBytes 16 (LinkNdChecksum.destination env).val = ip.pseudoDestination.toList.map Link.toWire) :
    ∃ r, putMessageBody env H options = ok r ∧
      match r with
      | .Ok pm =>
        env.hop_limit = 255#u8 ∧
        (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX ∧
        ∃ c : U16, ∃ opts,
          let W := LinkNdFixed.wireOf c H ++ options.val
          Writes ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm W ∧
          sendOpts H env.source options.val = some opts ∧
          c.val = Link.Nd.checksumFor ip (W.map Link.ofWire)
      | .Err _ =>
        env.hop_limit ≠ 255#u8 ∨
        MAX < (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ∨
        sendOpts H env.source options.val = none := by
  let b := Array.repeat 40#usize 0#u8
  have hwlen_le40 : (LinkNdFixed.wireLen H).val ≤ 40 := by
    cases H <;> simp [LinkNdFixed.wireLen]
  have hkind_eq : (LinkNdFixed.wireLen H).val = (LinkNdEmitRfc.kindOf H).fixedLen :=
    LinkNdEmitRfc.wireLen_val H
  obtain ⟨s1, hemit0, hs1_val⟩ := LinkNdFixed.emit_spec H 0#u16 (Array.to_slice b)
  have hnot_lt : ¬ (Array.to_slice b).length < (LinkNdFixed.wireLen H).val := by
    simp only [b, Array.length_to_slice, show (40#usize : Usize).val = 40 from rfl]; omega
  simp only [hnot_lt, ↓reduceIte] at hemit0 hs1_val
  have hw0_len : (LinkNdFixed.wireOf 0#u16 H).length = (LinkNdFixed.wireLen H).val :=
    LinkNdFixed.wireOf_length 0#u16 H
  have hmax_val : (UScalar.cast .Usize core.num.U32.MAX).val = MAX := by
    have hbig := LinkNdOptionRead.usize_large
    rw [UScalar.cast_val_eq]
    have h32 : core.num.U32.MAX.val = MAX := rfl
    rw [h32]
    exact Nat.mod_eq_of_lt (by unfold MAX; scalar_tac)
  obtain ⟨maxSub, hsub_eq, hsub_val⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := UScalar.cast .Usize core.num.U32.MAX) (y := LinkNdFixed.wireLen H)
      (by rw [hmax_val]; unfold MAX; omega))
  have hsub_nat : maxSub.val = MAX - (LinkNdFixed.wireLen H).val := by rw [hsub_val.1, hmax_val]
  by_cases htoo_big : Slice.len options > maxSub
  · refine ⟨.Err .Length, ?_, Or.inr (Or.inl (by
      have : maxSub.val < options.val.length := htoo_big
      omega))⟩
    unfold putMessageBody
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
    rw [hemit0]
    simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
      LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte]
  · have hfits : (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX := by
      have : ¬ (maxSub.val < options.val.length) := htoo_big
      omega
    have hfits_usize : (LinkNdFixed.wireLen H).val + (Slice.len options).val ≤ Usize.max := by
      have hlen_opt : (Slice.len options).val = options.val.length := rfl
      have hbig := LinkNdOptionRead.usize_large
      have hsub_le : (LinkNdFixed.wireLen H).val + options.val.length ≤ MAX := by omega
      unfold MAX at hsub_le
      exact le_trans (by omega) hbig
    obtain ⟨tot, htot_eq, htot_val⟩ := CodecMeaning.checked_add_ok (LinkNdFixed.wireLen H) (Slice.len options) hfits_usize
    obtain ⟨sum0, hsum0_eq, hsum0_holds⟩ := LinkNdChecksum.checksum_spec env
    have hs1_len40 : s1.val.length = 40 := by
      rw [hs1_val, List.length_append, hw0_len, List.length_drop, Array.val_to_slice]
      simp [b]; omega
    let b1 : Array U8 40#usize := b.from_slice s1
    have hb1_val : b1.val = s1.val := by
      simp [b1, Array.from_slice, hs1_len40]
    have hb1_take : b1.val.take (LinkNdFixed.wireLen H).val = LinkNdFixed.wireOf 0#u16 H := by
      rw [hb1_val, hs1_val, ← hw0_len, List.take_left]
    let hdrSl : Slice U8 := Slice.from (LinkNdFixed.wireOf 0#u16 H) (by
      have := LinkNdOptionRead.usize_large; omega)
    have hget_hdr : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.to_slice b1) { «end» := LinkNdFixed.wireLen H } = ok (some hdrSl) := by
      have hle40 : (LinkNdFixed.wireLen H).val ≤ (40#usize : Usize).val := by
        show (LinkNdFixed.wireLen H).val ≤ 40; exact hwlen_le40
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        Array.length_to_slice, hle40, ↓reduceIte]
      congr 2; apply Slice.ext
      simp only [hdrSl, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice, hb1_take]
    obtain ⟨_, hrun_hdr⟩ := LinkNdChecksum.run_ok sum0 hdrSl
    have hsum1_holds : Holds (hdrSl.val.foldl ibyte sum0) (LinkNdChecksum.pseudoStart env ++ LinkNdFixed.wireOf 0#u16 H) := by
      simpa [hdrSl] using CodecMeaning.holds_foldl hdrSl.val sum0 _ hsum0_holds
    obtain ⟨r5, hr5_eq, hr5_init⟩ := LinkNdInitial.raw_spec env
    cases r5 with
    | Err e =>
      obtain ⟨rfl, hhop⟩ := hr5_init
      refine ⟨.Err .HopLimit, ?_, Or.inl hhop⟩
      unfold putMessageBody
      simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
      rw [hemit0]
      simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
        LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte, htot_eq, core.option.Option.ok_or,
        hsum0_eq]
      rw [show (Array.repeat 40#usize 0#u8).from_slice s1 = b1 from rfl, hget_hdr]
      simp only [bind_ok, Library.result_branch_ok, hrun_hdr,
        uncurry_apply_pair, hr5_eq, Library.result_branch_err, Library.result_residual_same]
    | Ok parser0 =>
      obtain ⟨hhop, hready⟩ := hr5_init
      obtain ⟨h_env, h_rec, _, _, _, _, _, _, h_have0, _, _, _, h_out, h_done, h_ended, _⟩ := hready
      let pStart : ndp.Message ndp.RawReceiver := { parser0 with
        sum := hdrSl.val.foldl ibyte sum0
        total := LinkNdFixed.wireLen H
        header := H
        header_done := true
        sending := true }
      have hb0 : BetweenSend env H (LinkNdFixed.wireOf 0#u16 H) options 0 pStart :=
        { envelope := h_env
          receiver := h_rec
          sending := rfl
          done := h_done
          ended := h_ended
          out := h_out
          header_done := rfl
          have0 := h_have0
          header := rfl
          total := by show (LinkNdFixed.wireLen H).val = (LinkNdFixed.wireOf 0#u16 H).length + 0; omega
          sum := by simpa using hsum1_holds }
      obtain ⟨r6, parser1, hread_eq, hread_spec⟩ :=
        view_read_sending env H (LinkNdFixed.wireOf 0#u16 H) options (by omega) pStart hb0
      cases r6 with
      | Err e =>
        refine ⟨.Err e, ?_, Or.inr (Or.inr hread_spec)⟩
        unfold putMessageBody
        simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        rw [hemit0]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
          LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte, htot_eq, core.option.Option.ok_or,
          hsum0_eq]
        rw [show (Array.repeat 40#usize 0#u8).from_slice s1 = b1 from rfl, hget_hdr]
        simp only [bind_ok, Library.result_branch_ok, hrun_hdr, uncurry_apply_pair, hr5_eq]
        rw [hread_eq]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_err,
          Library.result_residual_same]
      | Ok _ =>
        obtain ⟨opts, hopts, hsum_all⟩ := hread_spec
        have hlen_w0 : tot.val = (LinkNdFixed.wireOf 0#u16 H ++ options.val).length := by
          simp only [List.length_append, hw0_len, htot_val]; rfl
        have hmin4 : 4 ≤ (LinkNdFixed.wireOf 0#u16 H ++ options.val).length := by
          have : 8 ≤ (LinkNdEmitRfc.kindOf H).fixedLen := by
            cases H <;> simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]
          simp only [List.length_append, hw0_len]; omega
        obtain ⟨csum, hcsum_eq, hcsum_val⟩ := LinkNdChecksum.checksum_for_refines env ip
          parser1.sum tot (LinkNdFixed.wireOf 0#u16 H ++ options.val) hsrc hpdst
          (by rw [zeroChecksum_wire]; simpa [List.append_assoc] using hsum_all) hlen_w0 hmin4
        obtain ⟨s4, hemit1, hs4_val⟩ := LinkNdFixed.emit_spec H csum (Array.to_slice b1)
        have hnot_lt1 : ¬ (Array.to_slice b1).length < (LinkNdFixed.wireLen H).val := by
          simp only [Array.length_to_slice, show (40#usize : Usize).val = 40 from rfl]; omega
        simp only [hnot_lt1, ↓reduceIte] at hemit1 hs4_val
        have hwc_len : (LinkNdFixed.wireOf csum H).length = (LinkNdFixed.wireLen H).val :=
          LinkNdFixed.wireOf_length csum H
        have hs4_len40 : s4.val.length = 40 := by
          rw [hs4_val, List.length_append, hwc_len, List.length_drop, Array.val_to_slice]
          simp [b1, hb1_val, hs1_len40]; omega
        let b2 : Array U8 40#usize := b1.from_slice s4
        have hb2_val : b2.val = s4.val := by
          simp [b2, Array.from_slice, hs4_len40]
        let pm : ndp.PutMessage := {
          header := b2
          length := LinkNdFixed.wireLen H
          «at» := 0#usize
          options := ⟨options⟩ }
        have hpm_writes : Writes ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm
            (LinkNdFixed.wireOf csum H ++ options.val) := by
          apply putMessage_writes
          refine ⟨Nat.zero_le _, hwlen_le40, ?_⟩
          simp only [pm, hb2_val, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hs4_val,
            ← hwc_len, List.take_left]
        have hcsum_rfc : csum.val =
            Link.Nd.checksumFor ip ((LinkNdFixed.wireOf csum H ++ options.val).map Link.ofWire) := by
          rw [hcsum_val, checksumFor_wire_eq, checksumFor_wire_eq]
        refine ⟨.Ok pm, ?_, hhop, hfits, csum, opts, hpm_writes, hopts, hcsum_rfc⟩
        unfold putMessageBody
        simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        rw [hemit0]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
          LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte, htot_eq, core.option.Option.ok_or,
          hsum0_eq]
        rw [show (Array.repeat 40#usize 0#u8).from_slice s1 = b1 from rfl, hget_hdr]
        simp only [bind_ok, Library.result_branch_ok, hrun_hdr, uncurry_apply_pair, hr5_eq]
        rw [hread_eq]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok, hcsum_eq]
        rw [hemit1]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok, emit.PutBytes.new, pm, b2, b1, b]

private theorem or_mul_pow24 (P t : Nat) (ht : t < 2 ^ 24) :
    (P * 2 ^ 24) ||| t = P * 2 ^ 24 + t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 24
  · have h0 : (P * 2 ^ 24).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ 24 ≤ i by omega]
    rw [h0, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ 24 = 2 ^ i * 2 ^ (24 - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (P * 2 ^ 24 + t) / 2 ^ i = P * 2 ^ (24 - i) + t / 2 ^ i := by
      rw [hpow, Nat.mul_left_comm, Nat.mul_add_div (Nat.two_pow_pos i), Nat.mul_comm]
    have heven : (P * 2 ^ (24 - i)) % 2 = 0 := by
      have h2 : 2 ^ (24 - i) = 2 * 2 ^ (23 - i) := by
        rw [show 24 - i = (23 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm P 2, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hdiv, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  · have h0 : t.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h0, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ 24 * 2 ^ (i - 24) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (P * 2 ^ 24 + t) / 2 ^ i = (P * 2 ^ 24) / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm P (2 ^ 24), Nat.mul_add_div (by decide : 0 < 2 ^ 24),
        Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 24)]
    rw [hdiv]

private theorem solicitedPrefix_byte (i : Nat) (hi : i < 13) :
    (20203800411157048776491156898303 / 256 ^ (12 - i)) % 256 =
      ([0xFF, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xFF].getD i (0 : UInt8)).toNat := by
  interval_cases i <;> decide +kernel

/-- The U128 formula `0xff02::1:ff00:0000 ||| (target &&& 0xffffff)` computes
`Link.Nd.solicitedNode` (RFC 4291 §2.7.1). -/
theorem solicitedNode_u128 (target : U128) :
    LinkWire.ip6 (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)).val =
      Link.Nd.solicitedNode (LinkWire.ip6 target.val) := by
  have hval : (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)).val =
      20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3 := by
    rw [UScalar.val_or, UScalar.val_and,
      show (16777215#u128 : U128).val = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      show (338963523518870617245727861372719464448#u128 : U128).val =
        20203800411157048776491156898303 * 2 ^ 24 from rfl]
    exact or_mul_pow24 20203800411157048776491156898303 (target.val % 2 ^ 24) (Nat.mod_lt _ (by decide))
  rw [hval]
  ext i hi
  have hi16 : i < 16 := hi
  simp only [Link.Nd.solicitedNode, Vector.getElem_ofFn, LinkWire.ip6_byte_val _ i hi16]
  have hlt : target.val % 256 ^ 3 < 256 ^ 3 := Nat.mod_lt _ (by decide)
  by_cases h13 : i < 13
  · have hpow : 256 ^ (15 - i) = 256 ^ 3 * 256 ^ (12 - i) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3) / 256 ^ (15 - i) =
        20203800411157048776491156898303 / 256 ^ (12 - i) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm 20203800411157048776491156898303 (256 ^ 3),
        Nat.mul_add_div (by decide : 0 < 256 ^ 3), Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [hdiv]
    simp only [h13, ↓reduceIte]
    exact solicitedPrefix_byte i h13
  · have hpow : 256 ^ 3 = 256 ^ (15 - i) * 256 ^ (i - 12) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 256 ^ (15 - i) := Nat.pow_pos (by decide)
    have hdiv1 : (20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3) / 256 ^ (15 - i) =
        20203800411157048776491156898303 * 256 ^ (i - 12) + (target.val % 256 ^ 3) / 256 ^ (15 - i) := by
      rw [hpow, Nat.mul_left_comm, Nat.mul_add_div hpos, Nat.mul_comm]
    have hdiv2 : target.val / 256 ^ (15 - i) =
        (target.val / 256 ^ 3) * 256 ^ (i - 12) + (target.val % 256 ^ 3) / 256 ^ (15 - i) := by
      calc target.val / 256 ^ (15 - i)
          = (256 ^ 3 * (target.val / 256 ^ 3) + target.val % 256 ^ 3) / 256 ^ (15 - i) := by
              rw [Nat.div_add_mod]
        _ = (256 ^ (15 - i) * (256 ^ (i - 12) * (target.val / 256 ^ 3)) + target.val % 256 ^ 3) /
              256 ^ (15 - i) := by rw [hpow, Nat.mul_assoc]
        _ = 256 ^ (i - 12) * (target.val / 256 ^ 3) + (target.val % 256 ^ 3) / 256 ^ (15 - i) :=
              Nat.mul_add_div hpos _ _
        _ = (target.val / 256 ^ 3) * 256 ^ (i - 12) + (target.val % 256 ^ 3) / 256 ^ (15 - i) := by
              rw [Nat.mul_comm]
    have hdvd : 256 ∣ 256 ^ (i - 12) := by
      rw [show i - 12 = (i - 13) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left 256 _
    obtain ⟨m, hm⟩ := hdvd
    have hmod : ∀ a b : Nat, (a * 256 ^ (i - 12) + b) % 256 = b % 256 := fun a b => by
      rw [hm, ← Nat.mul_assoc, Nat.mul_comm a 256, Nat.mul_assoc, Nat.mul_add_mod]
    have hstep : ((20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3) / 256 ^ (15 - i)) % 256 =
        (target.val / 256 ^ (15 - i)) % 256 := by
      rw [hdiv1, hdiv2, hmod, hmod]
    simp only [h13, ↓reduceIte]
    have hget : ((LinkWire.ip6 target.val).toList.getD i 0).toNat = (target.val / 256 ^ (15 - i)) % 256 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        Vector.getElem_toList, LinkWire.ip6_byte_val _ i hi16]
    rw [hget]
    exact hstep

/-- Full soundness and refusal completeness of `ndp.PutMessage.new` against `Link.Nd.Encodes`. -/
theorem put_message_refines (env : ndp.Envelope) (H : ndp.Header) (options : Slice U8)
    (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val)
    (hdst : ip.dst = LinkWire.ip6 env.destination.val)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hsrcB : Wire.beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hpdstB : Wire.beBytes 16 (LinkNdChecksum.destination env).val = ip.pseudoDestination.toList.map Link.toWire) :
    ∃ r, ndp.PutMessage.new env H options = ok r ∧
      match r with
      | .Ok pm =>
        env.hop_limit = 255#u8 ∧
        (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX ∧
        LinkNdAddressFacts.AddressValid (LinkNdEmitRfc.bodyOf H) ip.src ip.dst ∧
        ndp.sent_header H env = ok (.Ok ()) ∧
        (∀ target, H = .NeighborSolicitation target → env.source = 0#u128 →
          ip.dst = Link.Nd.solicitedNode (LinkNdEmitRfc.addr target)) ∧
        ∃ (c : U16) (opts : List Link.Nd.RawOption),
          let W := LinkNdFixed.wireOf c H ++ options.val
          let icmp := W.map Link.ofWire
          Writes ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm W ∧
          icmp.length = (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ∧
          Link.byteAt icmp 0 = (LinkNdEmitRfc.kindOf H).type ∧
          Link.byteAt icmp 1 = 0 ∧
          Link.Nd.bodyOf (LinkNdEmitRfc.kindOf H) icmp = LinkNdEmitRfc.bodyOf H ∧
          icmp.drop (LinkNdEmitRfc.kindOf H).fixedLen = opts.flatMap Link.Nd.RawOption.bytes ∧
          Link.Nd.fixedReservedZero (LinkNdEmitRfc.kindOf H) icmp ∧
          Link.be16At icmp 2 = Link.Nd.checksumFor ip icmp ∧
          (∀ o ∈ opts, Link.Nd.optionSenderOk o) ∧
          (Link.Nd.isUnspecified ip.src = true → LinkNdOptionRead.solicits H = true →
            Link.Nd.hasOption opts Link.Nd.optSourceLinkAddr = false)
      | .Err _ =>
        (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX →
        ∀ (s : Link.Nd.Sender) (cause : Link.Nd.Cause) (opts : List Link.Nd.RawOption) (icmp : Link.Bytes),
          icmp.drop (LinkNdEmitRfc.kindOf H).fixedLen = options.val.map Link.ofWire →
          ¬ Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf H) opts ip icmp := by
  have hbody_view : LinkNdValidate.bodyView H = LinkNdEmitRfc.bodyOf H := by
    cases H <;> simp [LinkNdValidate.bodyView, LinkNdEmitRfc.bodyOf, LinkNdEmitRfc.addr,
      LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
  have hkind_body : (LinkNdEmitRfc.bodyOf H).kind = LinkNdEmitRfc.kindOf H := by
    cases H <;> rfl
  -- Helper: show `ndp.PutMessage.new` equals `putMessageBody` once header validation passes.
  have hnew_body :
      ndp.validate_header H env = ok (.Ok ()) →
      ndp.sent_header H env = ok (.Ok ()) →
      (∀ target, H = .NeighborSolicitation target → env.source = 0#u128 →
        env.destination = (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128))) →
      ndp.PutMessage.new env H options = putMessageBody env H options := by
    intro hv hs hsol
    unfold ndp.PutMessage.new
    rw [hv, bind_ok, Library.result_branch_ok, bind_ok, hs, bind_ok, Library.result_branch_ok, bind_ok]
    dsimp only
    by_cases h0 : env.source = 0#u128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      cases H with
      | NeighborSolicitation target =>
        dsimp only
        have hdst_eq := hsol target rfl h0
        have hstep1 : lift (target &&& 16777215#u128) = ok (target &&& 16777215#u128) := rfl
        have hstep2 : lift (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) =
            ok (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) := rfl
        rw [hstep1, bind_ok, hstep2, bind_ok, hdst_eq,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp))]
        rfl
      | _ => rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      rfl
  -- Helper: `LinkWire.ip6 1 = Link.Nd.loopback`.
  have hlb1 : Link.Nd.isLoopback (LinkWire.ip6 1) = true := by decide
  -- Helper: derive `¬ Encodes` from `validate_header ≠ Ok ()`.
  have hval_refutes : ∀ e, ndp.validate_header H env = ok (.Err e) →
      ∀ s cause opts icmp, ¬ Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf H) opts ip icmp := by
    intro e hv s cause opts icmp henc
    have hnot : ¬ LinkNdAddressFacts.AddressValid (LinkNdEmitRfc.bodyOf H) ip.src ip.dst := by
      intro hav
      rw [← hbody_view, hsrc, hdst] at hav
      have hok := (LinkNdValidate.validate_header_accepts H env).mpr hav
      rw [hv] at hok; simp at hok
    apply hnot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ := henc
    cases H with
    | RouterSolicitation => trivial
    | RouterAdvertisement _ _ _ _ _ _ => exact hspec.2.1
    | NeighborSolicitation target => exact ⟨hspec.2.2.1, fun hu => (hspec.2.2.2.2.2.1 hu).2⟩
    | NeighborAdvertisement _ solicited _ target =>
      refine ⟨hspec.2.2.1, fun hsol => ?_⟩
      cases hm : Link.Nd.isMulticast ip.dst
      · rfl
      · have := hspec.2.2.2.1 hm; simp [hsol] at this
    | Redirect target dest =>
      obtain ⟨_, hll_src, _, hnm_dst, _, hcause⟩ := hspec
      refine ⟨hll_src, hnm_dst, ?_⟩
      cases cause with
      | redirects trigger hop targetMac =>
        obtain ⟨_, _, _, _, _, _, hhop_eq, _⟩ := hcause
        cases hop with
        | destination => exact Or.inr hhop_eq
        | router ll => exact Or.inl (hhop_eq.1 ▸ hhop_eq.2)
      | none => exact False.elim hcause
      | answers _ _ => exact False.elim hcause
      | answersRs _ _ => exact False.elim hcause
  -- Helper: derive `¬ Encodes` from `sent_header ≠ Ok ()`.
  have hsent_refutes : ∀ e, ndp.sent_header H env = ok (.Err e) →
      ∀ s cause opts icmp, ¬ Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf H) opts ip icmp := by
    intro e hs s cause opts icmp henc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hdu, hdl, hsl, _, hspec⟩ := henc
    have hd0 : env.destination ≠ 0#u128 := by
      intro h0; rw [h0] at hdst
      have : (0#u128).val = 0 := rfl
      rw [hdst, this, LinkNdAddressFacts.unspecified 0 (by decide)] at hdu; simp at hdu
    have hd1 : env.destination ≠ 1#u128 := by
      intro h1; rw [h1] at hdst
      have : (1#u128).val = 1 := rfl
      rw [hdst, this, hlb1] at hdl; simp at hdl
    have hs1 : env.source ≠ 1#u128 := by
      intro h1; rw [h1] at hsrc
      have : (1#u128).val = 1 := rfl
      rw [hsrc, this, hlb1] at hsl; simp at hsl
    cases H with
    | RouterSolicitation =>
      have hok := LinkNdSender.sent_header_others .RouterSolicitation env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (by simp) (by simp)
      rw [hs] at hok; simp at hok
    | NeighborAdvertisement r sol ov t =>
      have hok := LinkNdSender.sent_header_others (.NeighborAdvertisement r sol ov t) env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (by simp) (by simp)
      rw [hs] at hok; simp at hok
    | Redirect t d =>
      have hok := LinkNdSender.sent_header_others (.Redirect t d) env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (by simp) (by simp)
      rw [hs] at hok; simp at hok
    | RouterAdvertisement hop managed other lifetime reachable retrans =>
      obtain ⟨_, _, _, hmax4, _, _, _, hlife, hreach, _⟩ := hspec
      have hr_le : reachable.val ≤ 3600000 := by
        by_cases hz : reachable.val = 0
        · omega
        · exact hreach reachable.val (by simp [hz])
      have hok := LinkNdSender.sent_header_accepts hop managed other lifetime reachable retrans env
        hd0 hd1 hs1 s.maxRtrAdvInterval hmax4 hlife hr_le
      rw [hs] at hok; simp at hok
    | NeighborSolicitation target =>
      have hne0 : target ≠ 0#u128 := by
        intro h0; subst h0
        have hu := hspec.2.2.2.1
        have haddr0 : LinkNdEmitRfc.addr 0#u128 = LinkWire.ip6 0 := by
          simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
        rw [haddr0, LinkNdAddressFacts.unspecified 0 (by decide)] at hu
        simp at hu
      have hne1 : target ≠ 1#u128 := by
        intro h1; subst h1
        have hl := hspec.2.2.2.2.1
        have haddr1 : LinkNdEmitRfc.addr 1#u128 = LinkWire.ip6 1 := by
          simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
        rw [haddr1, hlb1] at hl
        simp at hl
      have hok := LinkNdSender.sent_header_others (.NeighborSolicitation target) env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (fun h => hne0 (by injection h)) (fun h => hne1 (by injection h))
      rw [hs] at hok; simp at hok
  -- Now run `validate_header`, `sent_header`, NS `source = 0` check, and `putMessageBody`!
  cases hval : LinkNdValidate.addressResult H env with
  | Err e =>
    have hv : ndp.validate_header H env = ok (.Err e) := by
      rw [LinkNdValidate.validate_header_total, hval]
    refine ⟨.Err e, ?_, fun _ s cause opts icmp _ => hval_refutes e hv s cause opts icmp⟩
    unfold ndp.PutMessage.new
    rw [hv, bind_ok, Library.result_branch_err, bind_ok]
    dsimp only
    rw [Library.result_residual_same]
  | Ok u =>
    cases u
    have hv : ndp.validate_header H env = ok (.Ok ()) := by
      rw [LinkNdValidate.validate_header_total, hval]
    have hav : LinkNdAddressFacts.AddressValid (LinkNdEmitRfc.bodyOf H) ip.src ip.dst := by
      rw [← hbody_view, hsrc, hdst]
      exact (LinkNdValidate.validate_header_accepts H env).mp hv
    obtain ⟨rs, hs⟩ : ∃ rs, ndp.sent_header H env = ok rs := by
      by_cases hd0 : env.destination = 0#u128
      · exact ⟨.Err .Destination, by unfold ndp.sent_header; simp [hd0]⟩
      · by_cases hd1 : env.destination = 1#u128
        · exact ⟨.Err .Destination, by unfold ndp.sent_header; simp [hd1]⟩
        · by_cases hs1 : env.source = 1#u128
          · exact ⟨.Err .Source, by unfold ndp.sent_header; simp [hd0, hd1, hs1]⟩
          · cases H with
            | NeighborSolicitation target =>
              by_cases ht0 : target = 0#u128
              · subst ht0; exact ⟨.Err .Target, (LinkNdSender.sent_header_ns_refuses env hd0 hd1 hs1).1⟩
              · by_cases ht1 : target = 1#u128
                · subst ht1; exact ⟨.Err .Target, (LinkNdSender.sent_header_ns_refuses env hd0 hd1 hs1).2⟩
                · exact ⟨.Ok (), LinkNdSender.sent_header_others _ env hd0 hd1 hs1
                    (fun _ _ _ _ _ _ h => by cases h) (fun h => ht0 (by injection h))
                    (fun h => ht1 (by injection h))⟩
            | RouterAdvertisement hop managed other lifetime reachable retrans =>
              unfold ndp.sent_header
              simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> exact ⟨_, rfl⟩
            | _ =>
              exact ⟨.Ok (), LinkNdSender.sent_header_others _ env hd0 hd1 hs1
                (fun _ _ _ _ _ _ h => by cases h) (by intro h; cases h) (by intro h; cases h)⟩
    cases rs with
    | Err e =>
      refine ⟨.Err e, ?_, fun _ s cause opts icmp _ => hsent_refutes e hs s cause opts icmp⟩
      unfold ndp.PutMessage.new
      rw [hv, bind_ok, Library.result_branch_ok, bind_ok]
      dsimp only
      rw [hs, bind_ok, Library.result_branch_err, bind_ok]
      dsimp only
      rw [Library.result_residual_same]
    | Ok u =>
      cases u
      -- Check the `env.source = 0 ∧ H = NS target` solicited-node check
      by_cases hns0 : ∃ target, H = .NeighborSolicitation target ∧ env.source = 0#u128 ∧
          env.destination ≠ (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128))
      · obtain ⟨target, rfl, h0, hne⟩ := hns0
        refine ⟨.Err .Destination, ?_, ?_⟩
        · unfold ndp.PutMessage.new
          rw [hv, bind_ok, Library.result_branch_ok, bind_ok, hs, bind_ok, Library.result_branch_ok,
            bind_ok]
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
          have hstep1 : lift (target &&& 16777215#u128) = ok (target &&& 16777215#u128) := rfl
          have hstep2 : lift (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) =
              ok (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) := rfl
          rw [hstep1, bind_ok, hstep2, bind_ok,
            ite_eq_left_of_eq_true _ _ (eq_true (bne_iff_ne.mpr hne))]
        · intro _ s cause opts icmp _ henc
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ := henc
          have hsrc_unspec : Link.Nd.isUnspecified ip.src = true := by
            rw [hsrc, h0, show (0#u128 : U128).val = 0 from rfl,
              LinkNdAddressFacts.unspecified 0 (by decide)]; rfl
          have hdst_sol : Link.Nd.isSolicitedNode ip.dst = true := (hspec.2.2.2.2.2.1 hsrc_unspec).2
          have hdst_eq : ip.dst = Link.Nd.solicitedNode (LinkNdEmitRfc.addr target) := by
            rcases hspec.2.1 with h | h
            · exact h
            · exfalso
              rw [h] at hdst_sol
              have hm := hspec.2.2.1
              have hpref := (LinkNdAddressFacts.solicitedNode_iff_prefix _).mp hdst_sol
              have hb0 : (LinkNdEmitRfc.addr target)[0] = 255 := by
                have := congrArg (fun l => l[0]?) hpref
                simp [LinkNdAddressFacts.solicitedPrefix] at this
                exact this
              simp [Link.Nd.isMulticast, hb0] at hm
          have haddr_eq : LinkNdEmitRfc.addr target = LinkWire.ip6 target.val := by
            simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
          rw [haddr_eq, ← solicitedNode_u128 target, hdst] at hdst_eq
          have hval_eq := (LinkWire.ip6_injective env.destination.hmax
            (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)).hmax).mp hdst_eq
          exact hne (UScalar.eq_of_val_eq hval_eq)
      · have hsol_ok : ∀ target, H = .NeighborSolicitation target → env.source = 0#u128 →
            env.destination = (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) := by
          intro target hH h0
          by_contra hne
          exact hns0 ⟨target, hH, h0, hne⟩
        rw [hnew_body hv hs hsol_ok]
        obtain ⟨r, hr, hspec⟩ := putMessageBody_spec env H options ip hsrcB hpdstB
        refine ⟨r, hr, ?_⟩
        cases r with
        | Ok pm =>
          obtain ⟨hhop255, hfits, c, opts, hwrites, hopts, hcsum⟩ := hspec
          obtain ⟨hmap_opts, hok_opts, hslla_opts⟩ := (sendOpts_iff H env.source options.val opts).mp hopts
          have hreads := LinkNdEmitRfc.reads H c
          have hw_len : (LinkNdFixed.wireOf c H).length = (LinkNdEmitRfc.kindOf H).fixedLen := by
            rw [LinkNdFixed.wireOf_length, LinkNdEmitRfc.wireLen_val]
          have hbyte_lt : ∀ i, i < (LinkNdEmitRfc.kindOf H).fixedLen →
              Link.byteAt ((LinkNdFixed.wireOf c H ++ options.val).map Link.ofWire) i =
              Link.byteAt ((LinkNdFixed.wireOf c H).map Link.ofWire) i := fun i hi =>
            LinkNdEmitRfc.byteAt_append_left (LinkNdFixed.wireOf c H) options.val i (by omega)
          have hkind_min : 8 ≤ (LinkNdEmitRfc.kindOf H).fixedLen := by
            cases H <;> simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]
          have hfixed_map : ((LinkNdFixed.wireOf c H ++ options.val).map Link.ofWire).take (LinkNdEmitRfc.kindOf H).fixedLen =
              (LinkNdFixed.wireOf c H).map Link.ofWire := by
            rw [List.map_append, List.take_append_of_le_length (by simp [hw_len]),
              List.take_of_length_le (by simp [hw_len])]
          refine ⟨hhop255, hfits, hav, hs, ?_, c, opts, hwrites, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hok_opts, ?_⟩
          · intro target hH h0
            have heq := hsol_ok target hH h0
            have haddr_eq : LinkNdEmitRfc.addr target = LinkWire.ip6 target.val := by
              simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
            rw [hdst, heq, haddr_eq, solicitedNode_u128]
          · simp [hw_len]
          · rw [hbyte_lt 0 (by omega)]
            have hk := hreads.kind
            cases H <;> simp [LinkNdEmitRfc.kindOf, Link.Nd.kindOf, Link.Nd.Kind.type] at hk ⊢ <;>
              (split at hk <;> simp_all)
          · rw [hbyte_lt 1 (by omega)]; exact hreads.code
          · -- `bodyOf` depends only on the first `fixedLen` bytes
            have hbo := hreads.body
            cases H with
            | RouterSolicitation => exact hbo
            | RouterAdvertisement hop managed other lifetime reachable retrans =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf, Link.be16At, Link.be32At] at hbo ⊢
              have hb16 : ∀ j, j < 16 →
                  Link.byteAt ((LinkNdFixed.wireOf c (.RouterAdvertisement hop managed other lifetime reachable retrans) ++ options.val).map Link.ofWire) j =
                  Link.byteAt ((LinkNdFixed.wireOf c (.RouterAdvertisement hop managed other lifetime reachable retrans)).map Link.ofWire) j := fun j hj =>
                hbyte_lt j (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; exact hj)
              simp only [hb16 4 (by omega), hb16 5 (by omega), hb16 6 (by omega),
                hb16 7 (by omega), hb16 8 (by omega), hb16 9 (by omega),
                hb16 10 (by omega), hb16 11 (by omega), hb16 12 (by omega),
                hb16 13 (by omega), hb16 14 (by omega), hb16 15 (by omega)]
              exact hbo
            | NeighborSolicitation target =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf] at hbo ⊢
              have hip_eq : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborSolicitation target) ++ options.val).map Link.ofWire) 8 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborSolicitation target)).map Link.ofWire) 8 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              rw [hip_eq]; exact hbo
            | NeighborAdvertisement router solicited overrides target =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf] at hbo ⊢
              have hip_eq : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborAdvertisement router solicited overrides target) ++ options.val).map Link.ofWire) 8 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborAdvertisement router solicited overrides target)).map Link.ofWire) 8 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              rw [hbyte_lt 4 (by omega), hip_eq]; exact hbo
            | Redirect target dest =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf] at hbo ⊢
              have hip1 : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest) ++ options.val).map Link.ofWire) 8 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest)).map Link.ofWire) 8 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              have hip2 : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest) ++ options.val).map Link.ofWire) 24 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest)).map Link.ofWire) 24 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              rw [hip1, hip2]; exact hbo
          · rw [List.map_append, List.drop_append,
              List.drop_eq_nil_of_le (by simp [hw_len]), List.nil_append,
              show (LinkNdEmitRfc.kindOf H).fixedLen - ((LinkNdFixed.wireOf c H).map Link.ofWire).length = 0 by simp [hw_len],
              List.drop_zero, hmap_opts]
          · have hres := hreads.reserved
            cases H with
            | RouterSolicitation => intro i h4 h8; rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres i h4 h8
            | RouterAdvertisement _ _ _ _ _ _ => show Link.byteAt _ 5 % 64 = 0; rw [hbyte_lt 5 (by omega)]; exact hres
            | NeighborSolicitation _ => intro i h4 h8; rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres i h4 h8
            | NeighborAdvertisement _ _ _ _ =>
              refine ⟨by rw [hbyte_lt 4 (by omega)]; exact hres.1,
                fun i h5 h8 => by rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres.2 i h5 h8⟩
            | Redirect _ _ => intro i h4 h8; rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres i h4 h8
          · rw [← hcsum]; unfold Link.be16At
            rw [hbyte_lt 2 (by omega), hbyte_lt 3 (by omega)]; exact hreads.checksum
          · intro hunspec hsol
            have h0 : env.source = 0#u128 := by
              rw [hsrc, LinkNdAddressFacts.unspecified _ env.source.hmax] at hunspec
              exact UScalar.eq_of_val_eq (by simpa using hunspec)
            exact hslla_opts h0 hsol
        | Err e =>
          intro hle s cause opts icmp hdrop_opts henc
          obtain ⟨_, _, _, _, _, hopts_drop, _, _, hopts_ok, hhop_enc, _, _, _, _, hbody_enc⟩ := henc
          rw [hkind_body] at hopts_drop
          rcases hspec with hhop_ne | hgt | hsend_none
          · apply hhop_ne; apply UScalar.eq_of_val_eq
            show env.hop_limit.val = 255; omega
          · omega
          · have hso : sendOpts H env.source options.val = some opts :=
              (sendOpts_iff H env.source options.val opts).mpr ⟨by rw [← hdrop_opts, hopts_drop],
                fun o ho => (hopts_ok o ho).1, fun h0 hsol => by
                  have hunspec : Link.Nd.isUnspecified ip.src = true := by
                    rw [hsrc, h0, show (0#u128 : U128).val = 0 from rfl,
                      LinkNdAddressFacts.unspecified 0 (by decide)]; rfl
                  cases H with
                  | RouterSolicitation => exact hbody_enc.2.1 hunspec
                  | NeighborSolicitation target => exact (hbody_enc.2.2.2.2.2.1 hunspec).1
                  | _ => simp [LinkNdOptionRead.solicits] at hsol⟩
            rw [hsend_none] at hso; simp at hso

end LinkNdEncode
