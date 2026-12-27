import SshProofs.Lemmas.RfcWriteFacts

/-! # Effect lemmas for `fixed_number`, `Message.number`, and `Message.write` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcWrite

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters
open SshKexWriter SshRfcMessages

/-- `fixed_number` is membership in `fixedNumbers`. -/
theorem fn_spec (x : U8) : ssh.fixed_number x = ok (decide (x.val ∈ fixedNumbers)) := by
  rw [decide_eq_decide.mpr (fixed_iff x.val)]
  unfold ssh.fixed_number
  repeat' split
  all_goals
    apply ok_bool
    simp only [UScalar.le_equiv, UScalar.eq_equiv, mk_val, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat,
      Nat.reducePow, Nat.reduceMod, Bool.false_eq_true, false_iff, iff_true, true_iff] at *
    scalar_tac

theorem fn_ok (x : U8) : ∃ b, ssh.fixed_number x = ok b := ⟨_, fn_spec x⟩

theorem w_disconnect (d : ssh.Disconnect) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Disconnect d) input out a ⦃ r out' => WPostEff (.Disconnect d) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 1#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.DISCONNECT, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (disconnect_write_spec d input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨c, dok⟩ := h1
      have W := wrote_trans h0 dok.wrote
      have hb := dok.total_le
      have hlen : (encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description)
          (spb input.val d.language))).length =
          13 + (spb input.val d.description).length + (spb input.val d.language).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, c, dok.code_eq, ?_⟩
      refine ⟨?_, show _ < _ by omega, show _ < _ by omega,
        fun ctx side => ⟨⟨Or.inl rfl, dok.send_valid⟩, decode_encode ctx _ dok.send_valid trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      simp only [encodeMsg, List.append_assoc]
      rfl
    · intro c hc req
      have hl := req.payload_le
      have hr := req.has_room
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 c hc { desc_in := req.desc_in, lang_in := req.lang_in, send_valid := req.send_valid, total_le := by omega, has_room := by omega }
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    intro c hc req
    have hr := req.has_room
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_ignore (d : ssh.Ignore) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Ignore d) input out a ⦃ r out' => WPostEff (.Ignore d) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 2#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.IGNORE, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (ignore_write_spec d input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp1, hb, w⟩ := h1
      have W := wrote_trans h0 w
      have hlen : (encodeMsg (.ignore (spb input.val d.data))).length =
          5 + (spb input.val d.data).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_, show _ < _ by omega,
        fun ctx side => ⟨⟨Or.inl rfl, trivial⟩, decode_encode ctx _ trivial trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro ⟨s1, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 ⟨s1, by omega, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_unimplemented (u : ssh.Unimplemented) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Unimplemented u) input out a ⦃ r out' =>
      WPostEff (.Unimplemented u) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 3#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.UNIMPLEMENTED, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    simp only [ssh.Unimplemented.pz_write_eq, bind_ok, lift]
    apply WP.spec_mono (put_spec o0 n0 _)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · rw [to_slice_val, ssh.Unimplemented.toBytes_val, SshReaders.unimplemented_bytes_eq, arr4_enc] at h1
      have W := wrote_trans h0 h1
      refine ⟨frame_of W, core.num.U32.from_be_bytes u.sequence, ?_⟩
      refine ⟨Pz.u32_get _, ?_,
        fun ctx side => ⟨⟨Or.inl rfl, trivial⟩, decode_encode ctx _ trivial trivial
          (by simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]; omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro c hc hr
      obtain ⟨-, -, hlt⟩ := h1
      obtain ⟨hn, -, hol, -⟩ := h0
      have h4 : (Std.Array.to_slice (ssh.Unimplemented.toBytes u)).length = 4 := by
        simp [Slice.length, to_slice_val]
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr hn
      omega
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro c hc hr
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_debug (d : ssh.Debug) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Debug d) input out a ⦃ r out' => WPostEff (.Debug d) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 4#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.DEBUG, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (debug_write_spec d input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · have W := wrote_trans h0 h1.wrote
      have hb := h1.total_le
      have hlen : (encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0)
          (spb input.val d.message) (spb input.val d.language))).length =
          10 + (spb input.val d.message).length + (spb input.val d.language).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_⟩
      refine ⟨?_, show _ < _ by omega, show _ < _ by omega,
        fun ctx side => ⟨⟨Or.inl rfl, h1.send_valid⟩, decode_encode ctx _ h1.send_valid trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      simp only [encodeMsg, List.append_assoc]
      rfl
    · intro req
      have hl := req.payload_le
      have hr := req.has_room
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 { msg_in := req.msg_in, lang_in := req.lang_in, send_valid := req.send_valid, total_le := by omega, has_room := by omega }
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    intro req
    have hr := req.has_room
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_serviceRequest (sv : ssh.Service) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.ServiceRequest sv) input out a ⦃ r out' => WPostEff (.ServiceRequest sv) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 5#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.SERVICE_REQUEST, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (service_write_spec sv input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp1, hv, w⟩ := h1
      have W := wrote_trans h0 w
      have hb := validAlgName_length _ hv
      have hlen : (encodeMsg (.serviceRequest (spb input.val sv.name))).length =
          5 + (spb input.val sv.name).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_, show _ < _ by omega,
        fun ctx => ⟨⟨Or.inr rfl, hv⟩, decode_encode ctx _ hv trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro ⟨s1, hv, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 ⟨s1, hv, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_serviceAccept (sv : ssh.Service) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.ServiceAccept sv) input out a ⦃ r out' => WPostEff (.ServiceAccept sv) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 6#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.SERVICE_ACCEPT, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (service_write_spec sv input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp1, hv, w⟩ := h1
      have W := wrote_trans h0 w
      have hb := validAlgName_length _ hv
      have hlen : (encodeMsg (.serviceAccept (spb input.val sv.name))).length =
          5 + (spb input.val sv.name).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_, show _ < _ by omega,
        fun ctx => ⟨⟨Or.inr rfl, hv⟩, decode_encode ctx _ hv trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro ⟨s1, hv, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 ⟨s1, hv, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_newkeys (input out : Slice U8) (a : Usize) :
    ssh.Message.write .NewKeys input out a ⦃ r out' => WPostEff .NewKeys input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 21#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.NEWKEYS, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨frame_of h0, ?_, fun ctx side => ⟨⟨Or.inl rfl, trivial⟩,
      decode_encode ctx _ trivial trivial (by simp [encodeMsg])⟩⟩
    rw [wrote_bytes h0]
    rfl
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    intro hr
    simp only [encodeMsg, List.length_singleton] at hr
    omega

theorem w_other (num : U8) (u : ssh.Unknown) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Other num u) input out a ⦃ r out' => WPostEff (.Other num u) input out a r out' ⦄ := by
  simp only [ssh.Message.write, ssh.Message.number, bind_ok, fn_spec]
  split
  · rename_i hc
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hc
    simp only [WP.spec_ok, WP.uncurry'_pair]
    rintro ⟨⟨hz, hn⟩, -⟩
    rcases hc with h | h
    · rw [ofbv_toNat] at hn
      exact hn h
    · exact hz (by rw [h]; rfl)
  · rename_i hc
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    obtain ⟨hnum, hz0⟩ := hc
    have hz : UInt8.ofBitVec num.bv ≠ 0 := by
      intro h
      apply hz0
      apply UScalar.eq_of_val_eq
      have := congrArg UInt8.toNat h
      rw [ofbv_toNat] at this
      rw [this]
      rfl
    have hv : Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) :=
      ⟨hz, by rw [ofbv_toNat]; exact hnum⟩
    apply WP.spec_bind (put_byte_spec out a _)
    rintro ⟨r0, o0⟩ h0
    simp only [WP.uncurry'_pair] at h0
    simp only [uncurry_apply_pair]
    rcases r0 with n0 | e0
    · tryok
      apply WP.spec_mono (unknown_write_spec u input o0 n0)
      rintro ⟨r1, o1⟩ h1
      simp only [WP.uncurry'_pair] at h1 ⊢
      rcases r1 with n1 | e1
      · obtain ⟨sp1, hb, w⟩ := h1
        have W := wrote_trans h0 w
        refine ⟨frame_of W, hv, ?_, fun ctx side hs hc => ⟨⟨hs, hv⟩, decode_encode ctx _ hv hc ?_⟩⟩
        · rw [wrote_bytes W]
          rfl
        · simp only [encodeMsg, List.length_append, List.length_singleton]
          omega
      · rintro ⟨-, s1, hl, hr⟩
        obtain ⟨hn, -, hol, -⟩ := h0
        simp only [encodeMsg, List.length_append, List.length_singleton] at hl hr hn
        exact h1 ⟨s1, by omega, by omega⟩
    · tryerr
      simp only [WP.uncurry'_pair]
      obtain ⟨-, -, hlt⟩ := h0
      rintro ⟨-, -, -, hr⟩
      simp only [encodeMsg, List.length_append, List.length_singleton] at hr
      omega

theorem w_kexinit (k : ssh.KexInit) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.KexInit k) input out a ⦃ r out' => WPostEff (.KexInit k) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 20#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.KEXINIT, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (kexinit_write_spec k input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨hC, hsum, w⟩ := h1
      exact kex_ok_post input k out o0 o1 a n0 n1 h0 hC hsum w
    · exact kex_err_post input k out o0 o1 a n0 e1 h0 h1
  · tryerr
    simp only [WP.uncurry'_pair]
    exact kex_err_room input k out _ a e0 h0.2.2

theorem message_write_spec (m : ssh.Message) (input out : Slice U8) (a : Usize) :
    ssh.Message.write m input out a ⦃ r out' => WPostEff m input out a r out' ⦄ := by
  cases m with
  | Disconnect d => exact w_disconnect d input out a
  | Ignore d => exact w_ignore d input out a
  | Unimplemented u => exact w_unimplemented u input out a
  | Debug d => exact w_debug d input out a
  | ServiceRequest sv => exact w_serviceRequest sv input out a
  | ServiceAccept sv => exact w_serviceAccept sv input out a
  | KexInit k => exact w_kexinit k input out a
  | NewKeys => exact w_newkeys input out a
  | Other num u => exact w_other num u input out a

end SshRfcWrite
