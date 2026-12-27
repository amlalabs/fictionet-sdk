import SshProofs.Lemmas.RfcMessagesFacts

/-! # Effect lemmas for `Unknown.fits`, `Unknown.parse`, `whole`, `Message.read`, and `Message.parse` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcMessages

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshDecodeFacts SshNameFacts

theorem unknown_fits_spec (u : ssh.Unknown) :
    ssh.Unknown.fits u ⦃ r =>
      r = if 1 + (u.data.end.val - u.data.start.val) ≤ 32768
        then .Ok () else .Err .Length ⦄ := by
  unfold ssh.Unknown.fits
  obtain ⟨q, hq, hqv⟩ := span_len_eq u.data
  rw [hq, bind_ok]
  simp only [lift, bind_ok, fits_eq, WP.spec_ok]
  have hmax := usize_max_ge
  simp only [core.num.Usize.saturating_add_val_eq]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

theorem unknown_parse_spec (source : Slice U8) (a : Usize) (ha : a.val ≤ source.length) :
    ssh.Unknown.parse source a ⦃ r => match r with
      | .Ok (u, n) => u.data.start = a ∧ u.data.end = Slice.len source ∧ n = Slice.len source ∧
          1 + (source.length - a.val) ≤ 32768
      | .Err _ => 32768 < 1 + (source.length - a.val) ⦄ := by
  unfold ssh.Unknown.parse ssh.to_end
  simp only [bind_ok, uncurry_apply_pair]
  apply WP.spec_bind (unknown_fits_spec _)
  intro rf hrf
  rw [hrf]
  simp only [Slice.len_val]
  by_cases hfit : 1 + (source.length - a.val) ≤ 32768
  · rw [ite_pos' hfit]
    simp only [WP.spec_ok, hfit, and_self]
  · rw [ite_neg' hfit]
    simp only [WP.spec_ok]
    omega

theorem message_read_spec (source : Slice U8) :
    ssh.Message.read source ⦃ r => MsgReadEff source r ∧ HeadPost source r ⦄ := by
  unfold ssh.Message.read
  apply WP.spec_bind (byte_spec source 0#usize)
  intro r h
  rcases r with ⟨num, n1⟩ | e <;> simp only [ByteRead] at h
  · obtain ⟨hn1, hS⟩ := head_of source num n1 h
    have hn1' : n1 = 1#usize := UScalar.eq_of_val_eq (by rw [hn1]; rfl)
    subst hn1'
    tryok
    split
    · -- Disconnect
      have hS' : octs source.val = 1 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (disconnect_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact ⟨post_disconnect_ok source body n hS' h, ⟨1, by decide, hS'⟩⟩
      · tryerr
        exact ⟨post_disconnect_err source e hS' h, trivial⟩
    · -- Ignore
      have hS' : octs source.val = 2 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (ignore_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact ⟨post_ignore_ok source body n hS' h, ⟨2, by decide, hS'⟩⟩
      · tryerr
        exact ⟨post_ignore_err source e hS' h, trivial⟩
    · -- Unimplemented
      have hS' : octs source.val = 3 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (fixed_unimplemented_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact ⟨post_unimplemented_ok source body n hS' h, ⟨3, by decide, hS'⟩⟩
      · tryerr
        exact ⟨post_unimplemented_err source e hS' h, trivial⟩
    · -- Debug
      have hS' : octs source.val = 4 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (debug_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact ⟨post_debug_ok source body n hS' h, ⟨4, by decide, hS'⟩⟩
      · tryerr
        exact ⟨post_debug_err source e hS' h, trivial⟩
    · -- ServiceRequest
      have hS' : octs source.val = 5 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (service_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        obtain ⟨hl, hdec⟩ := post_service_ok source body n 5 hS' h (by decide)
        refine ⟨⟨hl, fun ctx => ?_⟩, ⟨5, by decide, hS'⟩⟩
        show decodeMsg ctx ((octs source.val).take n.val) = _
        rw [hdec ctx]
        exact dec_service_request ctx _ (post_service_len source body n h)
      · tryerr
        refine ⟨?_, trivial⟩
        apply post_service_err source e 5 hS' h
        intro ctx M hM
        obtain ⟨d, rfl, hb, -⟩ := inv_service_request ctx _ M hM
        exact ⟨d, ⟨Or.inl rfl, fun hv => hv⟩, hb⟩
    · -- ServiceAccept
      have hS' : octs source.val = 6 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (service_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        obtain ⟨hl, hdec⟩ := post_service_ok source body n 6 hS' h (by decide)
        refine ⟨⟨hl, fun ctx => ?_⟩, ⟨6, by decide, hS'⟩⟩
        show decodeMsg ctx ((octs source.val).take n.val) = _
        rw [hdec ctx]
        exact dec_service_accept ctx _ (post_service_len source body n h)
      · tryerr
        refine ⟨?_, trivial⟩
        apply post_service_err source e 6 hS' h
        intro ctx M hM
        obtain ⟨d, rfl, hb, -⟩ := inv_service_accept ctx _ M hM
        exact ⟨d, ⟨Or.inr rfl, fun hv => hv⟩, hb⟩
    · -- KexInit
      have hS' : octs source.val = 20 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (kexinit_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact ⟨post_kexinit_ok source body n hS' h, ⟨20, by decide, hS'⟩⟩
      · tryerr
        exact ⟨post_kexinit_err source e hS' h, trivial⟩
    · -- NewKeys
      simp only [WP.spec_ok]
      exact ⟨post_newkeys source 1#usize rfl (by omega) hS, ⟨21, by decide, hS⟩⟩
    · -- Other
      rename_i h1 h2 h3 h4 h5 h6 h7 h8
      apply WP.spec_bind (unknown_parse_spec source 1#usize (by omega))
      intro r hu
      rcases r with ⟨u, n⟩ | e
      · obtain ⟨hs, he, hn, -⟩ := hu
        have hnum : num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] := by
          intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm <;>
            first
            | exact h1 (UScalar.eq_of_val_eq hm)
            | exact h2 (UScalar.eq_of_val_eq hm)
            | exact h3 (UScalar.eq_of_val_eq hm)
            | exact h4 (UScalar.eq_of_val_eq hm)
            | exact h5 (UScalar.eq_of_val_eq hm)
            | exact h6 (UScalar.eq_of_val_eq hm)
            | exact h7 (UScalar.eq_of_val_eq hm)
            | exact h8 (UScalar.eq_of_val_eq hm)
        tryok
        rw [WP.spec_ok]
        exact ⟨post_other_ok source num u n hS hnum (by rw [hn]; simp)
          (by rw [hs]; rfl) (by rw [he]; simp), trivial⟩
      · tryerr
        refine ⟨?_, trivial⟩
        unfold MsgReadEff
        intro hlen
        have e1 : (1#usize : Usize).val = 1 := rfl
        omega
  · obtain ⟨rfl, h0⟩ := h
    tryerr
    exact ⟨post_empty source _ h0, trivial⟩

/-- What `whole` gives: the end, when no octets follow it. -/
theorem whole_spec (source : Slice U8) (a : Usize) :
    ssh.whole source a ⦃ r => match r with
      | .Ok n => n = a ∧ source.length ≤ a.val
      | .Err e => e = .Shape .Spare ∧ a.val < source.length ⦄ := by
  unfold ssh.whole
  by_cases h : a < Slice.len source
  · simp only [h, ↓reduceIte, WP.spec_ok, true_and]
    scalar_tac
  · simp only [h, ↓reduceIte, WP.spec_ok, true_and]
    scalar_tac

theorem message_parse_spec (source : Slice U8) :
    ssh.Message.parse source ⦃ r => ParsePost source r ⦄ := by
  unfold ssh.Message.parse
  apply WP.spec_bind (message_read_spec source)
  rintro r ⟨hp, hh⟩
  rcases r with ⟨m, n⟩ | e
  · tryok
    apply WP.spec_bind (whole_spec source n)
    rintro r hw
    rcases r with n' | e'
    · obtain ⟨hn', hle⟩ := hw
      tryok
      rw [WP.spec_ok, hn']
      exact parse_whole source m n hp (by omega)
    · obtain ⟨-, hlt⟩ := hw
      tryerr
      exact parse_trailing source m n _ hp hh hlt
  · tryerr
    exact hp

end SshRfcMessages
