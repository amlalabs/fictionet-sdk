import FictionetProtoIp.Groups.icmp_encode_v4
import IcmpWrite
import IcmpChecksum
import CodecMeaning.Checksum

/-! # Totality and length preservation of `icmp.encode_v4`

`icmp.encode_v4` terminates on every `(message, data, out)` and preserves `out.length`. -/

open Aeneas Aeneas.Std Result fictionet_proto_ip

set_option autoImplicit false

namespace RouterProofs.Effect.Message

private theorem valid_v4_quote_total (quote : Slice U8) :
    icmp.valid_v4_quote quote ⦃ _ => True ⦄ := by
  unfold icmp.valid_v4_quote
  dsimp only
  split
  · simp [WP.spec_ok]
  · rename_i hge
    have h20 : 20 ≤ quote.length := by scalar_tac
    step as ⟨first, _⟩
    step as ⟨_, _⟩
    split
    · simp [WP.spec_ok]
    · simp only [lift, bind_ok]
      split
      · simp [WP.spec_ok]
      · have hlt16 : (first &&& 15#u8).val < 16 := by
          rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
            Nat.and_two_pow_sub_one_eq_mod]; omega
        have hcast : (UScalar.cast .Usize (first &&& 15#u8) : Usize).val = (first &&& 15#u8).val := by
          scalar_tac
        step as ⟨_, _⟩

private theorem reportable_v4_bad_ihl_total (quote : Slice U8) :
    icmp.reportable_v4_bad_ihl quote ⦃ _ => True ⦄ := by
  unfold icmp.reportable_v4_bad_ihl
  dsimp only
  split
  · simp [WP.spec_ok]
  · rename_i hge
    have h16 : 16 ≤ quote.length := by scalar_tac
    step as ⟨first, _⟩
    step as ⟨_, _⟩
    split
    · simp [WP.spec_ok]
    · simp only [lift, bind_ok]
      split
      · simp [WP.spec_ok]
      · unfold icmp.be16
        simp only [lift, bind_ok]
        step as ⟨_, _⟩
        step as ⟨_, _⟩
        step as ⟨i3, _⟩
        step as ⟨_, _⟩
        split
        · simp [WP.spec_ok]
        · step as ⟨s, _⟩
          step with CodecMeaning.internet_spec s as ⟨_, _⟩

private theorem valid_v4_data_total (msg : icmp.Message) (data : Slice U8) :
    icmp.valid_v4_data msg data ⦃ _ => True ⦄ := by
  unfold icmp.valid_v4_data
  cases msg with
  | V4DestinationUnreachable _ _ | V4Redirect _ _ | V4TimeExceeded _ =>
    exact valid_v4_quote_total data
  | V4ParameterProblem code ptr =>
    step with valid_v4_quote_total data as ⟨b⟩
    split
    · simp [WP.spec_ok]
    · split
      · split
        · exact reportable_v4_bad_ihl_total data
        · simp [WP.spec_ok]
      · simp [WP.spec_ok]
  | V4TimestampRequest _ | V4TimestampReply _ | V4InformationRequest _ | V4InformationReply _ =>
    step as ⟨_, _⟩
  | _ => simp [WP.spec_ok]

theorem icmp_encode_v4_spec (msg : icmp.Message) (data out : Slice U8) :
    icmp.encode_v4 msg data out ⦃ r => r.2.length = out.length ⦄ := by
  unfold icmp.encode_v4
  obtain ⟨⟨fam, k, c⟩, hk⟩ : ∃ t, icmp.kind_and_code msg = ok t := by
    cases msg <;> simp [icmp.kind_and_code]
  simp only [hk, bind_ok, uncurry_apply_pair]
  cases fam with
  | V6 => simp [WP.spec_ok]
  | V4 =>
    obtain ⟨r, hr⟩ : ∃ r, icmp.check_sent_code .V4 k c = ok r := by
      unfold icmp.check_sent_code
      dsimp only; split <;> (try split) <;> simp
    rw [hr, bind_ok]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨r1, hr1⟩ : ∃ r1, icmp.check_next_hop_mtu msg = ok r1 := by
        unfold icmp.check_next_hop_mtu
        split <;> (try split) <;> (try split) <;> simp
      rw [hr1, bind_ok]
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
      | Ok _ =>
        simp only [bind_ok]
        obtain ⟨r2, hr2⟩ : ∃ r2, icmp.sent_length msg = ok r2 := by
          cases msg <;> simp only [icmp.sent_length, icmp.header_length] <;> (try split) <;> simp
        rw [hr2, bind_ok]
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
        | Ok val =>
          simp only [bind_ok]
          step with valid_v4_data_total msg data as ⟨b⟩
          cases b with
          | false => simp [WP.spec_ok]
          | true =>
            simp only [↓reduceIte]
            by_cases hlt : Slice.len out < val
            · simp [hlt, WP.spec_ok]
            · rw [ite_eq_right hlt]
              have hval_le : val.val ≤ out.length := by scalar_tac
              step as ⟨i3, hi3⟩
              by_cases hgt : Slice.len data > i3
              · simp [hgt, WP.spec_ok]
              · rw [ite_eq_right hgt]
                have htot_le : val.val + data.length ≤ out.length := by scalar_tac
                have hmax : out.length ≤ Usize.max := out.property
                step as ⟨total, htotal⟩
                step as ⟨s, back, hs, hsl, hback⟩
                step with IcmpWrite.write_ok_cases { checksum := 0#u16, message := msg } s
                  as ⟨r3, s1, hr3⟩
                cases r3 with
                | Err e =>
                  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
                  show (back s1).val.length = out.val.length
                  rw [hback]; simp [List.length_setSlice!]
                | Ok val1 =>
                  simp only [bind_ok]
                  obtain ⟨_, _, _, _, _, _, hsent1, _, _, hs1_len, _⟩ := hr3
                  have hval_eq : val1 = val := by
                    rw [hr2] at hsent1
                    simp only [ok.injEq, core.result.Result.Ok.injEq] at hsent1
                    exact hsent1.symm
                  have hlen1 : (back s1).length = out.length := by
                    show (back s1).val.length = out.val.length
                    rw [hback]; simp [List.length_setSlice!]
                  step as ⟨s2, back1, hs2, hsl2, hback1⟩
                  step with core.slice.Slice.copy_from_slice.step_spec _ s2 data
                    (by rw [hval_eq] at hsl2; scalar_tac) as ⟨s3, _⟩
                  have hlen2 : (back1 s3).length = out.length := by
                    show (back1 s3).val.length = out.val.length
                    rw [hback1, Slice.setSlice!_val]; simp [List.length_setSlice!, Slice.length, hlen1]
                  step as ⟨s4, back2, hs4, hsl4, hback2⟩
                  step with IcmpChecksum.icmp4_seal s4 as ⟨_, s5, hs5_len, _, _⟩
                  show (back2 s5).val.length = out.val.length
                  rw [hback2, List.length_setSlice!]; exact hlen2

end RouterProofs.Effect.Message
