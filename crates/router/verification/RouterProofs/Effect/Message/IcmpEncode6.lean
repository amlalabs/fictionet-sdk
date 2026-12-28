import FictionetProtoIp.Groups.icmp_encode_v6
import IcmpWrite
import IcmpChecksum

/-! # Totality and length preservation of `icmp.encode_v6`

`icmp.encode_v6` terminates on every `(source, destination, message, data, out)`
and preserves `out.length`. -/

open Aeneas Aeneas.Std Result fictionet_proto_ip

set_option autoImplicit false

namespace RouterProofs.Effect.Message

theorem icmp_encode_v6_spec (src dst : U128) (msg : icmp.Message)
    (data out : Slice U8) :
    icmp.encode_v6 src dst msg data out ⦃ r => r.2.length = out.length ⦄ := by
  unfold icmp.encode_v6
  obtain ⟨⟨fam, k, c⟩, hk⟩ : ∃ t, icmp.kind_and_code msg = ok t := by
    cases msg <;> simp [icmp.kind_and_code]
  simp only [hk, bind_ok, uncurry_apply_pair]
  cases fam with
  | V4 => simp [WP.spec_ok]
  | V6 =>
    obtain ⟨r, hr⟩ : ∃ r, icmp.check_sent_code .V6 k c = ok r := by
      unfold icmp.check_sent_code
      dsimp only; split <;> (try simp only [bind_ok]) <;> (try split) <;> simp
    rw [hr, bind_ok]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨r1, hr1⟩ : ∃ r1, icmp.sent_length msg = ok r1 := by
        cases msg <;> simp only [icmp.sent_length, icmp.header_length] <;> (try split) <;> simp
      rw [hr1, bind_ok]
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
      | Ok val =>
        simp only [bind_ok]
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
              as ⟨r2, s1, hr2⟩
            cases r2 with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
              show (back s1).val.length = out.val.length
              rw [hback]; simp [List.length_setSlice!]
            | Ok val1 =>
              simp only [bind_ok]
              obtain ⟨_, _, _, _, _, _, hsent1, _, _, hs1_len, _⟩ := hr2
              have hval_eq : val1 = val := by
                rw [hr1] at hsent1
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
              step with IcmpChecksum.icmp6_seal src dst s4 as ⟨_, s5, hs5_len, _, _⟩
              show (back2 s5).val.length = out.val.length
              rw [hback2, List.length_setSlice!]; exact hlen2

end RouterProofs.Effect.Message
