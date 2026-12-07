import DnsEngine.Effect.Responder.Write.Flags

/-! # The flag word of an error reply

`flagWord q r` is the flag word `responder::write::Server::flags` builds with
AA and TC clear (`flagsVal_plain`): QR, the query's OPCODE, RD and CD, and the
RCODE's low four bits. `flag_*` read each header field out of it as the spec
reads a header (RFC 1035 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderError

/-- The flag word `flags` builds with AA and TC clear: QR, the query's OPCODE,
RD and CD, and the RCODE's low four bits. -/
def flagWord (q r : Nat) : Nat :=
  (((32768 ||| (q &&& 30720)) ||| (q &&& 256)) ||| (q &&& 16)) ||| (r &&& 15)

private theorem low16 (x : Nat) : x % 16 &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod (x % 16) 4
  simpa using this

private theorem low2 (x : Nat) : x % 2 &&& 1 = x % 2 := by
  simp

private theorem low8 (x : Nat) : x % 8 &&& 1 = x % 2 := by
  simp

theorem flag_qr (q r : Nat) : flagWord q r / 2 ^ 15 % 2 ^ 1 = 1 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_opcode (q r : Nat) : flagWord q r / 2 ^ 11 % 2 ^ 4 = q / 2 ^ 11 % 2 ^ 4 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

theorem flag_aa (q r : Nat) : flagWord q r / 2 ^ 10 % 2 ^ 1 = 0 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_tc (q r : Nat) : flagWord q r / 2 ^ 9 % 2 ^ 1 = 0 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_rd (q r : Nat) : flagWord q r / 2 ^ 8 % 2 ^ 1 = q / 2 ^ 8 % 2 ^ 1 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2]

theorem flag_ra (q r : Nat) : flagWord q r / 2 ^ 7 % 2 ^ 1 = 0 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_z (q r : Nat) : flagWord q r / 2 ^ 4 % 2 ^ 3 = q / 2 ^ 4 % 2 ^ 1 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2, low8]

theorem flag_rcode (q r : Nat) : flagWord q r % 2 ^ 4 = r % 2 ^ 4 := by
  unfold flagWord
  simp only [Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

/-- `flags` with AA and TC clear (`DnsEffect.Responder.Write.flagsVal`) is
`flagWord`. -/
theorem flagsVal_plain (q r : Nat) : DnsEffect.Responder.Write.flagsVal q false false r = flagWord q r := by
  simp [DnsEffect.Responder.Write.flagsVal, flagWord]

theorem flagWord_lt (q r : Nat) : flagWord q r < 2 ^ 16 := by
  unfold flagWord
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by norm_num)
    (Nat.and_lt_two_pow _ (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num)))
    (Nat.and_lt_two_pow _ (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num))

/-- The flag word `flags` builds with AA clear and TC set. -/
def flagWordTc (q r : Nat) : Nat :=
  ((((32768 ||| (q &&& 30720)) ||| (q &&& 256)) ||| (q &&& 16)) ||| 512) ||| (r &&& 15)

theorem flagTc_qr (q r : Nat) : flagWordTc q r / 2 ^ 15 % 2 ^ 1 = 1 := by
  unfold flagWordTc
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagTc_opcode (q r : Nat) : flagWordTc q r / 2 ^ 11 % 2 ^ 4 = q / 2 ^ 11 % 2 ^ 4 := by
  unfold flagWordTc
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

theorem flagTc_aa (q r : Nat) : flagWordTc q r / 2 ^ 10 % 2 ^ 1 = 0 := by
  unfold flagWordTc
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagTc_tc (q r : Nat) : flagWordTc q r / 2 ^ 9 % 2 ^ 1 = 1 := by
  unfold flagWordTc
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagTc_rd (q r : Nat) : flagWordTc q r / 2 ^ 8 % 2 ^ 1 = q / 2 ^ 8 % 2 ^ 1 := by
  unfold flagWordTc
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2]

theorem flagTc_ra (q r : Nat) : flagWordTc q r / 2 ^ 7 % 2 ^ 1 = 0 := by
  unfold flagWordTc
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagTc_z (q r : Nat) : flagWordTc q r / 2 ^ 4 % 2 ^ 3 = q / 2 ^ 4 % 2 ^ 1 := by
  unfold flagWordTc
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2, low8]

theorem flagTc_rcode (q r : Nat) : flagWordTc q r % 2 ^ 4 = r % 2 ^ 4 := by
  unfold flagWordTc
  simp only [Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

/-- `flags` with AA clear and TC set (`DnsEffect.Responder.Write.flagsVal`) is
`flagWordTc`. -/
theorem flagsVal_tc (q r : Nat) : DnsEffect.Responder.Write.flagsVal q false true r = flagWordTc q r := by
  simp [DnsEffect.Responder.Write.flagsVal, flagWordTc]

theorem flagWordTc_lt (q r : Nat) : flagWordTc q r < 2 ^ 16 := by
  unfold flagWordTc
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (by norm_num) (Nat.and_lt_two_pow _ (by norm_num)))
    (Nat.and_lt_two_pow _ (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num)))
    (by norm_num)) (Nat.and_lt_two_pow _ (by norm_num))

end DnsResponderError
