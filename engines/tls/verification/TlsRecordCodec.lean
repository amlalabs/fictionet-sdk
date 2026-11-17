import TlsProtoSpec

namespace TlsEngine

/-- RFC 8446 section 5: the common outer record header is five octets.
The ciphertext ceiling is checked before touching the body. The active
plaintext limit remains a state-dependent check in the record receiver. -/
def decodeRecord : Tls.Bytes → Except UInt8 Tls.TLSPlaintext
  | kind :: vh :: vl :: lh :: ll :: body =>
    let length := lh.toNat * 256 + ll.toNat
    if length > 16640 then .error 22
    else if body.length = length then
      .ok ⟨kind, UInt16.ofNat (vh.toNat * 256 + vl.toNat), body⟩
    else .error 50
  | _ => .error 50

theorem word_bound (hi lo : UInt8) : hi.toNat * 256 + lo.toNat < 65536 := by
  have hb : hi.toNat < 256 := UInt8.toNat_lt_size hi
  have lb : lo.toNat < 256 := UInt8.toNat_lt_size lo
  omega

theorem word_bytes (hi lo : UInt8) :
    Tls.be 2 (hi.toNat * 256 + lo.toNat) = [hi, lo] := by
  have hb : hi.toNat < 256 := UInt8.toNat_lt_size hi
  have lb : lo.toNat < 256 := UInt8.toNat_lt_size lo
  have div : (hi.toNat * 256 + lo.toNat) / 256 = hi.toNat := by omega
  have mod : (hi.toNat * 256 + lo.toNat) % 256 = lo.toNat := by omega
  simp [Tls.be, List.range_succ, div, mod, Nat.mod_eq_of_lt hb, UInt8.ofNat_toNat]

theorem word_version (hi lo : UInt8) :
    Tls.u16 (UInt16.ofNat (hi.toNat * 256 + lo.toNat)) = [hi, lo] := by
  unfold Tls.u16
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (word_bound hi lo)]
  exact word_bytes hi lo

/-- A successful decode has exactly the protocol grammar's bytes; no
supplied decoder can substitute a different record. -/
theorem decodeRecord_sound {bytes : Tls.Bytes} {record : Tls.TLSPlaintext}
    (decoded : decodeRecord bytes = .ok record) :
    Tls.tlsPlaintextG.Parses bytes record ∧ record.fragment.length ≤ 16640 := by
  unfold decodeRecord at decoded
  split at decoded
  · rename_i kind vh vl lh ll body
    dsimp only at decoded
    split at decoded
    · contradiction
    · rename_i limit
      split at decoded
      · rename_i length
        cases decoded
        constructor
        · constructor
          · dsimp [Tls.tlsPlaintextG]
            omega
          · dsimp [Tls.tlsPlaintextG]
            rw [word_version, length, word_bytes]
            rfl
        · dsimp
          omega
      · contradiction
  · contradiction

theorem decodeRecord_overflow (kind vh vl lh ll : UInt8) (body : Tls.Bytes)
    (large : 16640 < lh.toNat * 256 + ll.toNat) :
    decodeRecord (kind :: vh :: vl :: lh :: ll :: body) = .error 22 := by
  simp [decodeRecord, large]

/-- Alert framing is exact too: an authenticated two-byte alert cannot be
reinterpreted by a supplied decoder as a different closure or failure. -/
def decodeAlert : Tls.Bytes → Option Tls.AlertMsg
  | [level, description] => some ⟨level, description⟩
  | _ => none

theorem decodeAlert_exact {bytes : Tls.Bytes} {alert : Tls.AlertMsg}
    (decoded : decodeAlert bytes = some alert) : bytes = [alert.level, alert.description] := by
  unfold decodeAlert at decoded
  split at decoded
  · cases decoded; rfl
  · contradiction

#print axioms decodeAlert_exact
#print axioms decodeRecord_sound

end TlsEngine
