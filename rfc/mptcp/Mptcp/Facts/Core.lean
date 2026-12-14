import Mptcp.Spec.Core
import Mptcp.Spec.Core.Crypto
import WirePrelude

section

namespace MptcpSpec
namespace Sha256
end Sha256
/- RFC 8684 §3.4.2, verbatim:

                        1                   2                   3
    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
   +---------------+---------------+-------+-------+---------------+
   |     Kind      |Length = 3 + n |Subtype|(resvd)|   Address ID  | ...
   +---------------+---------------+-------+-------+---------------+
                              (followed by n-1 Address IDs, if required)
-/
/-- RFC 8684 section 3.4.2: every admitted identifier list has an encoding
within the TCP option limit, with no identifier silently discarded. -/
theorem removeAddr_encodes (ctx : SegFlags) (ids : Bytes) (nonempty : ids ≠ [])
    (fits : ids.length ≤ 37) :
    Encodes ctx (.removeAddr ids) ([30, UInt8.ofNat (ids.length + 3), 0x40] ++ ids) := by
  have hspace : ¬ 40 < ids.length + 3 := by omega
  have hone : 1 ≤ ids.length := by cases ids <;> simp_all
  simp [Encodes, decode, hspace, hone, Nat.add_comm, Nat.add_left_comm,
    mptcpKind, stCapable, stJoin, stDss, stAddAddr, stRemoveAddr,
    senderReservedZero, stTcpRst, senderValueOk, senderSegmentOk]
  omega

namespace Examples
end Examples

/-! ## An option fits the option area -/

/- RFC 9293 §3.1, verbatim:

     The number of 32-bit words in the TCP header.  This indicates where
     the data begins.  The TCP header (even one including options) is an
     integer multiple of 32 bits long.

   Options:  [TCP Option]; size(Options) == (DOffset-5)*32; present only
     when DOffset > 5.  Note that this size expression also includes any
     padding trailing the actual options present.
-/
/-- An accepted option fits the TCP option area: at most 40 octets
(RFC 9293 §3.1, `DecodeError.optionTooLong`). -/
theorem decode_length {ctx : SegFlags} {b : Bytes} {m : MptcpOption}
    (h : decode ctx b = .ok m) : b.length ≤ 40 := by
  unfold decode at h
  split at h
  next k len b2 rest =>
    by_cases h1 : k.toNat ≠ mptcpKind
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
    by_cases h2 : len.toNat ≠ (k :: len :: b2 :: rest).length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
    by_cases h3 : (k :: len :: b2 :: rest).length > 40
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at h; cases h
    omega
  next => cases h

namespace Examples
end Examples
end MptcpSpec

end
