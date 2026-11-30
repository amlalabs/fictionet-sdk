import Mptcp.Witnesses.Fixtures
import TcpProtoSpec
import WirePrelude

section

namespace MptcpSpec
namespace Sha256
end Sha256
namespace Examples
example : decode ⟨false, true, false⟩
    [30, 18, 0x20, 0x1c, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 1, 0, 11] =
    .ok (.dss ⟨none, some finMappingCoreEx, true⟩) := by rfl

-- RFC 6824 section 3.1 Figure 4: the SYN carries one key in v0;
-- RFC 8684 section 3.1 Figure 4: the v1 SYN carries no key.
example : decode ⟨true, false, false⟩
    [30, 12, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] =
    .ok (.capable (.synV0 ⟨false, 1⟩ 1)) := by rfl

example : decode ⟨true, false, false⟩ [30, 4, 1, 1] =
    .ok (.capable (.synV1 1 noChecksumCoreEx)) := by rfl

-- Rejected inputs: wrong kind, truncated option, no crypto proposal,
-- unsupported extensibility, JOIN on the wrong handshake leg, and
-- checksum corruption. These exercise the real decoder and checksum.
example : decode ⟨true, false, false⟩ [29, 4, 1, 1] = .error .notMptcpKind := by rfl
example : decode ⟨true, false, false⟩ [30, 5, 1, 1] = .error .lengthFieldMismatch := by rfl
example : decode ⟨true, false, false⟩ [30, 4, 1, 0] = .error .capableNoCrypto := by rfl
example : decode ⟨true, false, false⟩ [30, 4, 1, 0x41] =
    .error (.capableExtensibility 1) := by rfl
example : decode ⟨false, true, false⟩
    [30, 12, 0x10, 0, 0, 0, 0, 2, 0, 0, 0, 3] = .error .joinBadLength := by rfl
example : dssChecksumValid 0 1 1 [0x12] (dssChecksum 0 1 1 [0x12]) := by decide
example : ¬ dssChecksumValid 0 1 1 [0x13] (dssChecksum 0 1 1 [0x12]) := by decide

end Examples
namespace Examples

-- RFC 8684 §3.1 Figure 4: the v1 SYN with H alone keeps every sender rule.
example : Encodes ⟨true, false, false⟩ (.capable (.synV1 1 ⟨false, false, 1⟩)) [30, 4, 1, 1] := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp [senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  · simp [senderValueOk, capableSenderOk]

-- §3.3: a DSS with a reserved flag bit set is read, but no sender writes it.
example : decode ⟨false, true, false⟩ [30, 4, 0x20, 0x20] = .ok (.dss {}) := by rfl
example : ¬ Encodes ⟨false, true, false⟩ (.dss {}) [30, 4, 0x20, 0x20] := by
  rintro ⟨_, hr, _, _⟩
  simp [senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst] at hr

-- §3.3.3: DATA_FIN without a mapping is read, but no sender writes it.
example : decode ⟨false, true, false⟩ [30, 4, 0x20, 0x10] = .ok (.dss { dataFin := true }) := by
  rfl
example : ¬ Encodes ⟨false, true, false⟩ (.dss { dataFin := true }) [30, 4, 0x20, 0x10] := by
  rintro ⟨_, _, hv, _⟩
  simp [senderValueOk] at hv

end Examples
end MptcpSpec

end

section

namespace MptcpSpec
namespace Examples
example (keyA keyB : UInt64) (nonceA nonceB : UInt32) :
    joinSynAckHmac keyB keyA nonceB nonceA =
      u64 ((hmacSha256 (be64 keyB ++ be64 keyA)
        (be32 nonceB ++ be32 nonceA)).take 8) := by rfl

example (keyA keyB : UInt64) (nonceA nonceB : UInt32) :
    joinAckHmac keyA keyB nonceA nonceB =
      (hmacSha256 (be64 keyA ++ be64 keyB)
        (be32 nonceA ++ be32 nonceB)).take 20 := by rfl

end Examples
end MptcpSpec

end
