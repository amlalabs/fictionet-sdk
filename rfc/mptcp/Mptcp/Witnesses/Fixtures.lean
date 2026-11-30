import Mptcp.Facts.colRules
import TcpProtoSpec
import WirePrelude

section

namespace MptcpSpec
namespace Sha256
end Sha256
namespace Examples

def noChecksumCoreEx : FlagsV1 := ⟨false, false, 1⟩

-- RFC 8684 section 3.3.3: DSN 80, length 11 with DATA_FIN. Figure 9
-- carries a full DSN and no checksum here. The resulting DATA_FIN and Data
-- ACK numbers are `dataFinDsn` and `dataFinAck` in MptcpProtocolRules.
def finMappingCoreEx : Mapping := ⟨.long 80, 1, 11, none⟩

end Examples
namespace Examples
end Examples
end MptcpSpec

end

section

namespace MptcpSpec
namespace Examples

def noChecksumcolRulesEx : FlagsV1 := ⟨false, false, 1⟩
def withChecksum : FlagsV1 := ⟨true, false, 1⟩
def policycolRulesEx : HostPolicy := ⟨[1], fun _ => 1, true, true⟩

def finMappingcolRulesEx : Mapping := ⟨.long 80, 1, 11, none⟩

end Examples
end MptcpSpec

end
