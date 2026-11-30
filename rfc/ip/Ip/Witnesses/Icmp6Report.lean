import Ip.Witnesses.Fixtures

section

namespace FictionetSpec.Ip
namespace IcmpExtRecv
/-- RFC 4443 2.4 (d): the upper-layer protocol taken from the invoking packet
is UDP. -/
theorem timeExceeded6_protocol : invokingProtocol (timeExceeded6.drop 8) = some 17 := by
  decide +kernel

/-- RFC 4884 5.4, 7, 9 for ICMPv6. -/
theorem timeExceeded6_multipart :
    icmpMultipart true timeExceeded6 =
      some ⟨original6 ++ List.replicate 80 0, some extensionStructure⟩ := by
  decide +kernel

end IcmpExtRecv
end FictionetSpec.Ip

end
