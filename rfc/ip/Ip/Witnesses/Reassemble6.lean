import Ip.Witnesses.Fixtures

section

namespace FictionetSpec.Ip
namespace IcmpExtRecv
/-- RFC 4884 9, negative: length attribute 18 (144 octets, more than the 140
after the header) is improperly specified. -/
theorem timeExceeded6_length_past_end :
    icmpMultipart true ([3, 0, 30, 207, 18, 0, 0, 0] ++ original6 ++ List.replicate 80 0 ++
      extensionStructure) = none := by
  decide +kernel

end IcmpExtRecv
end FictionetSpec.Ip

end
