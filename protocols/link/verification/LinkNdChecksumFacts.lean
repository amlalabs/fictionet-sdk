import LinkWire
import CodecMeaning.ChecksumFacts

namespace LinkNdChecksumFacts

open Aeneas.Std Wire LinkWire

theorem pseudoHeader_wire (src dst : Link.Nd.Ip6) (length : Nat) :
    (Link.Nd.pseudoHeader src dst length).map Link.toWire =
      src.toList.map Link.toWire ++ dst.toList.map Link.toWire ++
        beBytes 4 length ++ [0#u8, 0#u8, 0#u8, 58#u8] := by
  simp [Link.Nd.pseudoHeader, Link.u32, List.map_map, Function.comp_def]
  decide

theorem checksum_accumulated (src dst : Link.Nd.Ip6) (data : Bytes) :
    internetChecksum (((src.toList.map Link.toWire ++ dst.toList.map Link.toWire) ++
        [0#u8, 58#u8]) ++ data ++
        (if data.length % 2 = 0 then [] else [0#u8]) ++ beBytes 4 data.length) =
      65535 - Link.Nd.onesSum
        (Link.Nd.pseudoHeader src dst data.length ++ data.map Link.ofWire) := by
  have even : (src.toList.map Link.toWire ++ dst.toList.map Link.toWire).length % 2 = 0 := by
    simp
  unfold internetChecksum
  rw [checksum_pseudo_order _ _ _ even (by simp)]
  have mapped : (data.map Link.ofWire).map Link.toWire = data := by
    rw [List.map_map]
    exact List.map_id _
  rw [Link.Nd.onesSum, List.map_append, pseudoHeader_wire, mapped]

#print axioms pseudoHeader_wire
#print axioms checksum_accumulated

def zeroChecksum (data : Bytes) : Bytes := data.take 2 ++ [0#u8, 0#u8] ++ data.drop 4

theorem zeroChecksum_length (data : Bytes) (h : 4 ≤ data.length) :
    (zeroChecksum data).length = data.length := by
  simp only [zeroChecksum, List.length_append, List.length_take, List.length_cons,
    List.length_nil, List.length_drop]
  omega

theorem checksumFor_wire (ip : Link.Nd.IpFields) (data : Bytes) :
    Link.Nd.checksumFor ip (data.map Link.ofWire) =
      65535 - Link.Nd.onesSum
        (Link.Nd.pseudoHeader ip.src ip.pseudoDestination data.length ++
          (zeroChecksum data).map Link.ofWire) := by
  simp only [Link.Nd.checksumFor, List.length_map, zeroChecksum,
    List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop]
  rfl

#print axioms zeroChecksum_length
#print axioms checksumFor_wire

end LinkNdChecksumFacts
