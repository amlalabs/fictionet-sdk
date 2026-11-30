import Mptcp.Facts.Core
import Mptcp.Spec.colRules
import TcpProtoSpec

section

namespace MptcpSpec
/- RFC 9293 §3.8.3, verbatim:

   However, the values of R1 and R2 may be different for SYN and data
   segments.  In particular, R2 for a SYN segment MUST be set large
   enough to provide retransmission of the segment for at least 3
   minutes (MUST-23).  The application can close the connection (i.e.,
   give up on the open attempt) sooner, of course.
-/
/-- The SYN floor is above the floor for other segments. -/
theorem r2MinMs_le_r2SynMinMs : r2MinMs ≤ r2SynMinMs := by decide

namespace Examples
theorem allKeys_nodup (N : Nat) (hN : N ≤ 2 ^ 64) :
    ((List.range N).map UInt64.ofNat).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb hab
  have ha' : a < 2 ^ 64 := Nat.lt_of_lt_of_le (List.mem_range.mp ha) hN
  have hb' : b < 2 ^ 64 := Nat.lt_of_lt_of_le (List.mem_range.mp hb) hN
  have := congrArg UInt64.toNat hab
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this

end Examples
end MptcpSpec

end
