import RfcFormIpHost.State

/-! # A cut ICMPv4 error has the ends of the whole one -/

open FictionetSpec.Ip FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace StackEffect

/-- A cut error has the source and destination of the whole one. -/
theorem ends_of_cut {limit : Nat} {orig : List UInt8} {full out : Ipv4Datagram}
    (cut : out = full ∨ QuoteCut limit orig full out) :
    out.header.src = full.header.src ∧ out.header.dst = full.header.dst := by
  rcases cut with rfl | ⟨_, _, _, header⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨congrArg (·.src) header, congrArg (·.dst) header⟩

end StackEffect
