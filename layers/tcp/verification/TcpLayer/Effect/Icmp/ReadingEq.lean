import FictionetLayerTcp.Groups.icmp_Reading

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

/-- Reading equality compares the tag and the MTU of Packet Too Big. -/
theorem reading_eq_eq (left right : icmp.Reading) :
    icmp.Reading.Insts.CoreCmpPartialEqReading.eq left right =
      ok (match left, right with
      | .Quench, .Quench | .Hard, .Hard | .Soft, .Soft => true
      | .TooBig a, .TooBig b => decide (a = b)
      | _, _ => false) := by
  unfold icmp.Reading.Insts.CoreCmpPartialEqReading.eq
  cases left <;> cases right <;> simp [icmp.Reading.read_discriminant, lift]

end TcpEffect
