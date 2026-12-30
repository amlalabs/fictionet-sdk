import IpLayer.Lemmas.FrontFittingLoop
import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Top.Form.InsideMove
import RfcFormIpHost

/-! # Where the octets of a message go

`aimOf` is the address they name, in either family. The ICMPv6 error about a datagram handed back names the address that sent it. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerOwedSource
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The destination that the octets of a message name. -/
def aimOf (octets : List UInt8) : List UInt8 := (frameKey ⟨[], octets, 0⟩).destination

variable {c₀ : Config} {st st' : IpEvolvedState} {t now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
  {taken : TakenAddress} {f : StackBoundary.Frame}

theorem aimOf_four {octets : List UInt8} (version : byteAt octets 0 / 16 = 4) : aimOf octets = destination4 octets := by
  unfold aimOf frameKey
  rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
  rfl

/-- The ICMPv6 error about a datagram handed back goes to its source. -/
theorem aimOf_returned6 {owe} (step : IpNativeRoutedStep c₀ st (.inHost t (.handBack6 now p link why owe) taken) st')
    (made : f ∈ owe.toList) : aimOf f.bytes = source6 p := by
  obtain rfl := Option.mem_toList.mp made
  obtain ⟨_, _, move, rfl⟩ := step.inside
  obtain ⟨⟨_, _, _, _, report, -, -, ⟨-, -, -, -, sent⟩, same⟩ | ⟨none_, -⟩, -⟩ := move.step
  · cases report with
    | none => exact same.elim
    | some report =>
      obtain ⟨-, whole, -, -, -, -, ⟨_, _, encodes, -⟩, to_, -⟩ := sent
      have long := Witness.encodes6_len encodes
      unfold aimOf frameKey
      rw [same.1, ite_eq_left (by simpa using And.intro long (encodes6_version encodes))]
      exact (IpLayerV6.destination6_eq _ long).trans ((congrArg _ to_).trans (IpLayerV6.source6_eq p whole).symm)
  · cases none_

end IpLayerTop
