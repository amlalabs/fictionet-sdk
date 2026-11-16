import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result fictionet_engines udp

namespace UdpProofs

theorem ip_always_has_room {B : Type} (buffer : core.convert.AsRef B (Slice U8))
    (s : Udp B) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.room buffer s = ok true := by
  rfl

theorem reports_preserve_command_room {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B)
    (report : Option (Datagram B)) :
    Udp.Insts.Fictionet_enginesShapeTakesCommand.room buffer { s with report := report } =
      Udp.Insts.Fictionet_enginesShapeTakesCommand.room buffer s := by
  rfl

def discarded {B : Type} (s : Udp B) : Udp B :=
  { s with dropped := core.num.U64.saturating_add s.dropped 1#u64 }

/-- Discarding changes only the saturating counter. -/
theorem discard_total {B : Type} (s : Udp B) :
    Udp.discard s = ok (discarded s) := by
  simp [Udp.discard, discarded, lift]

theorem discard_refines {B : Type} (s : Udp B) :
    (discarded s).dropped.val = min (2^64 - 1) (s.dropped.val + 1) := by
  simp only [discarded, core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    UScalar.max, UScalarTy.numBits, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := Nat.min_le_left (2^64 - 1) (s.dropped.val + 1)
  omega

#print axioms discard_total
#print axioms discard_refines

end UdpProofs
