import IpLayer.Top.PutOff

/-! # What `PutOff` tells apart

From any IP, a wait for one hop until 5: it is there at 4, not at 5, and not for another hop. The wrong
law that `unblocked` keeps a wait is refused by it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerTop.PutOffWitness

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (to_ : fictionet_core.addresses.Address)

/-- `ip` told to wait for `to_` until 5. -/
def untilFive : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { ip with retry := some (to_, .At 5#u64) }

theorem at_four : PutOff (untilFive ip to_) 4#u64 (addrOf to_) :=
  ⟨to_, _, rfl, rfl, fun _ same => by cases same; decide⟩

theorem not_at_five (hop : List UInt8) : ¬ PutOff (untilFive ip to_) 5#u64 hop := by
  rintro ⟨_, _, waits, -, before⟩
  cases waits
  exact absurd (before _ rfl) (by decide)

theorem no_other_hop {hop : List UInt8} (other : hop ≠ addrOf to_) (t : U64) : ¬ PutOff (untilFive ip to_) t hop := by
  rintro ⟨_, _, waits, same, -⟩
  cases waits
  exact other same.symm

include ip to_ in
/-- Wrong: that `unblocked` keeps a wait. -/
theorem unblocked_keeps_refused :
    ¬ ∀ (before after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (t : U64) (hop : List UInt8),
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked mem before = ok after →
      PutOff before t hop → PutOff after t hop := fun wrong =>
  have run := IpEffect.ip_unblocked_effect mem (untilFive ip to_)
  (unblocked_not_put_off run).1 (wrong _ _ _ _ run (at_four ip to_))

end IpLayerTop.PutOffWitness
