import StackProofs.Acceptance.Late

/-! # A log without an ECN-Echo holds nothing back for one -/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept.Written

theorem not_held {a : Agreed} {l : TcpEntries} {now : Nat}
    (plain : l.all (fun | .received x _ => !x.seg.header.flags.ece | _ => true) = true) : ¬ EcnHeld a l now := by
  rintro ⟨i, x, m, came, ⟨⟨-, echo, -⟩, -⟩, -⟩
  simpa [echo] using List.all_eq_true.mp plain _ (List.mem_of_getElem? came)

end StackAccept.Written
