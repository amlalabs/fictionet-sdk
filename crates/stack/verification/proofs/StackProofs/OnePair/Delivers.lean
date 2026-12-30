import StackProofs.OnePair.Hosts
import StackProofs.OnePair.Shown

/-! # One connection between two hosts

`pairDelivers`: the stack that runs meets the text of `StackProofs.Acceptance.OnePair`. The calls of each program are on record
(`hosts_on_record`), and with every such record what one program reads is the start of what the other wrote
(`reads_what_was_written`). -/

set_option autoImplicit false

namespace StackAccept.OnePair

/-- **What one program reads on its connection is the start of what the other wrote on its own.** -/
theorem pairDelivers : PairDelivers :=
  ⟨_, fun _ ran => ⟨fun e => (hosts_on_record ran e).imp fun _ => And.left, fun _ on _ has joined => reads_what_was_written on has joined⟩⟩

end StackAccept.OnePair
