import StackProofs.Top.Glue.PollPublicUdpSplitSendPublic
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # The split calls on owned and on borrowed memory

The storage laws hold of both, and storage written back as it was is the same storage.
So a refused `send_room` gives back the very table it was given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Writing back the entry that is there changes nothing. -/
theorem udpList_set_opt_same {α : Type} (l : List α) (i : Nat) : l.set_opt i l[i]? = l := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih => cases i <;> simp_all

end StackGlue.Poll
