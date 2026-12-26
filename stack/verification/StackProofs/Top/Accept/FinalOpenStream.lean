import StackProofs.Top.Accept.HeldBack

/-! # OPEN: what the first text of an answered dial rests on, in a stack at rest

NOT PROVED. `lost_text` reads this lemma; nothing else is in this file.

* `text_fits`: over IPv4 TCP loses no segment of text for its size. Such a segment is no longer than the device takes, and
  fits the limit that IP's refusal names, unless that is below 68 (`TcpRel.lost_size`). IP refuses only what is longer than the
  path, whose MTU is the device's or at least 552; but no Top fact of IP says so of the limit that it names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {d : Dial}

theorem text_fits (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) {a : Std.Array U8 4#usize}
    (four : d.remote.address = .V4 a) {tx : Tx} (text : tx.seg.data ≠ []) (held : HeldNow s r d tx) :
    ∀ e ∈ project r.tcpLog, HeldBack (tcpNameId d.nm) d.toFlow.pair tx e → ¬ TooLarge d.toFlow.pair tx e := sorry

end StackAccept.FinalOpen
