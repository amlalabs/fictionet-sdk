import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect

/-! # What `Udp.pull` leaves with any number of queued cold wildcards

A drop takes the first native entry of one row (`ColdWildcardHeadDropped`). The
wildcards behind it on that row move up one place and have their source checked
again; every other wildcard stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wildcard with a source chosen by an earlier `prepare` forgotten: a pull
may choose another row. Any other wildcard is unchanged. -/
def ColdWildcardTracked.settled (t : ColdWildcardTracked) : ColdWildcardTracked :=
  { t with phase := match t.phase with | .prepared _ => .syncedHeld | phase => phase }

/-- The wildcard after the head of row `i` is dropped and the row's sources are
checked at `c`. -/
def ColdWildcardTracked.afterHead (c : Cfg) (i : Usize) (t : ColdWildcardTracked) : ColdWildcardTracked :=
  if t.occ.slot = i then ⟨t.occ, t.pos - 1, t.occ.recheckedPhase c⟩ else t

section ColdWildcardManyPullOutcome

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMq (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `u'` is `u` without the first entry of row `i`, which satisfies `head`. The
later entries keep their order, octets and fields, with their source checked
again at `c`. Other rows keep all but their deferral mark. -/
structure ColdWildcardHeadDropped (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (u u' : UdpState)
    (n i : Usize) (head : List U8 → Meta → Prop) : Prop where
  frame : UdpPullFrame u u'
  inside : i.val < n.val
  other : ∀ j, j.val < n.val → j ≠ i → UdpRowKept mem u.rows u'.rows j
  row : ∃ sock sock' m rest rest' met met', ∃ pay : Slice U8,
    (uRowsMq mem).row u.rows i = ok (some sock) ∧
    (uRowsMq mem).row u'.rows i = ok (some sock') ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx rest' met' pay ∧
    head pay.val m ∧
    List.Forall₂ (StrictRechecked c.s4 c.s6 c.addrs) rest rest' ∧
    rest'.map (octetsOf pay.val) = rest.map (octetsOf pay.val) ∧
    SameSocket sock' sock ∧ sock'.rx = sock.rx ∧ sock'.wait_v6 = .None

end ColdWildcardManyPullOutcome

end StackGlue.Poll
