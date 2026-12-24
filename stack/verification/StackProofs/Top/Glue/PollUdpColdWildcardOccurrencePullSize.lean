import StackProofs.Top.Glue.PollUdpFamilyLimit
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPullTrace

/-! # The native size check behind a wildcard a pull refuses as too long

The pull that comes to its row reads the wildcard's own entry, first on the row,
and tests it at the limits the host has then. The report names the row and the
destination. It carries neither number. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- In the state `u` the pull reads, the first entry of its row is the wildcard `occ`,
and it fails native `fits_family` at the limits of `u`. -/
structure ColdWildcardPullSizeRefused (mem : memory.Memory UM U P Rows Addr) (u : UdpState)
    (occ : ColdWildcardOccurrence) : Prop where
  entry : ∃ sock m rest met pay check,
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows occ.slot = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    (check = .Unchecked ∨ check = .Held) ∧ ColdWildcardEntryMatch occ check pay.val m ∧
    fits_family m.remote m.len u.size4_max u.size6_max = ok false
  /-- The same in numbers. `8 + length` is the UDP length on the wire. -/
  tooLong : udpFamilyLength occ.remote < 8 + occ.payload.length ∨
    (udpFamilyLimit (u.size4_max, u.size6_max) occ.remote).val < 8 + occ.payload.length

theorem ColdWildcardHeadDropped.size_refused {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {u u' : UdpState} {n : Usize} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    (unfit : ∀ len : Usize, len.val = occ.payload.length →
      fits_family occ.remote len u.size4_max u.size6_max = ok false)
    (dropped : ColdWildcardHeadDropped mem c u u' n occ.slot fun pay m =>
      ∃ check, phase.queuedCheck = some check ∧ ColdWildcardEntryMatch occ check pay m) :
    ColdWildcardPullSizeRefused mem u occ := by
  obtain ⟨sock, _, m, rest, _, met, _, pay, read, _, view, _, ⟨check, queued, match_⟩, _⟩ := dropped.row
  have failed := unfit m.len match_.lenEq
  refine ⟨⟨sock, m, rest, met, pay, check, read, view, ColdWildcardPhase.queuedCheck_cases queued, match_,
    by rw [match_.remoteEq]; exact failed⟩, ?_⟩
  have numbers := (fits_family_false_iff occ.remote m.len (u.size4_max, u.size6_max)).mp failed
  rwa [match_.lenEq] at numbers

/-- A pull that refuses a queued wildcard, whatever the lookups are, answers with its
row and destination after this check. -/
theorem ColdWildcardResolvingPullMove.size_refused {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg}
    {n : Usize} {a b : ColdWildcardManyAt UM U P Rows Addr} {lookups lookups' : ColdWildcardLookups}
    {answer : layer.Pulled Ab} {occ : ColdWildcardOccurrence}
    (move : ColdWildcardResolvingPullMove mem cfg n a lookups answer b lookups' (.queued occ)) :
    answer = .Up (.Unsent occ.slot .DoesNotFit occ.remote) ∧ ColdWildcardPullSizeRefused mem a.u occ := by
  cases move with
  | wildcardRefused _ _ _ _ told _ _ _ _ unfit dropped => exact ⟨told, dropped.size_refused unfit⟩

#print axioms ColdWildcardHeadDropped.size_refused
#print axioms ColdWildcardResolvingPullMove.size_refused

end StackGlue.Poll
