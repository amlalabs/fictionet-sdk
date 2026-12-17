import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseLayer
import StackProofs.Top.Glue.PollUdpRetainedMixedProvenance

/-! # Public UDP close over retained accepted sends

Close sends nothing and drops nothing: the accepted sends and their order are
the same list before and after. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The accepted sends of every row are the same list after a close, at the
same places, with the same model state. -/
theorem UdpCloseOutcome.keeps_retained_accepted
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row)
    {cNow : Cfg} {q : Udp.Host.RunWithResolution} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (accepted : RetainedTableAccepted (udpMemOf udp) cNow q n before.udp tagged) :
    RetainedTableAccepted (udpMemOf udp) cNow q n after.udp tagged := by
  intro j sock inside read
  obtain ⟨old, prior, tx, _⟩ := closed.transmit_before read
  rw [tx]
  exact accepted j old inside prior

/-- Every return of `UdpSockets.close`, over the accepted sends it keeps. -/
theorem udpSockets_close_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {capacity : Usize} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (table : UdpSocketOccupiedTable udp us capacity) (hNz : h.tag ≠ 0#u64)
    (hClose : sockets.udp_calls.UdpSockets.close udp us h = ok (res, us')) :
    UdpSocketOccupiedTable udp us' capacity ∧
    (∀ (cNow : Cfg) (q : Udp.Host.RunWithResolution) (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)),
      RetainedTableAccepted (udpMemOf udp) cNow q n us.udp tagged →
      RetainedTableAccepted (udpMemOf udp) cNow q n us'.udp tagged) ∧
    match res with
    | .Err _ => us' = us
    | .Ok _ => ∃ slot entries entry row, UdpCloseOutcome udp us us' h slot entries entry row := by
  obtain ⟨after, outcome⟩ := udpSockets_close_outcome udpRows entriesLaw table hNz hClose
  refine ⟨after, ?_⟩
  cases res with
  | Err _ =>
      obtain ⟨_, rfl⟩ := outcome
      exact ⟨fun _ _ _ _ accepted => accepted, rfl⟩
  | Ok _ =>
      obtain ⟨slot, entries, entry, row, closed⟩ := outcome
      exact ⟨fun _ _ _ _ accepted => closed.keeps_retained_accepted accepted, slot, entries, entry, row, closed⟩

/-- Every return of `SocketSet.remove_udp`. It is the close above on the UDP
sockets, and nothing else in the set is written. -/
theorem socketSet_remove_udp_retained_outcome
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss ss' : Socks} {capacity : Usize} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (table : UdpSocketOccupiedTable udp ss.udp capacity) (hNz : h.tag ≠ 0#u64)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss h = ok (res, ss')) :
    ss' = { ss with udp := ss'.udp } ∧ UdpSocketOccupiedTable udp ss'.udp capacity ∧
    (∀ (cNow : Cfg) (q : Udp.Host.RunWithResolution) (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)),
      RetainedTableAccepted (udpMemOf udp) cNow q n ss.udp.udp tagged →
      RetainedTableAccepted (udpMemOf udp) cNow q n ss'.udp.udp tagged) ∧
    match res with
    | .Err _ => ss' = ss
    | .Ok _ => ∃ slot entries entry row, UdpCloseOutcome udp ss.udp ss'.udp h slot entries entry row := by
  unfold sockets.SocketSet.remove_udp at hRem
  obtain ⟨⟨answer, us'⟩, hClose, hRem⟩ := Library.bind_ok_inv hRem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRem)
  obtain ⟨after, accepted, outcome⟩ := udpSockets_close_retained_outcome udpRows entriesLaw table hNz hClose
  refine ⟨rfl, after, accepted, ?_⟩
  cases answer with
  | Err _ =>
      change us' = ss.udp at outcome
      subst outcome
      rfl
  | Ok _ => exact outcome

#print axioms UdpCloseOutcome.keeps_retained_accepted
#print axioms udpSockets_close_retained_outcome
#print axioms socketSet_remove_udp_retained_outcome

end StackGlue.Poll
