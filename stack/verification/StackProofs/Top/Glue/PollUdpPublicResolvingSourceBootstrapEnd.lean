import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import FictionetStack.Groups.sockets_SocketSet_end_ipv4_bootstrap

/-! # What `SocketSet.end_ipv4_bootstrap` does

It turns the row's permission off and takes back a reservation made from 0.0.0.0. It
writes no queue: what was queued under the permission keeps its check `.Unspecified`
until a later permission on the port revokes it or it leaves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- The entry after the permission ends: a reservation from 0.0.0.0 is gone, any
other one stays. -/
def udpEntryEnded (entry : sockets.UdpEntry) : sockets.UdpEntry :=
  match entry.pending.source with
  | .Unspecified => { entry with pending := { entry.pending with len := core.num.Usize.MAX } }
  | _ => entry

/-- What one `end_ipv4_bootstrap` answered, and the socket set it left. -/
inductive UdpEndCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Sockets)
    (handle : sockets.UdpHandle) : core.result.Result Unit sockets.InvalidHandle → Sockets → Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Err ())) :
      UdpEndCall udp before handle (.Err ()) before
  /-- The entry has no row in the layer. -/
  | noRow {after : Sockets} {slot : Usize} {entry : sockets.UdpEntry}
      (selected : UdpSplitEntryAt udp before.udp handle slot entry)
      (missing : (rowsOf udp).row before.udp.udp.rows slot = ok none)
      (entries : UdpSplitEntryWritten udp before.udp.entries after.udp.entries slot entry (udpEntryEnded entry))
      (frame : after = { before with udp := { before.udp with entries := after.udp.entries } }) :
      UdpEndCall udp before handle (.Ok ()) after
  /-- Whether or not the socket had the permission, it has none now. Its queues are as
  they were. -/
  | ended {after : Sockets} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      (selected : UdpSplitEntryAt udp before.udp handle slot entry)
      (rows : UdpSplitRowWritten udp before.udp.udp.rows after.udp.udp.rows slot row
        { row with bootstrap := .Off })
      (entries : UdpSplitEntryWritten udp before.udp.entries after.udp.entries slot entry (udpEntryEnded entry))
      (frame : after = { before with udp := { before.udp with
        udp := { before.udp.udp with rows := after.udp.udp.rows }, entries := after.udp.entries } }) :
      UdpEndCall udp before handle (.Ok ()) after

theorem socketSet_end_ipv4_bootstrap_call {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Sockets} {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    UdpEndCall udp before handle answer after := by
  unfold sockets.SocketSet.end_ipv4_bootstrap at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨given, residual, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    cases given with
    | Ok _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
    | Err _ => exact .invalidHandle named
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw before.udp.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    obtain ⟨u, ended, ran⟩ := Library.bind_ok_inv ran
    rw [mutEs, Std.bind_ok] at ran
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
    have wrote : answer = .Ok () ∧ after = { before with udp := { before.udp with
        udp := u, entries := back (es.set_opt slot (some (udpEntryEnded entry))) } } := by
      unfold udpEntryEnded
      cases source : entry.pending.source <;>
        simp only [source, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ran ⊢ <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran) <;>
        refine ⟨rfl, ?_⟩ <;> simp only [← source]
    obtain ⟨rfl, rfl⟩ := wrote
    have entries := udpSplitEntryWritten_of_back (udp := udp) readEs keepEs at_ (udpEntryEnded entry)
    unfold Udp.end_bootstrap at ended
    obtain ⟨o, rowBack, readRow, mutRow⟩ := laws.1 before.udp.udp.rows slot
    rw [mutRow, Std.bind_ok] at ended
    cases o with
    | none =>
      obtain rfl := Library.ok_inj ended
      have same_ := laws.2.2.2 before.udp.udp.rows slot rowBack mutRow
      refine .noRow selected readRow entries ?_
      simp only [same_]
    | some row =>
      obtain rfl := Library.ok_inj ended
      exact .ended selected (udpSplitRowWritten_of_back laws mutRow { row with bootstrap := .Off }) entries rfl

/-- After the end no reservation from 0.0.0.0 is left for the socket. -/
theorem udpEntryEnded_none (entry : sockets.UdpEntry) :
    (udpEntryEnded entry).pending.source = .Unspecified →
      (udpEntryEnded entry).pending.len = core.num.Usize.MAX := by
  unfold udpEntryEnded
  cases source : entry.pending.source <;> simp [source]

end StackGlue.Poll
