import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import FictionetStack.Groups.sockets_SocketSet_end_ipv4_bootstrap

/-! # What `SocketSet.end_ipv4_bootstrap` does

It turns the row's permission off, and nothing else. What was queued under the permission keeps its check
`.Unspecified` until a later permission on the port revokes it or it leaves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- What one `end_ipv4_bootstrap` answered, and the socket set it left. -/
inductive UdpEndCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Sockets)
    (handle : sockets.UdpHandle) : core.result.Result Unit sockets.InvalidHandle → Sockets → Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Err ())) :
      UdpEndCall udp before handle (.Err ()) before
  /-- The entry has no row in the layer. -/
  | noRow {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before.udp handle slot entry)
      (missing : (rowsOf udp).row before.udp.udp.rows slot = ok none) : UdpEndCall udp before handle (.Ok ()) before
  /-- Whether or not the socket had the permission, it has none now. Its queues are as
  they were. -/
  | ended {after : Sockets} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      (selected : UdpSplitEntryAt udp before.udp handle slot entry)
      (rows : UdpSplitRowWritten udp before.udp.udp.rows after.udp.udp.rows slot row
        { row with bootstrap := .Off })
      (frame : after = { before with udp := { before.udp with
        udp := { before.udp.udp with rows := after.udp.udp.rows } } }) :
      UdpEndCall udp before handle (.Ok ()) after

/-- What the call does whatever the storage: a stale handle changes nothing, and any other
one goes to the layer's `end_bootstrap`. -/
theorem socketSet_end_ipv4_bootstrap_layer {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : Sockets} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    (sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Err ()) ∧ answer = .Err () ∧ after = before) ∨
      ∃ slot u, sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot) ∧
        Udp.end_bootstrap (memOf udp) before.udp.udp slot = ok u ∧ answer = .Ok () ∧
        after = { before with udp := { before.udp with udp := u } } := by
  unfold sockets.SocketSet.end_ipv4_bootstrap at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨given, residual, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    cases given with
    | Ok _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
    | Err _ => exact .inl ⟨named, rfl, rfl⟩
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨u, ended, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .inr ⟨slot, u, named, ended, rfl, rfl⟩

/-- The TCP table stays. -/
theorem socketSet_end_ipv4_bootstrap_tcp {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : Sockets} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    after.tcp = before.tcp := by
  rcases socketSet_end_ipv4_bootstrap_layer ran with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl

theorem socketSet_end_ipv4_bootstrap_call {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Sockets} {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    UdpEndCall udp before handle answer after := by
  rcases socketSet_end_ipv4_bootstrap_layer ran with ⟨refused, rfl, rfl⟩ | ⟨slot, u, named, ended, rfl, rfl⟩
  · exact .invalidHandle refused
  obtain ⟨_, _, readEs, _⟩ := entriesLaw before.udp.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  unfold Udp.end_bootstrap at ended
  obtain ⟨o, rowBack, readRow, mutRow⟩ := laws.1 before.udp.udp.rows slot
  rw [mutRow, Std.bind_ok] at ended
  cases o with
  | none =>
    obtain rfl := Library.ok_inj ended
    have same_ := laws.2.2.2 before.udp.udp.rows slot rowBack mutRow
    simp only [same_]
    exact .noRow selected readRow
  | some row =>
    obtain rfl := Library.ok_inj ended
    exact .ended selected (udpSplitRowWritten_of_back laws mutRow { row with bootstrap := .Off }) rfl

/-- The call returns when the layer's `end_bootstrap` does. -/
theorem socketSet_end_ipv4_bootstrap_returns (tcp : sockets.TcpMemory TM TE B G C O)
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (before : Sockets) (handle : sockets.UdpHandle)
    (named : ∃ r, sockets.udp.UdpSockets.row_of udp before.udp handle = ok r)
    (layer : ∀ slot, ∃ u, Udp.end_bootstrap (memOf udp) before.udp.udp slot = ok u) :
    ∃ r, sockets.SocketSet.end_ipv4_bootstrap tcp udp before handle = ok r := by
  obtain ⟨r, named⟩ := named
  unfold sockets.SocketSet.end_ipv4_bootstrap
  cases r with
  | Err _ =>
    simp [named, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok slot =>
    obtain ⟨u, ended⟩ := layer slot
    simp [named, core.result.Result.Insts.CoreOpsTry.branch, ended]

end StackGlue.Poll
