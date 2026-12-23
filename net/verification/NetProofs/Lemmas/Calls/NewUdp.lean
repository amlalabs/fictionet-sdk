import NetProofs.Lemmas.Calls.Base
import NetProofs.Lemmas.Calls.InterfaceCore
import StackProofs.Effect.AddUdp
import StackProofs.Effect.SocketSetUdp
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # A new UDP row

`Net::bind_udp` starts with `new_udp`: it tells the sockets the interface's
addresses, adds a row and reads the options the row starts with. A new row's
options are always read, and the row takes them back, so the call is never
refused for them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- A handle finds the row of its number when the entry there has its tag. -/
theorem udp_row_found {p : PublicProfile} {table : p.UdpTable} {h : sockets.UdpHandle} {entries} {e : sockets.UdpEntry}
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries)
    (here : entries[UScalar.cast .Usize h.row]? = some e) (tag : e.tag = h.tag) :
    sockets.udp.UdpSockets.row_of p.udp table h = ok (.Ok (UScalar.cast .Usize h.row)) := by
  have same_row : (UScalar.cast .Usize h.row : Usize).val = h.row.val := U32.cast_Usize_val_eq _
  rw [slice_getElem?_eq_val, same_row] at here
  obtain ⟨_, read', stale | ⟨slot, _, found, same, _⟩⟩ := udpSockets_lookup p.storage.udpEntries table h
  · cases Library.ok_inj (read'.symm.trans read)
    exact absurd tag (stale.2 _ here)
  · rw [found, UScalar.eq_of_val_eq (same.trans same_row.symm)]

/-- A new row's options are always read, and set no hop limit. -/
theorem new_udp_options_read {p : PublicProfile} {ss next : p.Sockets} {h : sockets.UdpHandle} {answer}
    (added : sockets.SocketSet.add_udp p.tcp p.udp ss = ok (.Ok h, next))
    (read : sockets.udp_calls.UdpSockets.options p.udp next.udp h = ok answer) :
    ∃ options, answer = .Ok options ∧ options.hop_limit = none := by
  obtain ⟨final, generation, row⟩ := add_udp_new p.storage.udpEntries added
  cases udp_options_of_run read with
  | stale refused => cases Library.ok_inj (refused.symm.trans (udp_row_found row.left row.now rfl))
  | read slot es entry selected esRead here =>
    cases Library.ok_inj (selected.symm.trans (udp_row_found row.left row.now rfl))
    cases Library.ok_inj (esRead.symm.trans row.left)
    cases ((slice_getElem?_eq_val _ _).trans here).symm.trans row.now
    exact ⟨_, rfl, by simp [sockets.UdpEntry.EMPTY]⟩

/-- The new row takes back the options read from it. -/
theorem new_udp_options_taken {p : PublicProfile} {ss next : p.Sockets} {h : sockets.UdpHandle}
    {options : sockets.udp.UdpOptions} {answer : core.result.Result Unit sockets.udp.UdpOptionsError} {kept : p.UdpTable}
    (added : sockets.SocketSet.add_udp p.tcp p.udp ss = ok (.Ok h, next))
    (read : sockets.udp_calls.UdpSockets.options p.udp next.udp h = ok (.Ok options))
    (changed : sockets.udp_calls.UdpSockets.set_options p.udp next.udp h options = ok (answer, kept)) :
    answer = .Ok () := by
  obtain ⟨_, _, row⟩ := add_udp_new p.storage.udpEntries added
  obtain ⟨_, same, hop⟩ := new_udp_options_read added read
  cases same
  cases (udp_set_options_of_run p.storage.udpEntries changed).1 with
  | stale refused => cases Library.ok_inj (refused.symm.trans (udp_row_found row.left row.now rfl))
  | zeroHop _ _ zero => rw [hop] at zero; cases zero
  | set => rfl

/-- `new_udp` is these calls of the stack, whether or not they return. -/
theorem new_udp_eq {p : PublicProfile} (n : NetOf p) :
    fictionet_net.net.Net.new_udp p.tcp p.udp n = (do
      let told ← iface.InterfaceOf.sync_sockets p.tcp p.udp n.iface.core n.sockets
      let r ← sockets.SocketSet.add_udp p.tcp p.udp told
      match r.1 with
      | .Err _ => ok (.Err .Full, { n with sockets := r.2 })
      | .Ok h => do
        let read ← sockets.udp_calls.UdpSockets.options p.udp r.2.udp h
        match read with
        | .Ok options => ok (.Ok (h, options), { n with sockets := r.2 })
        | .Err _ => do
          let left ← sockets.SocketSet.remove_udp p.tcp p.udp r.2 h
          ok (.Err .InvalidHandle, { n with sockets := left.2 })) := by
  unfold fictionet_net.net.Net.new_udp
  simp only [interface_core_eq, socket_set_udp_eq, Std.bind_ok]
  congr 1
  funext told
  congr 1
  funext ⟨r, next⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      fictionet_net.net.error.Error.Insts.CoreConvertFromFull.from]
  | Ok h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair, Std.bind_ok]
    congr 1
    funext read
    cases read with
    | Ok options => rfl
    | Err e =>
      dsimp only
      congr 1
      funext ⟨_, _⟩
      simp [core.convert.IntoFrom.into, fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from]

/-- The stack calls of `new_udp`, what it answered and the network it left. -/
inductive NewUdp {p : PublicProfile} (n : NetOf p) :
    core.result.Result (sockets.UdpHandle × sockets.udp.UdpOptions) fictionet_net.net.error.Error → NetOf p → Prop
  /-- No row is free. -/
  | full (synced next : p.Sockets)
      (sync : iface.InterfaceOf.sync_sockets p.tcp p.udp n.iface.core n.sockets = ok synced)
      (added : sockets.SocketSet.add_udp p.tcp p.udp synced = ok (.Err (), next)) :
      NewUdp n (.Err .Full) { n with sockets := next }
  /-- The row is added and its options are read. -/
  | added (h : sockets.UdpHandle) (synced next : p.Sockets) (options : sockets.udp.UdpOptions)
      (sync : iface.InterfaceOf.sync_sockets p.tcp p.udp n.iface.core n.sockets = ok synced)
      (added : sockets.SocketSet.add_udp p.tcp p.udp synced = ok (.Ok h, next))
      (read : sockets.udp_calls.UdpSockets.options p.udp next.udp h = ok (.Ok options)) :
      NewUdp n (.Ok (h, options)) { n with sockets := next }

/-- Every run of `new_udp` is one of the two. -/
theorem new_udp {p : PublicProfile} {n n' : NetOf p} {answer}
    (ran : fictionet_net.net.Net.new_udp p.tcp p.udp n = ok (answer, n')) : NewUdp n answer n' := by
  unfold fictionet_net.net.Net.new_udp at ran
  simp only [interface_core_eq, Std.bind_ok] at ran
  obtain ⟨synced, sync, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error_from_full_eq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact .full synced next sync added
  | Ok h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, socket_set_udp_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨r, read, ran⟩ := Counted.bind_ok_inv ran
    obtain ⟨options, rfl, _⟩ := new_udp_options_read added read
    simp only [ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact .added h synced next options sync added read

end NetCalls
