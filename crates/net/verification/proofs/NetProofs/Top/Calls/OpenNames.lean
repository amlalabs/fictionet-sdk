import NetProofs.Lemmas.Calls.ListenRun
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.TcpNames
import NetProofs.Top.Calls.Connect
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpCalls

/-! # The TCP handles that `net.connect` and `net.listen` give name the rows they took

A row was free, or the table had no such row. After the call the handle finds it, and it is in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The stream `net.connect(remote, local, buffers, options)` answers holds the handle of a row it took (`TcpOpened`). -/
theorem connect_names {p : PublicProfile} {T S : Type}
    {intoRemote : core.convert.Into T addresses.Endpoint}
    {into : core.convert.Into S NetAccept.LocalEnd} {remote : T} {«local» : S}
    {n n' : NetOf p} {buffers : NetAccept.TcpBuffers} {options : sockets.tcp.TcpOptions}
    {stream : fictionet_net.net.handles.TcpStream} (reached : NetAccept.Reached n) (dev : p.D)
    (ran : fictionet_net.net.Net.connect p.tcp p.udp p.link.mem p.ip.mem intoRemote into n remote «local» buffers options = ok (.Ok stream, n')) :
    TcpOpened n.sockets.tcp n'.sockets.tcp stream.h := by
  obtain ⟨_, _, -, -, made⟩ := connect (dev := dev) ran
  split at made
  · cases made.1
  obtain ⟨calls, made⟩ := made
  generalize after : stateOf n' dev = last at calls made
  generalize took : (core.result.Result.Ok stream : core.result.Result _ _) = answer at made
  have left : n'.sockets = last.sockets := by rw [← after]; rfl
  rw [left]
  cases made with
  | taken h minted next added kept changed _ _ last context asked =>
    cases took
    exact .of_added reached.tcp_sized added ((tcp_set_options_kept p.storage.tcpEntries
      (StackEffect.tcp_view_set_options _ ▸ changed)).kept.tags.trans
      (tcp_connect_kept p.storage.tcpEntries (StackEffect.tcp_view_connect _ ▸ asked)).kept.tags)
  | _ => cases took

/-- The sockets of a listener took their rows. -/
private theorem opened {p : PublicProfile} {n : NetOf p} {dev : p.D} {asked : sockets.listener.Listening}
    {hs : List sockets.TcpHandle} {ss : p.Sockets} (held : NetAccept.ListenSockets n dev asked False hs ss)
    {h : sockets.TcpHandle} (mem : h ∈ hs) : TcpOpened n.sockets.tcp ss.tcp h := by
  obtain ⟨was, now, read, readNow, grows, -, each⟩ := held.entries
  have listens := held.listens h mem
  refine ⟨held.free mem, ⟨listens.tag, listens.row, ?_⟩, fun other names => ⟨names.apart (held.free mem), ?_⟩⟩
  · obtain ⟨_, now, new, -, readNow, here, rel⟩ := held.entries.named listens.row
    rw [NetAccept.EntryTook, ite_eq_left (List.mem_map_of_mem mem)] at rel
    exact ⟨now, new, readNow, here, rel.2.1⟩
  · obtain ⟨_, e, again, here, state, same⟩ := names.entry
    cases Library.ok_inj (read.symm.trans again)
    rw [slice_getElem?_eq_val] at here
    obtain ⟨new, there⟩ : ∃ new, now.val[_]? = some new :=
      ⟨_, List.getElem?_eq_getElem ((List.getElem?_eq_some_iff.mp here).1.trans_le grows)⟩
    have rel := each _ _ there
    rw [here, NetAccept.EntryTook] at rel
    split at rel
    · exact nomatch state.symm.trans rel.1
    · obtain ⟨still, tag, -⟩ := rel.resolve_right (·.1)
      exact .of_entry names.tag readNow ((slice_getElem?_eq_val _ _).trans there) (still.trans state) (tag.trans same)

/-- `net.listen(at_, backlog, buffers, options)` took the rows of all sockets of the listener it answers. There are
`backlog` of them, and that is not 0 (`NetAccept.listen_listens`). -/
theorem listen_names {p : PublicProfile} {T : Type} {into : core.convert.Into T NetAccept.ListenEnd} {n n' : NetOf p} {at_ : T}
    {backlog : Usize} {buffers : NetAccept.TcpBuffers} {options : sockets.tcp.TcpOptions}
    {listener : fictionet_net.net.handles.TcpListener} (reached : NetAccept.Reached n)
    (ran : fictionet_net.net.Net.listen p.tcp p.udp p.link.mem p.ip.mem into n at_ backlog buffers options =
      ok (.Ok listener, n')) :
    ∃ hs, NetAccept.SocketsOf n' listener hs ∧ hs.length = backlog.val ∧ ∀ h ∈ hs, TcpOpened n.sockets.tcp n'.sockets.tcp h := by
  obtain ⟨_, -, did⟩ := NetAccept.listened reached ran
  cases did with
  | opened _ _ filled all => exact ⟨_, filled.sockets, all, fun _ => opened filled.toListenSockets⟩

end NetCalls
