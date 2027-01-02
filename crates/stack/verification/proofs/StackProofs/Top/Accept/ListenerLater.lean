import StackProofs.Top.Accept.ListenerLaterOver
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpNoPlace
import StackProofs.Top.Accept.TcpRunsKept

/-! # What a call on one socket told stands over later calls on others

A call on a listener is made of calls on its sockets, and its text reads the records after the whole. `r` are the records after
one of these calls, `more` came in those after it. A clause of the call that stands with `r` stands with `r.and more`, for
what the later calls keep: they gave the place no other memory, made no SET of the connection, and took it only onward.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {a b : p.State} {s : Settings} {n n' : Nat} {m m' : PublicModel p} {g g' told told' : Program}
  {r more : Records} {step : Step} {h : sockets.TcpHandle} {calls : List UserCall}
  {asked : List (TcpSettleCall × TcpSettleAnswer)}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A socket that was added. Where places have their memory from the start, no later call gave its place other memory. -/
theorem TellsTcp.later_added {o : Offsets} {buffers} (tells : TellsTcp o s r step calls g g' (.tcpAdd buffers (.Ok h)))
    (quiet : s.tcpAtOpen = false → ∀ e ∈ more.tcpLog, e.fitted h.row.val = none) :
    TellsTcp o s (r.and more) step calls g g' (.tcpAdd buffers (.Ok h)) := by
  obtain ⟨none_, fresh, apart, inside, memory, has, is⟩ := tells
  refine ⟨none_, fresh, apart, inside.trans_le tcpPlacesNow_mono, memory, ?_, is⟩
  unfold TcpMemoryAt at has ⊢
  split at has <;> rename_i atOpen
  · rwa [ite_eq_left atOpen]
  · rwa [ite_eq_right atOpen, placeMemory_quiet (quiet (Bool.eq_false_iff.mpr atOpen))]

/-- One that could not be added, when no later call made a place. Where places have their memory from the start, none gave a
place other memory. -/
theorem TellsTcp.later_not_added {o : Offsets} {buffers e} (tells : TellsTcp o s r step calls g g' (.tcpAdd buffers (.Err e)))
    (places : tcpPlacesNow s (r.and more) = tcpPlacesNow s r)
    (quiet : s.tcpAtOpen = false → ∀ e ∈ more.tcpLog, ∀ slot, e.fitted slot = none) :
    TellsTcp o s (r.and more) step calls g g' (.tcpAdd buffers (.Err e)) :=
  ⟨tells.1, tells.2.1, tells.2.2.later places quiet⟩

theorem RunsWith.later {nm : TcpName} {options} (runs : RunsWith (userCalls r.tcpEvents) nm options)
    (events : more.tcpEvents = TcpTop.callEvents asked) (unset : NoSetOn nm (userCalls more.tcpEvents)) :
    RunsWith (userCalls (r.and more).tcpEvents) nm options := by
  rw [show (r.and more).tcpEvents = r.tcpEvents ++ more.tcpEvents from rfl, events, userCalls_append_callEvents, ← events]
  exact runs.and_calls unset

/-- Options that a socket got. Its connection is over then as later, for its row keeps its state. It may get the same options
once more. -/
theorem TellsTcp.later_options {options}
    (tells : TellsTcp codeOffsets s r step calls g g' (.tcpOptions h options (.Ok ())))
    (stands : StandsWith codeOffsets s n a m told r) (after : StandsWith codeOffsets s n' b m' told' (r.and more))
    (same : told.nm h = g.nm h) (events : more.tcpEvents = TcpTop.callEvents asked)
    (kept : NamesKept s r a b)
    (stays : ∀ nm, g.nm h = some nm → TcpRowSendKept TcpMem nm.row a.sockets.tcp.host b.sockets.tcp.host ∧
      (NoSetOn nm (userCalls more.tcpEvents) ∨ RunsWith (userCalls (r.and more).tcpEvents) nm options)) :
    TellsTcp codeOffsets s (r.and more) step calls g g' (.tcpOptions h options (.Ok ())) := by
  obtain ⟨has, is, hop, sets, runs⟩ := tells
  have over : (∃ nm, g.nm h = some nm ∧ Over codeOffsets s (r.and more) nm) ↔
      ∃ nm, g.nm h = some nm ∧ Over codeOffsets s r nm :=
    exists_congr fun nm => and_congr_right fun named =>
      ⟨stands.over_earlier after (same.trans named) (stays nm named).1, stands.over_later after kept⟩
  refine ⟨has, is.trans (by congr 2; split <;> split <;> simp_all), hop, sets,
    fun nm named => (stays nm named).2.elim ((runs nm named).later events) id⟩

/-- A socket that listens. -/
theorem TellsTcp.later_listens {o : Offsets} {at_} (tells : TellsTcp o s r step calls g g' (.tcpListen h at_ (.Ok ())))
    (events : more.tcpEvents = TcpTop.callEvents asked)
    (unset : ∀ nm, g'.nm h = some nm → NoSetOn nm (userCalls more.tcpEvents)) :
    TellsTcp o s (r.and more) step calls g g' (.tcpListen h at_ (.Ok ())) := by
  obtain ⟨has, call, nm, opens, listens, rfl, runs⟩ := tells
  exact ⟨has, call, nm, opens, listens, rfl, runs.later events (unset nm (by simp [Program.opened, put]))⟩

/-- An end that the user asked for, or that had come. -/
theorem Ends.later {nm : Option TcpName} {ends : TcpName → UserCall} (ended : Ends codeOffsets s r calls nm ends)
    (stands : StandsWith codeOffsets s n a m told r) (after : StandsWith codeOffsets s n' b m' told' (r.and more))
    (kept : NamesKept s r a b) :
    Ends codeOffsets s (r.and more) calls nm ends := by
  cases nm with
  | none => exact ended
  | some who => exact ended.imp_right (.imp_right (stands.ended_later after kept))

/-- A socket that was released. -/
theorem TellsTcp.later_released (tells : TellsTcp codeOffsets s r step calls g g' (.tcpRelease h (.Ok ())))
    (stands : StandsWith codeOffsets s n a m told r) (after : StandsWith codeOffsets s n' b m' told' (r.and more))
    (kept : NamesKept s r a b) :
    TellsTcp codeOffsets s (r.and more) step calls g g' (.tcpRelease h (.Ok ())) := by
  obtain ⟨has, is, ends⟩ := tells
  refine ⟨has, is, ?_⟩
  cases named : g.nm h with
  | none => simpa only [named] using ends
  | some nm =>
    simp only [named] at ends ⊢
    exact ends.imp_right fun ⟨why, rest, is, ended⟩ => ⟨why, rest, is, ended.later stands after kept⟩

/-- A socket that was removed. -/
theorem TellsTcp.later_removed (tells : TellsTcp codeOffsets s r step calls g g' (.tcpRemove h (.Ok ())))
    (stands : StandsWith codeOffsets s n a m told r) (after : StandsWith codeOffsets s n' b m' told' (r.and more))
    (kept : NamesKept s r a b) :
    TellsTcp codeOffsets s (r.and more) step calls g g' (.tcpRemove h (.Ok ())) :=
  ⟨tells.1, tells.2.1.later stands after kept, tells.2.2⟩

end StackAccept
