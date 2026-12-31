import StackProofs.Top.Accept.MemoryFrom
import StackProofs.Top.Accept.TcpRowsFreed
import StackProofs.Top.Glue.ListenerStepCall
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetStartMemory
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceTcpRowWidth
import StackProofs.Top.Glue.PollReturnsTcpTableListener
import StackProofs.Top.Glue.PollTcpPlacesGrow

/-! # Where a row takes its memory at an open, a free row has none

What its last connection had went back (`public_net_free_rows_bare`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open TcpProtoSpec.HostCalls (RowPlaces rowPlaces tcpNameId)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

/-- The log gives a place without an entry in use no memory. -/
def TcpFreeBare (state : p.State) (m : PublicModel p) : Prop :=
  p.tcp.AT_OPEN = ok true → ∀ i : Usize, ¬ TcpEntryInUse p.tcp state.sockets.tcp i →
    ¬ ((m.base.tcpCfg.after m.tcpLog).places (tcpNameId ⟨i, 0#u64⟩)).HasMemory

theorem TcpFreeBare.step (bare : TcpFreeBare before m) {call : PublicCall p before after}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (follows : m.Follows seen next) (there : PublicReached p after next)
    (kept : PublicTcpTableKept p before.sockets.tcp) : TcpFreeBare after next := by
  have seated := (reached.tcpTableKept kept call).seated
  intro gives i free
  by_cases used : TcpEntryInUse p.tcp before.sockets.tcp i
  · obtain ⟨_, was, _, read, -⟩ := kept.seated.sized
    obtain ⟨_, now, _, readNow, -⟩ := seated.sized
    obtain ⟨_, here, _⟩ := used _ read
    have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1.trans_le
      (call.tcp_entries_from kept read readNow).1
    obtain ⟨_, _, _, _, held⟩ :=
      seated.row now readNow i _ ((slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem inside))
    have none_ := (reached.tcp_held_or_bare kept call gives used).resolve_left free
    rwa [show rowPlaces _ after.sockets.tcp.host.rows i.val = _ from TcpTop.row_places_unnumbered there.tcp.1 held] at none_
  · rw [follows.base, follows.tcpLog]
    rcases TcpLayerTopJoin.placesAfter_name_cases m.base.tcpCfg.places m.tcpLog (PublicObservation.tcpSteps seen)
        ⟨i, 0#u64⟩ with same | ⟨_, member, fitted⟩
    · exact fun has => bare gives i used ((congrArg RowPlaces.HasMemory same).mp has)
    · cases (saw.memory_from reached follows there kept.seated.sized seated member fitted).2 with
      | fresh made row =>
        have at_ : UScalar.cast .Usize _ = i := UScalar.eq_of_val_eq ((u32_cast_usize_val _).trans row)
        exact (free (at_ ▸ call.new_tcp_used made)).elim
      | gone _ _ none_ | left _ _ _ _ none_ => exact none_

theorem _root_.StackGlue.Poll.PublicNetStart.tcpFreeBare (start : PublicNetStart p before)
    (initial : p.InitialModel start m) : TcpFreeBare before m := by
  intro gives i _
  rw [initial.tcpLog, initial.tcpCfg]
  exact fun has => start.tcpNoneYet gives i.val (by
    simpa [TcpProtoSpec.HostCalls.TcpHostConfig.after, TcpLayerTopJoin.placesAfter, TcpProtoSpec.HostCalls.tcpHostConfig,
      TcpProtoSpec.HostCalls.nameRow, tcpNameId] using has)

/-- To write which socket comes next frees no entry. -/
theorem TcpFreeBare.set_next (bare : TcpFreeBare before m) {h next table}
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp before.sockets.tcp h next = ok table) :
    TcpFreeBare (before.withTcp table) m :=
  fun gives i free => bare gives i fun used => free (used.of_meta p.storage.tcpEntries (tcp_set_next_kept ran).entries)

/-- Every public call keeps it. -/
theorem TcpFreeBare.call (call : PublicCall p before after) (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (bare : TcpFreeBare before m) :
    ∃ m', PublicReached p after m' ∧ TcpFreeBare after m' := by
  have one {a b : p.State} {m : PublicModel p} (call : PublicCall p a b) (one : call.onListener = false)
      (reached : PublicReached p a m) (kept : PublicTcpTableKept p a.sockets.tcp) (bare : TcpFreeBare a m) :
      ∃ m', PublicReached p b m' ∧ TcpFreeBare b m' :=
    have ⟨_, _, _, _, saw, ordered, there⟩ := public_call_saw reached call one
    ⟨_, there, bare.step saw reached ordered.valid.follows there kept⟩
  cases on : call.onListener with
  | false => exact one call on reached kept bare
  | true => exact call.along_listener on reached kept (fun _ _ ran bare => bare.set_next ran) one bare

/-- After any sequence of public calls. -/
theorem _root_.StackGlue.Poll.PublicTrace.tcpFreeBare (calls : PublicTrace p before after)
    (reached : PublicReached p before m) (kept : PublicTcpTableKept p before.sockets.tcp) (bare : TcpFreeBare before m) :
    ∃ last, PublicReached p after last ∧ TcpFreeBare after last := by
  induction calls generalizing m with
  | nil => exact ⟨m, reached, bare⟩
  | cons call _ ih =>
    obtain ⟨_, there, bare⟩ := bare.call call reached kept
    exact ih there (reached.tcpTableKept kept call) bare

theorem TcpFreeBare.entry (bare : TcpFreeBare before m) (reached : PublicReached p before m)
    (seated : TcpSeated p.tcp before.sockets.tcp) (gives : p.tcp.AT_OPEN = ok true) {es : Slice sockets.TcpEntry} {i : Usize}
    {e : sockets.TcpEntry} (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (here : es[i]? = some e) (free : e.state = .Free) :
    ¬ (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host.rows i.val).HasMemory := by
  obtain ⟨_, _, _, _, held⟩ := seated.row es read i e here
  rw [show rowPlaces _ before.sockets.tcp.host.rows i.val = _ from TcpTop.row_places_unnumbered reached.tcp.1 held]
  refine bare gives i fun used => ?_
  obtain ⟨_, again, inUse⟩ := used es read
  cases here.symm.trans again
  exact inUse free

theorem public_net_free_rows_bare (start : PublicNetStart p before) (calls : PublicTrace p before after)
    (gives : p.tcp.AT_OPEN = ok true) {es : Slice sockets.TcpEntry} {i : Usize} {e : sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.sockets.tcp.entries = ok es)
    (here : es[i]? = some e) (free : e.state = .Free) :
    ¬ (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host.rows i.val).HasMemory := by
  obtain ⟨_, initial, reached⟩ := public_net_constructed_reached start
  have kept := start.tcpTableKept reached
  obtain ⟨_, there, bare⟩ := calls.tcpFreeBare reached kept (start.tcpFreeBare initial)
  exact bare.entry there (calls.tcpTableKept reached kept).seated gives read here free

end StackAccept
