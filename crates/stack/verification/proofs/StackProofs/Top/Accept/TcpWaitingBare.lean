import StackProofs.Top.Accept.PolledLeaving
import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.TcpFreeBare
import StackProofs.Top.Accept.TcpLeavingCalls
import StackProofs.Top.Glue.PollTcpLeavingGivenUp
import StackProofs.Top.Glue.PollTcpLeavingWaits

/-! # Where a row takes its memory at an open, one that waits in TIME-WAIT for no socket has none

The memory went back in the call or the poll that brought it there (`public_net_waiting_rows_bare`), and a row that a socket
left gets no memory after that (`PublicCall.Saw.left_bare`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open TcpLayerTopJoin (PlaceRests)
open TcpProtoSpec.HostCalls (RowPlaces rowPlaces)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

/-- The entry of a new socket is no leaving one. -/
private theorem new_tcp_stays (call : PublicCall p before after) {h : sockets.TcpHandle} (new : (shownBy call).newTcp = some h) :
    sockets.tcp.TcpSockets.leaving p.tcp after.sockets.tcp (UScalar.cast .Usize h.row) ≠ ok true := by
  cases call <;> try cases new
  case addTcp answer _ ran =>
    cases answer <;> cases new
    intro leaves
    obtain ⟨-, _, _, read, now⟩ := StackEffect.add_tcp_named p.storage.tcpEntries ran
    obtain ⟨_, _, again, here, left⟩ := leaving_entry.mp leaves
    cases Library.ok_inj (read.symm.trans again)
    cases now.symm.trans here
    cases left

/-- A call brings no memory to a row that its socket left. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.left_bare {call : PublicCall p before after} {seen : List (PublicObservation p)}
    (saw : call.Saw m next seen) (reached : PublicReached p before m) (follows : m.Follows seen next)
    (there : PublicReached p after next) (kept : PublicTcpTableKept p before.sockets.tcp) {i : Usize}
    (was : sockets.tcp.TcpSockets.leaving p.tcp before.sockets.tcp i = ok true)
    (leaves : sockets.tcp.TcpSockets.leaving p.tcp after.sockets.tcp i = ok true)
    (bare : ¬ (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host.rows i.val).HasMemory) :
    ¬ (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host.rows i.val).HasMemory := by
  have seated := (reached.tcpTableKept kept call).seated
  have places {state : p.State} {m : PublicModel p} (at_ : PublicReached p state m) (seated : TcpSeated p.tcp state.sockets.tcp)
      (left : sockets.tcp.TcpSockets.leaving p.tcp state.sockets.tcp i = ok true) :=
    have ⟨es, e, read, here, _⟩ := leaving_entry.mp left
    have ⟨_, _, _, _, held⟩ := seated.row es read i e here
    TcpTop.row_places_unnumbered at_.tcp.1 held
  rw [show rowPlaces _ after.sockets.tcp.host.rows i.val = _ from places there seated leaves, follows.base, follows.tcpLog]
  rw [show rowPlaces _ before.sockets.tcp.host.rows i.val = _ from places reached kept.seated was] at bare
  rcases TcpLayerTopJoin.placesAfter_name_cases m.base.tcpCfg.places m.tcpLog (PublicObservation.tcpSteps seen)
      ⟨i, 0#u64⟩ with same | ⟨_, member, fitted⟩
  · exact fun has => bare ((congrArg RowPlaces.HasMemory same).mp has)
  · cases (saw.memory_from reached follows there kept.seated.sized seated member fitted).2 with
    | fresh made row =>
      have at_ : UScalar.cast .Usize _ = i := UScalar.eq_of_val_eq ((u32_cast_usize_val _).trans row)
      exact (new_tcp_stays call made (at_ ▸ leaves)).elim
    | gone _ _ none_ | left _ _ _ _ none_ => exact none_

/-- What stands of the rows that sockets left, between two calls. -/
structure TcpLeavingBare (p : PublicProfile) (table : p.TcpTable) : Prop where
  kept : TcpLeavingKept p.tcp table
  given : TcpLeavingGivenUp p.tcp table
  /-- One in TIME-WAIT has no memory. -/
  bare : ∀ i, sockets.tcp.TcpSockets.leaving p.tcp table i = ok true →
    PlaceRests p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host i →
      ¬ (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host.rows i.val).HasMemory

/-- To write which socket comes next. -/
theorem TcpLeavingBare.set_next (held : TcpLeavingBare p before.sockets.tcp) {h next table}
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp before.sockets.tcp h next = ok table) :
    TcpLeavingBare p (before.withTcp table).sockets.tcp where
  kept := held.kept.step (.set_next ran)
  given := held.given.stays (.set_next ran)
  bare i leaves rests := by
    have same : table.host = before.sockets.tcp.host := by rw [set_next_only ran]
    rw [show (before.withTcp table).sockets.tcp.host = _ from same] at rests ⊢
    exact held.bare i ((TcpLeavingStays.set_next ran).leaves i leaves) rests

/-- A public call that is not on a listener: each row that leaves and waits has no memory, or left and waited before. -/
theorem TcpLeavingBare.waits_from (held : TcpLeavingBare p before.sockets.tcp) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (gives : p.tcp.AT_OPEN = ok true) (call : PublicCall p before after)
    (one : call.onListener = false) :
    TcpWaitsFrom p.tcp before.sockets.tcp after.sockets.tcp ∧ TcpLeavingGivenUp p.tcp after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  have counted : ∃ n, _ := (reached.tcpTableKept table call).seated.sized.imp fun _ held => held.choose_spec.1
  cases polls : call.isPoll with
  | true =>
    obtain ⟨_, _, polled⟩ := reached.tcp_polled call (by cases call <;> first | rfl | cases polls)
    have untouched := (tcp_slot_polled call 0#usize (by cases call <;> trivial)).untouched
    have waits := polled.waits laws entries memory gives untouched { held.kept with } counted
    exact ⟨waits, TcpLeavingGivenUp.rows (by exact held.given) (polled.leaving_rows entries laws memory)⟩
  | false =>
    have left {at_ : Usize} (left : TcpLeft p.tcp at_ before.sockets.tcp after.sockets.tcp) :=
      And.intro (left.waits laws gives counted) (held.given.left left)
    have same (same : after.sockets = before.sockets) : TcpWaitsFrom p.tcp before.sockets.tcp after.sockets.tcp ∧
        TcpLeavingGivenUp p.tcp after.sockets.tcp := by rw [same]; exact ⟨.refl _, held.given⟩
    have was : ∃ n, _ := table.seated.sized.imp fun _ held => held.choose_spec.1
    rcases reached.leaving_stays table call polls one with stays | ⟨_, _, ran | ran⟩
    · exact ⟨stays.waits laws counted, held.given.stays stays⟩
    · exact (remove_tcp_left entries laws memory ran was).elim same (·.elim fun _ => left)
    · exact (release_tcp_left entries laws memory ran was).elim same (·.elim fun _ => left)

/-- Every public call keeps it. -/
theorem TcpLeavingBare.call (gives : p.tcp.AT_OPEN = ok true) (call : PublicCall p before after)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    (held : TcpLeavingBare p before.sockets.tcp) :
    ∃ m', PublicReached p after m' ∧ TcpLeavingBare p after.sockets.tcp := by
  have one {a b : p.State} {m : PublicModel p} (call : PublicCall p a b) (one : call.onListener = false)
      (reached : PublicReached p a m) (table : PublicTcpTableKept p a.sockets.tcp) (held : TcpLeavingBare p a.sockets.tcp) :
      ∃ m', PublicReached p b m' ∧ TcpLeavingBare p b.sockets.tcp :=
    have ⟨_, _, _, _, saw, ordered, there⟩ := public_call_saw reached call one
    have ⟨waits, given⟩ := held.waits_from reached table gives call one
    ⟨_, there, reached.leaving_kept there table held.kept call, given, fun i leaves rests =>
      (waits i leaves rests).elim id fun ⟨was, waited⟩ =>
        saw.left_bare reached ordered.valid.follows there table was leaves (held.bare i was waited)⟩
  cases on : call.onListener with
  | false => exact one call on reached table held
  | true =>
    exact call.along_listener (I := fun state _ => TcpLeavingBare p state.sockets.tcp) on reached table
      (fun _ _ ran held => held.set_next ran) one held

/-- After any sequence of public calls. -/
theorem _root_.StackGlue.Poll.PublicTrace.tcpLeavingBare (gives : p.tcp.AT_OPEN = ok true) (calls : PublicTrace p before after)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    (held : TcpLeavingBare p before.sockets.tcp) : TcpLeavingBare p after.sockets.tcp := by
  induction calls generalizing m with
  | nil => exact held
  | cons call _ ih =>
    obtain ⟨_, there, held⟩ := held.call gives call reached table
    exact ih there (reached.tcpTableKept table call) held

theorem public_net_waiting_rows_bare (start : PublicNetStart p before) (calls : PublicTrace p before after)
    (gives : p.tcp.AT_OPEN = ok true) {es : Slice sockets.TcpEntry} {i : Usize} {e : sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.sockets.tcp.entries = ok es)
    (here : es[i]? = some e) (left : e.state = .Leaving)
    (waits : fictionet_layer_tcp.stream.Tcp.row_state p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host i =
      ok (some .TimeWait)) :
    ¬ (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host.rows i.val).HasMemory := by
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  have none_ := start.none_leaving
  have table := start.tcpTableKept reached
  have held := calls.tcpLeavingBare gives reached table
    ⟨.of_none none_, fun i _ leaves => (none_ i leaves).elim, fun i leaves => (none_ i leaves).elim⟩
  have leaves := leaving_entry.mpr ⟨es, e, read, here, left⟩
  obtain ⟨row, slot⟩ := (calls.tcpTableKept reached table).seated.row es read i e here
  refine held.bare i leaves ⟨row, slot.choose_spec.2.2, ?_⟩
  have state := (tcp_row_state_time_wait slot.choose_spec.2.2 waits).mp rfl
  exact ⟨(held.given i row leaves slot).resolve_right fun closed => (nomatch closed.symm.trans state), state⟩

#print axioms public_net_waiting_rows_bare

end StackAccept
