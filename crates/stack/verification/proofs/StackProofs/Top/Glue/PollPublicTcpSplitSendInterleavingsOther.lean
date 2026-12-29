import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsTable
import StackProofs.Effect.Sockets.Close
import StackProofs.Effect.Sockets.TcpConnect

/-! # Calls on another row

A call that names another row keeps the room's entry, its marks and its row. Two of them
may pull reports, which go to their own entries and change no room. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

theorem tcpSockets_drop_room_other (law : SliceLawful EntriesRef EntriesMut) {slot at_ : Usize}
    {table after : TcpSocks} (other : slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.drop_room tcp table at_ = ok after) : TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp_calls.TcpSockets.drop_room at ran
  obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at ran
  have kept : after = { table with entries := back (entriesUpdated entries at_ ({ · with room := 0#usize })) } := by
    unfold entriesUpdated
    cases held : entries[at_]? <;> (rw [held] at ran; exact (Library.ok_inj ran).symm)
  rw [kept]
  exact ⟨⟨.of_update law write rfl (fun here => (other here).elim), rfl, id, id⟩, .of_rows rfl⟩

theorem tcpSockets_close_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot : Usize} {table after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok at_) → slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.close tcp table handle = ok (answer, after)) :
    TcpSlotFrame tcp slot table after := by
  cases StackEffect.close_to_run ran with
  | stale => exact .refl slot _
  | gone row drop close =>
    exact (tcpSockets_drop_room_other law (other _ row) drop).trans
      (.of_host (tcpCloseAt_other laws (other _ row) close) rfl rfl id id)
  | taken row drop close =>
    exact (tcpSockets_drop_room_other law (other _ row) drop).trans
      (.of_host (tcpCloseAt_other laws (other _ row) close) rfl rfl id (fun _ => rfl))

theorem tcpSockets_abort_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot : Usize} {table after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok at_) → slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.abort tcp table handle = ok (answer, after)) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp_calls.TcpSockets.abort at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    exact .refl slot _
  | Ok at_ =>
    have other := other at_ lookup
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, drop, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨outcome, host⟩, aborted, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    have kept := tcpAbortAt_other laws other aborted
    refine (tcpSockets_drop_room_other law other drop).trans ?_
    obtain ⟨⟨host', reset⟩, same, ran⟩ := Library.bind_ok_inv ran
    obtain rfl : host' = host := by cases outcome <;> exact (Library.ok_pair_inj same).1.symm
    cases reset with
    | true =>
      simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact .of_host kept rfl rfl id (fun _ => rfl)
    | false =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact .of_host kept rfl rfl id id

/-! ### OPEN

An active OPEN that is taken may have taken a reset of the row, one that is refused has not. -/

/-- Whether a call of the table was taken. -/
def tcpCallTaken {α β : Type} : core.result.Result α β → Bool
  | .Ok _ => true
  | .Err _ => false

/-- An OPEN refused for want of a row pulls the reports and is made once more. -/
theorem tcpSockets_open_refused_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot : Usize} {table after : TcpSocks} {call : fictionet_interface_streams.tcp.TcpHostCall} {error} {answer}
    (other : slot ≠ tcpHostCallRow call)
    (ran : sockets.tcp_calls.TcpSockets.open_refused tcp table call error = ok (answer, after)) :
    TcpSlotFrame tcp slot table after (tcpHostCallDials call && tcpCallTaken answer) := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at ran
  obtain ⟨again, _, ran⟩ := Library.bind_ok_inv ran
  cases again with
  | false => obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨found, pulled⟩, pull, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    have first {dialed : Bool} := (tcpSockets_pull_reports_frame laws law slot pull).any (dialed := dialed)
    cases found with
    | false => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact first
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨⟨said, host⟩, called, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      refine first.trans ?_
      have kept := tcpHostCall_other laws other called
      cases said <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact .of_host kept rfl rfl id id)

theorem tcpSockets_open_passive_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} {port : U16} {bound} {answer} (other : slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.open_passive tcp table at_ port bound = ok (answer, after)) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at ran
  obtain ⟨⟨said, host⟩, called, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have kept : TcpSlotFrame tcp slot table { table with host := host } :=
    .of_host (tcpHostCall_other laws (by exact other) called) rfl rfl id id
  cases said with
  | Refused _ => exact kept.trans (tcpSockets_open_refused_other laws law (by exact other) ran)
  | _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact kept

theorem tcpSockets_open_active_once_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} {ends} {answer} (other : slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.open_active_once tcp table at_ ends = ok (answer, after)) :
    TcpSlotFrame tcp slot table after (tcpCallTaken answer) := by
  unfold sockets.tcp_calls.TcpSockets.open_active_once at ran
  obtain ⟨⟨said, host⟩, called, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have kept : TcpSlotFrame tcp slot table { table with host := host } (tcpHostNamed said) :=
    .of_host (tcpHostCall_other laws (by exact other) called) rfl rfl id id
  cases said with
  | Refused _ => exact kept.any.trans (tcpSockets_open_refused_other laws law (by exact other) ran)
  | _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact kept

theorem tcpSockets_retry_ephemeral_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} (other : slot ≠ at_) :
    ∀ (table : TcpSocks) ends (tries : U32) out,
      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp table at_ ends tries = ok out →
      TcpSlotFrame tcp slot table out.2 (tcpCallTaken out.1) := by
  apply sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.fixpoint_induct tcp at_
    (motive := fun loop => ∀ table ends tries out, loop table ends tries = ok out →
      TcpSlotFrame tcp slot table out.2 (tcpCallTaken out.1))
  · exact Loop.answers_admissible3 _
  · intro loop ih table ends tries out run
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨said, opened⟩, once, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have kept := tcpSockets_open_active_once_other laws law other once
      obtain ⟨⟨next, _, more⟩, same, run⟩ := Library.bind_ok_inv run
      cases said with
      | Ok _ =>
        cases Library.ok_inj same
        cases Library.ok_inj run
        exact kept
      | Err _ =>
        obtain ⟨_, _, same⟩ := Library.bind_ok_inv same
        cases Library.ok_inj same
        cases more with
        | true => exact kept.any.trans (ih _ _ _ _ run)
        | false => cases Library.ok_inj run; exact kept
    · obtain rfl := Library.ok_inj run
      exact .refl slot _

theorem tcpSockets_open_active_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} {ends} {drawn : Bool} {answer} (other : slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.open_active tcp table at_ ends drawn = ok (answer, after)) :
    TcpSlotFrame tcp slot table after (tcpCallTaken answer) := by
  unfold sockets.tcp_calls.TcpSockets.open_active at ran
  obtain ⟨⟨said, opened⟩, once, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have kept := tcpSockets_open_active_once_other laws law other once
  cases said with
  | Ok _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact kept
  | Err error =>
    cases error with
    | ConnectionAlreadyExists =>
      dsimp only at ran
      cases drawn with
      | true => exact kept.any.trans (tcpSockets_retry_ephemeral_other laws law other _ _ _ _ ran)
      | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact kept
    | _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact kept

theorem tcpSockets_abort_before_open_other (laws : TcpStorageLaws TcpMem) {slot at_ : Usize}
    {table after : TcpSocks} (other : slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.abort_before_open tcp table at_ = ok after) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at ran
  obtain ⟨⟨outcome, host⟩, aborted, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have kept := tcpAbortAt_other laws other aborted
  obtain ⟨⟨host', reset⟩, same, ran⟩ := Library.bind_ok_inv ran
  obtain rfl : host' = host := by cases outcome <;> exact (Library.ok_pair_inj same).1.symm
  cases reset with
  | true => obtain rfl := Library.ok_inj ran; exact .of_host kept rfl rfl id (fun _ => rfl)
  | false => obtain rfl := Library.ok_inj ran; exact .of_host kept rfl rfl id id

theorem tcpSockets_finish_open_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} {connection} {endpoint} (other : slot ≠ at_)
    (ran : sockets.tcp.TcpSockets.finish_open tcp table at_ connection endpoint = ok after) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.finish_open at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at ran
  obtain ⟨⟨stored, connection'⟩, wrote, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have value : stored = back (entriesUpdated entries at_ fun e =>
      { e with opened := some connection.generation, listen := endpoint, icmp := none, abandoned := 0#u64,
               room := 0#usize, shown := 0#usize }) := by
    unfold entriesUpdated
    cases held : entries[at_]? <;> (rw [held] at wrote; exact (Library.ok_pair_inj wrote).1.symm)
  refine TcpSlotFrame.trans ?_ (tcpSockets_give_changed_frame laws slot ran)
  exact ⟨⟨.of_update law write value (fun here => (other here).elim), rfl, id, fun _ => rfl⟩, .of_rows rfl⟩

theorem tcpSockets_listen_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot : Usize} {table after : TcpSocks} {handle : sockets.TcpHandle} {endpoint} {answer}
    (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok at_) → slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.listen tcp table handle endpoint = ok (answer, after)) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp_calls.TcpSockets.listen at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
  | Ok at_ =>
    have other := other at_ lookup
    dsimp only at ran
    split at ran
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨said, opened⟩, open_, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      have kept := tcpSockets_open_passive_other laws law other open_
      cases said with
      | Ok _ =>
        obtain ⟨_, finish, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
        exact kept.trans (tcpSockets_finish_open_other laws law other finish)
      | Err _ =>
        obtain ⟨⟨said, last⟩, again, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        have second : TcpSlotFrame tcp slot opened last := by
          unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at again
          obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
          obtain ⟨waiting, _, again⟩ := Library.bind_ok_inv again
          cases waiting with
          | false => obtain ⟨_, rfl⟩ := Library.ok_pair_inj again; exact .refl slot _
          | true =>
            simp only [↓reduceIte] at again
            obtain ⟨_, aborted, again⟩ := Library.bind_ok_inv again
            obtain ⟨⟨reply, _⟩, open_, again⟩ := Library.bind_ok_inv again
            simp only [uncurry_apply_pair] at again
            have both := (tcpSockets_abort_before_open_other laws other aborted).trans
              (tcpSockets_open_passive_other laws law other open_)
            cases reply <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj again; exact both)
        cases said with
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
          obtain ⟨_, finish, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
          exact (kept.trans second).trans (tcpSockets_finish_open_other laws law other finish)
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
          exact kept.trans second

theorem tcpSockets_connect_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot : Usize} {table after : TcpSocks} {handle : sockets.TcpHandle} {i i' : ifaceOn! lm R MB}
    {remote} {endpoint} {answer}
    (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok at_) → slot ≠ at_)
    (ran : sockets.tcp_calls.TcpSockets.connect tcp lm.mem table handle i remote endpoint = ok (answer, after, i')) :
    TcpSlotFrame tcp slot table after (tcpCallTaken answer) := by
  cases StackEffect.tcpSockets_connect_ran ran with
  | stale | busy | ends => exact .refl slot _
  | @asked _ _ _ _ _ _ mid _ opened _ _ _ row _ _ _ _ aborted wide open_ ended =>
    have other := other _ row
    have first : TcpSlotFrame tcp slot table mid := by
      split at aborted
      · exact tcpSockets_abort_before_open_other laws other aborted
      · exact Library.ok_inj aborted ▸ .refl slot _
    cases Library.ok_inj wide
    have both := first.any.trans (by
      refine TcpSlotFrame.trans ?_ (tcpSockets_open_active_other laws law other open_)
      exact .of_host (.of_rows rfl) rfl rfl id id)
    cases opened with
    | Ok _ =>
      obtain ⟨rfl, finish⟩ := ended
      exact both.trans (tcpSockets_finish_open_other laws law other finish).any
    | Err _ => obtain ⟨rfl, rfl⟩ := ended; exact both

end StackGlue.Poll
