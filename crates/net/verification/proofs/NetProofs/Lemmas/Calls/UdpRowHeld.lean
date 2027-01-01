import NetProofs.Lemmas.Calls.UdpBeside
import StackProofs.Effect.AddTcp
import StackProofs.Effect.AddUdp
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollPublicUdpCheckedBindEphemeral
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # A new UDP row while a call holds it

`net.bind_udp` adds a row, sets its options and binds it, and gives it back if the bind is refused.
Here is what each of those stack calls does to the row, and to the sockets beside it, on a well-formed table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The row of `h` was not in use in `before`. In `table`, `h` names it and it has queued nothing.
The sockets of `before` are on other rows, and stay. -/
structure UdpRowHeld {p : PublicProfile} (before table : p.UdpTable) (h : sockets.UdpHandle)
    (entries final : Slice sockets.UdpEntry) (old new : sockets.UdpEntry) : Prop where
  turned : UdpRowTurned .Named before table h entries final old new
  tag : new.tag = h.tag
  empty : ∀ sock, (udpRowsOf p.udp).row table.udp.rows (UScalar.cast .Usize h.row) = ok (some sock) →
    sock.tx.len = 0#usize
  beside : ∀ i, UdpSocketAt before i → i ≠ UScalar.cast .Usize h.row ∧ UdpSocketStays before table i

/-- The row an `add_udp` gave is held. -/
theorem udp_row_held {p : PublicProfile} {ss next : p.Sockets} {h : sockets.UdpHandle} {buffers} {capacity}
    (table : UdpSocketOccupiedTable p.udp ss.udp capacity)
    (added : sockets.SocketSet.add_udp p.tcp p.udp ss buffers = ok (.Ok h, next)) :
    ∃ entries final old new, UdpRowHeld ss.udp next.udp h entries final old new := by
  obtain ⟨first, firstRead, length, -⟩ := table.backing
  obtain ⟨did, -⟩ :=
    socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory table added
  have beside i (at_ : UdpSocketAt ss.udp i) := (udp_add_beside table added at_).symm.imp_left (· h rfl)
  generalize next.udp = after at did beside ⊢
  cases did with
  | @named _ _ _ mid entries _ _ _ _ sweep found free reused read named =>
    obtain ⟨_, again, -, -, swept, -⟩ :=
      udpSockets_sweep_leaving_table p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory table
    cases Library.ok_inj (again.symm.trans sweep)
    have inside := found.at_le p.storage.udpLayer swept rfl
    obtain ⟨_, again, freed⟩ := reused.entries first firstRead
    cases Library.ok_inj (read.symm.trans again)
    obtain ⟨⟨_, old, again, found, state, _⟩, sock, there, _, idle⟩ := free
    cases Library.ok_inj (read.symm.trans again)
    cases named with
    | @named _ _ generation _ _ row _ _ was grown left _ =>
      subst row
      cases Option.some.inj (was.symm.trans found)
      have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries _).symm.trans was)).1
      -- What the entry was before the call.
      obtain ⟨unnamed, generations⟩ : (first[UScalar.cast .Usize h.row]?.getD .EMPTY).state ≠ .Named ∧
          (first[UScalar.cast .Usize h.row]?.getD .EMPTY).generation = old.generation := by
        have here := freed (UScalar.cast .Usize h.row : Usize).val
        rw [← slice_getElem?_eq_val, ← slice_getElem?_eq_val, was] at here
        generalize first[UScalar.cast .Usize h.row]? = before at here ⊢
        cases here with
        | same => exact ⟨by simp [state], rfl⟩
        | left leaving => exact ⟨by simp [leaving], rfl⟩
        | new => exact ⟨by simp [sockets.UdpEntry.EMPTY], rfl⟩
      exact ⟨first, _, _, newUdpEntry generation h.tag,
        { turned :=
            { read := firstRead, left, inside := by rw [← Slice.length, length]; exact inside, was := rfl, unnamed
              now := slice_set_opt_some_getElem?_self _ _ _ bound
              state := rfl
              grown := by rw [generations]; exact grown
              others := fun i other => by
                rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other), slice_getElem?_eq_val, slice_getElem?_eq_val]
                exact freed i.val }
          tag := rfl
          empty := fun _ here => by cases Library.ok_inj (there.symm.trans here); exact idle
          beside }⟩

/-- The handle names the row it holds. -/
theorem UdpRowHeld.names {p : PublicProfile} {before table : p.UdpTable} {h : sockets.UdpHandle}
    {entries final old new} (held : UdpRowHeld before table h entries final old new) (minted : h.tag ≠ 0#u64) :
    UdpNames table h :=
  ⟨minted, udp_row_found held.turned.left held.turned.now held.tag, final, new, held.turned.left, held.turned.now,
    held.turned.state⟩

/-- Setting the row's options, taken or refused, keeps what it holds. Taken, the entry has them. -/
theorem UdpRowHeld.set_options {p : PublicProfile} {before table kept : p.UdpTable} {h : sockets.UdpHandle}
    {entries final old new options answer} (held : UdpRowHeld before table h entries final old new)
    (ran : sockets.udp_calls.UdpSockets.set_options p.udp table h options = ok (answer, kept)) :
    ∃ last now, UdpRowHeld before kept h entries last old now ∧
      (answer = .Ok () → options = ⟨now.hop_limit, now.df_mode, now.ip_options⟩) := by
  cases (udp_set_options_of_run p.storage.udpEntries ran).1 with
  | stale _ same => cases same; exact ⟨_, _, held, nofun⟩
  | zeroHop _ _ _ same => cases same; exact ⟨_, _, held, nofun⟩
  | set slot entry found _ fields written =>
    cases Library.ok_inj (found.symm.trans (udp_row_found held.turned.left held.turned.now held.tag))
    obtain ⟨es, last, read, left, here, eq⟩ := written
    cases Library.ok_inj (read.symm.trans held.turned.left)
    cases ((slice_getElem?_eq_val _ _).trans here).symm.trans held.turned.now
    have bound := (List.getElem?_eq_some_iff.mp here).1
    refine ⟨last, { new with hop_limit := options.hop_limit, df_mode := options.df_mode, ip_options := options.ip_options },
      { turned :=
          { held.turned with
            left
            now := by rw [slice_getElem?_eq_val, eq]; exact List.getElem?_set_self bound
            state := held.turned.state
            grown := held.turned.grown
            others := fun i other => ?_ }
        tag := held.tag
        empty := by rw [congrArg sockets.udp.UdpSockets.udp fields]; exact held.empty
        beside := fun i at_ => (held.beside i at_).imp_right fun stays => stays.trans ?_ }, fun _ => rfl⟩
    rotate_left
    · refine ⟨fun again there => ⟨last, left, ?_⟩, by rw [fields]; exact fun there => ⟨_, there, .refl _⟩⟩
      cases Library.ok_inj (held.turned.left.symm.trans again)
      rwa [slice_getElem?_eq_val last, eq, List.getElem?_set_ne fun same => (held.beside i at_).1 (UScalar.eq_of_val_eq same.symm),
        ← slice_getElem?_eq_val]
    rw [slice_getElem?_eq_val last, eq, List.getElem?_set_ne fun same => other (UScalar.eq_of_val_eq same.symm),
      ← slice_getElem?_eq_val]
    exact held.turned.others i other

/-- A bind, taken or refused, writes no entry. -/
theorem udp_bind_entries {p : PublicProfile} {state : p.State} {after : p.Sockets} {h : sockets.UdpHandle}
    {endpoint answer}
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets h endpoint = ok (answer, after)) :
    after.udp.entries = state.sockets.udp.entries := by
  obtain ⟨_, _, _, table, bind, rfl⟩ := public_bind_of_run ran
  rw [← table.entries]
  cases udpSockets_checked_bind_of_run bind <;> rfl

/-- The table a bind works on holds the row as well. -/
private theorem UdpRowHeld.copied {p : PublicProfile} {before copied : p.UdpTable} {state : p.State} {read : p.Iface}
    {h : sockets.UdpHandle} {entries final old new} (held : UdpRowHeld before state.sockets.udp h entries final old new)
    (table : UdpBindTable state read copied) : UdpRowHeld before copied h entries final old new where
  turned := { held.turned with left := table.entries ▸ held.turned.left }
  tag := held.tag
  empty sock there := by
    obtain ⟨was, _, read, _⟩ := p.storage.udpLayer.rows.1 state.sockets.udp.udp.rows (UScalar.cast .Usize h.row)
    cases was with
    | none => cases Library.ok_inj ((table.aged.rows.none_ _ read).symm.trans there)
    | some _ =>
      obtain ⟨_, now, aged⟩ := table.aged.rows.some_ _ _ read
      cases Library.ok_inj (now.symm.trans there)
      exact aged.tx.empty (held.empty _ read)
  beside i at_ := (held.beside i at_).imp_right (·.trans (.copied table i))

/-- A refused bind keeps what the row holds. -/
theorem UdpRowHeld.bind_refused {p : PublicProfile} {before : p.UdpTable} {state : p.State} {tried : p.Sockets}
    {h : sockets.UdpHandle} {entries final old new endpoint e}
    (held : UdpRowHeld before state.sockets.udp h entries final old new)
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets h endpoint = ok (.Err e, tried)) :
    UdpRowHeld before tried.udp h entries final old new := by
  obtain ⟨_, _, _, table, bind, rfl⟩ := public_bind_of_run ran
  have held := held.copied table
  rcases udpSockets_checked_bind_refused_state p.storage.udpLayer.rows bind with rfl | ⟨_, _, rfl⟩
  · exact held
  · exact { held with
      turned := { held.turned with left := held.turned.left }, empty := held.empty
      beside := fun i at_ => (held.beside i at_).imp_right fun stays => ⟨stays.entry, stays.row⟩ }

/-- Giving the row back leaves it free, one generation on, and the sockets beside it stay. -/
theorem UdpRowHeld.removed {p : PublicProfile} {before : p.UdpTable} {ss last : p.Sockets} {h : sockets.UdpHandle}
    {entries final old new answer capacity} (held : UdpRowHeld before ss.udp h entries final old new)
    (table : UdpSocketOccupiedTable p.udp ss.udp capacity) (minted : h.tag ≠ 0#u64)
    (ran : sockets.SocketSet.remove_udp p.tcp p.udp ss h = ok (answer, last)) :
    (∃ left now, UdpRowTurned .Free before last.udp h entries left old now) ∧
      ∀ i, UdpSocketAt before i → UdpSocketStays before last.udp i := by
  have found := udp_row_found held.turned.left held.turned.now held.tag
  have closed := (udpSockets_close_outcome p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory table minted
    (socketSet_remove_udp_closes ran).1).2
  cases answer with
  | Err _ => cases Library.ok_inj (closed.1.symm.trans found)
  | Ok _ =>
    obtain ⟨_, _, _, row, closed⟩ := closed
    cases Library.ok_inj (closed.lookup.symm.trans found)
    cases Library.ok_inj (held.turned.left.symm.trans closed.priorEntries)
    cases held.turned.now.symm.trans closed.selected
    have idle : udpWaiting row = 0#usize := by
      cases row with
      | none => rfl
      | some sock => exact held.empty sock closed.priorRow
    have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val final _).symm.trans held.turned.now)).1
    refine ⟨⟨_, _,
      { held.turned with
        left := closed.entriesAfter
        now := slice_set_opt_some_getElem?_self _ _ _ bound
        state := by rw [udpRemovedEntry, ite_eq_left idle]
        grown := held.turned.grown
        others := fun i other => by
          rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other)]
          exact held.turned.others i other }⟩, fun i at_ => ?_⟩
    obtain ⟨other, stays⟩ := held.beside i at_
    refine stays.trans ⟨fun again there => ⟨_, closed.entriesAfter, ?_⟩, fun there => ⟨_, (closed.others i other).trans there, .refl _⟩⟩
    cases Library.ok_inj (held.turned.left.symm.trans again)
    rwa [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other)]

end NetCalls
