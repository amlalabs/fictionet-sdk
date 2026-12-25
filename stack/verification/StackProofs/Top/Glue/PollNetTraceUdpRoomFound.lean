import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollNetTraceDeviceChronologyFold
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose

/-! # Which places `end_ipv4_bootstrap` gives up

An accepted `send_room` finds a source and a check for its datagram, as `send_slice` does.
The place keeps one bit of that: whether the check was `.Unspecified`, the mark of a send
from 0.0.0.0 under the permission. Here the bit is tied to the call that found it, through
any public calls since, and so is what the end of the permission gives up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The call is an accepted `send_room` of `handle`, and `check` is what native code found for
the source of its datagram. -/
def PublicCall.RoomFound {before after : p.State} (call : PublicCall p before after) (handle : sockets.UdpHandle)
    (check : SourceCheck) : Prop :=
  match call with
  | .udpSendRoom h _ len to_ answer _ _ _ _ => h = handle ∧ (∃ first, answer = .Ok first) ∧
      ∃ slot entry row loc, UdpSplitEntryAt p.udp before.sockets.udp h slot entry ∧
        (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row) ∧
        udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row to_ len =
          ok (.Ok (loc, to_.remote.address, check))
  | _ => False

/-- No call is an accepted `send_room` of `handle`. -/
def PublicTrace.NoRoom (handle : sockets.UdpHandle) :
    {before after : p.State} → PublicTrace p before after → Prop
  | _, _, .nil _ => True
  | _, _, .cons call rest => (∀ check, ¬ call.RoomFound handle check) ∧ rest.NoRoom handle

/-- The last accepted `send_room` of `handle` found `check`. -/
def PublicTrace.LastRoomFound (handle : sockets.UdpHandle) (check : SourceCheck) :
    {before after : p.State} → PublicTrace p before after → Prop
  | _, _, .nil _ => False
  | _, _, .cons call rest => rest.LastRoomFound handle check ∨ call.RoomFound handle check ∧ rest.NoRoom handle

private theorem udpHandle_eq {a b : sockets.UdpHandle} (tag : a.tag = b.tag) (row : a.row = b.row) : a = b := by
  cases a; cases b; cases tag; cases row; rfl

/-- The place `pending` stands under `handle`. -/
private def Stands (state : p.State) (handle : sockets.UdpHandle) (pending : sockets.udp.Pending) : Prop :=
  ∃ slot : Usize, slot.val = handle.row.val ∧ UdpReservedAt p.udp state.sockets.udp slot handle.tag pending

/-- A place that stands after a call was given by it, with the mark of the check it found, or
stood before it. -/
private theorem PublicCall.stands {before after : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) (call : PublicCall p before after) {handle : sockets.UdpHandle}
    {pending : sockets.udp.Pending} (now : Stands after handle pending) :
    (∃ check, call.RoomFound handle check ∧ (pending.bootstrap = true ↔ check = .Unspecified)) ∨
      (∀ check, ¬ call.RoomFound handle check) ∧ Stands before handle pending := by
  have storage := p.storage.udpLayer
  have entriesLaw := p.storage.udpEntries
  have table := reached.udp.carrier.table
  have quiet : (∀ check, ¬ call.RoomFound handle check) → ∀ room : NativeUdpRoomCall p.driver p.tcp p.udp before after,
      room.Minted → (∀ h w, ¬ room.Gives h w) →
      (∃ check, call.RoomFound handle check ∧ (pending.bootstrap = true ↔ check = .Unspecified)) ∨
        (∀ check, ¬ call.RoomFound handle check) ∧ Stands before handle pending := by
    intro none_ room minted gives
    obtain ⟨slot, row, held⟩ := now
    exact .inr ⟨none_, slot, row, ((room.effect storage entriesLaw minted table).reservations entriesLaw storage.rows
      (fun h got => got.elim (gives h)) slot handle.tag pending held).1⟩
  have idle : ∀ h', (none : Option sockets.UdpHandle) = some h' → h'.tag ≠ 0#u64 := nofun
  have never : ∀ {h : sockets.UdpHandle}, h.tag ≠ 0#u64 → ∀ h', some h = some h' → h'.tag ≠ 0#u64 :=
    fun minted _ is => Option.some.inj is ▸ minted
  cases call with
  | poll timestamp answer _ ran => exact quiet (fun _ h => h) (.poll timestamp answer ran) idle fun _ _ h => h
  | pollIngressSingle timestamp answer _ ran =>
    exact quiet (fun _ h => h) (.pollIngress timestamp answer ran) idle fun _ _ h => h
  | pollEgress timestamp answer _ ran =>
    exact quiet (fun _ h => h) (.pollEgress timestamp answer ran) idle fun _ _ h => h
  | syncSockets _ ran => exact quiet (fun _ h => h) (.sync ran rfl) idle fun _ _ h => h
  | pollMaintenance timestamp _ _ ran =>
    exact quiet (fun _ h => h) (.maintenance timestamp ran rfl) idle fun _ _ h => h
  | addTcp _ _ ran =>
    refine quiet (fun _ h => h) (.beside ?_) idle fun _ _ h => h
    exact (congrArg sockets.SocketSet.udp (tcp_add_only ran) :)
  | removeTcp _ _ _ _ ran =>
    exact quiet (fun _ h => h) (.beside (congrArg sockets.SocketSet.udp (tcp_remove_only ran) :)) idle fun _ _ h => h
  | releaseTcp _ _ _ _ ran =>
    exact quiet (fun _ h => h) (.beside (congrArg sockets.SocketSet.udp (tcp_release_only ran) :)) idle fun _ _ h => h
  | accept _ _ _ _ _ ran =>
    exact quiet (fun _ h => h) (.beside (congrArg sockets.SocketSet.udp (public_tcp_accept_calls (timed := false)
      (laws := p.storage.tcpLayer) (mtu := model.base.mtu) p.storage.tcpLayer.rows ran).choose_spec.2.2 :)) idle fun _ _ h => h
  | addUdp answer next ran =>
    obtain ⟨added, rest⟩ := udpRoomCall_of_add (before := before) (after := before.withSockets next) ran
    exact quiet (fun _ h => h) (.table (.add answer added) (congrArg before.withSockets rest)) idle fun _ _ h => h
  | removeUdp h minted answer next ran =>
    obtain ⟨closed, rest⟩ := udpRoomCall_of_remove (before := before) (after := before.withSockets next) ran
    exact quiet (fun _ h => h) (.table (.close h answer closed) (congrArg before.withSockets rest)) (never minted)
      fun _ _ h => h
  | closeUdp h minted answer _ ran =>
    exact quiet (fun _ h => h) (.table (.close h answer ran) rfl) (never minted) fun _ _ h => h
  | bindUdp h minted endpoint answer _ ran =>
    exact quiet (fun _ h => h) (.table (.bind h endpoint answer ran) rfl) (never minted) fun _ _ h => h
  | setUdpOptions h minted options answer _ ran =>
    exact quiet (fun _ h => h) (.table (.setOptions h options answer ran) rfl) (never minted) fun _ _ h => h
  | takeUdpError h minted answer _ ran =>
    exact quiet (fun _ h => h) (.table (.takeIcmpError h answer ran) rfl) (never minted) fun _ _ h => h
  | permitBootstrap h minted answer _ ran =>
    exact quiet (fun _ h => h) (.permit h answer ran rfl) (never minted) fun _ _ h => h
  | endBootstrap h minted answer _ ran =>
    exact quiet (fun _ h => h) (.endPermit h answer ran rfl) (never minted) fun _ _ h => h
  | udpSendSlice h minted data to_ answer _ ran =>
    exact quiet (fun _ h => h) (.table (.sendSlice h data to_ answer ran) rfl) (never minted) fun _ _ h => h
  | udpSendWritten h minted answer _ ran =>
    exact quiet (fun _ h => h) (.splitSend (.written h answer ran rfl)) (never minted) fun _ _ h => h
  | udpRecv h minted answer _ ran =>
    exact quiet (fun _ h => h) (.table (.recv h answer ran) rfl) (never minted) fun _ _ h => h
  | udpRecvSlice h minted out answer _ filled ran =>
    exact quiet (fun _ h => h) (.table (.recvSlice h out filled answer ran) rfl) (never minted) fun _ _ h => h
  | udpSendRoom h minted len to_ answer back written ran length =>
    cases answer with
    | Err why =>
      exact quiet (fun _ found => nomatch found.2.1.choose_spec) (.splitSend (.room h len to_ (.Err why) back written ran length rfl rfl))
        (never minted) fun _ _ gives => nomatch gives.2.2.choose_spec
    | Ok first =>
      have made := udpSockets_send_room_call storage entriesLaw ran written length
      obtain ⟨slot, row, stands, entries, entry', read', at_, tag, isPending⟩ := now
      cases made with
      | @room _ here entry sock _ loc check place _ _ selected found _ _ _ _ rows wrote _ _ =>
        by_cases same_ : h = handle
        · subst same_
          obtain rfl : slot = here := UScalar.eq_of_val_eq (row.trans selected.row.symm)
          obtain ⟨_, readNow, written_⟩ := wrote.now
          obtain rfl := Library.ok_inj (readNow.symm.trans read')
          obtain rfl := Option.some.inj (written_.symm.trans at_)
          refine .inl ⟨check, ⟨rfl, ⟨first, rfl⟩, _, entry, sock, loc, selected, rows.read, found⟩, ?_⟩
          rw [← isPending]
          change udpFromZero check = true ↔ _
          cases check <;> simp [udpFromZero]
        · refine .inr ⟨fun _ found => same_ found.1, slot, row, stands, ?_⟩
          obtain ⟨old, new, readOld, readNew, was, isNew⟩ := wrote
          obtain rfl := Library.ok_inj (readNew.symm.trans read')
          have apart : here.val ≠ slot.val := by
            intro eq
            rw [isNew, ← eq, List.getElem?_set_self (List.getElem?_eq_some_iff.1 was).1] at at_
            obtain rfl := Option.some.inj at_
            have tags : h.tag = handle.tag := selected.tag.symm.trans tag
            have rowsEq : h.row = handle.row := UScalar.eq_of_val_eq (selected.row.symm.trans (eq.trans row))
            exact same_ (udpHandle_eq tags rowsEq)
          exact ⟨old, entry', readOld, by rw [isNew, List.getElem?_set_ne apart] at at_; exact at_, tag, isPending⟩
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨slot, row, held⟩ := now
    exact .inr ⟨fun _ h => h, slot, row,
      ((udpSocketUnblocked_aged storage (stack_learn_neighbour4_told ran).2).steady.reservations entriesLaw storage.rows
        slot handle.tag pending held).1⟩
  | _ => exact quiet (fun _ h => h) (.beside rfl) idle fun _ _ h => h

/-- A place that stands after the calls has the mark of the check that the last accepted
`send_room` of its handle found, or it stood before them all. -/
private theorem PublicTrace.stands {before after : p.State} (calls : PublicTrace p before after)
    {model : PublicModel p} (reached : PublicReached p before model) {handle : sockets.UdpHandle}
    {pending : sockets.udp.Pending} (now : Stands after handle pending) :
    (∃ check, calls.LastRoomFound handle check ∧ (pending.bootstrap = true ↔ check = .Unspecified)) ∨
      calls.NoRoom handle ∧ Stands before handle pending := by
  induction calls generalizing model with
  | nil => exact .inr ⟨trivial, now⟩
  | cons call rest ih =>
    obtain ⟨_, _, _, there⟩ := public_call_steps call reached
    rcases ih there now with ⟨check, found, mark⟩ | ⟨none_, stood⟩
    · exact .inl ⟨check, Or.inl found, mark⟩
    · rcases call.stands reached stood with ⟨check, found, mark⟩ | ⟨no, stood⟩
      · exact .inl ⟨check, Or.inr ⟨found, none_⟩, mark⟩
      · exact .inr ⟨⟨no, none_⟩, stood⟩

/-- **`end_ipv4_bootstrap` gives up a place exactly when the `send_room` that gave it found the
check `.Unspecified`.** `calls` are any public calls since the constructors, and `check` is what
the last accepted `send_room` of the handle found. With that check the entry has no place after
the call, and before it the row held the permission and the send named 0.0.0.0. With any other
check the entry is as it was. Every other entry is as it was. -/
theorem public_end_ipv4_bootstrap_gives_up {initial before : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial before) {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next))
    {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (stands : entry.pending.len ≠ core.num.Usize.MAX) :
    ∃ check entry', calls.LastRoomFound handle check ∧
      UdpSplitEntryWritten p.udp before.sockets.udp.entries next.udp.entries slot entry entry' ∧
      (check = .Unspecified → entry'.pending.len = core.num.Usize.MAX ∧
        ∃ row a, (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row) ∧
          row.bootstrap = .Acquiring ∧ entry.pending.to.local = some a ∧ UdpUnspecified4 a) ∧
      (check ≠ .Unspecified → entry' = entry) := by
  obtain ⟨model, _, reached⟩ := public_net_constructed_reached start
  obtain ⟨es, read, at_⟩ := selected.read
  obtain ⟨_, _, _, _, _, last⟩ :=
    public_trace_ordered_replays (fun call _ reached _ => public_call_steps call reached) calls reached
  have wrote : UdpSplitEntryWritten p.udp before.sockets.udp.entries next.udp.entries slot entry (udpEntryEnded entry) := by
    cases socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran with
    | invalidHandle refused => rw [selected.selected] at refused; cases Library.ok_inj refused
    | noRow chosen _ entries | ended chosen _ entries =>
      obtain ⟨rfl, rfl⟩ := selected.unique chosen
      exact entries
  rcases calls.stands reached ⟨slot, selected.row, stands, es, entry, read, at_, selected.tag, rfl⟩ with
    ⟨check, found, mark⟩ | ⟨_, slot', _, stood, es', entry', read', at', _, isPending⟩
  · refine ⟨check, _, found, wrote, fun is => ?_, fun other => ?_⟩
    · have marked := mark.mpr is
      obtain ⟨row, there, made⟩ := last.udp.rooms es slot entry read at_ stands
      obtain ⟨held, a, asked, zero⟩ := made.mark marked
      exact ⟨by unfold udpEntryEnded; rw [ite_eq_left marked], row, a, there, held, asked, zero⟩
    · unfold udpEntryEnded; rw [ite_eq_right fun marked => other (mark.mp marked)]
  · -- The constructors give no place.
    have empty := (udpSocketTableInv_of_new p.storage.udpLayer.rows p.storage.udpEntries start.udpNew start.socketsNew).2
      es' read' slot' (List.getElem?_eq_some_iff.mp at').1
    obtain rfl := Option.some.inj (at'.symm.trans empty)
    rw [← isPending] at stood
    exact absurd (by simp only [sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]) stood

#print axioms public_end_ipv4_bootstrap_gives_up

end StackGlue.Poll
