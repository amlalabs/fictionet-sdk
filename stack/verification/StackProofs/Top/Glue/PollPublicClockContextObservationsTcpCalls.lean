import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable

/-! # Public TCP calls that keep every socket keep the TCP table ready

A handle whose tag no entry carries is refused and changes nothing. Every other
call here keeps the count of named sockets and the tags. With a socket named
the table asks the TCP host itself for its deadline, so nothing else is needed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

section

variable {TM TE B G C O : Type}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable {tcp : sockets.TcpMemory TM TE B G C O}

/-- The count of named sockets and the tags are the same. -/
structure TcpTableKept (tcp : sockets.TcpMemory TM TE B G C O) (before after : TcpSocks) : Prop where
  count : after.count = before.count
  tags : TcpTagsKept tcp before after

theorem TcpTableKept.same {before after : TcpSocks} (count : after.count = before.count)
    (entries : after.entries = before.entries) : TcpTableKept tcp before after :=
  ⟨count, .of_meta fun es read => ⟨es, entries ▸ read, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩⟩

theorem TcpTableKept.refl (ts : TcpSocks) : TcpTableKept tcp ts ts := .same rfl rfl

theorem TcpTableKept.trans {a b c : TcpSocks} (first : TcpTableKept tcp a b) (second : TcpTableKept tcp b c) :
    TcpTableKept tcp a c :=
  ⟨second.count.trans first.count, first.tags.trans second.tags⟩

theorem TcpTableKept.of_meta {before after : TcpSocks}
    (kept : after.set = before.set ∧ after.count = before.count ∧ TcpEntriesMetaEq tcp before after) :
    TcpTableKept tcp before after := ⟨kept.2.1, .of_meta kept.2.2⟩

/-- What a call with `handle` does to the table: nothing when the handle names
no socket, and in every case the count and the tags stay. -/
structure TcpCallKept (tcp : sockets.TcpMemory TM TE B G C O) (handle : sockets.TcpHandle)
    (before after : TcpSocks) : Prop where
  refused : sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Err ()) → after = before
  kept : TcpTableKept tcp before after

/-- With no socket named, a handle with a tag is refused. -/
theorem TcpEntriesCounted.refuses {ts : TcpSocks} {handle : sockets.TcpHandle} (counted : TcpEntriesCounted tcp ts)
    (none : ts.count = 0#usize) (tag : handle.tag ≠ 0#u64) :
    sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Err ()) := by
  obtain ⟨es, read, count, _⟩ := counted.read
  have zero : tcpTagged es.val = 0 := by rw [← count, none]; rfl
  unfold tcpTagged at zero
  rw [List.countP_eq_zero] at zero
  refine tcpSockets_row_of_err_of_ne read fun e h eq => ?_
  have := zero e (List.mem_of_getElem? h)
  have : e.tag = 0#u64 := by simpa only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not] using this
  exact tag (eq ▸ this)

/-- A call with a tagged handle that keeps the table keeps it ready. -/
theorem TcpTableReady.call {before after : TcpSocks} {handle : sockets.TcpHandle} (ready : TcpTableReady tcp before)
    (tag : handle.tag ≠ 0#u64) (call : TcpCallKept tcp handle before after) : TcpTableReady tcp after := by
  refine ⟨ready.entries.keep call.kept.count call.kept.tags, fun none quiet => ?_⟩
  have start := call.kept.count.symm.trans none
  have same := call.refused (ready.entries.refuses start tag)
  rw [same] at quiet ⊢
  exact ready.resting start quiet

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

private theorem drop_room_kept {ts after : TcpSocks} {slot : Usize}
    (run : sockets.tcp_calls.TcpSockets.drop_room tcp ts slot = ok after) : TcpTableKept tcp ts after := by
  unfold sockets.tcp_calls.TcpSockets.drop_room at run
  obtain ⟨⟨es, back⟩, borrowed, run⟩ := Library.bind_ok_inv run
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
      ok (es[slot]?, fun y => es.set_opt slot y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  simp only [uncurry_apply_pair] at run
  rw [get, Std.bind_ok] at run
  simp only [uncurry_apply_pair] at run
  cases at_ : es[slot]? with
  | none =>
    rw [at_] at run; cases Library.ok_inj run
    exact ⟨rfl, tcp_entry_written_tags tcpEntries borrowed (next := none) rfl fun _ _ _ h => by cases h⟩
  | some e =>
    rw [at_] at run; cases Library.ok_inj run
    refine ⟨rfl, tcp_entry_written_tags tcpEntries borrowed (next := some { e with room := 0#usize }) rfl
      fun old h new eq => ?_⟩
    cases Option.some.inj (at_.symm.trans h); cases eq
    exact ⟨rfl, id⟩

/-- `listen` keeps the table. -/
theorem tcp_listen_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle endpoint = ok (answer, after)) :
    TcpCallKept tcp handle ts after := by
  refine ⟨fun refused => ?_, .of_meta (tcpSockets_listen_metaEq tcpEntries run)⟩
  unfold sockets.tcp_calls.TcpSockets.listen at run
  rw [refused, Std.bind_ok] at run
  exact (Library.ok_pair_inj run).2.symm

/-- `set_options` keeps the table. -/
theorem tcp_set_options_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {answer} (run : sockets.tcp.TcpSockets.set_options tcp ts handle options = ok (answer, after)) :
    TcpCallKept tcp handle ts after := by
  refine ⟨fun refused => ?_, .of_meta (tcpSockets_set_options_metaEq tcpEntries run)⟩
  unfold sockets.tcp.TcpSockets.set_options at run
  rw [refused, Std.bind_ok] at run
  exact (Library.ok_pair_inj run).2.symm

/-- `close` keeps the table. -/
theorem tcp_close_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts handle = ok (answer, after)) :
    TcpCallKept tcp handle ts after := by
  unfold sockets.tcp_calls.TcpSockets.close at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run
    exact ⟨fun _ => rfl, .refl ts⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨mid, dropped, run⟩ := Library.bind_ok_inv run
    refine (drop_room_kept tcpEntries dropped).trans ?_
    obtain ⟨⟨o, host⟩, _, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => cases (Library.ok_pair_inj run).2; exact .same rfl rfl
    | some res =>
      obtain ⟨⟨_, gone⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      split at run
      · cases (Library.ok_pair_inj run).2; exact .same rfl rfl
      · unfold sockets.tcp.TcpSockets.mark_input at run
        rw [Std.bind_ok] at run
        cases (Library.ok_pair_inj run).2; exact .same rfl rfl

/-- `abort` keeps the table. -/
theorem tcp_abort_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (run : sockets.tcp_calls.TcpSockets.abort tcp ts handle = ok (answer, after)) :
    TcpCallKept tcp handle ts after := by
  unfold sockets.tcp_calls.TcpSockets.abort at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run
    exact ⟨fun _ => rfl, .refl ts⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨mid, dropped, run⟩ := Library.bind_ok_inv run
    refine (drop_room_kept tcpEntries dropped).trans ?_
    obtain ⟨⟨o, host⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, called⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · unfold sockets.tcp.TcpSockets.mark_input at run
      rw [Std.bind_ok] at run
      cases (Library.ok_pair_inj run).2; exact .same rfl rfl
    · cases (Library.ok_pair_inj run).2; exact .same rfl rfl

/-- `send_written` keeps the table. -/
theorem tcp_send_written_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {n : Usize} {answer}
    (run : sockets.tcp_data.TcpSockets.send_written tcp ts handle n = ok (answer, after)) :
    TcpCallKept tcp handle ts after := by
  unfold sockets.tcp_data.TcpSockets.send_written at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact ⟨fun _ => rfl, .refl ts⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    obtain ⟨⟨room, epoch⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨mid, dropped, run⟩ := Library.bind_ok_inv run
    refine (drop_room_kept tcpEntries dropped).trans ?_
    split at run
    · cases (Library.ok_pair_inj run).2; exact .refl _
    · split at run
      · cases (Library.ok_pair_inj run).2; exact .refl _
      · obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
        cases named with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
          obtain ⟨_, rfl⟩ := run; exact .refl _
        | Ok nm =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
            sockets.tcp.TcpSockets.mark_input] at run
          obtain ⟨⟨said, _⟩, _, run⟩ := Library.bind_ok_inv run
          cases said <;> (cases (Library.ok_pair_inj run).2; exact .same rfl rfl)

/-- The room `send_room` lends, given back, keeps the table. -/
theorem tcp_send_room_kept {ts : TcpSocks} {handle : sockets.TcpHandle} {first : Slice U8} {back}
    (run : sockets.tcp_data.TcpSockets.send_room tcp ts handle = ok (.Ok first, back)) (written) :
    TcpCallKept tcp handle ts (back written) := by
  unfold sockets.tcp_data.TcpSockets.send_room at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).1
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
    cases named with
    | Err _ => cases (Library.ok_pair_inj run).1
    | Ok nm =>
      obtain ⟨may, _, run⟩ := Library.bind_ok_inv run
      cases may with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        cases (Library.ok_pair_inj run).1
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨room, _⟩, _, run⟩ := Library.bind_ok_inv run
        cases room with
        | none => cases (Library.ok_pair_inj run).1
        | some p =>
          obtain ⟨front, second⟩ := p
          simp only [uncurry_apply_pair] at run
          obtain ⟨empty, _, run⟩ := Library.bind_ok_inv run
          cases empty with
          | true =>
            simp only [↓reduceIte] at run
            cases (Library.ok_pair_inj run).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨⟨es, give⟩, borrowed, run⟩ := Library.bind_ok_inv run
            have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
                ok (es[slot]?, fun y => es.set_opt slot y) := by
              unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
            simp only [uncurry_apply_pair] at run
            rw [get, Std.bind_ok] at run
            simp only [uncurry_apply_pair] at run
            cases at_ : es[slot]? with
            | none =>
              rw [at_] at run
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
              exact ⟨rfl, tcp_entry_written_tags tcpEntries borrowed (next := none) rfl fun _ _ _ h => by cases h⟩
            | some e =>
              rw [at_] at run
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
              refine ⟨rfl, tcp_entry_written_tags tcpEntries borrowed
                (next := some { e with room := Slice.len front, room_epoch := ts.epoch }) rfl fun old h new eq => ?_⟩
              cases Option.some.inj (at_.symm.trans h); cases eq
              exact ⟨rfl, id⟩

/-- `send_slice` keeps the table. -/
theorem tcp_send_slice_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {data : Slice U8} {answer}
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts handle data = ok (answer, after)) :
    TcpCallKept tcp handle ts after := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact ⟨fun _ => rfl, .refl ts⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    obtain ⟨mid, dropped, run⟩ := Library.bind_ok_inv run
    have first : TcpTableKept tcp ts mid := by
      split at dropped
      · exact drop_room_kept tcpEntries dropped
      · cases Library.ok_inj dropped; exact .refl _
    refine first.trans ?_
    obtain ⟨⟨sent, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases sent with
    | Err _ => cases (Library.ok_pair_inj run).2; exact .same rfl rfl
    | Ok count =>
      simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
      split at run <;> (cases (Library.ok_pair_inj run).2; exact .same rfl rfl)

omit tcpEntries in
/-- `consume` keeps the table. -/
theorem tcp_consume_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {n : Usize} {answer}
    (run : sockets.tcp_data.TcpSockets.consume tcp ts handle n = ok (answer, after)) :
    TcpCallKept tcp handle ts after := by
  unfold sockets.tcp_data.TcpSockets.consume at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact ⟨fun _ => rfl, .refl ts⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
    cases named with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
      obtain ⟨_, rfl⟩ := run; exact .refl _
    | Ok nm =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at run
      split at run
      · cases (Library.ok_pair_inj run).2; exact .refl _
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        split at run
        · cases (Library.ok_pair_inj run).2; exact .refl _
        · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).2; exact .same rfl rfl

omit tcpEntries in
/-- `recv_slice` keeps the table. -/
theorem tcp_recv_slice_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {out out' : Slice U8} {answer}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts handle out = ok (answer, after, out')) :
    TcpCallKept tcp handle ts after := by
  have into {slot : Usize} {answer} (run : sockets.tcp_data.TcpSockets.read_into tcp ts slot out = ok (answer, after, out')) :
      TcpTableKept tcp ts after := by
    unfold sockets.tcp_data.TcpSockets.read_into at run
    obtain ⟨⟨read, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases read with
    | Ok p =>
      obtain ⟨_, owes⟩ := p
      simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
      split at run <;> (cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact .same rfl rfl)
    | Err =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact .same rfl rfl
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact ⟨fun _ => rfl, .refl ts⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact into run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact .refl _
      · exact into run

private theorem finish_open_kept {a b : TcpSocks} {slot : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {endpoint : sockets.ListenEndpoint} (run : sockets.tcp.TcpSockets.finish_open tcp a slot nm endpoint = ok b) :
    TcpTableKept tcp a b := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  pop run
  obtain ⟨⟨es, back⟩, borrowed, run⟩ := Library.bind_ok_inv run
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
      ok (es[slot]?, fun y => es.set_opt slot y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  simp only [uncurry_apply_pair] at run
  rw [get, Std.bind_ok] at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨t, _⟩, write, run⟩ := Library.bind_ok_inv run
  have wrote : TcpTableKept tcp a { a with entries := t } := by
    cases at_ : es[slot]? with
    | none =>
      rw [at_] at write; cases (Library.ok_pair_inj write).1
      exact ⟨rfl, tcp_entry_written_tags tcpEntries borrowed (next := none) rfl fun _ _ _ h => by cases h⟩
    | some e =>
      rw [at_] at write; cases (Library.ok_pair_inj write).1
      refine ⟨rfl, tcp_entry_written_tags tcpEntries borrowed
        (next := some { e with opened := some nm.generation, listen := endpoint, icmp := none, abandoned := 0#u64, room := 0#usize })
        rfl fun old h new eq => ?_⟩
      cases Option.some.inj (at_.symm.trans h); cases eq
      exact ⟨rfl, id⟩
  simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
  obtain ⟨_, count, entries⟩ := tcpSockets_give_changed_keeps_meta run
  exact wrote.trans (.same count entries)

private theorem open_active_once_kept {a b : TcpSocks} {slot : Usize} {ends : sockets.tcp_calls.Active} {answer}
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp a slot ends = ok (answer, b)) : TcpTableKept tcp a b := by
  unfold sockets.tcp_calls.TcpSockets.open_active_once at run
  obtain ⟨⟨said, host⟩, _, run⟩ := Library.bind_ok_inv run
  cases said with
  | Named _ | Taken | Received _ | Status _ => cases (Library.ok_pair_inj run).2; exact .same rfl rfl
  | Refused e =>
    refine TcpTableKept.trans (b := { a with host }) (.same rfl rfl) ?_
    simp only [uncurry_apply_pair] at run
    unfold sockets.tcp_calls.TcpSockets.open_refused at run
    obtain ⟨again, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨more, mid⟩, pull, run⟩ := Library.bind_ok_inv run
      have first : TcpTableKept tcp { a with host } mid := .of_meta (tcpSockets_pull_reports_metaEq tcpEntries pull)
      cases more with
      | true =>
        obtain ⟨⟨said, _⟩, _, run⟩ := Library.bind_ok_inv run
        cases said <;> (cases (Library.ok_pair_inj run).2; exact first.trans (.same rfl rfl))
      | false => cases (Library.ok_pair_inj run).2; exact first
    · cases (Library.ok_pair_inj run).2; exact .refl _

private theorem retry_ephemeral_kept {slot : Usize} : ∀ (a : TcpSocks) (ends : sockets.tcp_calls.Active) (tries : U32) res,
    sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp a slot ends tries = ok res → TcpTableKept tcp a res.2 := by
  apply sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.fixpoint_induct tcp slot
    (motive := fun loop => ∀ a ends tries res, loop a ends tries = ok res → TcpTableKept tcp a res.2)
  · exact Loop.answers_admissible3 _
  · intro loop ih a ends tries res run
    dsimp only at run
    pop run
    split at run
    · pop run; pop run
      obtain ⟨⟨r, mid⟩, once, run⟩ := Library.bind_ok_inv run
      have first := open_active_once_kept tcpEntries once
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨mid', r', more⟩, kind, last⟩ := Library.bind_ok_inv run
      have same : mid' = mid := by
        cases r with
        | Ok _ => exact (Prod.mk.inj (Library.ok_inj kind)).1.symm
        | Err _ =>
          obtain ⟨_, _, kind⟩ := Library.bind_ok_inv kind
          exact (Prod.mk.inj (Library.ok_inj kind)).1.symm
      subst same
      simp only [uncurry_apply_pair] at last
      split at last
      · exact first.trans (ih _ _ _ _ last)
      · cases Library.ok_inj last; exact first
    · cases Library.ok_inj run; exact .refl _

/-- `connect` keeps the table. -/
theorem tcp_connect_kept {ts after : TcpSocks} {handle : sockets.TcpHandle} {cx cx' : iface.context.Context}
    {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts handle cx remote endpoint = ok (answer, after, cx')) :
    TcpCallKept tcp handle ts after := by
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact ⟨fun _ => rfl, .refl ts⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    obtain ⟨state, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨may, _, run⟩ := Library.bind_ok_inv run
    cases may with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact .refl _
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ends, _, run⟩ := Library.bind_ok_inv run
      cases ends with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        obtain ⟨_, rfl, _⟩ := run; exact .refl _
      | Ok val =>
        obtain ⟨source, drawn⟩ := val
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨abort, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨mid, aborted, run⟩ := Library.bind_ok_inv run
        have first : TcpTableKept tcp ts mid := by
          split at aborted
          · unfold sockets.tcp_calls.TcpSockets.abort_before_open at aborted
            obtain ⟨⟨_, _⟩, _, aborted⟩ := Library.bind_ok_inv aborted
            simp only [uncurry_apply_pair] at aborted
            obtain ⟨⟨_, _⟩, _, aborted⟩ := Library.bind_ok_inv aborted
            simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input] at aborted
            split at aborted <;> (cases Library.ok_inj aborted; exact .same rfl rfl)
          · cases Library.ok_inj aborted; exact .refl _
        refine first.trans ?_
        pop run
        obtain ⟨host, _, run⟩ := Library.bind_ok_inv run
        refine TcpTableKept.trans (b := { mid with host }) (.same rfl rfl) ?_
        obtain ⟨⟨opened, next⟩, open_, run⟩ := Library.bind_ok_inv run
        have second : TcpTableKept tcp { mid with host } next := by
          unfold sockets.tcp_calls.TcpSockets.open_active at open_
          obtain ⟨⟨once, mid2⟩, ran, open_⟩ := Library.bind_ok_inv open_
          have one := open_active_once_kept tcpEntries ran
          cases once with
          | Ok _ => cases (Library.ok_pair_inj open_).2; exact one
          | Err te =>
            cases te <;> try (cases (Library.ok_pair_inj open_).2; exact one)
            simp only [uncurry_apply_pair] at open_
            split at open_
            · exact one.trans (retry_ephemeral_kept tcpEntries _ _ _ _ open_)
            · cases (Library.ok_pair_inj open_).2; exact one
        refine second.trans ?_
        cases opened with
        | Ok nm =>
          simp only [uncurry_apply_pair] at run
          pop run
          obtain ⟨last, finish, run⟩ := Library.bind_ok_inv run
          cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
          exact finish_open_kept tcpEntries finish
        | Err te => cases te <;> (cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact .refl _)

end

#print axioms TcpTableReady.call
#print axioms tcp_connect_kept

end StackGlue.Poll
