import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Glue.PollTcpTableRanClose

/-! # `Tells`: `abort`, `remove_tcp` and `release_tcp` answering `Ok ()`

The `Ok ()` arms of `TellsTcp` for `.tcpAbort`, `.tcpRemove` and `.tcpRelease`.

Each theorem takes the clean host-row-to-entry tie for an `Abort` call emitted by `abort_at`
(since `ProgramOf` does not yet carry the invariant relating `entries[slot].opened` to
`host.rows[slot]`): if `g.nm handle = none` then `abort_at` refuses, and if `g.nm handle = some n`
then either `abort_at` took `Abort n` or it refused and `n` is already ended or user-ended on
record. For `release_tcp` when the host takes `Release nm`, that premise is unused and the
`[.released nm]` arm holds outright.

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostAnswer)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The host-call obligation for `abort_at` on `handle`: when the handle has no connection, the
abort is refused; when it has `n`, either the abort was taken on `n` or it was refused and `n` is
already ended or user-ended on record. -/
def AbortAtEnds (o : Offsets) (s : Settings) (r' : Records) (nm : Option TcpName)
    (who : TcpName) (ans : TcpHostAnswer) : Prop :=
  match nm with
  | none => ∃ e, ans = .Refused e
  | some n =>
    (who = n ∧ ans = .Taken) ∨
    ((∃ e, ans = .Refused e) ∧
      ConnectionNow o s r' n fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true)

private theorem ends_of_abortAtEnds {o : Offsets} {s : Settings} {r' : Records}
    {nm : Option TcpName} {who : TcpName} {ans : TcpHostAnswer}
    (hEnds : AbortAtEnds o s r' nm who ans) :
    Ends o s r' (userCalls (tcpHostEvents [(.inl (.Abort who, tcpNoOctets), .inl (ans, []))])) nm .aborted := by
  cases nm with
  | none =>
    obtain ⟨e, rfl⟩ := hEnds
    intro c hc
    simp only [userCalls_tcpHostEvents_cons_inl, userCalls_tcpHostEvents_nil, List.mem_singleton, userCallOf] at hc
    exact ⟨.Abort who, e, hc⟩
  | some n =>
    rcases hEnds with ⟨rfl, rfl⟩ | ⟨⟨e, rfl⟩, hConn⟩
    · exact .inl rfl
    · refine .inr ⟨?_, hConn⟩
      intro c hc
      simp only [userCalls_tcpHostEvents_cons_inl, userCalls_tcpHostEvents_nil, List.mem_singleton, userCallOf] at hc
      exact ⟨.Abort who, e, hc⟩

private theorem userCalls_pulls_nil {pulls : List (TcpSettleCall × TcpSettleAnswer)}
    (hPulls : ∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) :
    userCalls (tcpHostEvents pulls) = [] := by
  induction pulls with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨p, rfl⟩ := hPulls head (List.mem_cons_self ..)
    exact ih (fun c hc => hPulls c (List.mem_cons_of_mem _ hc))

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- The `Ok ()` arm of `TellsTcp` for `.tcpAbort`. -/
theorem tellsTcp_abort_ok (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {next : p.TcpTable}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Ok (), next))
    (named : tcpAbortCalls p.tcp before.sockets.tcp handle = ok calls)
    (r' : Records)
    (hEnds : ∀ who ans, calls = [(.inl (.Abort who, tcpNoOctets), .inl (ans, []))] →
      AbortAtEnds o s r' (g.nm handle) who ans)
    (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g (g.ending handle (some .aborted))
      (.tcpAbort handle (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, _, _, _, slot, _, who, ans, hRow, _, _, _, _, rfl, _⟩ :=
    public_tcp_abort_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨selectedSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  have hHeld : handle ∈ g.tcps := (program.tcps handle).mpr ⟨entry, tcpNamed_of_selected minted selected⟩
  exact ⟨hHeld, ends_of_abortAtEnds (hEnds who ans rfl), rfl⟩

/-- The `Ok ()` arm of `TellsTcp` for `.tcpRemove`. -/
theorem tellsTcp_remove_ok (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {next : p.Sockets}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    (named : tcpRemoveTcpCalls p.tcp before.sockets.tcp handle = ok calls)
    (r' : Records)
    (hEnds : ∀ who ans rest, calls = (.inl (.Abort who, tcpNoOctets), .inl (ans, [])) :: rest →
      AbortAtEnds o s r' (g.nm handle) who ans)
    (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g (g.withoutTcp handle)
      (.tcpRemove handle (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, _, _, _, slot, _, who, ans, pulls, settled, hRow, rfl, _, hPulls, _, _, _, _⟩ :=
    public_tcp_remove_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨selectedSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  have hHeld : handle ∈ g.tcps := (program.tcps handle).mpr ⟨entry, tcpNamed_of_selected minted selected⟩
  have hTail : userCalls (tcpHostEvents (pulls ++ [(.inr (.inl slot), .inr (.inl settled))])) = [] := by
    rw [userCalls_tcpHostEvents_append, userCalls_pulls_nil hPulls]; rfl
  have hCallsEq : userCalls (tcpHostEvents ((.inl (.Abort who, tcpNoOctets), .inl (ans, [])) ::
      (pulls ++ [(.inr (.inl slot), .inr (.inl settled))]))) =
      userCalls (tcpHostEvents [(.inl (.Abort who, tcpNoOctets), .inl (ans, []))]) := by
    rw [userCalls_tcpHostEvents_cons_inl, hTail]; rfl
  refine ⟨hHeld, ?_, rfl⟩
  rw [hCallsEq]
  exact ends_of_abortAtEnds (hEnds who ans _ rfl)

/-- The `Ok ()` arm of `TellsTcp` for `.tcpRelease`. -/
theorem tellsTcp_release_ok (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {next : p.Sockets}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    (named : tcpReleaseTcpCalls p.tcp before.sockets.tcp handle = ok calls)
    (r' : Records)
    (hEnds : ∀ pref who ans rest, calls = pref ++ (.inl (.Abort who, tcpNoOctets), .inl (ans, [])) :: rest →
      AbortAtEnds o s r' (g.nm handle) who ans)
    (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g (g.withoutTcp handle)
      (.tcpRelease handle (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, _, _, _, slot, _, hRow, _, _, _, _, hKind⟩ :=
    public_tcp_release_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨selectedSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selectedSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans read)
  have hNamed : TcpNamed before.sockets handle entry := tcpNamed_of_selected minted selected
  have hHeld : handle ∈ g.tcps := (program.tcps handle).mpr ⟨entry, hNamed⟩
  have hSock := program.tcp handle entry hNamed
  have hSlotEq : UScalar.cast .Usize handle.row = slot := by
    apply UScalar.eq_of_val_eq
    have hb := handle.row.hBounds
    have : (UScalar.cast .Usize handle.row : Usize).val = handle.row.val := by
      simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : handle.row.val < 2 ^ System.Platform.numBits)]
    exact this.trans selected.row.symm
  have hNameAt : sockets.tcp.TcpSockets.name_at p.tcp before.sockets.tcp slot = ok (g.nm handle) := by
    unfold sockets.tcp.TcpSockets.name_at
    rw [read, Std.bind_ok]
    have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
        ok (some entry) := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
      simpa using congrArg Result.ok selected.at_
    rw [hGet, Std.bind_ok, hSock.nm, hSlotEq]
    cases entry.opened <;> rfl
  refine ⟨hHeld, rfl, ?_⟩
  rcases hKind with ⟨nm, hNa, rfl⟩ | ⟨pref, who, ans, pulls, settled, hPref, rfl, _, hPulls⟩
  · have hEq : g.nm handle = some nm := Library.ok_inj (hNameAt.symm.trans hNa)
    rw [hEq]
    exact .inl rfl
  · have hTail : userCalls (tcpHostEvents (pulls ++ [(.inr (.inl slot), .inr (.inl settled))])) = [] := by
      rw [userCalls_tcpHostEvents_append, userCalls_pulls_nil hPulls]; rfl
    have hAbortEq : userCalls (tcpHostEvents ((.inl (.Abort who, tcpNoOctets), .inl (ans, [])) ::
        (pulls ++ [(.inr (.inl slot), .inr (.inl settled))]))) =
        userCalls (tcpHostEvents [(.inl (.Abort who, tcpNoOctets), .inl (ans, []))]) := by
      rw [userCalls_tcpHostEvents_cons_inl, hTail]; rfl
    rcases hPref with ⟨rfl, hNa⟩ | ⟨nm, hNa, rfl⟩
    · have hEq : g.nm handle = none := Library.ok_inj (hNameAt.symm.trans hNa)
      rw [hEq]
      simp only [List.nil_append, hAbortEq]
      have hE := ends_of_abortAtEnds (hEnds [] who ans _ rfl)
      rw [hEq] at hE
      exact hE
    · have hEq : g.nm handle = some nm := Library.ok_inj (hNameAt.symm.trans hNa)
      rw [hEq]
      refine .inr ⟨.ConnectionDoesNotExist,
        userCalls (tcpHostEvents [(.inl (.Abort who, tcpNoOctets), .inl (ans, []))]), ?_, ?_⟩
      · simp only [List.singleton_append, userCalls_tcpHostEvents_cons_inl, hAbortEq]; rfl
      · have hE := ends_of_abortAtEnds (hEnds [_] who ans _ rfl)
        rw [hEq] at hE
        exact hE

#print axioms tellsTcp_abort_ok
#print axioms tellsTcp_remove_ok
#print axioms tellsTcp_release_ok

end StackAccept
