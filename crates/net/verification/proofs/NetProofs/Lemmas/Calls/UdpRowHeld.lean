import NetProofs.Lemmas.Calls.UdpRow
import StackProofs.Effect.AddTcp
import StackProofs.Effect.AddUdp
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollPublicUdpCheckedBindEphemeral
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # A new UDP row while a call holds it

`net.bind_udp` adds a row, sets its options and binds it, and gives it back if the bind is refused.
Here is what each of those stack calls does to the row, on a well-formed table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The UDP table of a reached state is well formed. -/
theorem udp_table_of {p : PublicProfile} {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    UdpSocketOccupiedTable p.udp state.sockets.udp m.udpRows := reached.udp.carrier.table

/-- What a search leaves of the entries it passed: each is as it was, or was a closed socket's and is free. -/
structure UdpPassed (entries final : Slice sockets.UdpEntry) : Prop where
  length : final.val.length = entries.val.length
  rows : ∀ i : Usize, final[i]? = entries[i]? ∨
    ∃ e : sockets.UdpEntry, entries[i]? = some e ∧ e.state = .Leaving ∧ final[i]? = some { e with state := .Free }

theorem UdpPassed.refl (entries : Slice sockets.UdpEntry) : UdpPassed entries entries := ⟨rfl, fun _ => .inl rfl⟩

theorem UdpPassed.trans {a b c : Slice sockets.UdpEntry} (first : UdpPassed a b) (next : UdpPassed b c) :
    UdpPassed a c where
  length := next.length.trans first.length
  rows i := by
    rcases next.rows i with same | ⟨e, was, leaving, now⟩
    · exact (first.rows i).imp same.trans fun ⟨e, was, leaving, now⟩ => ⟨e, was, leaving, same.trans now⟩
    · rcases first.rows i with same | ⟨_, _, _, freed⟩
      · exact .inr ⟨e, same.symm.trans was, leaving, now⟩
      · cases was.symm.trans freed; cases leaving

/-- Such a row, by use and generation. -/
theorem UdpPassed.beside {entries final : Slice sockets.UdpEntry} (passed : UdpPassed entries final) (i : Usize) :
    UdpRowBeside entries[i]? final[i]? := by
  rcases passed.rows i with same | ⟨e, was, leaving, now⟩
  · exact .inl (congrArg _ same)
  · exact .inr ⟨e.generation, e.tag, by rw [was, Option.map_some, udpUse, leaving], by rw [now]; rfl⟩

/-- One step of an add's walk. -/
theorem reclaimed {p : PublicProfile} {capacity at_ : Usize} {before mid : p.UdpTable}
    (table : UdpSocketOccupiedTable p.udp before capacity) (inside : at_ < capacity)
    (run : sockets.udp.UdpSockets.free_if_settled p.udp before at_ = ok mid) :
    UdpSocketOccupiedTable p.udp mid capacity ∧
    ∃ entries final, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
      p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref mid.entries = ok final ∧ UdpPassed entries final := by
  obtain ⟨entries, read, length, _, _⟩ := table.backing
  have bound : at_.val < entries.val.length := by rw [← Slice.length, length]; exact inside
  have found : entries[at_]? = some entries.val[at_.val] := by
    rw [slice_getElem?_eq_val, List.getElem?_eq_getElem bound]
  obtain ⟨_, _, branch⟩ := udpSockets_reclaim_exact p.storage.udpLayer.rows p.storage.udpEntries read found run
  refine ⟨branch.preserves_occupancy table read found, ?_⟩
  cases branch with
  | kept _ same => subst mid; exact ⟨entries, entries, read, read, .refl _⟩
  | freed leaving _ _ afterRead _ _ =>
    refine ⟨entries, _, read, afterRead, by simp, fun i => ?_⟩
    by_cases here : i = at_
    · subst i
      exact .inr ⟨_, found, leaving, slice_set_opt_some_getElem?_self _ _ _ bound⟩
    · exact .inl (slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm here))

/-- The table after a row that an add does not take. -/
theorem passed_table {p : PublicProfile} {capacity : Usize} {mid next : p.UdpTable} {entries}
    (table : UdpSocketOccupiedTable p.udp mid capacity)
    (midRead : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref mid.entries = ok entries)
    (nextRead : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref next.entries = ok entries)
    (fields : next = { mid with entries := next.entries }) : UdpSocketOccupiedTable p.udp next capacity := by
  obtain ⟨seen, ref, length, count, facts⟩ := table.backing
  cases Library.ok_inj (ref.symm.trans midRead)
  have nextLayer := congrArg sockets.udp.UdpSockets.udp fields
  have nextSet := congrArg sockets.udp.UdpSockets.set fields
  have nextCount := congrArg sockets.udp.UdpSockets.count fields
  exact ⟨by rw [nextLayer]; exact table.rowCount, _, nextRead, length, by rw [nextCount]; exact count,
    fun i e bound found => by rw [nextSet, nextLayer]; exact facts i e bound found⟩

/-- The row of `h` was not in use in `before`. In `table`, `h` names it and it has queued nothing. -/
structure UdpRowHeld {p : PublicProfile} (before table : p.UdpTable) (h : sockets.UdpHandle)
    (entries final : Slice sockets.UdpEntry) (old new : sockets.UdpEntry) : Prop where
  turned : UdpRowTurned .Named before table h entries final old new
  tag : new.tag = h.tag
  empty : ∀ sock, (udpRowsOf p.udp).row table.udp.rows (UScalar.cast .Usize h.row) = ok (some sock) →
    sock.tx.len = 0#usize

/-- A step before the walk went on is not seen. -/
private theorem UdpRowHeld.earlier {p : PublicProfile} {before next after : p.UdpTable} {h : sockets.UdpHandle}
    {first between entries final : Slice sockets.UdpEntry} {old new : sockets.UdpEntry}
    (held : UdpRowHeld next after h entries final old new)
    (nextRead : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref next.entries = ok between)
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok first)
    (passed : UdpPassed first between) : ∃ was, UdpRowHeld before after h first final was new := by
  cases Library.ok_inj (nextRead.symm.trans held.turned.read)
  have others : ∀ i : Usize, i ≠ UScalar.cast .Usize h.row → UdpRowBeside first[i]? final[i]? := fun i other =>
    (passed.beside i).trans (held.turned.others i other)
  have inside := passed.length ▸ held.turned.inside
  have here := held.turned.was
  rcases passed.rows (UScalar.cast .Usize h.row) with same | ⟨e, was, leaving, now⟩
  · exact ⟨old, { held with turned := { held.turned with read, inside, was := same ▸ here, others } }⟩
  · rw [now] at here
    subst here
    exact ⟨e, { held with
      turned := { held.turned with
        read, inside, was := by rw [was]; rfl, unnamed := by rw [leaving]; nofun, grown := held.turned.grown, others } }⟩

/-- The walk of an add that answers a handle leaves its row held. -/
private theorem scanned {p : PublicProfile} {capacity start : Usize} {before after : p.UdpTable} {answer}
    (walk : UdpAddScan p.udp capacity before start answer after)
    (table : UdpSocketOccupiedTable p.udp before capacity) :
    ∀ h, answer = .Ok h → start.val ≤ (UScalar.cast .Usize h.row : Usize).val ∧
      (UScalar.cast .Usize h.row : Usize).val < capacity.val ∧ ∃ entries final old new, UdpRowHeld before after h entries final old new := by
  induction walk with
  | end_ _ => nofun
  | @passed before mid next after at_ nextIndex answer inside advance reclaim read fields _ ih =>
    intro h named
    obtain ⟨midTable, entries, midEntries, beforeRead, midRead, step⟩ := reclaimed table inside reclaim
    obtain ⟨_, _, midRead', _, _, nextRead⟩ := read
    cases Library.ok_inj (midRead.symm.trans midRead')
    obtain ⟨from_, below, _, final, _, new, held⟩ := ih (passed_table midTable midRead nextRead fields) h named
    have advanced := Library.add_val advance
    obtain ⟨was, done⟩ := held.earlier nextRead beforeRead step
    exact ⟨by simp only [UScalar.ofNatCore_val_eq] at advanced; omega, below, entries, final, was, new, done⟩
  | @unrepresentable before mid next after at_ nextIndex answer generation tag inside advance reclaim width mint _ ih =>
    -- No later row has a number either.
    intro h named
    obtain ⟨from_, _⟩ := ih (mint.keeps_occupancy (reclaimed table inside reclaim).1) h named
    have advanced := Library.add_val advance
    obtain ⟨_, fits⟩ := row_u32_of_cast h.row
    cases Library.ok_inj ((row_u32_narrow width
      (by simp only [UScalar.ofNatCore_val_eq] at advanced; omega)).symm.trans fits)
  | @returned before mid after at_ generation tag row inside reclaim width mint =>
    intro h named
    cases named
    obtain ⟨midTable, entries, midEntries, beforeRead, midRead, step⟩ := reclaimed table inside reclaim
    obtain ⟨_, old, midRead', was, free, _, grown, written⟩ := mint.slots
    cases Library.ok_inj (midRead.symm.trans midRead')
    have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val midEntries at_).symm.trans was)).1
    cases row_u32_cast_back width
    have held : UdpRowHeld mid after ⟨tag, row⟩ midEntries _ old (udpMintedEntry generation tag) :=
      { turned :=
          { read := midRead
            left := written
            inside := Nat.le_of_lt bound
            was := by rw [was]; rfl
            unnamed := by rw [free]; nofun
            now := slice_set_opt_some_getElem?_self _ _ _ bound
            state := rfl
            grown
            others := fun i other => .inl (by rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other)]) }
        tag := rfl
        empty := by
          obtain ⟨_, ref, _, _, facts⟩ := midTable.backing
          cases Library.ok_inj (ref.symm.trans midRead)
          have known := facts _ old inside was
          rw [free] at known
          rw [congrArg sockets.udp.UdpSockets.udp mint.fields]
          exact known.2 }
    obtain ⟨was, done⟩ := held.earlier midRead beforeRead step
    exact ⟨le_rfl, inside, entries, _, was, _, done⟩

/-- The search of a table with no free row passes every entry, where each row has a number. -/
private theorem passed_all {p : PublicProfile} {capacity start : Usize} {before after : p.UdpTable} {answer} {row : U32}
    (walk : UdpAddScan p.udp capacity before start answer after)
    (table : UdpSocketOccupiedTable p.udp before capacity) (named : sockets.row_u32 capacity = ok (some row)) :
    answer = .Err () → ∃ entries final,
      p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
      p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok final ∧ UdpPassed entries final := by
  induction walk with
  | end_ =>
    obtain ⟨entries, read, _⟩ := table.backing
    exact fun _ => ⟨entries, entries, read, read, .refl _⟩
  | passed inside _ reclaim read fields _ ih =>
    intro full
    obtain ⟨midTable, entries, _, beforeRead, midRead, step⟩ := reclaimed table inside reclaim
    obtain ⟨_, _, midRead', _, _, nextRead⟩ := read
    cases Library.ok_inj (midRead.symm.trans midRead')
    obtain ⟨_, final, again, left, rest⟩ := ih (passed_table midTable midRead nextRead fields) full
    cases Library.ok_inj (nextRead.symm.trans again)
    exact ⟨entries, final, beforeRead, left, step.trans rest⟩
  | unrepresentable inside _ _ narrow =>
    cases Library.ok_inj ((row_u32_narrow narrow (Nat.le_of_lt inside)).symm.trans named)
  | returned => nofun

/-- The row an `add_udp` gave is held. -/
theorem udp_row_held {p : PublicProfile} {ss next : p.Sockets} {h : sockets.UdpHandle} {capacity}
    (table : UdpSocketOccupiedTable p.udp ss.udp capacity)
    (added : sockets.SocketSet.add_udp p.tcp p.udp ss = ok (.Ok h, next)) :
    ∃ entries final old new, UdpRowHeld ss.udp next.udp h entries final old new := by
  obtain ⟨_, did, _, _⟩ :=
    socketSet_add_udp_native_exact p.storage.udpLayer.rows p.storage.udpEntries p.storage.udpGrow table added
  cases did with
  | free scan => exact (scanned scan table h rfl).2.2
  | made scan searched grown one room last named =>
    obtain ⟨_, named⟩ := named
    obtain ⟨first, seen, read, readSeen, passed⟩ := passed_all scan table named rfl
    obtain ⟨from_, below, entries, final, old, new, held⟩ := scanned last room h rfl
    obtain ⟨_, again, are⟩ := grown.storage.entries seen readSeen
    cases Library.ok_inj (again.symm.trans held.turned.read)
    obtain ⟨_, readSeen', length, _⟩ := searched.backing
    cases Library.ok_inj (readSeen.symm.trans readSeen')
    have end_ : (UScalar.cast .Usize h.row : Usize).val = seen.val.length := by
      rw [← Slice.length, length]; omega
    -- The row is the one the table grew by.
    have empty : old = .EMPTY := by
      rw [← held.turned.was, slice_getElem?_eq_val, are, end_, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    subst empty
    refine ⟨first, final, .EMPTY, new, { held with turned := { held.turned with
      read
      inside := by rw [← passed.length, end_]
      was := by rw [slice_getElem?_eq_val, List.getElem?_eq_none (by rw [← passed.length, end_])]; rfl
      others := fun i other => ?_ } }⟩
    refine (passed.beside i).trans ?_
    have beside := held.turned.others i other
    rw [slice_getElem?_eq_val entries, are] at beside
    by_cases old_ : i.val < seen.val.length
    · rwa [List.getElem?_append_left old_, ← slice_getElem?_eq_val] at beside
    · have past : seen.val.length < i.val := by
        refine Nat.lt_of_le_of_ne (Nat.le_of_not_lt old_) fun same => other (UScalar.eq_of_val_eq ?_)
        rw [end_, same]
      rw [List.getElem?_append_right (Nat.le_of_not_lt old_), List.getElem?_eq_none (by simp; omega)] at beside
      rwa [slice_getElem?_eq_val seen, List.getElem?_eq_none (Nat.le_of_not_lt old_)]

/-- The handle names the row it holds. -/
theorem UdpRowHeld.names {p : PublicProfile} {before table : p.UdpTable} {h : sockets.UdpHandle}
    {entries final old new} (held : UdpRowHeld before table h entries final old new) (minted : h.tag ≠ 0#u64) :
    UdpNames table h :=
  ⟨minted, udp_row_found held.turned.left held.turned.now held.tag, final, new, held.turned.left, held.turned.now,
    held.turned.state⟩

/-- Setting the row's options, taken or refused, keeps what it holds. -/
theorem UdpRowHeld.set_options {p : PublicProfile} {before table kept : p.UdpTable} {h : sockets.UdpHandle}
    {entries final old new options answer} (held : UdpRowHeld before table h entries final old new)
    (ran : sockets.udp_calls.UdpSockets.set_options p.udp table h options = ok (answer, kept)) :
    ∃ last now, UdpRowHeld before kept h entries last old now := by
  cases (udp_set_options_of_run p.storage.udpEntries ran).1 with
  | stale _ same => cases same; exact ⟨_, _, held⟩
  | zeroHop _ _ _ same => cases same; exact ⟨_, _, held⟩
  | set slot entry found _ fields written =>
    cases Library.ok_inj (found.symm.trans (udp_row_found held.turned.left held.turned.now held.tag))
    obtain ⟨es, last, read, left, here, eq⟩ := written
    cases Library.ok_inj (read.symm.trans held.turned.left)
    cases ((slice_getElem?_eq_val _ _).trans here).symm.trans held.turned.now
    have bound := (List.getElem?_eq_some_iff.mp here).1
    refine ⟨last, { new with hop_limit := options.hop_limit, df_mode := options.df_mode },
      { turned :=
          { held.turned with
            left
            now := by rw [slice_getElem?_eq_val, eq]; exact List.getElem?_set_self bound
            state := held.turned.state
            grown := held.turned.grown
            others := fun i other => ?_ }
        tag := held.tag
        empty := by rw [congrArg sockets.udp.UdpSockets.udp fields]; exact held.empty }⟩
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
  · exact { held with turned := { held.turned with left := held.turned.left }, empty := held.empty }

/-- Giving the row back leaves it free, one generation on. -/
theorem UdpRowHeld.removed {p : PublicProfile} {before : p.UdpTable} {ss last : p.Sockets} {h : sockets.UdpHandle}
    {entries final old new answer capacity} (held : UdpRowHeld before ss.udp h entries final old new)
    (table : UdpSocketOccupiedTable p.udp ss.udp capacity) (minted : h.tag ≠ 0#u64)
    (ran : sockets.SocketSet.remove_udp p.tcp p.udp ss h = ok (answer, last)) :
    ∃ left now, UdpRowTurned .Free before last.udp h entries left old now := by
  have found := udp_row_found held.turned.left held.turned.now held.tag
  obtain ⟨closed, _, _⟩ := socketSet_remove_udp_native_exact p.storage.udpLayer.rows p.storage.udpEntries table minted ran
  cases closed with
  | refused nothing _ => cases Library.ok_inj (nothing.symm.trans found)
  | @closed mid slot es entry oldRow found' _ _ atSlot marked reclaimed _ =>
    cases Library.ok_inj (found'.symm.trans found)
    cases Library.ok_inj (held.turned.left.symm.trans marked.priorEntries)
    cases held.turned.now.symm.trans atSlot
    have idle : udpReclaimLength (oldRow.map UdpQueue.closed) = 0#usize := by
      cases oldRow with
      | none => rfl
      | some sock => exact held.empty sock marked.priorRow
    cases reclaimed with
    | kept why _ =>
      rcases why with illegal | used
      · exact (illegal rfl).elim
      · rw [idle] at used
        exact (lt_irrefl _ used).elim
    | freed _ _ _ freedRead _ _ =>
      have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val final _).symm.trans held.turned.now)).1
      exact ⟨_, _,
        { held.turned with
          left := freedRead
          now := slice_set_opt_some_getElem?_self _ _ _ (by
            simpa only [Slice.set_opt_val_eq, list_set_opt_some, List.length_set] using bound)
          state := rfl
          grown := held.turned.grown
          others := fun i other => by
            rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other),
              slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other)]
            exact held.turned.others i other }⟩

end NetCalls
