import StackProofs.Top.Accept.ProgramOfTcpTable
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Glue.PollPublicNetListenerAdd

/-! # The TCP table after `add_tcp` gave a handle

`add_tcp` answering `Ok h` wrote the empty entry, named, at a free row. The ledger with `h` added (the
text's `.tcpAdd (.Ok h)`) is true of the new table.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

private theorem handle_ext {a b : sockets.TcpHandle} (tag : a.tag = b.tag) (row : a.row = b.row) : a = b := by
  cases a; cases b; simp_all

/-- The handle is new, its row is no held socket's and is one of the table's places; the UDP table,
the TCP clock and the count of rooms' ends are as they were; and the ledger with the handle added is
true of the new TCP table. -/
theorem TcpTableOf.added (program : ProgramOf o s before g r) {h : sockets.TcpHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok h, next)) :
    h ∉ g.tcps ∧ (∀ k ∈ g.tcps, k.row ≠ h.row) ∧ h.row.val < s.tcpPlaces ∧
      next.udp = before.sockets.udp ∧ next.tcp.now = before.sockets.tcp.now ∧
      TcpTableOf o s next { g.withoutTcp h with tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows } r := by
  obtain ⟨⟨n, rowsRan, count⟩, ⟨es, read, length⟩, small⟩ := program.tcpPlaces
  have rowsLe : ∀ r, sockets.tcp.TcpSockets.rows p.tcp before.sockets.tcp = ok r → r.val ≤ U32.max := by
    intro r' ran'
    obtain rfl := Library.ok_inj (rowsRan.symm.trans ran')
    omega
  obtain ⟨udp, -, host, -, -, -, minted, slot, es', eOld, eNew, -, slotRow, old, new, free, -, named, tag,
      generation, -, read', length', -, others⟩ :=
    socketSet_add_tcp_ok_spec p.storage.tcpEntries read rowsLe ran
  obtain ⟨-, slot2, es2, eNew2, slotRow2, read2, new2, empty⟩ :=
    socketSet_add_tcp_ok_entry p.storage.tcpEntries read rowsLe ran
  have shape := socketSet_add_tcp_shape ran
  have sameSlot : slot = slot2 := slotRow.trans slotRow2.symm
  subst sameSlot
  have sameEntries : es' = es2 := Library.ok_inj (read'.symm.trans read2)
  subst sameEntries
  have sameNew : eNew = eNew2 := Option.some.inj (new.symm.trans new2)
  subst sameNew
  have epoch : next.tcp.epoch = before.sockets.tcp.epoch := congrArg (fun x => x.tcp.epoch) shape
  have clock : next.tcp.now = before.sockets.tcp.now := congrArg (fun x => x.tcp.now) shape
  have slotVal : slot.val = h.row.val := by rw [slotRow]; exact handleRow_val h.row
  have oldHere : es.val[h.row.val]? = some eOld := by rw [← slotVal]; exact old
  have newHere : es'.val[h.row.val]? = some eNew := by rw [← slotVal]; exact new
  have oldAt : TcpEntryAt before.sockets h.row eOld := ⟨es, read, oldHere⟩
  have other : ∀ row : U32, row ≠ h.row → es'.val[row.val]? = es.val[row.val]? := by
    intro row ne
    have same : es'.val[(UScalar.cast .Usize row : Usize).val]? = es.val[(UScalar.cast .Usize row : Usize).val]? :=
      others (UScalar.cast .Usize row) (by
        intro eq
        have vals := congrArg (fun x : Usize => x.val) eq
        simp only [handleRow_val] at vals
        exact ne (UScalar.eq_of_val_eq (by omega)))
    rw [handleRow_val] at same
    exact same
  have entryNext : ∀ row e, TcpEntryAt next row e ↔
      (row = h.row ∧ e = eNew) ∨ (row ≠ h.row ∧ TcpEntryAt before.sockets row e) := by
    intro row e
    constructor
    · rintro ⟨es0, read0, at0⟩
      obtain rfl := Library.ok_inj (read'.symm.trans read0)
      by_cases eq : row = h.row
      · subst eq
        exact .inl ⟨rfl, Option.some.inj (at0.symm.trans newHere)⟩
      · exact .inr ⟨eq, es, read, by rw [← other row eq]; exact at0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨ne, es0, read0, at0⟩)
      · exact ⟨es', read', newHere⟩
      · obtain rfl := Library.ok_inj (read.symm.trans read0)
        exact ⟨es', read', by rw [other row ne]; exact at0⟩
  have notHeld : ∀ k ∈ g.tcps, k.row ≠ h.row := by
    intro k held same
    obtain ⟨e, minted', ⟨es0, read0, at0⟩, tag0⟩ := (program.tcps k).1 held
    obtain rfl := Library.ok_inj (read.symm.trans read0)
    have named0 := (program.tcp k e ⟨minted', ⟨es, read, at0⟩, tag0⟩).named
    rw [same] at at0
    obtain rfl : eOld = e := Option.some.inj (oldHere.symm.trans at0)
    rw [free] at named0
    cases named0
  have fresh : h ∉ g.tcps := fun held => notHeld h held rfl
  have noName : g.nm h = none := program.unheld h fresh
  have isNew : ∀ k : sockets.TcpHandle, k.row = h.row → eNew.tag = k.tag → k = h := by
    intro k row tag0
    exact handle_ext (tag0.symm.trans tag) row
  have places : h.row.val < s.tcpPlaces :=
    Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp oldHere).1 length
  have gone : (g.leaving ++ ((g.nm h).map (h.row, ·)).toList) = g.leaving := by rw [noName]; simp
  obtain ⟨opened, listen, icmp, abandoned, room, ack, stamps, nagle, hop, tos, algorithm, timeout, alive⟩ :=
    tcpEntry_empty_fields
  rw [empty] at named
  refine ⟨fresh, notHeld, places, udp, clock, ?_⟩
  exact
    { tcps := by
        intro k
        show k ∈ h :: g.tcps ↔ _
        constructor
        · intro mem
          rcases List.mem_cons.mp mem with rfl | held
          · exact ⟨eNew, minted, (entryNext _ _).2 (.inl ⟨rfl, rfl⟩), tag⟩
          · obtain ⟨e, minted', at0, tag0⟩ := (program.tcps k).1 held
            exact ⟨e, minted', (entryNext _ _).2 (.inr ⟨notHeld k held, at0⟩), tag0⟩
        · rintro ⟨e, minted', at0, tag0⟩
          rcases (entryNext _ _).1 at0 with ⟨row, rfl⟩ | ⟨ne, at1⟩
          · exact List.mem_cons.mpr (.inl (isNew k row tag0))
          · exact List.mem_cons_of_mem _ ((program.tcps k).2 ⟨e, minted', at1, tag0⟩)
      tcpOnce := List.nodup_cons.mpr ⟨fresh, program.tcpOnce⟩
      unheld := by
        intro k out
        show put g.nm h none k = none
        unfold put
        split
        · rfl
        · exact program.unheld k fun held => out (List.mem_cons_of_mem _ held)
      tcpPlaces := ⟨⟨n, by rw [tcpSockets_rows_of_host host]; exact rowsRan, count⟩,
        ⟨es', read', length'.trans length⟩, small⟩
      tcp := by
        rintro k e ⟨minted', at0, tag0⟩
        rcases (entryNext _ _).1 at0 with ⟨row, rfl⟩ | ⟨ne, at1⟩
        · obtain rfl := isNew k row tag0
          rw [empty]
          exact
            { named := rfl
              nm := by show put g.nm k none k = _; rw [opened]; simp [put]
              listens := by show _ = ((put g.listens k none) k).getD _; rw [listen]; simp [put]
              icmp := by show _ = put g.icmp k none k; rw [icmp]; simp [put]
              abandoned := by show _ = min (put g.abandoned k 0 k) U64.max; rw [abandoned]; simp [put]
              options := by
                show SettingsOf (put g.options k newTcpOptions k) _
                rw [show put g.options k newTcpOptions k = newTcpOptions from by simp [put]]
                exact ⟨by rw [ack]; rfl, stamps, nagle, hop, tos, algorithm, by rw [timeout]; rfl,
                  by rw [alive]; rfl⟩
              room := by show (put g.room k [] k).length = _; rw [room]; simp [put]
              dated := fun some_ => (some_ room).elim }
        · have was := program.tcp k e ⟨minted', at1, tag0⟩
          have ne' : k ≠ h := fun eq => ne (by rw [eq])
          have putNe : ∀ {B : Type} (f : sockets.TcpHandle → B) (v : B), put f h v k = f k :=
            fun f v => by simp [put, ne']
          exact
            { named := was.named
              nm := by have old := was.nm; rw [← putNe g.nm none] at old; exact old
              listens := by have old := was.listens; rw [← putNe g.listens none] at old; exact old
              icmp := by have old := was.icmp; rw [← putNe g.icmp none] at old; exact old
              abandoned := by have old := was.abandoned; rw [← putNe g.abandoned 0] at old; exact old
              options := by have old := was.options; rw [← putNe g.options newTcpOptions] at old; exact old
              room := by have old := was.room; rw [← putNe g.room [], ← epoch] at old; exact old
              dated := fun some_ => (was.dated some_).trans_eq (congrArg (·.val) epoch.symm) }
      leaving := by
        intro row e at0
        show _ → ∃ x ∈ g.leaving ++ ((g.nm h).map (h.row, ·)).toList, x.1 = row ∧ LeftRow next.tcp x
        simp only [LeftRow, gone, host]
        rcases (entryNext _ _).1 at0 with ⟨rfl, rfl⟩ | ⟨ne, at1⟩
        · rw [empty]
          intro leaving
          cases leaving
        · exact program.leaving row e at1
      tcpRows := by
        intro row e at0
        show _ = (h.row :: g.tcpRows).count row
        rcases (entryNext _ _).1 at0 with ⟨rfl, rfl⟩ | ⟨ne, at1⟩
        · rw [List.count_cons_self, generation, program.tcpRows h.row eOld oldAt]
        · have was := program.tcpRows row e at1
          simp [was, Ne.symm ne]
      over := by
        intro how k nm
        show put g.over h none k = some how → put g.nm h none k = some nm → _
        intro isOver hasName
        by_cases eq : k = h
        · subst eq
          simp [put] at isOver
        · rw [show put g.over h none k = g.over k from by simp [put, eq]] at isOver
          rw [show put g.nm h none k = g.nm k from by simp [put, eq]] at hasName
          exact program.over k nm isOver hasName
      shown := fun k => by
        by_cases eq : k = h
        · simp [ShownWaits, Program.withoutTcp, put, eq]
        · simpa [Program.withoutTcp, put, eq] using program.shown k
      ahead := by
        rintro k e nm ⟨minted', at0, tag0⟩ hasName
        rcases (entryNext _ _).1 at0 with ⟨row, rfl⟩ | ⟨ne, at1⟩
        · obtain rfl := isNew k row tag0
          simp [Program.withoutTcp, put] at hasName
        · have eq : k ≠ h := fun eq => ne (by rw [eq])
          simpa [host, Program.withoutTcp, put, eq] using
            program.ahead k e nm ⟨minted', at1, tag0⟩ (by simpa [Program.withoutTcp, put, eq] using hasName)
      runs := by
        intro k nm
        show put g.nm h none k = some nm → RunsWith _ nm (put g.options h newTcpOptions k)
        intro hasName
        by_cases eq : k = h
        · subst eq
          simp [put] at hasName
        · rw [show put g.nm h none k = g.nm k from by simp [put, eq]] at hasName
          rw [show put g.options h newTcpOptions k = g.options k from by simp [put, eq]]
          exact program.runs k nm hasName }

/-- The table after an `add_tcp` that found no free place. -/
theorem TcpTableOf.not_added (program : ProgramOf o s before g r) {next : p.Sockets}
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err (), next)) :
    next.udp = before.sockets.udp ∧ next.tcp.now = before.sockets.tcp.now ∧ TcpTableOf o s next g r := by
  obtain ⟨⟨n, rowsRan, count⟩, ⟨es, read, -⟩, small⟩ := program.tcpPlaces
  have shape := socketSet_add_tcp_shape ran
  obtain ⟨udp, -, -, -, host, -, -, read', -⟩ := socketSet_add_tcp_full_spec p.storage.tcpEntries read (fun _ again => by
    obtain rfl := Library.ok_inj (rowsRan.symm.trans again)
    omega) ran
  exact ⟨udp, congrArg (·.tcp.now) shape, program.tcpTable.same_table
    (fun _ again => by obtain rfl := Library.ok_inj (read.symm.trans again); exact read') host
    (congrArg (·.tcp.epoch) shape)⟩

#print axioms TcpTableOf.added
#print axioms TcpTableOf.not_added

end StackAccept
