import StackProofs.Top.Accept.KeepsTcpNoRow

/-! # The step law for `addTcp`

Answering `Ok h` it names a free row, and the ledger of the text's `.tcpAdd (.Ok h)` is true of the new table; answering
`Err` it leaves the entries, and the ledger, as they were.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

theorem keepsProgram_addTcp (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets)
    {buffers : sockets.layout.TcpBuffers} (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (answer, next)) :
    KeepsProgram codeOffsets s (PublicCall.addTcp (p := p) (before := before) buffers answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨_, _, _, calls, grown, named, -, -, ran_⟩ := public_tcp_add_calls (laws := p.storage.tcpLayer)
    (mtu := m.base.mtu) p.storage.tcpMemory p.storage.tcpEntries ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  have told_ := tells.1
  rw [shown.said] at told_
  cases answer with
  | Err e =>
    obtain rfl : told = g := told_.2.1
    exact stands.keeps_no_row reached (by exact named) ran named shown tells clock
  | Ok h =>
    obtain ⟨-, -, -, -, memory, -, toldIs⟩ := told_
    obtain rfl : told = g.withTcp h memory := toldIs
    obtain ⟨_, made, again, row⟩ := stands.row_added ran
    cases Library.ok_inj (named.symm.trans again)
    obtain ⟨host, rfl⟩ := row.alone
    obtain ⟨_, entry⟩ := row.entry
    have table := row.table memory
    have unnamed : (g.withTcp h memory).nm h = none := by simp [Program.withTcp, Program.withoutTcp, put]
    have written := TcpRowWritten.settled (host := host) (late := []) row.settles (.refl entry)
    rw [List.append_nil] at written
    refine stands.keeps_written (mid := { before.sockets with tcp := made }) reached (by exact named) ⟨_, _, grown, ran_⟩ row.from_
      row.ran (fun c mem => (row.settles c mem).onRow) shown tells clock rfl { Program.SameUdp.refl g with } table
      (Program.withTcp_others memory) written (.refl _ _)
      rfl table.tcpOnce
      { kept := fun _ => ⟨entry.2.2, { table.tcp h _ entry with }⟩
        gone := fun not_ => (not_ (List.mem_cons_self ..)).elim
        unreported := fun _ has => nomatch unnamed.symm.trans has
        over := fun _ has => nomatch unnamed.symm.trans has
        shown := fun some_ => ?_
        ahead := fun _ has => nomatch unnamed.symm.trans has
        runs := fun _ has => nomatch unnamed.symm.trans has }
    obtain ⟨_, has, -⟩ := table.shown h some_
    cases unnamed.symm.trans has

#print axioms keepsProgram_addTcp

end StackAccept
