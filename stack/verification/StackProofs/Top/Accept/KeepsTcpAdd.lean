import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.StandsSameState
import StackProofs.Top.Glue.PollInitialSockets

/-! # The step law for `addTcp`

`add_tcp` calls no layer. Answering `Ok h` it names a free row, and the ledger of the text's
`.tcpAdd (.Ok h)` is true of the new table; answering `Err` it leaves the entries, and the ledger, as
they were.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

theorem keepsProgram_addTcp (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets)
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)) :
    KeepsProgram o s (PublicCall.addTcp (p := p) (before := before) answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  have told_ := tells.1
  rw [said] at told_
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  have quiet : step.noPoll ∧ step.givesNothing ∧
      ∀ (g' : Program) (R : Records) (t : Nat), (g'.after o s step R {} t).limit = g'.limit ∧
        (g'.after o s step R {} t).anyIp = g'.anyIp ∧ (g'.after o s step R {} t).settledAt = none := by
    simp [Step.noPoll, Step.givesNothing, Program.after, said, shownBy]
  obtain ⟨noPoll, nothing, fields⟩ := quiet
  change ProgramOf o s _ (told.after o s step (r.and {}) {} g.tcpNow) (r.and {})
  rw [Records.and_nothing]
  have shape := socketSet_add_tcp_shape ran
  have kept := Program.after_sockets o s told step r {} g.tcpNow noPoll device rfl rfl
  cases answer with
  | Err full =>
    obtain rfl : told = g := told_.2.1
    obtain ⟨-, ⟨es, read, -⟩, -⟩ := stands.program.tcpPlaces
    have rowsLe : ∀ r, sockets.tcp.TcpSockets.rows p.tcp before.sockets.tcp = ok r → r.val ≤ U32.max := by
      intro r' ran'
      obtain ⟨⟨n', rowsRan, count⟩, -, small⟩ := stands.program.tcpPlaces
      obtain rfl := Library.ok_inj (rowsRan.symm.trans ran')
      omega
    obtain ⟨udp, -, -, -, host, -, -, read', -⟩ := socketSet_add_tcp_full_spec p.storage.tcpEntries read rowsLe ran
    have table : TcpTableOf o s next told r :=
      stands.program.tcpTable.same_table
        (fun es0 read0 => by obtain rfl := Library.ok_inj (read.symm.trans read0); exact read')
        (tcpSockets_rows_of_host host)
        (congrArg (fun x => x.tcp.epoch) shape)
    exact stands.program.frame_tcp_table udp
      ((⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : Program.SameUdp told told).then kept)
      (table.same kept)
      ((fields _ _ _).1.trans stands.program.limit) ((fields _ _ _).2.1.trans stands.program.anyIp)
      ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
      (stands.program.given.after o s step r {} told.tcpNow nothing)
      (stands.program.tcpNow.trans (congrArg (fun x => x.tcp.now.val) shape).symm)
      (by intro polled last; rw [(fields _ _ _).2.2] at last; cases last)
  | Ok h =>
    obtain rfl : told = _ := told_.2.2.2.2
    obtain ⟨-, -, -, udp, tcpClock, table⟩ := TcpTableOf.added stands.program ran
    exact stands.program.frame_tcp_table udp
      ((⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : Program.SameUdp g
        ({ g.withoutTcp h with tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows } : Program)).then kept)
      (table.same kept)
      ((fields _ _ _).1.trans stands.program.limit) ((fields _ _ _).2.1.trans stands.program.anyIp)
      ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
      ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState
        ({ g.withoutTcp h with tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows } : Program)).after
          o s step r {} g.tcpNow nothing)
      (stands.program.tcpNow.trans (congrArg (fun x => x.val) tcpClock).symm)
      (by intro polled last; rw [(fields _ _ _).2.2] at last; cases last)

#print axioms keepsProgram_addTcp

end StackAccept
