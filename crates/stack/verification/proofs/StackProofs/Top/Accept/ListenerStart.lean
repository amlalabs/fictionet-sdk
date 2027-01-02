import StackProofs.Top.Accept.ListenerAlong
import StackProofs.Top.Accept.NoHostCalls
import StackProofs.Top.Glue.PollPublicTcpReportReads

/-! # Where a call on a listener starts

A program that removes a socket there is not changes nothing. So what stands before a call on a listener stands as it would after
that one (`Stands.no_socket`), and with it what a call shows that no layer had a part in. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss : p.Sockets} {g : Program} {r : Records} {step : Step}

/-- Some handle that a program may hold names no socket of the table. -/
private theorem no_row (table : p.TcpTable) :
    ∃ h : sockets.TcpHandle, h.tag ≠ 0#u64 ∧ sockets.tcp.TcpSockets.row_of p.tcp table h = ok (.Err ()) := by
  obtain ⟨entries, _, read, -⟩ := p.storage.tcpEntries table.entries
  let first := (entries[UScalar.cast .Usize 0#u32]?).elim 0#u64 (·.tag)
  refine ⟨{ tag := if first = 1#u64 then 2#u64 else 1#u64, row := 0#u32 }, by dsimp only; split <;> decide,
    tcpSockets_row_of_err_iff.mpr ⟨entries, read, fun entry at_ => ?_⟩⟩
  have is : first = entry.tag := by simp only [first, at_, Option.elim]
  rw [← is]
  dsimp only
  split
  next one => rw [one]; decide
  next other => exact other

/-- To remove a socket that is not there puts nothing on record. -/
private theorem _root_.StackGlue.Poll.PublicCall.Saw.no_socket_silent {before : p.State} {h : sockets.TcpHandle} {minted e after ran}
    {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem}
    (saw : (PublicCall.removeTcp (before := before) h minted (.Err e) after ran).Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) : recordsSeen seen items = {} := by
  cases saw with
  | nothing =>
    obtain rfl := no_items read rfl
    rfl
  | tcp _ calls named steps quiet =>
    obtain rfl := named.unique (removeTcp_refused_no_call ran)
    obtain rfl := quiet rfl
    obtain rfl := no_items read rfl
    rfl
  | poll _ other | udp _ _ _ other | made _ _ _ _ other | setting _ _ _ _ other => cases other

/-- What stands, stands after a call that finds no socket, and that call is right about it. -/
theorem Stands.no_socket (stands : Stands codeOffsets s n i ss g r) (at_ : AtInterface i step) :
    Stands codeOffsets s n i ss (g.heard {} step g.tcpNow) r ∧ ∃ part h, part.call = .tcpRemove h (.Err ()) ∧
      part.now = step.now ∧ part.addressing = step.addressing ∧ CallShows codeOffsets s g g r {} part g.tcpNow := by
  obtain ⟨h, minted, none_⟩ := no_row ss.tcp
  obtain ⟨_, _, seen, _, _, items, part, told, c, tells, placed⟩ := stands.call_ran (driver := p.driver) (device := stands.choose)
    (left := stands.choose) (.removeTcp h minted (.Err ()) ss (StackEffect.socketSet_remove_tcp_iff.mpr (.inl ⟨none_, rfl, rfl⟩))) rfl
  have shown := c.ran.shown
  have one : ofListener part.call = true := by rw [shown.said]; rfl
  have nothing_ : recordsSeen seen items = {} := c.saw.no_socket_silent c.items
  obtain rfl : told = g := by
    have told := tells.1
    rw [shown.said] at told
    exact told.2.2
  have shows := c.callShows (c.recordsTold tells) tells
  have after_ := c.stands rfl tells placed stands.choose
  obtain ⟨_, -, -, read, -, wrote⟩ := shown.device
  have same : AtInterface i part := shown.atInterface
  rw [nothing_, Records.and_nothing, Program.after_heard (by rw [one]; rfl) read wrote rfl, Program.heard_at_interface at_ same,
    CallRan.tcpNow, shown.said] at after_
  rw [nothing_, CallRan.tcpNow, shown.said] at shows
  obtain ⟨⟨_, clock, now_⟩, addressing⟩ := at_
  obtain ⟨⟨_, clock', now'⟩, addressing'⟩ := same
  cases Library.ok_inj (clock.symm.trans clock')
  exact ⟨after_, part, h, shown.said, now'.trans now_.symm, Library.ok_inj (addressing'.symm.trans addressing), shows⟩

/-- **Where it starts.** -/
theorem ListenerAlong.start (stands : Stands codeOffsets s n i ss g r) (at_ : AtInterface i step) :
    ListenerAlong s n i g r step ss g {} where
  stands := by simpa [Records.and_nothing] using (stands.no_socket at_).1
  hold := by simpa [Records.and_nothing] using stands.recordsHold
  onlyTcp := rfl
  calls := fun _ here => nomatch here
  clock := by
    obtain ⟨_, _, _, said, -, -, shows⟩ := stands.no_socket at_
    have clock := shows.tcp
    rw [said] at clock
    exact clock

end StackAccept
