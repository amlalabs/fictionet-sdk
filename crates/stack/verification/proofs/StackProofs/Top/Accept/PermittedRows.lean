import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.BootstrapHeld
import StackProofs.Top.Accept.UdpNamedLookup
import StackProofs.Top.Accept.UdpNamesHeld

/-! # A socket the program has the permission for has a row that may send from 0.0.0.0

`PermittedRows state g`: where the ledger has the permission for a UDP socket of the program, its row holds it. It is
the other direction of `PermitsHeld`. Every public call keeps it (`PermittedRows.step`). A send that names 0.0.0.0
with the permission goes from 0.0.0.0 (`Program.asksSource`) by it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g told : Program}
  {r r' more : Records} {m next : PublicModel p} {seen : List (PublicObservation p)} {one : Step}
  {call : PublicCall p before after} {tcpNow : Nat}

def PermittedRows (state : p.State) (g : Program) : Prop :=
  ∀ h ∈ g.udps, g.permitted h = true → ∀ slot : Usize, slot.val = h.row.val → ∃ port, PublicHolds p state.sockets port slot

/-- The socket whose permission the call ended. -/
private def endedBy : ProgramCall → Option sockets.UdpHandle
  | .udpPermission h false true | .udpClose h (.Ok _) => some h
  | _ => none

/-- A socket that has the permission after a call had it before, or this call gave it. The call did not end it. -/
private theorem TellsOne.permitted_back (tells : TellsOne o s r more g told one) {h : sockets.UdpHandle} (mine : h ∈ told.udps)
    (has : told.permitted h = true) : h ∈ g.udps ∧ (g.permitted h = true ∨ one.call = .udpPermission h true true) ∧
      ∀ k, endedBy one.call = some k → k ∈ g.udps ∧ h ≠ k := by
  have udp := tells.2.1
  cases renamed : renames one.call with
  | true =>
    rcases renames_cases renamed with ⟨_, k, is⟩ | ⟨_, _, is⟩ | ⟨k, is⟩ <;> rw [is] at udp ⊢
    · obtain ⟨-, -, -, -, -, _, -, rfl⟩ := udp
      have other : h ≠ k := by rintro rfl; simp [Program.withoutUdp, put] at has
      exact ⟨(List.mem_cons.mp mine).resolve_left other, .inl (by simpa [Program.withoutUdp, put, other] using has), nofun⟩
    · obtain ⟨-, -, -, _, _, -, -, -, -, -, rfl⟩ := udp
      exact ⟨mine, .inl has, nofun⟩
    · obtain ⟨-, known, rfl, -⟩ := udp
      obtain ⟨mine, other⟩ : h ∈ g.udps ∧ h ≠ k := by simpa [Program.withoutUdp] using mine
      refine ⟨mine, .inl (by simpa [Program.withoutUdp, put, other] using has), ?_⟩
      rintro _ ⟨⟩
      exact ⟨known, other⟩
  | false =>
    rw [(tells.sameUdpNames renamed).1] at mine
    cases on : permits one.call with
    | false =>
      rw [tells.samePermits renamed on] at has
      refine ⟨mine, .inl has, fun k ended => ?_⟩
      unfold endedBy at ended
      split at ended <;> simp_all [renames, permits]
    | true =>
      obtain ⟨k, given, is⟩ : ∃ k given, one.call = .udpPermission k given true := by
        unfold permits at on
        split at on
        · exact ⟨_, _, ‹_›⟩
        · cases on
      rw [is] at udp ⊢
      obtain ⟨-, -, known, -, rfl⟩ := udp
      by_cases same : h = k <;> cases given <;> simp_all [put, endedBy]

/-- A close leaves the rows of the other sockets. -/
private theorem close_keeps (reached : PublicReached p before m) {handle : sockets.UdpHandle}
    (minted : handle.tag ≠ 0#u64) {answer : core.result.Result Unit sockets.InvalidHandle} {table : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, table)) {slot : Usize}
    (apart : answer = .Ok () → ∀ {i : Usize}, i.val = handle.row.val → slot ≠ i) :
    (udpRowsOf p.udp).row table.udp.rows slot = (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot := by
  cases (udpSockets_close_written p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory reached.udp.carrier.table minted ran).1 with
  | refused _ same => rw [same]
  | closed selected wrote => exact wrote.rows slot (apart rfl selected.row)

/-- **After every public call.** -/
theorem PermittedRows.step (held : PermittedRows before g) (reached : PublicReached p before m)
    (program : ProgramOf o s before g r) (valid : call.Valid p m next seen) (saw : call.Saw m next seen)
    (there : PublicReached p after next) (shown : StepOf call one) (tells : TellsOne o s r more g told one) :
    PermittedRows after (told.after o s one (r.and more) more tcpNow) := by
  intro h mine has slot row
  have storage := p.storage.udpLayer
  obtain ⟨mine, was, other⟩ := tells.permitted_back mine has
  rw [shown.said] at was other
  -- A row the call did not end the permission of.
  have apart {k : sockets.UdpHandle} (ended : endedBy (shownBy call) = some k) {i : Usize} (at_ : i.val = k.row.val) :
      slot ≠ i := by
    rintro rfl
    exact (other k ended).2 (program.udp_row_unique mine (other k ended).1 (row.symm.trans at_))
  rcases was with was | gives
  · obtain ⟨port, holds⟩ := held h mine was slot row
    refine ⟨port, ?_⟩
    obtain ⟨own, read, is_⟩ := id holds
    cases call with
    | endBootstrap handle _ _ _ ran =>
      cases socketSet_end_ipv4_bootstrap_call storage.rows p.storage.udpEntries ran with
      | invalidHandle | noRow => exact holds
      | ended selected rows => exact ⟨own, (rows.other slot (apart rfl selected.row)).trans read, is_⟩
    | closeUdp _ minted _ _ ran =>
      rw [StackEffect.udp_view_close] at ran
      exact ⟨own, (close_keeps reached minted ran fun yes => apart (by subst yes; rfl)).trans read, is_⟩
    | removeUdp _ minted _ next ran =>
      have ran := (udpRoomCall_of_remove (before := before) (after := before.withSockets next) ran).1
      exact ⟨own, (close_keeps reached minted ran fun yes => apart (by subst yes; rfl)).trans read, is_⟩
    | _ => exact valid.holds_forth saw reached there rfl holds
  · cases call with
    | permitBootstrap _ _ answer _ ran =>
      cases answer with
      | Err _ => cases gives
      | Ok _ =>
        cases gives
        cases socketSet_permit_ipv4_bootstrap_call storage.rows ran with
        | again named may had rows =>
          obtain rfl := UScalar.eq_of_val_eq (row.trans (udp_selected named).1.symm)
          exact ⟨_, _, (rows.rows slot).trans may.read, rfl, had⟩
        | fresh named _ _ _ _ rows =>
          obtain rfl := UScalar.eq_of_val_eq (row.trans (udp_selected named).1.symm)
          exact ⟨_, _, rows.wrote, rfl, rfl⟩
    | _ => cases gives

#print axioms PermittedRows.step

end StackAccept
