import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.ProgramOfUdpOne
import StackProofs.Top.Accept.UdpCallItems
import StackProofs.Top.Accept.UdpEntryWrittenOf
import StackProofs.Top.Glue.PollNetTraceStepCloseUdp
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose

/-! # The step law for the close of a UDP socket

`close` and `remove_udp` make one native close. The entry of the handle loses its tag, so the handle names nothing, and
the ledger holds nothing of it. A datagram that waits to be sent stays in its row.

Two of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step}
  {tcpNow : Nat} {now : p.UdpTable} {handle : sockets.UdpHandle}

/-- The ledger without a handle holds nothing of it, and of any other what it held. -/
theorem Program.withoutUdp_other {h : sockets.UdpHandle} (ne : h ≠ handle) :
    Program.SameUdpHandle g (g.withoutUdp handle) h := by
  constructor <;> simp [Program.withoutUdp, put, ne]

/-- What a close leaves on record: of any other row what there was, and its own is bound to nothing. -/
private theorem close_records {row : Option (Socket p.U p.P)} {closed : Usize} {run : List RetainedUdpEvent}
    (read : UdpItemsOf (PublicObservation.udps (udpRanSeen (p := p) run (udpCloseCalls closed row))) items) :
    (∀ mtu slot, errorsOn mtu slot (passedIn items) = []) ∧ (∀ slot, slot ≠ closed →
      boundAt slot (udpCalls (ordinaryIn (r.udpLog ++ items))) = boundAt slot (udpCalls (ordinaryIn r.udpLog)) ∧
        permittedAt slot (ordinaryIn (r.udpLog ++ items)) false = permittedAt slot (ordinaryIn r.udpLog) false) ∧
      (items = [] ∨ boundAt closed (udpCalls (ordinaryIn (r.udpLog ++ items))) = none ∧
        permittedAt closed (ordinaryIn (r.udpLog ++ items)) false = false) := by
  have is := items_of_ran read
  cases row with
  | none =>
    obtain rfl : items = [] := is
    exact ⟨fun _ _ => rfl, fun _ _ => by simp, .inl rfl⟩
  | some _ =>
    refine ⟨fun _ _ => by rw [is]; rfl, fun slot ne => ?_, .inr ?_⟩ <;> rw [is]
    · exact ⟨(boundAt_append_call ..).trans (ite_eq_right ne.symm),
        (permittedAt_append_call ..).trans (ite_eq_right ne.symm)⟩
    · exact ⟨(boundAt_append_call ..).trans (ite_eq_left rfl), (permittedAt_append_call ..).trans (ite_eq_left rfl)⟩

private theorem keeps_close {answer : core.result.Result Unit sockets.InvalidHandle}
    {call : PublicCall p before (before.withUdp now)} (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, now))
    (stands : StandsWith o s n before m g r) (saw : call.Saw m next seen) (shown : StepOf call step)
    (said : shownBy call = .udpClose handle answer)
    (record : ∃ record, UdpCloseRecord p.udp before.sockets.udp handle answer record ∧ seen = record.seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withUdp now) (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items)
      tcpNow) (r.and (recordsSeen seen items)) := by
  have on : onUdpSocket (shownBy call) = true := by rw [said]; rfl
  have told_ := tells.2.1
  rw [shown.said, said] at told_
  have table := stands.program.udpTable
  have outcome := (udpSockets_close_outcome p.storage.udpLayer.rows p.storage.udpEntries
    stands.reached.udp.carrier.table minted ran).2
  obtain ⟨_, record, rfl⟩ := record
  cases answer with
  | Err _ =>
    obtain rfl := outcome.2
    obtain rfl := record
    obtain rfl := no_items read rfl
    exact stands.keeps_udp_told_nothing saw shown on tells clock rfl (fun _ _ => rfl) told_.2.2.2 rfl
      (.of_same fun _ => rfl) (by simp)
  | Ok _ =>
    obtain ⟨slot, row, selected, priorRow, rfl⟩ := record
    obtain ⟨_, _, entry, _, closed⟩ := outcome
    cases Library.ok_inj (selected.symm.trans closed.lookup)
    cases Library.ok_inj (priorRow.symm.trans closed.priorRow)
    obtain ⟨es, _, readEs, at_, place, named⟩ := udp_selected_named minted selected
    cases Library.ok_inj (readEs.symm.trans closed.priorEntries)
    cases Option.some.inj (at_.symm.trans ((slice_getElem?_eq_val ..).symm.trans closed.selected))
    obtain ⟨-, held, rfl, calls⟩ := told_
    obtain ⟨noError, records, own⟩ := close_records (r := r) read
    have written : UdpEntryWritten p.udp before.sockets.udp.entries now.entries slot entry
        (udpEntryAfterClose entry row) :=
      ⟨_, _, closed.priorEntries, closed.entriesAfter, at_, by rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]⟩
    have gone : ∀ e, ¬ UdpNamed (before.withUdp now).sockets handle e := fun e ⟨_, here, tag⟩ => by
      cases (udpEntryAt_written (set := before.sockets) place written).mp here
      exact minted tag.symm
    refine stands.keeps_udp saw shown on tells clock rfl noError
      { Program.SameTcp.refl g with } (table.at_one (table.apart held)
        (fun j e ne => udpEntryAt_other (fun is => ne (UScalar.eq_of_val_eq (is.symm.trans place))) written)
        ⟨_, (udpEntryAt_written (set := before.sockets) place written).mpr rfl⟩
        (fun e here => by
          cases (udpEntryAt_written (set := before.sockets) place written).mp here
          exact ⟨table.udpRows _ entry named.2.1, .inr rfl⟩)
        (fun j was ne found => ⟨was, by
          rw [show _ = _ from closed.rows j, ite_eq_right fun is : j = slot => ne (is ▸ place)]; exact found, .refl _⟩)
        (fun h ne => Program.withoutUdp_other ne) (fun _ _ => rfl) (table.udpOnce.filter _)
        (fun j ne => records j fun is => ne (is ▸ place)) (by simp [Records.and])
        { held := by simp [Program.withoutUdp, gone]
          socket := fun e is => (gone e is).elim
          bound := by simp [Program.withoutUdp]
          unbound := by simp [Program.withoutUdp, put]
          permitted := by simp [Program.withoutUdp]
          next := by simp [Program.withoutUdp, put]
          drafted := (table.drafted handle).trans (by simp [Records.and]) }
        fun _ j its => ?_)
    obtain rfl : j = slot := UScalar.eq_of_val_eq (its.trans place.symm)
    refine own.elim (fun none_ => ?_) id
    have free : g.port handle = none := by
      cases port : g.port handle with
      | none => rfl
      | some at_ =>
        rw [port] at calls
        have calls : udpCalls (ordinaryIn items) = [.closed at_.1] := calls
        rw [none_] at calls; cases calls
    have bound := table.bound handle held j its
    have permitted := table.permitted handle held j its
    rw [free] at bound
    rw [(table.unbound handle free).2] at permitted
    change boundAt j (udpCalls (ordinaryIn (r.udpLog ++ items))) = none ∧
      permittedAt j (ordinaryIn (r.udpLog ++ items)) false = false
    rw [none_, List.append_nil]
    exact ⟨bound, permitted.symm⟩

theorem keepsProgram_closeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.close p.udp before.sockets.udp handle = ok (answer, now)) :
    KeepsProgram o s (PublicCall.closeUdp (p := p) (before := before) handle minted answer now ran) :=
  fun stands saw _ _ shown read tells _ clock =>
    keeps_close minted (StackEffect.udp_view_close _ ▸ ran) stands saw shown.1 rfl ((saw.udp_record rfl rfl).resolve_right id) read tells
      clock

theorem keepsProgram_removeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (now : p.Sockets)
    (ran : sockets.SocketSet.remove_udp p.tcp p.udp before.sockets handle = ok (answer, now)) :
    KeepsProgram o s (PublicCall.removeUdp (p := p) (before := before) handle minted answer now ran) := by
  obtain ⟨close, rest⟩ := socketSet_remove_udp_closes ran
  obtain ⟨table, rfl⟩ : ∃ table, now = { before.sockets with udp := table } := ⟨_, rest⟩
  exact fun stands saw _ _ shown read tells _ clock =>
    keeps_close (now := table) minted close stands saw shown.1 rfl
      ((saw.udp_record rfl rfl).resolve_right id) read tells clock

#print axioms keepsProgram_closeUdp
#print axioms keepsProgram_removeUdp

end StackAccept
