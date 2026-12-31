import NetProofs.Lemmas.Calls.ListenRun

/-! # What a refused `listen` gives back, and when it answers `Full`

The clause `listen` of `RefusalsMeet`, with the clause's own text, for the call that runs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

/-- A row that has no socket has no connection either. -/
private theorem Between.unopened {dev : p.D} {m : PublicModel p} (stands : Between (stateOf n dev) m) {entries : Slice sockets.TcpEntry}
    {r : Nat} {e : sockets.TcpEntry} (read : TcpEntries n entries) (here : entries.val[r]? = some e) (free : e.state = .Free) :
    Unopened n r := by
  obtain ⟨i, rfl⟩ := index_of here
  rw [← slice_getElem?_eq_val] at here
  obtain ⟨row, slot⟩ := stands.table.seated.row _ read i e here
  have bare := stands.reached.tcpLive.unopened i row slot (stands.table.free.entry read here free slot)
  exact ⟨i, row, rfl, slot.choose_spec.2.2, bare.generation, bare.closed, bare.reset, bare.reports⟩

theorem listen_freed {T : Type} {into : core.convert.Into T ListenEnd} {at_ : T} {backlog : Usize} {buffers : TcpBuffers}
    {options : TcpOptions} {e : ListenError} (reached : Reached n)
    (ran : nativeOpens.listen p into n at_ backlog buffers options = ok (.Err e, left)) :
    (e ≠ .Full → left = n) ∧
      (e = .Full → TcpGivenBack n left ∧ (¬ TcpRoom n buffers backlog.val ∨ NoNames left)) := by
  obtain ⟨_, -, did⟩ := listened reached ran
  cases did with
  | invalid | port => exact ⟨fun _ => rfl, nofun⟩
  | full _ _ gone why =>
    obtain ⟨_, stands⟩ := gone.stands
    obtain ⟨was, now, read, readNow, grows, -, each⟩ := gone.entries
    refine ⟨fun other => (other rfl).elim, fun _ => ⟨⟨⟨was, now, read, readNow, grows, fun r new here => ?_⟩, gone.passed.owed⟩, why⟩⟩
    exact ((ite_eq_right List.not_mem_nil).mp (each r new here)).imp_right fun ⟨_, free, again, number⟩ =>
      ⟨free, again, number, stands.unopened readNow here again⟩

end NetAccept
