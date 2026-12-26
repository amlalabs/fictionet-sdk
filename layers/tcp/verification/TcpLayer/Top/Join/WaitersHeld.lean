import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Timers.RowUnsent.Told
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Top.Join.RowsKept

/-! # Every connection that waits by the log has the mark

`WaitersHeld`: a row that is not CLOSED, and whose connection waits for a next hop by the log
(`LastWait`), is marked with that next hop. So a failed lookup finds everyone who waits for it.
`WaitersAccounted` is the other direction: who has the mark waits by the log.

The frame is `WaitersHeld.step`: a row after the step was there before it, with the same mark, or the
step logged the lookup as failed or a segment of the connection as refused. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersRowUnsentCond

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- By the log, the last wait of the connection `nm` was for the next hop `token`; since then the
lookup did not fail, and IP refused no segment of the connection.

At a refusal the host drops the mark (`Tcp::unsent_chosen`, and before it `resolution_failed_v6` when the
address is unreachable). A segment that went, before the wait or after it, ends no wait. No wait is for the token 0, which marks a row that
waits for nothing (`ResolutionEvent.valid`). -/
def LastWait (log : List (CallsEv Msg)) (nm token : Nat) : Prop :=
  ∃ before after, log = before ++ .resolution (.waiting token (some nm)) :: after ∧
    (∀ other, .resolution (.waiting other (some nm)) ∉ after) ∧
    (∀ told, .resolution (.failed token told) ∉ after) ∧ ¬ RefusedIn nm after

/-- Every connection that waits by the log and is not CLOSED has the mark of what it waits for. -/
structure WaitersHeld (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (log : List (CallsEv Msg)) : Prop where
  /-- Who waits is a connection of the log. -/
  named : ∀ nm token, .resolution (.waiting token (some nm)) ∈ log → nm ∈ HostForm.names (toHostLog log)
  marked : ∀ i row token, SlotSome mem s i row → row.incarnation.state ≠ .Closed →
    LastWait log (slotRecordId i row) token → row.incarnation.wait_v6.val = token

section log

variable {log es : List (CallsEv Msg)} {nm token : Nat}

theorem LastWait.logged (waits : LastWait log nm token) : .resolution (.waiting token (some nm)) ∈ log := by
  obtain ⟨before, after, rfl, _⟩ := waits
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- After calls in which `nm` began no wait, it waits as before them, and nothing in them ended that. -/
theorem LastWait.of_append (waits : LastWait (log ++ es) nm token)
    (quiet : ∀ other, .resolution (.waiting other (some nm)) ∉ es) :
    LastWait log nm token ∧ (∀ told, .resolution (.failed token told) ∉ es) ∧ ¬ RefusedIn nm es := by
  obtain ⟨before, after, split, last, unfailed, unrefused⟩ := waits
  obtain ⟨more, _, right⟩ | ⟨more, left, right⟩ := List.append_eq_append_iff.mp split
  · exact (quiet token (right ▸ List.mem_append_right _ (List.mem_cons_self ..))).elim
  · cases more with
    | nil => exact (quiet token (by rw [← List.nil_append es, ← right]; exact List.mem_cons_self ..)).elim
    | cons first rest =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj right
      exact ⟨⟨before, rest, left, fun other member => last other (List.mem_append_left _ member),
          fun told member => unfailed told (List.mem_append_left _ member),
          fun refused => unrefused (refusedIn_append.mpr (.inl refused))⟩,
        fun told member => unfailed told (List.mem_append_right _ member),
        fun refused => unrefused (refusedIn_append.mpr (.inr refused))⟩

/-- A wait just logged is the last one. -/
theorem LastWait.newest {asked : Nat}
    (waits : LastWait (log ++ [.resolution (.waiting asked (some nm))]) nm token) : asked = token := by
  obtain ⟨before, after, split, last, _, _⟩ := waits
  rcases List.eq_nil_or_concat after with rfl | ⟨more, e, rfl⟩
  · have same := List.append_inj_right' split rfl
    injection same with same
    injection same with same
    injection same with same
  · simp only [List.concat_eq_append] at split last
    rw [← List.cons_append, ← List.append_assoc] at split
    have same := List.append_inj_right' split rfl
    injection same with same
    exact (last asked (same ▸ List.mem_append_right _ (List.mem_singleton_self _))).elim

theorem unwaiting_of_resolutions (none_ : resolutions es = []) :
    ∀ token nm, .resolution (.waiting token (some nm)) ∉ es := fun token nm member => by
  have inside : ResolutionEvent.waiting token (some nm) ∈ resolutions es :=
    List.mem_filterMap.mpr ⟨_, member, rfl⟩
  rw [none_] at inside
  cases inside

end log

theorem WaitersHeld.nil {s : Tcp M Bf Rn Rw Ow} : WaitersHeld mem s [] where
  named _ _ member := by cases member
  marked _ _ _ _ _ waits := by cases waits.logged

variable {before after : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)}

/-- Why the row at `i` after a step has the mark of `old`, or need not have it. -/
def MarkTold (es : List (CallsEv Msg)) (i : Usize) (old row : conn.Conn Bf Rn) : Prop :=
  row.incarnation.wait_v6 = old.incarnation.wait_v6 ∨
    (∃ told, .resolution (.failed old.incarnation.wait_v6.val told) ∈ es) ∨ RefusedIn (slotRecordId i row) es

/-- The frame, over a step in which no connection begins to wait. -/
theorem WaitersHeld.step (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (back : ∀ i row, SlotSome mem after i row → row.incarnation.state ≠ .Closed →
      slotRecordId i row ∈ HostForm.names (toHostLog log) →
      ∃ old, SlotSome mem before i old ∧ slotRecordId i row = slotRecordId i old ∧
        old.incarnation.state ≠ .Closed ∧ MarkTold es i old row) :
    WaitersHeld mem after (log ++ es) where
  named nm token member := by
    rcases List.mem_append.mp member with old | new
    · rw [toHostLog_append]
      exact TcpLayerTopFrameToListen.mem_names_append.mpr (.inl (held.named nm token old))
    · exact (quiet token nm new).elim
  marked i row token slot live waits := by
    obtain ⟨waited, unfailed, unrefused⟩ := waits.of_append (quiet · _)
    obtain ⟨old, prior, same, open_, why⟩ := back i row slot live (held.named _ token waited.logged)
    have mark := held.marked i old token prior open_ (same ▸ waited)
    rcases why with kept | ⟨told, failed⟩ | refused
    · rw [kept]; exact mark
    · exact (unfailed told (mark ▸ failed)).elim
    · exact (unrefused refused).elim

/-- A row held as before that is not CLOSED was not CLOSED, and has its mark. -/
theorem HeldStill.told {old row : conn.Conn Bf Rn} (same : HeldStill old row) (i : Usize)
    (live : row.incarnation.state ≠ .Closed) :
    slotRecordId i row = slotRecordId i old ∧ old.incarnation.state ≠ .Closed ∧ MarkTold es i old row :=
  ⟨same.id_eq i, fun over => live (same.closed over), .inl (same.marker.resolve_left fun gone => live gone.1)⟩

/-- The frame of a step that says of each place how its row is held. -/
theorem WaitersHeld.of_rel {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (held : WaitersHeld mem before log) (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (rows : RowsRel mem R before after)
    (why : ∀ i old row, SlotSome mem before i old → SlotSome mem after i row → R i old row →
      row.incarnation.state ≠ .Closed → HeldAs old row ∧ MarkTold es i old row) :
    WaitersHeld mem after (log ++ es) :=
  held.step quiet fun i row slot live _ => by
    obtain ⟨old, prior, how⟩ := rows.back i row slot
    obtain ⟨same, told⟩ := why i old row prior slot how live
    exact ⟨old, prior, same.id_eq i, fun over => live (same.closed over), told⟩

theorem WaitersHeld.of_taken {taken : Usize → Nat} (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) (kept : RowsTaken mem taken before after) :
    WaitersHeld mem after (log ++ es) :=
  held.of_rel quiet kept fun i _ _ _ _ same live => ⟨same.1.toHeldAs, (same.1.told i live).2.2⟩

theorem WaitersHeld.of_rowsKept (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) (kept : RowsKept mem before after) :
    WaitersHeld mem after (log ++ es) :=
  held.of_taken quiet (kept.taken (taken := 0))

/-- The frame of a step that is not in the log. -/
theorem WaitersHeld.of_same_log (held : WaitersHeld mem before log) (kept : RowsKept mem before after) :
    WaitersHeld mem after log := by
  simpa only [List.append_nil] using held.of_rowsKept (es := []) (by simp) kept

/-- The row at `at_` begins to wait for `token`, and the log says so. -/
theorem WaitersHeld.of_waiting (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) {at_ : Usize} {row : conn.Conn Bf Rn}
    {token : U128} (slot : SlotSome mem after at_ row) (mark : row.incarnation.wait_v6 = token)
    (named : slotRecordId at_ row ∈ HostForm.names (toHostLog log))
    (others : ∀ i r, i ≠ at_ → (SlotSome mem after i r ↔ SlotSome mem before i r)) :
    WaitersHeld mem after (log ++ es ++ [.resolution (.waiting token.val (some (slotRecordId at_ row)))]) where
  named nm asked member := by
    rw [List.append_assoc, toHostLog_append]
    refine TcpLayerTopFrameToListen.mem_names_append.mpr (.inl ?_)
    rcases List.mem_append.mp member with early | last
    · rcases List.mem_append.mp early with old | new
      · exact held.named nm asked old
      · exact (quiet asked nm new).elim
    · simp only [List.mem_singleton, CallsEv.resolution.injEq, ResolutionEvent.waiting.injEq,
        Option.some.injEq] at last
      rw [last.2]; exact named
  marked i found asked there live waits := by
    by_cases here : i = at_
    · subst here
      obtain rfl := SlotSome.unique there slot
      rw [mark]; exact waits.newest
    · have other : slotRecordId i found ≠ slotRecordId at_ row :=
        fun same => here (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
      rw [List.append_assoc] at waits
      refine held.marked i found asked ((others i found here).mp there) live (waits.of_append fun token member => ?_).1
      rcases List.mem_append.mp member with new | last
      · exact quiet token _ new
      · simp only [List.mem_singleton, CallsEv.resolution.injEq, ResolutionEvent.waiting.injEq,
          Option.some.injEq] at last
        exact other last.2

end TcpLayerTopJoin
