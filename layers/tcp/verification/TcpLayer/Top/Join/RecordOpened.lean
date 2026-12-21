import RfcFormTcpHeldEveryReading
import RfcFormTcpHost.Facts1
import TcpLayer.Top.Join.UnopenedTrace

/-! # A record with no OPEN holds nothing and never ends

The host rules hand a record no segment and no error unless it holds a connection or
listens (`Holds`), so the first connection log of a record with no OPEN, no setting and no
call that gives it up keeps to `Idle` (`TcpLayerTopJoin.no_send_of_idle`,
`no_close_of_idle`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message : Type}

theorem entries_append (l m : List (Ev Message)) : entries (l ++ m) = entries l ++ entries m := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

/-- What the record of a name may hold if no OPEN gave the name and nothing gave it up. -/
def Unopened (e : Ev Message) : Prop :=
  e.isOpen = false ∧ ∀ x, e = .entry x → x.discards = false ∧ x.setting = false

/-- The first connection log of a record with no OPEN, whose events of one deferral lie less
than 180 seconds apart, is idle throughout. -/
theorem idle_of_unopened {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
    (unopened : ∀ x ∈ subLog nm log, Unopened x.ev)
    (near : ∀ x ∈ subLog nm log, ∀ y ∈ subLog nm log, ∀ f seq syn t, x.ev = .entry (.lowerDeferred f seq syn) →
      y.ev = .entry (.timerExpired t) → t < f + 180000) :
    ∃ c ∈ cs nm, ∀ e ∈ entries c.log, Idle e := by
  have rec_ := reads.1 nm inside
  obtain ⟨⟨c, rest, split, fresh, uncarried⟩, _, _, _, _, events, _, tags, good⟩ := rec_
  refine ⟨c, by rw [split]; exact List.mem_cons_self .., ?_⟩
  obtain ⟨net, _, evs, trace⟩ := good c (by rw [split]; exact List.mem_cons_self ..)
  have whole : c.log = c.own := by unfold Conn.log; rw [uncarried, List.nil_append]
  rw [whole, fresh] at trace
  rw [whole]
  have evAt : ∀ {k : Nat} {e : Ev Message}, c.own[k]? = some e → ∃ x : Tagged Message, (subLog nm log)[k]? = some x ∧ x.ev = e := by
    intro k e found
    have small := (List.getElem?_eq_some_iff.mp found).1
    have : ((subLog nm log).map Tagged.ev)[k]? = some e := by
      rw [events, split, List.map_cons, List.flatten_cons, List.getElem?_append_left small, found]
    rw [List.getElem?_map, Option.map_eq_some_iff] at this
    exact this
  suffices every : ∀ k, k ≤ c.own.length → ∀ e ∈ entries (c.own.take k), Idle e by
    have := every c.own.length le_rfl
    rwa [List.take_length] at this
  intro k
  induction k with
  | zero => intro _ e member; cases member
  | succ k ih =>
    intro bound
    have idle := ih (by omega)
    have found : c.own[k]? = some c.own[k] := List.getElem?_eq_getElem (by omega)
    generalize c.own[k] = ev at found
    obtain ⟨x, atSub, evEq⟩ := evAt found
    obtain ⟨i, atLog, count⟩ := Uniq.subLog_index atSub
    have mine := unopened x (List.mem_of_getElem? atSub)
    rw [evEq] at mine
    have cut : c.own = c.own.take k ++ ev :: c.own.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k c.own, List.drop_eq_getElem_cons (by omega : k < c.own.length)]
      rw [List.getElem?_eq_getElem (by omega)] at found
      rw [Option.some.inj found]
    -- the record holds nothing yet
    have free : ∀ w, ¬ Holds cs (log.take i) nm w := by
      have state : recordAt cs (log.take i) nm = ⟨[], []⟩ := by
        unfold recordAt stateOf
        have now_ : current (cs nm) (subLog nm (log.take i)).length = some (c, c.own.take k) := by
          rw [split, count]
          cases rest with
          | nil => simp [current, uncarried]
          | cons d more => simp [current, uncarried, (by omega : k < c.own.length)]
        rw [now_]
        dsimp only
        rw [ended_of_idle idle, phase_of_idle idle]
        have notListening : listens (c.own.take k) = false := by
          unfold listens
          rw [lastCall_of_idle idle fun c b read => by cases c <;> first | rfl | cases read]; rfl
        have notOpening : activeOpen (c.own.take k) = false := by
          unfold activeOpen
          rw [lastCall_of_idle idle fun c b read => by cases c <;> first | rfl | cases read]; rfl
        rw [notListening, notOpening]
        rfl
      intro w holds
      unfold Holds at holds
      rw [state] at holds
      cases w <;> first | exact holds | cases holds
    have rule := reads.2.1 i _ atLog
    have paired : ev.addressed = true → ∃ p, x.pair = some p := by
      intro addressed
      obtain ⟨d, _, ok⟩ := tags k x atSub
      exact ⟨d.pair, ok.2.1 (by rw [evEq]; exact addressed)⟩
    have okEv := evs ev (List.mem_of_getElem? found)
    have nearAt : ∀ f seq syn t, Entry.lowerDeferred f seq syn ∈ entries (c.own.take k) →
        Entry.timerExpired t ∈ entries (c.own.take k) → t < f + 180000 := by
      have source : ∀ e, e ∈ entries (c.own.take k) → Idle e → (∀ x m, e ≠ .sent x m) →
          (∀ x m, e ≠ .received x m) → (∀ t b d, e ≠ .optionReset t b d) → ∃ y ∈ subLog nm log, y.ev = .entry e := by
        intro e member _ notSent notReceived notReset
        have : ∀ l : List (Ev Message), (∀ v ∈ l, v.Ok net) → e ∈ entries l → .entry e ∈ l := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons v more ih =>
            intro oks h
            have later := fun h => List.mem_cons_of_mem v (ih (fun v h => oks v (List.mem_cons_of_mem _ h)) h)
            cases v with
            | entry e' => rcases List.mem_cons.mp h with rfl | h
                          · exact List.mem_cons_self ..
                          · exact later h
            | dropped => exact later h
            | reset t s d => rcases List.mem_cons.mp h with rfl | h
                             · exact (notReset _ _ _ rfl).elim
                             · exact later h
            | rebuilt e' =>
              rcases List.mem_cons.mp h with rfl | h
              · have := oks (.rebuilt e) (List.mem_cons_self ..)
                cases e with
                | sent => exact (notSent _ _ rfl).elim
                | received => exact (notReceived _ _ rfl).elim
                | _ => cases this
              · exact later h
        have at_ := this _ (fun v h => evs v (List.mem_of_mem_take h)) member
        obtain ⟨j, place⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take at_)
        obtain ⟨y, atY, read⟩ := evAt place
        exact ⟨y, List.mem_of_getElem? atY, read⟩
      intro f seq syn t first second
      obtain ⟨y, inY, readY⟩ := source _ first trivial (by simp) (by simp) (by simp)
      obtain ⟨z, inZ, readZ⟩ := source _ second trivial (by simp) (by simp) (by simp)
      exact near y inY z inZ f seq syn t readY readZ
    have step : ∀ e, entries [ev] = [e] → (∀ x m, e ≠ .sent x m) ∧ ∀ t c, e ≠ .wire (.closed t c) := by
      intro e single
      rw [cut, entries_append, show ev :: c.own.drop (k + 1) = [ev] ++ c.own.drop (k + 1) from rfl, entries_append,
        single] at trace
      exact ⟨no_send_of_idle trace idle, no_close_of_idle trace idle nearAt⟩
    rw [List.take_add_one, found, Option.toList_some, entries_append]
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact idle e old
    · cases ev with
      | entry v =>
        obtain rfl := List.mem_singleton.mp new
        obtain ⟨notSent, notClosed⟩ := step _ rfl
        unfold EvOk at rule
        dsimp only at rule
        cases e with
        | sent y m => exact (notSent _ _ rfl).elim
        | received r m =>
          obtain ⟨p, pair⟩ := paired rfl
          rw [evEq, pair] at rule
          obtain ⟨w, _, holds, _⟩ := rule
          exact (free _ holds).elim
        | icmp t err =>
          rw [evEq] at rule
          obtain ⟨p, _, _, holds, _⟩ := rule
          exact (free _ holds).elim
        | optionReset => cases okEv
        | reclaimed t => have := (mine.2 _ rfl).1; cases this
        | wire w =>
          have shape := trace.1 (.wire w) (by rw [cut, entries_append]; simp [entries])
          cases w with
          | closed t cause => exact (notClosed _ _ rfl).elim
          | sent | received => cases shape
          | _ => trivial
        | user t call =>
          obtain ⟨gone, set⟩ := mine.2 _ rfl
          refine ⟨set, ?_, ?_, ?_⟩
          · have := mine.1; cases call <;> first | rfl | cases this
          · rintro rfl; cases gone
          · rintro rfl; cases gone
        | _ => trivial
      | dropped => cases new
      | reset t s d =>
        obtain ⟨p, pair⟩ := paired rfl
        unfold EvOk at rule
        dsimp only at rule
        rw [evEq, pair] at rule
        exact (free _ rule).elim
      | rebuilt v =>
        obtain rfl := List.mem_singleton.mp new
        cases e with
        | sent y m => exact ((step _ rfl).1 _ _ rfl).elim
        | received r m =>
          obtain ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, _, _, _, _, _, _, _, _, _, holds, _⟩ :=
            reads.2.cookieOpensOk.1 i nm x r m atLog evEq
          exact (free _ holds).elim
        | _ => cases okEv

#print axioms idle_of_unopened

end TcpLayerTopJoin
