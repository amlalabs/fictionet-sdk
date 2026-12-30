import RfcFormTcpDataPutOff
import TcpLayer.Inv.TopInv.TaggedList

/-! # What a host's log says of the connections it opened (`OpenedLog`)

An active OPEN that names its connection is the first event of its record, since the OPEN takes a
name no record has. And a segment is put off only on a connection that is there (`Uniq.TimerOpen`). -/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The event puts a segment off. -/
def ofTimerConn : HostEv Msg → Bool
  | .conn _ x => Uniq.ofTimer x.ev
  | _ => false

/-! ## Events that open nothing and put nothing off -/

/-- No event of the log is an accepted active OPEN that names its connection, and none puts a segment
off. -/
structure NoOpenOrTimer (log : List (HostEv Msg)) : Prop where
  no_open : ∀ nm (tag : Tagged Msg) t la b r op, HostEv.conn nm tag ∈ log →
    tag.ev = .entry (.user t (.openActive la b r)) → tag.opens = some op → False
  no_timer : log.any ofTimerConn = false

namespace NoOpenOrTimer

theorem nil : NoOpenOrTimer [] where
  no_open _ _ _ _ _ _ _ member := by cases member
  no_timer := rfl

theorem append {l r : List (HostEv Msg)} (left : NoOpenOrTimer l) (right : NoOpenOrTimer r) :
    NoOpenOrTimer (l ++ r) where
  no_open nm tag t la b rc op member :=
    (List.mem_append.mp member).elim (left.no_open nm tag t la b rc op) (right.no_open nm tag t la b rc op)
  no_timer := by rw [List.any_append, left.no_timer, right.no_timer]; rfl

theorem conn {nm : Nat} {tag : Tagged Msg} (other : ∀ t la b r, tag.ev ≠ .entry (.user t (.openActive la b r)))
    (stays : Uniq.ofTimer tag.ev = false := by rfl) : NoOpenOrTimer [.conn nm tag] where
  no_open _ tag' t la b r _ member call _ := by
    rw [(HostEv.conn.inj (List.mem_singleton.mp member)).2] at call
    exact other t la b r call
  no_timer := by simpa [ofTimerConn] using stays

theorem nonConn {event : HostEv Msg} (other : ∀ nm tag, event ≠ .conn nm tag) : NoOpenOrTimer [event] where
  no_open nm tag _ _ _ _ _ member := (other nm tag (List.mem_singleton.mp member).symm).elim
  no_timer := by
    cases event with
    | conn nm tag => exact absurd rfl (other nm tag)
    | _ => rfl

theorem taggedList {nm : Nat} {tags : List (Tagged Msg)}
    (safe : ∀ tag ∈ tags, ∀ t la b r, tag.ev ≠ .entry (.user t (.openActive la b r)))
    (stays : (tags.any fun tag => Uniq.ofTimer tag.ev) = false := by rfl) :
    NoOpenOrTimer (tags.map (HostEv.conn nm)) where
  no_open _ tag t la b r _ member call _ := by
    obtain ⟨event, present, equal⟩ := List.mem_map.mp member
    rw [← (HostEv.conn.inj equal).2] at call
    exact safe event present t la b r call
  no_timer := by rw [List.any_map]; exact stays

theorem notOpen {nm : Nat} {xs : List (Tagged Msg)} (closed : ∀ x ∈ xs, x.ev.isOpen = false)
    (stays : (xs.any fun tag => Uniq.ofTimer tag.ev) = false := by rfl) :
    NoOpenOrTimer (xs.map (HostEv.conn nm)) :=
  taggedList (fun tag member t la b r call => by
    have closed := closed tag member
    simp [call, Ev.isOpen] at closed) stays

theorem appendCalls {l es : List (CallsEv Msg)} (before : NoOpenOrTimer (toHostLog l))
    (added : NoOpenOrTimer (toHostLog es)) : NoOpenOrTimer (toHostLog (l ++ es)) := by
  rw [toHostLog_append]
  exact before.append added

theorem call {event : CallsEv Msg}
    (safe : ∀ nm (tag : Tagged Msg) t la b r, event = .host (.conn nm tag) →
      tag.ev ≠ .entry (.user t (.openActive la b r)))
    (stays : (toHostLog [event]).any ofTimerConn = false := by rfl) : NoOpenOrTimer (toHostLog [event]) where
  no_open nm tag t la b r _ member call _ := by
    cases event with
    | host native => exact safe nm tag t la b r (congrArg CallsEv.host (List.mem_singleton.mp member).symm) call
    | _ => simp [toHostLog] at member; try aesop
  no_timer := stays

end NoOpenOrTimer

/-- No protocol event comes before a record of the timer, and one asks for `going`. A segment after the SYN that was put
off asks for `went`. -/
def TimerFirst (going : Prop) (xs : List (Tagged Msg)) (went : Prop := False) : Prop :=
  Uniq.timerFirst xs = true ∧ ((xs.any fun x => Uniq.ofTimer x.ev) = true → going) ∧
    ((xs.any fun x => Uniq.putsText x.ev) = true → went)

theorem TimerFirst.of_no_text {going went : Prop} {xs : List (Tagged Msg)} (first : Uniq.timerFirst xs = true) (goes : going)
    (none_ : (xs.any fun x => Uniq.putsText x.ev) = false) : TimerFirst going xs went :=
  ⟨first, fun _ => goes, fun puts => (Bool.false_ne_true (none_.symm.trans puts)).elim⟩

theorem TimerFirst.none {going went : Prop} {xs : List (Tagged Msg)}
    (other : (xs.any fun x => Uniq.ofTimer x.ev) = false) : TimerFirst going xs went :=
  have never {some_ : Prop} (is : (xs.any fun x => Uniq.ofTimer x.ev) = true) : some_ :=
    (Bool.false_ne_true (other.symm.trans is)).elim
  ⟨Uniq.timerFirst_of_none other, never, fun puts => by
    obtain ⟨x, here, text⟩ := List.any_eq_true.mp puts
    exact never (List.any_eq_true.mpr ⟨x, here, Uniq.ofTimer_of_putsText text⟩)⟩

/-! ## The log -/

structure OpenedLog (log : List (HostEv Msg)) : Prop where
  first : ∀ nm, Uniq.OpenFirst (subLog nm log)
  timer : ∀ nm, Uniq.TimerOpen (subLog nm log)
  text : ∀ nm, Uniq.TextPutOff (subLog nm log)

namespace OpenedLog

theorem nil : OpenedLog [] where
  first _ _ _ _ _ _ _ _ get := by simp [subLog] at get
  timer _ := .nil
  text _ := .nil

/-- The record's events after a step that opens nothing. -/
theorem first_append {l r : List (HostEv Msg)} (before : ∀ nm, Uniq.OpenFirst (subLog nm l))
    (added : ∀ nm (tag : Tagged Msg) t la b rc op, HostEv.conn nm tag ∈ r →
      tag.ev = .entry (.user t (.openActive la b rc)) → tag.opens = some op → False) (nm : Nat) :
    Uniq.OpenFirst (subLog nm (l ++ r)) := by
  intro k x t la b rc op get call opens
  rw [Uniq.subLog_append] at get
  rcases Nat.lt_or_ge k (subLog nm l).length with early | late
  · rw [List.getElem?_append_left early] at get
    exact before nm k x t la b rc op get call opens
  · rw [List.getElem?_append_right late] at get
    exact (added nm x t la b rc op (Uniq.mem_subLog (List.mem_of_getElem? get)) call opens).elim

theorem append {l r : List (HostEv Msg)} (before : OpenedLog l) (added : NoOpenOrTimer r) :
    OpenedLog (l ++ r) :=
  have quiet (nm x) (member : x ∈ subLog nm r) : Uniq.ofTimer x.ev = false := by
    simpa [ofTimerConn] using List.any_eq_false.mp added.no_timer _ (Uniq.mem_subLog member)
  { first := first_append before.first added.no_open
    timer := fun nm => Uniq.subLog_append nm l r ▸ (before.timer nm).append (quiet nm)
    text := fun nm => Uniq.subLog_append nm l r ▸ (before.text nm).append (quiet nm) }

theorem appendCalls {l es : List (CallsEv Msg)} (before : OpenedLog (toHostLog l))
    (added : NoOpenOrTimer (toHostLog es)) : OpenedLog (toHostLog (l ++ es)) := by
  rw [toHostLog_append]
  exact before.append added

theorem subLog_conns (n nm : Nat) : ∀ xs : List (Tagged Msg),
    subLog n (xs.map (HostEv.conn nm)) = if nm = n then xs else []
  | [] => by simp [subLog]
  | x :: rest => by
    rw [List.map_cons]
    unfold subLog
    rw [subLog_conns n nm rest]
    split <;> rfl

/-- A step's entries under one name. -/
theorem record {l es : List (CallsEv Msg)} {nm : Nat} {xs : List (Tagged Msg)} {going went : Prop}
    (before : OpenedLog (toHostLog l)) (log : toHostLog es = xs.map (HostEv.conn nm))
    (closed : ∀ x ∈ xs, x.ev.isOpen = false) (first : TimerFirst going xs went)
    (begun : going → Uniq.Begun (subLog nm (toHostLog l)))
    (sent : went → Uniq.SynWent (proj (entries ((subLog nm (toHostLog l)).map Tagged.ev))) := by exact False.elim) :
    OpenedLog (toHostLog (l ++ es)) where
  first := by
    rw [toHostLog_append, log]
    refine first_append before.first fun _ _ _ _ _ _ _ member call _ => ?_
    obtain ⟨x, inside, same⟩ := List.mem_map.mp member
    have closed := closed x inside
    rw [(HostEv.conn.inj same).2, call] at closed
    cases closed
  timer n := by
    rw [toHostLog_append, log, Uniq.subLog_append]
    by_cases same : nm = n
    · subst same
      rw [subLog_conns, ite_eq_left rfl]
      exact (before.timer nm).records first.1 fun of => begun (first.2.1 of)
    · rw [subLog_conns, ite_eq_right same, List.append_nil]
      exact before.timer n
  text n := by
    rw [toHostLog_append, log, Uniq.subLog_append]
    by_cases same : nm = n
    · subst same
      rw [subLog_conns, ite_eq_left rfl]
      exact (before.text nm).records first.1 fun of => sent (first.2.2 of)
    · rw [subLog_conns, ite_eq_right same, List.append_nil]
      exact before.text n

/-- A record event under a name the log has not used is its record's first
event, whatever it is. -/
theorem fresh {l : List (HostEv Msg)} {nm : Nat} {tag : Tagged Msg} (before : OpenedLog l)
    (fresh : nm ∉ names l) (stays : Uniq.ofTimer tag.ev = false := by rfl) :
    OpenedLog (l ++ [.conn nm tag]) where
  first n k x t la b rc op get call opens := by
    by_cases same : nm = n
    · subst same
      rw [Uniq.subLog_append, subLog_nil_of_not_mem_names fresh] at get
      simp only [subLog, ↓reduceIte, List.nil_append] at get
      cases k with
      | zero => rfl
      | succ k => simp at get
    · rw [Uniq.subLog_append] at get
      have none : subLog n [HostEv.conn nm tag] = [] := by simp [subLog, same]
      rw [none, List.append_nil] at get
      exact before.first n k x t la b rc op get call opens
  timer n := Uniq.subLog_append n l _ ▸ (before.timer n).append fun x member =>
    (HostEv.conn.inj (List.mem_singleton.mp (Uniq.mem_subLog member))).2 ▸ stays
  text n := Uniq.subLog_append n l _ ▸ (before.text n).append fun x member =>
    (HostEv.conn.inj (List.mem_singleton.mp (Uniq.mem_subLog member))).2 ▸ stays

end OpenedLog

end TcpLayerTopInv
