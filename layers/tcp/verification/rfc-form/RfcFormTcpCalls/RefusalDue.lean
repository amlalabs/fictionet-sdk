import RfcFormTcpCalls.RefusalKept

/-! # When the answer to a segment PAWS refused is due

RFC 9293 3.8.6.3: "the delay MUST be less than 0.5 seconds (MUST-40)". `RefusalKept` says no time.
`RefusalDue` says it of an unfinished log: every segment PAWS refused was answered in time, or an
answer at `T` still is. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

open TcpProtoSpec TcpProtoSpec.HostForm

variable {Message : Type} {log log' : List (CallsEv Message)} {nm : Nat} {tr : List Event} {T : Nat}

/-- An answer at `t` to `x` is in time: in less than 500 ms, unless the layer below deferred it. -/
def InTime (log : List (CallsEv Message)) (nm : Nat) (x : Rx) (t : Nat) : Prop :=
  t < x.t + ackDelayMs ∨ AckDeferredBelow log nm x

/-- `AckedOrEnded`, in time. -/
def AnsweredInTime (log : List (CallsEv Message)) (nm : Nat) (tr : List Event) (i : Nat) (x : Rx) : Prop :=
  (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧ InTime log nm x t.t ∧ t.seg.header.flags.ack = true ∧
    t.seg.header.flags.rst = false ∧ le32 x.d.rcvNxt t.seg.header.ack = true) ∨
  ∃ k e, i ≤ k ∧ tr[k]? = some e ∧ InTime log nm x e.time ∧ ended (tr.take (k + 1)) = true

/-- Every segment PAWS refused and TCP does not drop was answered in time, or an answer at `T` is. -/
def RefusalDue (log : List (CallsEv Message)) (nm : Nat) (tr : List Event) (T : Nat) : Prop :=
  ∀ i x, tr[i]? = some (.received x) → x.d.verdict = .rejectSendAck → x.d.action ≠ .dropSilent →
    AnsweredInTime log nm tr i x ∨ InTime log nm x T

theorem InTime.earlier {x : Rx} {t t' : Nat} (soon : InTime log nm x t') (le : t ≤ t') :
    InTime log nm x t :=
  soon.imp_left (Nat.lt_of_le_of_lt le)

theorem InTime.in_log {x : Rx} {t : Nat} (soon : InTime log nm x t)
    (more : AckDeferredBelow log nm x → AckDeferredBelow log' nm x) : InTime log' nm x t :=
  soon.imp_right more

theorem AnsweredInTime.in_log {i : Nat} {x : Rx} (answered : AnsweredInTime log nm tr i x)
    (more : AckDeferredBelow log nm x → AckDeferredBelow log' nm x) : AnsweredInTime log' nm tr i x := by
  rcases answered with ⟨k, t, past, found, soon, rest⟩ | ⟨k, e, past, found, soon, over⟩
  · exact .inl ⟨k, t, past, found, soon.in_log more, rest⟩
  · exact .inr ⟨k, e, past, found, soon.in_log more, over⟩

theorem AnsweredInTime.append {i : Nat} {x : Rx} (answered : AnsweredInTime log nm tr i x)
    (es : List Event) : AnsweredInTime log nm (tr ++ es) i x := by
  rcases answered with ⟨k, t, past, found, rest⟩ | ⟨k, e, past, found, soon, over⟩
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    exact .inl ⟨k, t, past, by rw [List.getElem?_append_left inside]; exact found, rest⟩
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    exact .inr ⟨k, e, past, by rw [List.getElem?_append_left inside]; exact found, soon,
      by rw [List.take_append_of_le_length inside]; exact over⟩

/-- The answer that a log no later than `T` holds is in time, if one at `T` is. -/
theorem AckedOrEnded.in_time {i : Nat} {x : Rx} (answered : AckedOrEnded tr i x)
    (times : ∀ e ∈ tr, e.time ≤ T) (soon : InTime log nm x T) : AnsweredInTime log nm tr i x := by
  rcases answered with ⟨k, t, past, found, rest⟩ | ⟨k, past, few, over⟩
  · exact .inl ⟨k, t, past, found, soon.earlier (times _ (List.mem_of_getElem? found)), rest⟩
  · exact .inr ⟨k, tr[k], past, List.getElem?_eq_getElem few,
      soon.earlier (times _ (List.getElem_mem few)), over⟩

/-- In a log that ended, every such segment was answered in time. -/
theorem RefusalDue.answered_of_ended (due : RefusalDue log nm tr T) (times : ∀ e ∈ tr, e.time ≤ T)
    (over : ended tr = true) {i : Nat} {x : Rx} (found : tr[i]? = some (.received x))
    (refused : x.d.verdict = .rejectSendAck) (kept : x.d.action ≠ .dropSilent) :
    AnsweredInTime log nm tr i x := by
  rcases due i x found refused kept with answered | soon
  · exact answered
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    exact AckedOrEnded.in_time (.inr ⟨tr.length - 1, by omega, by omega,
      by rw [Nat.sub_add_cancel (by omega), List.take_length]; exact over⟩) times soon

/-- In a log that owes no ACK, every such segment was answered in time. -/
theorem RefusalDue.answered_of_kept {a : Agreed} (due : RefusalDue log nm tr T)
    (times : ∀ e ∈ tr, e.time ≤ T) (kept : RefusalKept a tr) {i : Nat} {x : Rx}
    (found : tr[i]? = some (.received x)) (refused : x.d.verdict = .rejectSendAck)
    (replies : x.d.action = .replyAck) (none_ : Reply.ack x.d.rcvNxt ∉ owedReplies a tr) :
    AnsweredInTime log nm tr i x := by
  rcases due i x found refused (by rw [replies]; decide) with answered | soon
  · exact answered
  · exact ((kept i x found refused replies).resolve_right none_).in_time times soon

theorem RefusalDue.earlier {T' : Nat} (due : RefusalDue log nm tr T') (le : T ≤ T') :
    RefusalDue log nm tr T :=
  fun i x found refused kept => (due i x found refused kept).imp_right (·.earlier le)

theorem RefusalDue.in_log (due : RefusalDue log nm tr T)
    (more : ∀ x, AckDeferredBelow log nm x → AckDeferredBelow log' nm x) : RefusalDue log' nm tr T :=
  fun i x found refused kept => (due i x found refused kept).imp (·.in_log (more x)) (·.in_log (more x))

/-- The log grows by events of which the arrivals come at `T` or later. -/
theorem RefusalDue.append {es : List Event} (due : RefusalDue log nm tr T)
    (late : ∀ x, Event.received x ∈ es → T ≤ x.t) : RefusalDue log nm (tr ++ es) T := by
  intro i x found refused kept
  rcases Nat.lt_or_ge i tr.length with inside | outside
  · rw [List.getElem?_append_left inside] at found
    exact (due i x found refused kept).imp_left (·.append es)
  · rw [List.getElem?_append_right outside] at found
    have := late x (List.mem_of_getElem? found)
    exact .inr (.inl (by unfold ackDelayMs; omega))

end TcpProtoSpec.HostCalls
