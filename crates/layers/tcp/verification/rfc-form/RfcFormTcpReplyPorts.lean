import RfcFormTcpCalls.Bridge
import RfcFormTcpCalls.OldestTo

/-! # The ports of a queued reply are those of the segment it answers -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls

variable {Message : Type}

/-- The host log has a segment of no connection, answered with `seg`. -/
def Answered (L : List (HostEv Message)) (a : Arriving) (seg : Segment) (bs : Bytes) : Prop :=
  ∃ t, .closed t a (some (seg, bs)) ∈ L ∨ (∃ nm, .listen t nm a (some (seg, bs)) ∈ L) ∨
    ∃ diffserv, .cookie t a diffserv (seg, bs) ∈ L

theorem Answered.append {L : List (HostEv Message)} {a : Arriving} {seg : Segment} {bs : Bytes}
    (h : Answered L a seg bs) (more : List (HostEv Message)) : Answered (L ++ more) a seg bs := by
  obtain ⟨t, h | ⟨nm, h⟩ | ⟨diffserv, h⟩⟩ := h
  · exact ⟨t, .inl (List.mem_append_left _ h)⟩
  · exact ⟨t, .inr (.inl ⟨nm, List.mem_append_left _ h⟩)⟩
  · exact ⟨t, .inr (.inr ⟨diffserv, List.mem_append_left _ h⟩)⟩

/-- Each queued reply answers a segment of the host log, and no reset held on a row is one. -/
def QueueAnswers (L : List (HostEv Message)) (owed : OwedState) : Prop :=
  (∀ a diffserv seg bs, .reply a diffserv seg bs ∈ owed.replies → Answered L a seg bs) ∧
    ∀ nm a diffserv seg bs, (nm, QueuedReply.reply a diffserv seg bs) ∉ owed.aborts

private theorem erase_sub {nm : Nat} {x : Nat × QueuedReply} :
    ∀ {l : List (Nat × QueuedReply)}, x ∈ eraseFirstAbort nm l → x ∈ l
  | [], h => h
  | p :: rest, h => by
    unfold eraseFirstAbort at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (erase_sub h)

theorem QueueAnswers.step {L : List (HostEv Message)} {owed next : OwedState}
    {e : CallsEv Message} (before : QueueAnswers L owed) (run : owedStep owed e = some next) :
    QueueAnswers (L ++ toHostLog [e]) next := by
  have kept : QueueAnswers (L ++ toHostLog [e]) owed :=
    ⟨fun a diffserv seg bs inside => (before.1 a diffserv seg bs inside).append _, before.2⟩
  have dropped {rest : List QueuedReply} (fewer : rest ⊆ owed.replies) :
      QueueAnswers (L ++ toHostLog [e]) { owed with replies := rest } :=
    ⟨fun a diffserv seg bs inside => kept.1 a diffserv seg bs (fewer inside), kept.2⟩
  have conn (aborts : List (Nat × QueuedReply)) (sub : ∀ x ∈ aborts, x ∈ owed.aborts)
      (r : QueuedReply) (reset : ∀ a diffserv seg bs, r ≠ .reply a diffserv seg bs) :
      QueueAnswers (L ++ toHostLog [e]) { replies := owed.replies ++ [r], aborts } := by
    refine ⟨fun a diffserv seg bs inside => ?_, fun nm a diffserv seg bs inside => kept.2 nm a diffserv seg bs (sub _ inside)⟩
    rcases List.mem_append.mp inside with inside | inside
    · exact kept.1 a diffserv seg bs inside
    · exact absurd (List.mem_singleton.mp inside).symm (reset a diffserv seg bs)
  have reply (a : Arriving) (diffserv : Nat) (seg : Segment) (bs : Bytes)
      (logged : Answered (L ++ toHostLog [e]) a seg bs) :
      QueueAnswers (L ++ toHostLog [e]) { owed with replies := owed.replies ++ [.reply a diffserv seg bs] } := by
    refine ⟨fun _ _ _ _ inside => ?_, kept.2⟩
    rcases List.mem_append.mp inside with inside | inside
    · exact kept.1 _ _ _ _ inside
    · cases List.mem_singleton.mp inside; exact logged
  cases e with
  | host e =>
    simp only [owedStep] at run
    split at run
    · cases run; exact kept
    · cases run
  | closedOwe t a seg bs =>
    cases run
    exact reply a _ seg bs ⟨t, .inl (List.mem_append_right _ List.mem_cons_self)⟩
  | listenOwe t nm a seg bs =>
    cases run
    exact reply a _ seg bs ⟨t, .inr (.inl ⟨nm, List.mem_append_right _ List.mem_cons_self⟩)⟩
  | cookieOwe t a diffserv seg bs =>
    cases run
    exact reply a diffserv seg bs ⟨t, .inr (.inr ⟨diffserv, List.mem_append_right _ List.mem_cons_self⟩)⟩
  | connRstOwe => cases run; exact conn owed.aborts (fun _ h => h) _ (fun _ _ _ _ => nofun)
  | abortOwe | keepAliveAbortOwe =>
    cases run
    refine ⟨kept.1, fun nm a diffserv seg bs inside => ?_⟩
    rcases List.mem_append.mp inside with inside | inside
    · exact kept.2 nm a diffserv seg bs inside
    · cases List.mem_singleton.mp inside
  | flushAbort t nm =>
    simp only [owedStep] at run
    split at run
    · cases run
    · rename_i who item found
      cases run
      refine conn _ (fun _ => erase_sub) item fun a diffserv seg bs same => ?_
      exact kept.2 who a diffserv seg bs (same ▸ List.mem_of_find?_eq_some found)
  | sendReply | unsentReply | sendConnReply | unsentConnReply =>
    simp only [owedStep] at run
    split at run
    · rename_i taken
      split at run
      · cases run; exact dropped (mem_of_takeOldestTo taken).2
      · cases run
    · cases run
  | droppedReply =>
    simp only [owedStep] at run
    split at run
    · split at run
      · rename_i queue
        cases run; exact dropped (by simp [queue])
      · cases run
    · cases run
  | _ => cases run; exact kept

theorem queueAnswers {l : List (CallsEv Message)} {owed : OwedState}
    (queue : owedState l = some owed) : QueueAnswers (toHostLog l) owed := by
  induction l using List.reverseRecOn generalizing owed with
  | nil => cases queue; exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩
  | append_singleton l e ih =>
    rw [owedState_append] at queue
    cases before : owedState l with
    | none => rw [before] at queue; cases queue
    | some held =>
      rw [before] at queue
      have run : owedStep held e = some owed := by
        simp only [Option.bind_some, owedFrom] at queue
        split at queue
        · rename_i after; rw [after]; exact queue
        · cases queue
      rw [toHostLog_append]
      exact (ih before).step run

/-- A queued reply goes back to the ports the segment it answers came from. -/
theorem reply_ports {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {l : List (CallsEv Message)}
    {cs : Nat → List (Inc Message)} {owed : OwedState}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (queue : owedState l = some owed) {a : Arriving} {diffserv : Nat} {seg : Segment} {bs : Bytes}
    (queued : .reply a diffserv seg bs ∈ owed.replies) :
    seg.header.srcPort = a.seg.header.dstPort ∧ seg.header.dstPort = a.seg.header.srcPort := by
  obtain ⟨t, inside | ⟨nm, inside⟩ | ⟨_, inside⟩⟩ := (queueAnswers queue).1 a diffserv seg bs queued <;>
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inside <;> have rule := reads.2.1 i _ at_
  · obtain ⟨-, -, -, -, -, answer⟩ := rule
    unfold ClosedOk at answer
    split at answer
    · cases answer
    · obtain ⟨r, same, form⟩ := answer
      cases same
      exact ⟨form.1, form.2.1⟩
  · obtain ⟨-, -, -, w, -, -, answer⟩ := rule
    obtain ⟨-, -, -, -, form⟩ := answer
    exact ⟨form.1, form.2.1⟩
  · obtain ⟨-, -, -, -, -, -, -, k, net, -, -, form, -⟩ := rule
    exact form.ports

end HostCalls
end TcpProtoSpec
