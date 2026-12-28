import TcpLayer.Lemmas.ReceiveGives.InOneCall

/-! # A connection's log over one call

The record of a name grows by the events of one call. `log_of_call`: when none of them is an arrival or an OPEN, the log of the
connection that was there before the call grows by all octets of the call, and the log of any other by none. `log_without`: a call
that gives or takes no octet leaves every log as it is. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.SendStream (sendStream_append receivedStream_append)

set_option autoImplicit false

namespace TcpLayerReceiveGives

/-- Where the log at `k` begins among the events of its record. -/
def startAt {M : Type} (zs : List (Inc M)) (k : Nat) : Nat := ((zs.take k).flatMap (·.own)).length

/-- The log of the connection `z`, at `k` of a record, when the record has `n` events; it is empty until the connection begins. -/
def logTo {M : Type} (zs : List (Inc M)) (k : Nat) (z : Inc M) (n : Nat) : List (Entry M) :=
  if startAt zs k ≤ n then entries (z.carried ++ z.own.take (n - startAt zs k)) else []

/-- When the record has `n` events, the connection `z` at `k` has begun and the next has not. -/
def InPlace {M : Type} (zs : List (Inc M)) (k : Nat) (z : Inc M) (n : Nat) : Prop :=
  logTo zs k z n ≠ [] ∧ (n < startAt zs (k + 1) ∨ zs.length = k + 1)

/-- A part `m` of three lists in a row, cut where they meet. -/
private theorem cut {α : Type} {a o c b m d : List α} (is : a ++ (o ++ c) = b ++ (m ++ d)) :
    m = (a.take (b.length + m.length)).drop b.length ++ ((o.take (b.length + m.length - a.length)).drop (b.length - a.length) ++
      (c.take (b.length + m.length - a.length - o.length)).drop (b.length - a.length - o.length)) := by
  have whole : m = ((a ++ (o ++ c)).take (b.length + m.length)).drop b.length := by
    rw [is, ← List.append_assoc, List.take_left' (List.length_append ..), List.drop_left]
  conv_lhs => rw [whole]
  simp only [List.take_append, List.drop_append, List.length_take]
  congr 3 <;> omega

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)} {nm : Nat} {z : Inc M}
  (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
include reads named

/-- A connection that ended has events of its own; and only a segment, the last of them, reopens it. -/
private theorem next_from_start {k : Nat} {b : Inc M} (before : (cs nm)[k]? = some b) (at_ : (cs nm)[k + 1]? = some z) :
    ∃ front e, b.own = front ++ [e] ∧ (Still e → z.start.isReopened = false) := by
  obtain ⟨_, ⟨ended_, -, carried⟩, -⟩ := follows_at none _ k b z (reads.1 nm named).2.1 before at_
  rcases List.eq_nil_or_concat b.own with none_ | ⟨front, e, own⟩
  · have := TcpLayerTopRecoverable.carried_not_ended reads named b (List.mem_of_getElem? before)
    unfold Conn.proto Conn.log at ended_
    rw [show b.toConn.own = [] from none_, List.append_nil, this] at ended_
    cases ended_
  · rw [List.concat_eq_append] at own
    refine ⟨front, e, own, fun still => ?_⟩
    cases start : z.start with
    | reopened =>
      rw [show z.toConn.start = .reopened from start] at carried
      obtain ⟨x, _, m, last, -⟩ := carried
      unfold Conn.log at last
      rw [show b.toConn.own = _ from own, ← List.append_assoc, List.getLast?_concat] at last
      exact (still.2.2 x m (Option.some.inj last)).elim
    | resumed => rw [show z.toConn.start = .resumed _ from start] at carried; exact carried.elim
    | _ => rfl

/-- Connections that begin while no segment comes and no OPEN passes have no octet yet. -/
private theorem none_later : ∀ (later : List (Inc M)) (k : Nat), (cs nm).drop k = later →
    (∀ z, (cs nm)[k]? = some z → z.start.isReopened = false) → ∀ part, part <+: later.flatMap (·.own) → (∀ e ∈ part, Still e) →
    sendStream (entries part) = [] ∧ receivedStream (entries part) = []
  | [], _, _, _, part, begins, _ => by rw [List.prefix_nil.mp begins]; exact ⟨rfl, rfl⟩
  | z :: later, k, are, fromStart, part, begins, still => by
    have at_ : (cs nm)[k]? = some z := by rw [← List.head?_drop, are]; rfl
    have next : (cs nm).drop (k + 1) = later := by rw [← List.tail_drop, are]; rfl
    rw [List.flatMap_cons] at begins
    obtain ⟨more, begins⟩ := begins
    obtain ⟨rest, rfl, tail⟩ | ⟨v, own, -⟩ := List.append_eq_append_iff.mp begins.symm
    rotate_left
    · exact none_at_start reads named at_ (fromStart z at_) own still
    · have own := none_at_start reads named at_ (fromStart z at_) (List.append_nil _).symm
        fun e here => still e (List.mem_append_left _ here)
      have others := none_later later (k + 1) next (fun y after => by
        obtain ⟨front, e, is, calm⟩ := next_from_start reads named at_ after
        exact calm (still e (List.mem_append_left _ (is ▸ List.mem_append_right _ List.mem_cons_self))))
        rest ⟨more, tail.symm⟩ fun e here => still e (List.mem_append_right _ here)
      rw [entries_append, sendStream_append, receivedStream_append, own.1, own.2, others.1, others.2]
      exact ⟨rfl, rfl⟩

variable {k : Nat} (at_ : (cs nm)[k]? = some z)
include at_

/-- A reopened connection took over the segment that opened it. -/
private theorem from_start_of_bare (bare : entries z.carried = []) : z.start.isReopened = false := by
  have record := reads.1 nm named
  cases k with
  | zero => rw [(first_of_recReads record at_).1]; rfl
  | succ k =>
    obtain ⟨_, ⟨-, -, carried⟩, -⟩ := follows_at none _ k _ z record.2.1
      (List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)) at_
    cases start : z.start with
    | reopened =>
      rw [show z.toConn.start = .reopened from start] at carried
      obtain ⟨_, _, _, -, -, carried⟩ := carried
      rw [show z.carried = _ from carried, reopenCarried, entries_append] at bare
      exact (List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp bare).2).elim
    | resumed => rw [show z.toConn.start = .resumed _ from start] at carried; exact carried.elim
    | _ => rfl

omit named reads in
private theorem next_at : startAt (cs nm) (k + 1) = startAt (cs nm) k + z.own.length := by
  unfold startAt
  rw [List.take_add_one, at_, List.flatMap_append, List.length_append]
  simp

/-- The log gets its part of the next `m` events, and nothing of what the connection took over is an octet. -/
private theorem grown (n m : Nat) :
    let part := (z.own.take (n + m - startAt (cs nm) k)).drop (n - startAt (cs nm) k)
    sendStream (logTo (cs nm) k z (n + m)) = sendStream (logTo (cs nm) k z n) ++ sendStream (entries part) ∧
      receivedStream (logTo (cs nm) k z (n + m)) = receivedStream (logTo (cs nm) k z n) ++ receivedStream (entries part) := by
  intro part
  have carried := carried_streams reads named (List.mem_of_getElem? at_)
  by_cases begun : startAt (cs nm) k ≤ n
  · have whole : z.own.take (n + m - startAt (cs nm) k) = z.own.take (n - startAt (cs nm) k) ++ part := by
      conv_lhs => rw [← List.take_append_drop (n - startAt (cs nm) k) (z.own.take _), List.take_take, Nat.min_eq_left (by omega)]
    unfold logTo
    rw [ite_eq_left begun, ite_eq_left (by omega), whole, ← List.append_assoc, entries_append _ part, sendStream_append,
      receivedStream_append]
    exact ⟨rfl, rfl⟩
  · have all : part = z.own.take (n + m - startAt (cs nm) k) := by
      unfold part
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ startAt (cs nm) k), List.drop_zero]
    unfold logTo
    rw [ite_eq_right begun, all]
    split
    · rw [entries_append, sendStream_append, receivedStream_append, carried.1, carried.2]
      exact ⟨rfl, rfl⟩
    · rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero]
      exact ⟨rfl, rfl⟩

variable {before more after : List (Ev M)} (events : (subLog nm log).map Tagged.ev = before ++ (more ++ after))
include events

private theorem shared : more = (((cs nm).take k).flatMap (·.own) |>.take (before.length + more.length)).drop before.length ++
    ((z.own.take (before.length + more.length - startAt (cs nm) k)).drop (before.length - startAt (cs nm) k) ++
      ((((cs nm).drop (k + 1)).flatMap (·.own)).take (before.length + more.length - startAt (cs nm) k - z.own.length)).drop
        (before.length - startAt (cs nm) k - z.own.length)) := by
  refine cut (d := after) ?_
  rw [← events, (reads.1 nm named).2.2.2.2.2.1, ← List.flatMap_def]
  conv_rhs => rw [← List.take_append_drop k (cs nm), List.flatMap_append,
    ← List.getElem_cons_drop (List.getElem?_eq_some_iff.mp at_).1, (List.getElem?_eq_some_iff.mp at_).2, List.flatMap_cons]

/-- A call that gives no octet, or takes none, adds none to a log. -/
theorem log_without :
    (sendStream (entries more) = [] →
      sendStream (logTo (cs nm) k z (before.length + more.length)) = sendStream (logTo (cs nm) k z before.length)) ∧
    (receivedStream (entries more) = [] →
      receivedStream (logTo (cs nm) k z (before.length + more.length)) = receivedStream (logTo (cs nm) k z before.length)) := by
  obtain ⟨sent, received⟩ := grown reads named at_ before.length more.length
  have is := shared reads named at_ events
  constructor <;> intro none_ <;> rw [is, entries_append, entries_append] at none_
  · rw [sendStream_append, sendStream_append, List.append_eq_nil_iff, List.append_eq_nil_iff] at none_
    rw [sent, none_.2.1, List.append_nil]
  · rw [receivedStream_append, receivedStream_append, List.append_eq_nil_iff, List.append_eq_nil_iff] at none_
    rw [received, none_.2.1, List.append_nil]

variable (still : ∀ e ∈ more, Still e)
include still

/-- **The octets of a call are on the log that it found**, when the next connection of the name had not begun. -/
theorem log_of_call (place : InPlace (cs nm) k z before.length) :
    sendStream (logTo (cs nm) k z (before.length + more.length)) =
        sendStream (logTo (cs nm) k z before.length) ++ sendStream (entries more) ∧
      receivedStream (logTo (cs nm) k z (before.length + more.length)) =
        receivedStream (logTo (cs nm) k z before.length) ++ receivedStream (entries more) := by
  obtain ⟨held, last⟩ := place
  obtain ⟨sent, received⟩ := grown reads named at_ before.length more.length
  have is := shared reads named at_ events
  have begun : startAt (cs nm) k ≤ before.length := by
    by_contra no
    exact held (ite_eq_right no)
  rw [List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le' ..) begun), List.nil_append] at is
  generalize ownPart : (z.own.take (before.length + more.length - startAt (cs nm) k)).drop (before.length - startAt (cs nm) k) = part
    at is sent received
  generalize laterPart : List.drop _ (List.take _ (((cs nm).drop (k + 1)).flatMap (·.own))) = later at is
  suffices none_ : sendStream (entries later) = [] ∧ receivedStream (entries later) = [] by
    rw [sent, received, is, entries_append, sendStream_append, receivedStream_append, none_.1, none_.2, List.append_nil,
      List.append_nil]
    exact ⟨rfl, rfl⟩
  by_cases empty : later = []
  · rw [empty]; exact ⟨rfl, rfl⟩
  rcases last with last | last
  · rw [next_at at_] at last
    rw [show before.length - startAt (cs nm) k - z.own.length = 0 by omega, List.drop_zero] at laterPart
    have long : z.own.length < before.length + more.length - startAt (cs nm) k := by
      by_contra short
      exact empty (by rw [← laterPart, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt short), List.take_zero])
    refine none_later reads named _ (k + 1) rfl (fun y next => ?_) later (laterPart ▸ List.take_prefix _ _)
      fun e here => still e (is ▸ List.mem_append_right _ here)
    obtain ⟨front, e, own, calm⟩ := next_from_start reads named at_ next
    refine calm (still e (is ▸ List.mem_append_left _ (ownPart ▸ ?_)))
    rw [own, List.length_append, List.length_singleton] at last
    rw [List.take_of_length_le (Nat.le_of_lt long), own, List.drop_append_of_le_length (by omega)]
    exact List.mem_append_right _ List.mem_cons_self
  · rw [List.drop_eq_nil_of_le (Nat.le_of_eq last)] at laterPart
    exact (empty (by simpa using laterPart.symm)).elim

omit reads named at_ events still in
private theorem still_of_nothing {es : List (Ev M)} (none_ : entries es = []) : ∀ e ∈ es, Still e := by
  intro e here
  have none_ : ∀ x, x ∉ entries [e] := fun x inside => List.not_mem_nil (none_ ▸ mem_entries.mpr ⟨e, here, inside⟩)
  cases e with
  | dropped => exact ⟨rfl, rfl, by simp⟩
  | _ => exact (none_ _ List.mem_cons_self).elim

/-- **Any other log of the name gets no octet of a call.** -/
theorem log_of_other (other : ¬ InPlace (cs nm) k z before.length) :
    sendStream (logTo (cs nm) k z (before.length + more.length)) = sendStream (logTo (cs nm) k z before.length) ∧
      receivedStream (logTo (cs nm) k z (before.length + more.length)) = receivedStream (logTo (cs nm) k z before.length) := by
  obtain ⟨sent, received⟩ := grown reads named at_ before.length more.length
  have is := shared reads named at_ events
  generalize ownPart : (z.own.take (before.length + more.length - startAt (cs nm) k)).drop (before.length - startAt (cs nm) k) = part
    at is sent received
  have calm : ∀ e ∈ part, Still e := fun e here => still e (is ▸ List.mem_append_right _ (List.mem_append_left _ here))
  suffices none_ : sendStream (entries part) = [] ∧ receivedStream (entries part) = [] by
    rw [sent, received, none_.1, none_.2, List.append_nil, List.append_nil]
    exact ⟨rfl, rfl⟩
  by_cases begun : startAt (cs nm) k ≤ before.length
  · by_cases held : logTo (cs nm) k z before.length = []
    · unfold logTo at held
      rw [ite_eq_left begun, entries_append, List.append_eq_nil_iff] at held
      have whole : z.own.take (before.length + more.length - startAt (cs nm) k) =
          z.own.take (before.length - startAt (cs nm) k) ++ part := by
        rw [← ownPart]
        conv_lhs => rw [← List.take_append_drop (before.length - startAt (cs nm) k) (z.own.take _), List.take_take,
          Nat.min_eq_left (by omega)]
      have all := none_at_start reads named at_ (from_start_of_bare reads named at_ held.1)
        (List.take_append_drop _ _).symm (whole ▸ fun e here =>
        (List.mem_append.mp here).elim (still_of_nothing held.2 e) (calm e))
      rwa [whole, entries_append, held.2, List.nil_append] at all
    · have past := (not_or.mp fun last => other ⟨held, last⟩).1
      rw [next_at at_] at past
      rw [← ownPart, List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le' ..) (by omega))]
      exact ⟨rfl, rfl⟩
  · by_cases empty : part = []
    · rw [empty]; exact ⟨rfl, rfl⟩
    rw [Nat.sub_eq_zero_of_le (by omega : before.length ≤ startAt (cs nm) k), List.drop_zero] at ownPart
    have long : startAt (cs nm) k < before.length + more.length := by
      by_contra short
      exact empty (by rw [← ownPart, Nat.sub_eq_zero_of_le (by omega), List.take_zero])
    refine none_at_start reads named at_ ?_ (ownPart ▸ (List.take_append_drop _ _).symm) calm
    cases k with
    | zero => exact (begun (Nat.zero_le _)).elim
    | succ k =>
      obtain ⟨b, there⟩ : ∃ b, (cs nm)[k]? = some b :=
        ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)⟩
      obtain ⟨front, e, own, fromStart⟩ := next_from_start reads named there at_
      refine fromStart (still e (is ▸ List.mem_append_left _ ?_))
      have length := next_at there
      rw [own, List.length_append, List.length_singleton] at length
      rw [List.take_of_length_le (Nat.le_of_lt long), List.take_add_one, there, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton, own, ← List.append_assoc, List.drop_append_of_le_length (by
          rw [List.length_append]; unfold startAt at length begun; omega)]
      exact List.mem_append_right _ List.mem_cons_self

#print axioms log_without
#print axioms log_of_call
#print axioms log_of_other

end TcpLayerReceiveGives
