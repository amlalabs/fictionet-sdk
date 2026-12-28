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

/-- When the record has `n` events, the connection `z` at `k` has begun and no later one has. -/
def InPlace {M : Type} (zs : List (Inc M)) (k : Nat) (z : Inc M) (n : Nat) : Prop :=
  ¬ Unbegun (logTo zs k z n) ∧ ∀ j y, k < j → zs[j]? = some y → Unbegun (logTo zs j y n)

/-- What the connection `z` at `k` has of the events from `n` to `n'`. -/
def partOf {M : Type} (zs : List (Inc M)) (k : Nat) (z : Inc M) (n n' : Nat) : List (Ev M) :=
  (z.own.take (n' - startAt zs k)).drop (n - startAt zs k)

/-- The events give no octet and take none. -/
def NoOctet {M : Type} (es : List (Ev M)) : Prop := sendStream (entries es) = [] ∧ receivedStream (entries es) = []

theorem NoOctet.append {M : Type} {es es' : List (Ev M)} : NoOctet (es ++ es') ↔ NoOctet es ∧ NoOctet es' := by
  unfold NoOctet
  rw [entries_append, sendStream_append, receivedStream_append, List.append_eq_nil_iff, List.append_eq_nil_iff]
  exact and_and_and_comm

theorem start_mono {M : Type} (zs : List (Inc M)) {k j : Nat} (le : k ≤ j) : startAt zs k ≤ startAt zs j := by
  obtain ⟨more, is⟩ : zs.take k <+: zs.take j := List.take_prefix_take_left le
  unfold startAt
  rw [← is, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- A connection that has begun has its place in the record. -/
theorem start_of_begun {M : Type} {zs : List (Inc M)} {k n : Nat} {z : Inc M} (begun : ¬ Unbegun (logTo zs k z n)) : startAt zs k ≤ n := by
  by_contra no
  exact begun (by rw [logTo, ite_eq_right no]; exact List.forall_mem_nil _)

/-- A log that has its place in the record gets longer by its part of the new events. -/
theorem log_longer {M : Type} {zs : List (Inc M)} {k n : Nat} {z : Inc M} (placed : startAt zs k ≤ n) (m : Nat) :
    logTo zs k z (n + m) = logTo zs k z n ++ entries (partOf zs k z n (n + m)) := by
  have whole : z.own.take (n + m - startAt zs k) = z.own.take (n - startAt zs k) ++ partOf zs k z n (n + m) := by
    conv_lhs => rw [← List.take_append_drop (n - startAt zs k) (z.own.take _), List.take_take, Nat.min_eq_left (by omega)]
    rfl
  unfold logTo
  rw [ite_eq_left placed, ite_eq_left (by omega), whole, ← List.append_assoc, entries_append]

/-- It begins the log that the reading has. -/
theorem log_begins {M : Type} (zs : List (Inc M)) (k : Nat) (z : Inc M) (n : Nat) : logTo zs k z n <+: entries z.log := by
  unfold logTo
  split
  · refine ⟨entries (z.own.drop (n - startAt zs k)), ?_⟩
    rw [← entries_append, List.append_assoc, List.take_append_drop]
    rfl
  · exact List.nil_prefix

/-- It only grows with the record. -/
theorem log_grows {M : Type} (zs : List (Inc M)) (k : Nat) (z : Inc M) {n n' : Nat} (le : n ≤ n') : logTo zs k z n <+: logTo zs k z n' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  by_cases placed : startAt zs k ≤ n
  · exact ⟨_, (log_longer placed m).symm⟩
  · rw [logTo, ite_eq_right placed]; exact List.nil_prefix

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

variable {k : Nat} (at_ : (cs nm)[k]? = some z)
include at_

omit named reads in
theorem next_at : startAt (cs nm) (k + 1) = startAt (cs nm) k + z.own.length := by
  unfold startAt
  rw [List.take_add_one, at_, List.flatMap_append, List.length_append]
  simp

/-- The events of the record are those of the connections before `z`, then its own, then those of the later ones. -/
theorem record_around : (subLog nm log).map Tagged.ev =
    ((cs nm).take k).flatMap (·.own) ++ (z.own ++ ((cs nm).drop (k + 1)).flatMap (·.own)) := by
  rw [(reads.1 nm named).2.2.2.2.2.1, ← List.flatMap_def]
  conv_lhs => rw [← List.take_append_drop k (cs nm), List.flatMap_append,
    ← List.getElem_cons_drop (List.getElem?_eq_some_iff.mp at_).1, (List.getElem?_eq_some_iff.mp at_).2, List.flatMap_cons]

/-- The log gets its part of the next `m` events, and nothing of what the connection took over is an octet. -/
private theorem grown (n m : Nat) :
    sendStream (logTo (cs nm) k z (n + m)) = sendStream (logTo (cs nm) k z n) ++ sendStream (entries (partOf (cs nm) k z n (n + m))) ∧
      receivedStream (logTo (cs nm) k z (n + m)) =
        receivedStream (logTo (cs nm) k z n) ++ receivedStream (entries (partOf (cs nm) k z n (n + m))) := by
  have carried := carried_streams reads named (List.mem_of_getElem? at_)
  by_cases begun : startAt (cs nm) k ≤ n
  · rw [log_longer begun m, sendStream_append, receivedStream_append]
    exact ⟨rfl, rfl⟩
  · unfold logTo partOf
    rw [ite_eq_right begun, Nat.sub_eq_zero_of_le (by omega : n ≤ startAt (cs nm) k), List.drop_zero]
    split
    · rw [entries_append, sendStream_append, receivedStream_append, carried.1, carried.2]
      exact ⟨rfl, rfl⟩
    · rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero]
      exact ⟨rfl, rfl⟩

/-- Before the first event it is empty: the first connection takes nothing over, and a later one begins behind events of the one before. -/
theorem log_zero : logTo (cs nm) k z 0 = [] := by
  unfold logTo
  split
  · next first =>
    cases k with
    | zero => rw [(first_of_recReads (reads.1 nm named) at_).2, Nat.zero_sub, List.take_zero]; rfl
    | succ k =>
      obtain ⟨b, before⟩ : ∃ b, (cs nm)[k]? = some b :=
        ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)⟩
      obtain ⟨_, _, own, -⟩ := next_from_start reads named before at_
      rw [next_at before, own, List.length_append, List.length_singleton] at first
      omega
  · rfl

variable {before more after : List (Ev M)} (events : (subLog nm log).map Tagged.ev = before ++ (more ++ after))
include events

/-- The new events are those of the connections before `z`, then those of `z`, then those of the later ones. -/
private theorem shared : more = (((cs nm).take k).flatMap (·.own) |>.take (before.length + more.length)).drop before.length ++
    (partOf (cs nm) k z before.length (before.length + more.length) ++
      ((((cs nm).drop (k + 1)).flatMap (·.own)).take (before.length + more.length - startAt (cs nm) (k + 1))).drop
        (before.length - startAt (cs nm) (k + 1))) := by
  rw [next_at at_, ← Nat.sub_sub, ← Nat.sub_sub]
  refine cut (d := after) ?_
  rw [← events, record_around reads named at_]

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

theorem part_still : ∀ e ∈ partOf (cs nm) k z before.length (before.length + more.length), Still e := fun e here =>
  still e (shared reads named at_ events ▸ List.mem_append_right _ (List.mem_append_left _ here))

/-- A connection that had not begun before the call has no octet of it. -/
private theorem none_of_unbegun (none_ : Unbegun (logTo (cs nm) k z before.length)) :
    NoOctet (partOf (cs nm) k z before.length (before.length + more.length)) := by
  have is := shared reads named at_ events
  have calm := part_still reads named at_ events still
  by_cases begun : startAt (cs nm) k ≤ before.length
  · have longer := log_longer (z := z) begun more.length
    obtain ⟨rest, begins⟩ := log_begins (cs nm) k z (before.length + more.length)
    have all := none_unbegun reads named (List.mem_of_getElem? at_) begins.symm
      (longer ▸ none_.append (unbegun_of_still calm))
    rw [longer, sendStream_append, receivedStream_append, List.append_eq_nil_iff, List.append_eq_nil_iff] at all
    exact ⟨all.1.2, all.2.2⟩
  · by_cases empty : partOf (cs nm) k z before.length (before.length + more.length) = []
    · rw [empty]; exact ⟨rfl, rfl⟩
    have ownPart : partOf (cs nm) k z before.length (before.length + more.length) =
        z.own.take (before.length + more.length - startAt (cs nm) k) := by
      rw [partOf, Nat.sub_eq_zero_of_le (by omega : before.length ≤ startAt (cs nm) k), List.drop_zero]
    have long : startAt (cs nm) k < before.length + more.length := by
      by_contra short
      exact empty (by rw [ownPart, Nat.sub_eq_zero_of_le (by omega), List.take_zero])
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

omit at_ in
/-- Nor have all the connections from `j` on, when none of them had begun. -/
private theorem none_later : ∀ (later : List (Inc M)) (j : Nat), (cs nm).drop j = later →
    (∀ i y, j ≤ i → (cs nm)[i]? = some y → Unbegun (logTo (cs nm) i y before.length)) →
    NoOctet (((later.flatMap (·.own)).take (before.length + more.length - startAt (cs nm) j)).drop (before.length - startAt (cs nm) j))
  | [], _, _, _ => by simp [NoOctet, entries, sendStream, receivedStream]
  | y :: later, j, are, none_ => by
    have there : (cs nm)[j]? = some y := by rw [← List.head?_drop, are]; rfl
    have others := none_later later (j + 1) (by rw [← List.tail_drop, are]; rfl) fun i y' le => none_ i y' (Nat.le_of_succ_le le)
    rw [next_at there, ← Nat.sub_sub, ← Nat.sub_sub] at others
    rw [List.flatMap_cons, List.take_append, List.drop_append, NoOctet.append]
    refine ⟨none_of_unbegun reads named there events still (none_ j y (Nat.le_refl j) there), ?_⟩
    rw [List.length_take]
    by_cases long : y.own.length ≤ before.length + more.length - startAt (cs nm) j
    · rwa [Nat.min_eq_right long]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le long), List.take_zero, List.drop_nil]
      exact ⟨rfl, rfl⟩

omit at_ in
/-- A call that gives an octet finds a connection in place. -/
theorem placed_of_given (given : receivedStream (entries more) ≠ []) :
    ∃ k z, (cs nm)[k]? = some z ∧ InPlace (cs nm) k z before.length := by
  by_contra no
  have unbegun : ∀ d i y, (cs nm).length ≤ i + d → (cs nm)[i]? = some y → Unbegun (logTo (cs nm) i y before.length) := by
    intro d
    induction d with
    | zero => exact fun i y past there => absurd (List.getElem?_eq_some_iff.mp there).1 (Nat.not_lt_of_le past)
    | succ d ih =>
      exact fun i y past there => by_contra fun begun => no ⟨i, y, there, begun, fun j y' later => ih j y' (by omega)⟩
  have none_ := none_later reads named events still _ 0 rfl fun i y _ => unbegun (cs nm).length i y (Nat.le_add_left ..)
  rw [List.drop_zero, List.flatMap_def, ← (reads.1 nm named).2.2.2.2.2.1, events, ← List.append_assoc,
    show startAt (cs nm) 0 = 0 from rfl, Nat.sub_zero, Nat.sub_zero, List.take_left' (List.length_append ..), List.drop_left] at none_
  exact given none_.2

/-- **The octets of a call are on the log of the connection that was in place before it.** -/
theorem log_of_call (place : InPlace (cs nm) k z before.length) :
    sendStream (logTo (cs nm) k z (before.length + more.length)) =
        sendStream (logTo (cs nm) k z before.length) ++ sendStream (entries more) ∧
      receivedStream (logTo (cs nm) k z (before.length + more.length)) =
        receivedStream (logTo (cs nm) k z before.length) ++ receivedStream (entries more) := by
  obtain ⟨sent, received⟩ := grown reads named at_ before.length more.length
  have later := none_later reads named events still _ (k + 1) rfl fun j y => place.2 j y
  have is := shared reads named at_ events
  rw [List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le' ..) (start_of_begun place.1)), List.nil_append] at is
  rw [sent, received]
  generalize partOf (cs nm) k z before.length (before.length + more.length) = part at is ⊢
  generalize List.drop _ (List.take _ (((cs nm).drop (k + 1)).flatMap (·.own))) = rest at is later
  rw [is, entries_append, sendStream_append, receivedStream_append, later.1, later.2, List.append_nil, List.append_nil]
  exact ⟨rfl, rfl⟩

/-- **Any other log of the name gets no octet of a call.** -/
theorem log_of_other (other : ¬ InPlace (cs nm) k z before.length) :
    sendStream (logTo (cs nm) k z (before.length + more.length)) = sendStream (logTo (cs nm) k z before.length) ∧
      receivedStream (logTo (cs nm) k z (before.length + more.length)) = receivedStream (logTo (cs nm) k z before.length) := by
  obtain ⟨sent, received⟩ := grown reads named at_ before.length more.length
  suffices none_ : NoOctet (partOf (cs nm) k z before.length (before.length + more.length)) by
    rw [sent, received, none_.1, none_.2, List.append_nil, List.append_nil]
    exact ⟨rfl, rfl⟩
  by_cases none_ : Unbegun (logTo (cs nm) k z before.length)
  · exact none_of_unbegun reads named at_ events still none_
  · obtain ⟨j, y, later, -, begun⟩ : ∃ j y, k < j ∧ (cs nm)[j]? = some y ∧ ¬ Unbegun (logTo (cs nm) j y before.length) := by
      by_contra no
      exact other ⟨none_, fun j y later there => by_contra fun begun => no ⟨j, y, later, there, begun⟩⟩
    have past := Nat.le_trans (start_mono (cs nm) later) (start_of_begun begun)
    rw [Nat.succ_eq_add_one, next_at at_] at past
    rw [partOf, List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le' ..) (by omega))]
    exact ⟨rfl, rfl⟩

end TcpLayerReceiveGives
