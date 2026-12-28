import TcpProtoSpec.Received
import TcpTwoEnds.Receiver.Arrival

/-! # What a receiver has came in the segments it took

`At` is what holds of the receiver's variables after a log: RCV.NXT, the octets passed and the octets held are at their places
in one stream, and each octet and the FIN is the one a segment brought that was taken while its place was in the window
(`Came`). One arrival keeps it, whether the segment brings nothing (`At.quiet`) or is taken (`At.busy`). -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds.Receiver

open TcpProtoSpec.SendStream TcpProtoSpec.Received

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {base : UInt32} {n : Nat} {r : Rx}

/-- A segment that `has` this was taken when the place `k` was in the window. -/
def Came (a : Agreed) (p : List Event) (k : Nat) (has : Segment → Prop) : Prop :=
  ∃ before r after, p = before ++ .received r :: after ∧ r.taken = true ∧ has r.seg ∧
    (peerOctets a before).length ≤ k ∧ k < (peerOctets a before).length + 2 ^ 30

theorem Came.later {k : Nat} {has : Segment → Prop} (came : Came a p k has) (e : Event) : Came a (p ++ [e]) k has := by
  obtain ⟨before, r, after, rfl, rest⟩ := came
  exact ⟨before, r, after ++ [e], by simp, rest⟩

/-- What holds of the receiver's variables after the log `p`, for the stream that begins at `base`. -/
structure At (a : Agreed) (p : List Event) (base : UInt32) (q : ReceiveState) (o : RecvOctets) : Prop where
  next : q.next = base + .ofNat (o.stream.length + q.finDone.toNat)
  queued : ∀ y ∈ q.queued, ∃ k, Near base o.stream.length y k
  fin : ∀ f, q.fin = some f → ∃ k, Near base o.stream.length f k ∧ (q.finDone = true → k = o.stream.length) ∧
    Came a p k fun s => s.header.flags.fin = true ∧ finSeqOf s = f
  ended : q.finDone = true → q.fin.isSome = true
  held : ∀ x ∈ o.held, ∃ k, Near base o.stream.length x.1 k ∧ Came a p k fun s => octetAt s x.1 = some x.2
  full : ∀ y ∈ q.queued, (∃ v, (y, v) ∈ o.held) ∨ q.fin = some y
  stream : ∀ k < o.stream.length, ∃ v, o.stream[k]? = some (some v) ∧ Came a p k fun s => octetAt s (base + .ofNat k) = some v

/-- An event that moves nothing, and may drop what was held. -/
theorem At.keep {q c : ReceiveState} {o left : RecvOctets} (at_ : At a p base q o) (e : Event) (next : c.next = q.next)
    (done : c.finDone = q.finDone) (queued : ∀ y ∈ c.queued, y ∈ q.queued) (fin : ∀ f, c.fin = some f → q.fin = some f)
    (ended : c.finDone = true → c.fin.isSome = true)
    (held : ∀ x ∈ left.held, x ∈ o.held) (full : ∀ y ∈ c.queued, (∃ v, (y, v) ∈ left.held) ∨ c.fin = some y)
    (stream : left.stream = o.stream) : At a (p ++ [e]) base c left where
  next := by rw [next, done, stream]; exact at_.next
  queued y member := stream ▸ at_.queued y (queued y member)
  fin f is := by
    obtain ⟨k, near, last, came⟩ := at_.fin f (fin f is)
    exact ⟨k, stream ▸ near, stream ▸ done ▸ last, came.later e⟩
  ended := ended
  held x member := by
    obtain ⟨k, near, came⟩ := at_.held x (held x member)
    exact ⟨k, stream ▸ near, came.later e⟩
  full := full
  stream k inside := by
    rw [stream] at inside ⊢
    exact (at_.stream k inside).imp fun _ h => ⟨h.1, h.2.later e⟩

/-! ## One arrival -/

private theorem got_eq {β : Type} {passes : Nat → β} {fin : Nat → Bool} {m d : Nat} (le : m ≤ d)
    (before : ∀ j < m, fin j = false) (after : ∀ j, m ≤ j → j < d → fin j = true) :
    (List.range d).filterMap (fun j => if fin j = true then none else some (passes j)) = (List.range m).map passes := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le le
  have rest : (List.map (m + ·) (List.range e)).filterMap (fun j => if fin j = true then none else some (passes j)) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun j member => ?_
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp member
    simp [after (m + i) (by omega) (by have := List.mem_range.mp inside; omega)]
  rw [List.range_add, List.filterMap_append, rest, List.append_nil, ← List.filterMap_eq_map]
  exact List.filterMap_congr fun j member => by simp [before j (List.mem_range.mp member)]

/-- The next arrival, where the segment brings nothing: it was not taken, or the FIN was passed. -/
theorem At.quiet {q : ReceiveState} (at_ : At a p base q (recvOctets a p)) (state : receiveState a p = some q)
    (queue : ReceiveQueueOk a p r) (none_ : r.taken = false ∨ q.finDone = true) :
    ∃ c, receiveState a (p ++ [.received r]) = some c ∧ c.finDone = q.finDone ∧
      peerOctets a (p ++ [.received r]) = peerOctets a p ∧
      At a (p ++ [.received r]) base c (recvOctets a (p ++ [.received r])) := by
  obtain ⟨same, now_, octets⟩ := Received.quiet state none_
  unfold ReceiveQueueOk at queue
  rw [state, same] at queue
  refine ⟨_, now_, rfl, by unfold peerOctets; rw [octets], ?_⟩
  rw [octets]
  refine at_.keep _ rfl rfl queue (fun f is => (Option.filter_eq_some_iff.mp is).1) (fun done => ?_)
    (fun x => List.mem_of_mem_filter) (fun y member => ?_) rfl
  · obtain ⟨f, is⟩ := Option.isSome_iff_exists.mp (at_.ended done)
    simp [is, show q.finDone = true from done]
  · have here := List.contains_iff_mem.mpr member
    exact (at_.full y (queue y member)).imp (fun ⟨v, there⟩ => ⟨v, List.mem_filter.mpr ⟨there, here⟩⟩)
      fun is => Option.filter_eq_some_iff.mpr ⟨is, by rw [here, Bool.or_true]⟩

/-- The next arrival, where the segment was taken before the FIN was passed: RCV.NXT moves on by `d`. -/
theorem At.busy {q : ReceiveState} (at_ : At a p base q (recvOctets a p))
    (is : (receiveState a p).getD (fresh r) = q) (queue : ReceiveQueueOk a p r) (taken : r.taken = true)
    (open_ : q.finDone = false)
    (added : ∀ y ∈ receivePositions a p r, ∃ k, Near base (peerOctets a p).length y k)
    (octets : ∀ y ∈ receivePositions a p r, (∃ v, octetAt r.seg y = some v) ∨
      r.seg.header.flags.fin = true ∧ finSeqOf r.seg = y) :
    ∃ c d, receiveState a (p ++ [.received r]) = some c ∧
      (peerOctets a (p ++ [.received r])).length + c.finDone.toNat = (peerOctets a p).length + d ∧ d ≤ 2 ^ 30 ∧
      At a (p ++ [.received r]) base c (recvOctets a (p ++ [.received r])) := by
  have next : q.next = base + .ofNat (peerOctets a p).length := by have next := at_.next; rwa [open_] at next
  have own : ∀ k (has : Segment → Prop), has r.seg → (peerOctets a p).length ≤ k ∧ k < (peerOctets a p).length + 2 ^ 30 →
      Came a (p ++ [.received r]) k has := fun k has is near => ⟨p, r, [], rfl, taken, is, near⟩
  -- What is held, with what the segment brings.
  generalize brings : (if (r.taken && !q.finDone) = true then
      (receivePositions a p r).filterMap fun y =>
        if (le32 q.next y && !q.queued.contains y) = true then (octetAt r.seg y).map (y, ·) else none
    else []) = new
  rw [taken, open_, Bool.not_false, Bool.and_self, ite_eq_left rfl] at brings
  have held : ∀ x ∈ (recvOctets a p).held ++ new, ∃ k, Near base (peerOctets a p).length x.1 k ∧
      Came a (p ++ [.received r]) k fun s => octetAt s x.1 = some x.2 := by
    intro x member
    rcases List.mem_append.mp member with old | member
    · obtain ⟨k, near, came⟩ := at_.held x old
      exact ⟨k, near, came.later _⟩
    · rw [← brings] at member
      obtain ⟨y, there, is_⟩ := List.mem_filterMap.mp member
      split at is_
      · obtain ⟨v, has, rfl⟩ := Option.map_eq_some_iff.mp is_
        obtain ⟨k, near⟩ := added y there
        exact ⟨k, near, own k _ has near.2⟩
      · cases is_
  have brought : ∀ y ∈ receivePositions a p r, y ∉ q.queued →
      (∃ v, (y, v) ∈ (recvOctets a p).held ++ new) ∨ r.seg.header.flags.fin = true ∧ finSeqOf r.seg = y := by
    intro y there absent
    refine (octets y there).imp_left fun ⟨v, has⟩ => ⟨v, List.mem_append_right _ ?_⟩
    obtain ⟨k, at_, from_, to_⟩ := added y there
    have ahead : le32 q.next y = true := by rw [next, at_]; exact le32_pos base from_ (by omega)
    rw [← brings]
    exact List.mem_filterMap.mpr ⟨y, there, by simp [ahead, absent, has]⟩
  obtain ⟨c, d, step, stop, short, whole, queued, passed, fin⟩ := arrived (n := (peerOctets a p).length)
    (P := fun y => ∃ v, (y, v) ∈ (recvOctets a p).held ++ new) taken is open_ next at_.queued
    (fun f is => (at_.fin f is).imp fun _ h => h.1) added
    (fun y there => (at_.full y there).imp_left fun ⟨v, old⟩ => ⟨v, List.mem_append_left _ old⟩) brought
  unfold ReceiveQueueOk at queue
  rw [step] at queue
  have now_ : receiveState a (p ++ [.received r]) = some { c with
      queued := r.d.queued, fin := c.fin.filter fun f => c.finDone || r.d.queued.contains f } := by
    rw [receiveState_snoc]
    simp only [receiveStep, step, Option.map_some]
  -- The FIN is the last place passed, if it is passed.
  have last : ∀ j < d, c.fin = some (base + .ofNat ((peerOctets a p).length + j)) → c.finDone = true ∧ j + 1 = d := by
    intro j inside is_
    obtain ⟨⟨k, ⟨at_, _, _⟩, ends⟩, -⟩ := fin _ is_
    have := same_of_near at_ (by omega) (by omega)
    split at ends
    · next done => exact ⟨done, by omega⟩
    · omega
  -- The octets passed: all that RCV.NXT moved over but the FIN.
  obtain ⟨m, count, stays, passes⟩ : ∃ m, m + c.finDone.toNat = d ∧
      (∀ j < m, c.fin ≠ some (base + .ofNat ((peerOctets a p).length + j))) ∧
      ∀ j, m ≤ j → j < d → c.finDone = true ∧ c.fin = some (base + .ofNat ((peerOctets a p).length + j)) := by
    cases done : c.finDone with
    | false => exact ⟨d, rfl, fun j inside is_ => by simp [(last j inside is_).1] at done, fun j _ _ => by omega⟩
    | true =>
      obtain ⟨f, is_⟩ := Option.isSome_iff_exists.mp (whole done)
      obtain ⟨⟨k, ⟨at_, _, _⟩, ends⟩, -⟩ := fin f is_
      rw [done, ite_eq_left rfl] at ends
      refine ⟨d - 1, by simp only [Bool.toNat_true]; omega, fun j inside is_ => ?_, fun j _ _ => ⟨rfl, ?_⟩⟩
      · have := (last j (by omega) is_).2
        omega
      · rw [is_, at_]
        congr 3
        omega
  have walked : recvOctets a (p ++ [.received r]) =
      ⟨((recvOctets a p).held ++ new).filter fun x => r.d.queued.contains x.1, peerOctets a p ++ (List.range m).map fun j =>
        ((recvOctets a p).held ++ new).lookup (base + .ofNat ((peerOctets a p).length + j))⟩ := by
    have moved : (c.next - q.next).toNat = d := by
      rw [stop, next, SendStream.sub_pos]
      omega
    rw [recvOctets_snoc]
    simp only [recvOctetStep, now_, is, taken, open_, Bool.not_false, Bool.and_self, ite_true, brings, moved]
    congr 2
    rw [← got_eq (fin := fun j => c.fin.filter (fun f => c.finDone || r.d.queued.contains f) ==
      some (base + .ofNat ((peerOctets a p).length + j))) (by omega : m ≤ d)
      (fun j inside => Bool.eq_false_iff.mpr fun same =>
        stays j inside (Option.filter_eq_some_iff.mp (beq_iff_eq.mp same)).1)
      fun j from_ to_ => by simp [passes j from_ to_]]
    refine List.filterMap_congr fun j _ => ?_
    rw [next, pos_add]
  have length : (peerOctets a p ++ (List.range m).map fun j =>
      ((recvOctets a p).held ++ new).lookup (base + .ofNat ((peerOctets a p).length + j))).length =
      (peerOctets a p).length + m := by simp
  refine ⟨_, d, now_, by
    rw [show peerOctets a (p ++ [.received r]) = _ from congrArg RecvOctets.stream walked, length]; dsimp only; omega, short, ?_⟩
  rw [walked]
  refine ⟨?_, fun y member => ?_, fun f is_ => ?_, fun done => ?_, fun x member => ?_, fun y member => ?_,
    fun k inside => ?_⟩
  all_goals try simp only [length]
  · rw [stop, ← count, Nat.add_assoc]
  · obtain ⟨⟨k, ⟨at_, _, _⟩, _⟩, _⟩ := queued y (queue y member)
    exact ⟨k, at_, by omega, by omega⟩
  · have is_ := (Option.filter_eq_some_iff.mp is_).1
    obtain ⟨⟨k, near, last⟩, origin⟩ := fin f is_
    have ⟨place, from_, to_⟩ := near
    refine ⟨k, ⟨place, ?_, by omega⟩, fun done => ?_, ?_⟩
    · split at last
      · next done => rw [done, Bool.toNat_true] at count; omega
      · next open_ => rw [Bool.not_eq_true] at open_; rw [open_, Bool.toNat_false] at count; omega
    · rw [done] at last count
      simp only [ite_true, Bool.toNat_true] at last count
      omega
    · rcases origin with old | ⟨flag, is_⟩
      · obtain ⟨k', ⟨place', from', to'⟩, -, came⟩ := at_.fin f old
        change (peerOctets a p).length ≤ k' at from'
        change k' < (peerOctets a p).length + _ at to'
        obtain rfl := same_of_near (place'.symm.trans place) (by omega) (by omega)
        exact came.later _
      · exact own k _ ⟨flag, is_⟩ near.2
  · obtain ⟨f, is_⟩ := Option.isSome_iff_exists.mp (whole done)
    simp [is_, show c.finDone = true from done]
  · have ⟨there, kept⟩ := List.mem_filter.mp member
    obtain ⟨k, ⟨place, from_, to_⟩, came⟩ := held x there
    obtain ⟨⟨k', ⟨place', from', to'⟩, ahead⟩, _⟩ := queued x.1 (queue x.1 (List.contains_iff_mem.mp kept))
    obtain rfl := same_of_near (place'.symm.trans place) (by omega) (by omega)
    exact ⟨k', ⟨place, by omega, by omega⟩, came⟩
  · have here := List.contains_iff_mem.mpr member
    exact (queued y (queue y member)).2.imp (fun ⟨v, there⟩ => ⟨v, List.mem_filter.mpr ⟨there, here⟩⟩)
      fun is_ => Option.filter_eq_some_iff.mpr ⟨is_, by rw [here, Bool.or_true]⟩
  · rcases Nat.lt_or_ge k (peerOctets a p).length with old | new_
    · obtain ⟨v, is_, came⟩ := at_.stream k old
      exact ⟨v, by rw [List.getElem?_append_left old]; exact is_, came.later _⟩
    · rw [length] at inside
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le new_
      obtain ⟨w, there⟩ := (passed j (by omega)).resolve_right (stays j (by omega))
      obtain ⟨v, found⟩ := Option.ne_none_iff_exists'.mp fun none_ =>
        absurd (beq_self_eq_true _) (bne_iff_ne.mp (List.lookup_eq_none_iff.mp none_ _ there))
      refine ⟨v, by rw [List.getElem?_append_right new_, Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_range (by omega), Option.map_some, found], ?_⟩
      obtain ⟨before, after, split_, -⟩ := List.lookup_eq_some_iff.mp found
      obtain ⟨k', ⟨place, from_, to_⟩, came⟩ := held (_, v) (by rw [split_]; exact List.mem_append_right _ List.mem_cons_self)
      obtain rfl := same_of_near place (by omega) (by omega)
      exact came

/-- `peerFinSeq` is there once the FIN is passed. -/
theorem At.passed_fin {q : ReceiveState} {o : RecvOctets} (at_ : At a p base q o) (state : receiveState a p = some q) :
    (peerFinSeq a p).isSome = q.finDone := by
  unfold peerFinSeq
  rw [state, Option.bind_some]
  cases done : q.finDone with
  | false => rfl
  | true => exact at_.ended done

end TcpProtoSpec.TwoEnds.Receiver
