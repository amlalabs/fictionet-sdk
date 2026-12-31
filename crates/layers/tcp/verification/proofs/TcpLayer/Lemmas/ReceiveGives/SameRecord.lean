import TcpLayer.Lemmas.Close.Reopen.EvEndsOfMemOwn
import TcpLayer.Lemmas.ReceiveGives.LogOfCall
import TcpLayer.Lemmas.ReceiveGives.Restart

/-! # Two readings of one record

A record may be read as connection logs in more than one way: a call after the end of a connection may be the last of its log or the
first of the next. `log_gists`: the log of the connection that is in place has the gists of the record from its last restart on, so they
are the same in every reading. It takes that an OPEN is the first event of the name, for two connections of a name are told apart by
their restart alone. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.SendStream (receivedStream_append)

set_option autoImplicit false

namespace TcpLayerReceiveGives

/-- Where nothing crosses and no octet is given there is no gist and no restart. -/
private theorem calm_of_silent {M : Type} {es : List (Ev M)} (quiet : proj (entries es) = []) (none_ : receivedStream (entries es) = []) {e : Ev M}
    (inside : e ∈ es) : Calm e := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem inside
  rw [← List.singleton_append, entries_append, entries_append] at quiet none_
  rw [proj_append, proj_append, List.append_eq_nil_iff, List.append_eq_nil_iff] at quiet
  rw [receivedStream_append, receivedStream_append, List.append_eq_nil_iff, List.append_eq_nil_iff] at none_
  replace quiet := quiet.2.1
  replace none_ := none_.2.1
  unfold Calm mark
  rcases entries_one e with shows | ⟨x, shows⟩ <;> rw [shows]
  · exact ⟨rfl, rfl⟩
  · rw [shows] at quiet none_
    cases x with
    | user t call =>
      cases call with
      | receive d => exact ⟨rfl, by simp_all [receivedStream, gists, gist]⟩
      | _ => exact ⟨rfl, rfl⟩
    | wire | sent | received => cases quiet
    | _ => exact ⟨rfl, rfl⟩

/-- The last event that crosses, and what stands behind it. -/
private theorem last_crossing {M : Type} {es : List (Ev M)} (some_ : proj (entries es) ≠ []) :
    ∃ u e v w, es = u ++ e :: v ∧ proj (entries [e]) = [w] ∧ mark e = restart w ∧ proj (entries v) = [] := by
  induction es using List.reverseRecOn with
  | nil => exact (some_ rfl).elim
  | append_singleton es e ih =>
    by_cases quiet : proj (entries [e]) = []
    · rw [entries_append, proj_append, quiet, List.append_nil] at some_
      obtain ⟨u, e', v, w, rfl, is, marks, none_⟩ := ih some_
      exact ⟨u, e', v ++ [e], w, by simp, is, marks, by rw [entries_append, proj_append, none_, quiet]; rfl⟩
    · refine ⟨es, e, [], ?_⟩
      unfold mark
      rcases entries_one e with shows | ⟨x, shows⟩ <;> rw [shows] at quiet ⊢
      · exact (quiet rfl).elim
      · cases is : x.event? with
        | none => exact (quiet (by simp [proj, is])).elim
        | some w => exact ⟨w, rfl, by simp [proj, is], by simp [is], rfl⟩

/-- When the last of a log is an arrival, nothing stands behind what crossed last. -/
private theorem alone_of_final {M : Type} {z : Conn M} {u v : List (Ev M)} {e : Ev M} {x : Rx} {m : RecvMore} (own : z.own = u ++ e :: v)
    (final : z.log.getLast? = some (.entry (.received x m))) (quiet : proj (entries v) = []) : v = [] := by
  rcases List.eq_nil_or_concat v with none_ | ⟨v', l, rfl⟩
  · exact none_
  · unfold Conn.log at final
    rw [own, List.concat_eq_append, ← List.cons_append, ← List.append_assoc, ← List.append_assoc, List.getLast?_concat,
      Option.some.injEq] at final
    rw [List.concat_eq_append, final, entries_append, proj_append, List.append_eq_nil_iff] at quiet
    cases quiet.2

variable {Secret M : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)} {nm : Nat} {z : Inc M}
  (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
include reads named

/-- No octet is given on a connection that goes back to LISTEN. -/
private theorem none_of_listens (inside : z ∈ cs nm) (back : nextStart z.toConn = .listen) : receivedStream (entries z.log) = [] := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 z inside
  have given := Received.received_prefix trace.receive_data _ [] (List.append_nil _).symm
  rwa [show peerOctets z.agreed (proj (entries z.log)) = [] from
    peerOctets_of_unsynchronized (unsynchronized_of_listens (z := z.toConn) trace.valid_trace back), List.prefix_nil,
    List.map_eq_nil_iff] at given

/-- A log ends with the event that restarts its name: nothing crosses behind it. -/
private theorem next_of_mark (inside : z ∈ cs nm) {u v : List (Ev M)} {e : Ev M} {g : List Gist} (own : z.own = u ++ e :: v)
    (is : mark e = some g) : ended z.proto = true ∧ proj (entries v) = [] ∧
      (nextStart z.toConn = .listen ∧ g = [] ∨ nextStart z.toConn = .reopened) := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 z inside
  obtain ⟨w, crosses, marks⟩ : ∃ w, proj (entries [e]) = [w] ∧ restart w = some g := by
    unfold mark at is
    rcases entries_one e with shows | ⟨x, shows⟩ <;> rw [shows] at is ⊢
    · cases is
    · change x.event?.bind restart = some g at is
      obtain ⟨w, event, restarts⟩ := Option.bind_eq_some_iff.mp is
      exact ⟨w, by simp [proj, event], restarts⟩
  have whole : z.proto = proj (entries (z.carried ++ u)) ++ w :: proj (entries v) := by
    unfold Conn.proto Conn.log
    rw [own, ← List.singleton_append, ← List.append_assoc, ← List.append_assoc, entries_append, entries_append _ [e], proj_append, proj_append,
      crosses, List.append_assoc]
    rfl
  have over := ended_of_restart (p := proj (entries (z.carried ++ u))) marks
  have last : proj (entries v) = [] := by
    cases rest : proj (entries v) with
    | nil => rfl
    | cons w' rest' =>
      have := (trace.events_ok (proj (entries (z.carried ++ u)) ++ [w], w') (by
        rw [show proj (entries z.log) = proj (entries (z.carried ++ u)) ++ [w] ++ w' :: rest' by
          rw [show proj (entries z.log) = _ from whole, rest]; simp]
        exact mem_withPrefix_split ..)).2.1
      cases over.symm.trans this
  rw [last] at whole
  refine ⟨whole ▸ over, last, ?_⟩
  unfold nextStart
  rw [whole, List.getLast?_concat]
  unfold restart at marks
  split at marks <;> simp_all
  grind

/-- What a connection that has begun took over has the gists of the restart before it. Behind that restart, and up to the first event of
the connection, nothing has a gist. -/
private theorem taken_over {k n : Nat} (at_ : (cs nm)[k]? = some z) (begun : ¬ Unbegun (logTo (cs nm) k z n))
    (opens : ∀ k e, ((subLog nm log).map Tagged.ev)[k]? = some e → e.isOpen = true → k = 0) :
    since (((cs nm).take k).flatMap (·.own)) = gists (entries z.carried) ∧ ∀ m < startAt (cs nm) k,
      (∀ e ∈ (((cs nm).take k).flatMap (·.own)).drop m, mark e = none) → since ((((cs nm).take k).flatMap (·.own)).take m) = [] := by
  have record := reads.1 nm named
  unfold startAt
  cases k with
  | zero => rw [(first_of_recReads record at_).2]; exact ⟨rfl, fun m less => (Nat.not_lt_zero _ less).elim⟩
  | succ k =>
    obtain ⟨b, before⟩ : ∃ b, (cs nm)[k]? = some b :=
      ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)⟩
    have inside := List.mem_of_getElem? before
    obtain ⟨_, ⟨ended_, how, carried⟩, -⟩ := follows_at none _ k b z record.2.1 before at_
    obtain ⟨u, e, v, w, own, crosses, marks, quiet⟩ := last_crossing (es := b.own) fun none_ => by
      unfold Conn.proto Conn.log at ended_
      rw [entries_append, proj_append, none_, List.append_nil, TcpLayerTopRecoverable.carried_not_ended reads named b inside] at ended_
      cases ended_
    rw [List.take_add_one, before, Option.toList_some, List.flatMap_append, List.flatMap_singleton, own, ← List.append_assoc]
    generalize ((cs nm).take k).flatMap (·.own) ++ u = front
    -- It is enough that the event is a restart, and that only a restart to LISTEN has anything behind it.
    suffices ∃ g, mark e = some g ∧ gists (entries z.carried) = g ∧ (∀ x ∈ v, Calm x) ∧ (v = [] ∨ g = []) by
      obtain ⟨g, is, same, calm, whole⟩ := this
      have grown {v' : List (Ev M)} (part : ∀ x ∈ v', x ∈ v) : since (front ++ e :: v') = g := by
        rw [List.append_cons, since_append _ fun x here => (calm x (part x here)).1, since_mark is,
          gists_calm fun x here => calm x (part x here), List.append_nil]
      refine ⟨(grown fun _ => id).trans same.symm, fun m less unmarked => ?_⟩
      by_cases short : m ≤ front.length
      · rw [unmarked e (by rw [List.drop_append_of_le_length short]; simp)] at is
        cases is
      · obtain ⟨m, rfl⟩ : ∃ m', m = front.length + (m' + 1) := ⟨m - front.length - 1, by omega⟩
        rw [List.take_length_add_append, List.take_succ_cons, grown fun _ => List.mem_of_mem_take]
        exact whole.resolve_left fun none_ => by subst none_; simp at less
    have last : b.proto.getLast? = some w := by
      unfold Conn.proto Conn.log
      rw [own, ← List.singleton_append, ← List.append_assoc, entries_append, entries_append, entries_append, proj_append, proj_append, proj_append,
        crosses, quiet, List.append_nil, List.getLast?_append, List.getLast?_append]
      rfl
    split at carried
    · -- Afresh only an OPEN begins it, and that is the first event of the name.
      next start =>
      obtain ⟨_, _, _, trace⟩ := record.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? at_)
      rw [show z.start.isReopened = false from congrArg Start.isReopened start] at trace
      obtain ⟨after, begins⟩ := log_begins (cs nm) (k + 1) z n
      refine (begun (unbegun_of_no_open trace begins.symm fun x here => ?_)).elim
      unfold logTo at here
      rw [ite_eq_left (start_of_begun begun), show z.carried = [] from carried, List.nil_append] at here
      obtain ⟨y, inOwn, of_⟩ := mem_entries.mp here
      by_contra open_
      have open_ := Bool.eq_true_of_not_eq_false open_
      obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take inOwn)
      have event : ((subLog nm log).map Tagged.ev)[startAt (cs nm) (k + 1) + i]? = some y := by
        rw [record_around reads named at_, startAt, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
          List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there]
      have first := opens _ _ event (by
        cases y with
        | entry x' =>
          obtain rfl := List.mem_singleton.mp of_
          cases x with
          | user _ call => cases call <;> first | rfl | cases open_
          | _ => cases open_
        | dropped => cases of_
        | reset => obtain rfl := List.mem_singleton.mp of_; cases open_
        | rebuilt x' =>
          obtain rfl := List.mem_singleton.mp of_
          cases x with
          | user => exact (rebuilt_call_not_mem record at_ (List.mem_append_right _ (List.mem_of_mem_take inOwn))).elim
          | _ => cases open_)
      have := next_at before
      rw [own, List.length_append, List.length_cons] at this
      omega
    · next start =>
      have back : nextStart b.toConn = .listen := how.elim (·.symm.trans start) And.left
      have none_ := none_of_listens reads named inside back
      unfold Conn.log at none_
      rw [own, ← List.singleton_append, entries_append, entries_append, entries_append, receivedStream_append, receivedStream_append,
        receivedStream_append] at none_
      obtain ⟨_, _, _, trace⟩ := record.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? at_)
      refine ⟨[], ?_, gists_calm fun x => calm_of_start trace (entries_append ..)
        (carried_start reads named at_ (congrArg Start.isReopened start)).1,
        fun x => calm_of_silent quiet (by simp_all), .inr rfl⟩
      rw [marks]
      rcases nextStart_listen_cases _ _ back with ⟨_, _, ends, _⟩ | ⟨_, _, ends⟩ | ⟨_, _, ends⟩ <;>
        rw [ends, List.getLast?_concat, Option.some.injEq] at last <;> subst last <;> simp [restart, *]
    · next start =>
      obtain ⟨x, y, m, final, process, carried⟩ := carried
      obtain ⟨net, pair, _, _⟩ := record.2.2.2.2.2.2.2.2 b inside
      obtain ⟨-, -, ⟨x', y', _, last', reopens, first, -, -, arrival⟩, -⟩ :=
        TcpLayerTopCloseReopen.incReopens_walk _ _ _ _ record.2.2.2.1 before at_ start net pair
      rw [last, Option.some.injEq] at last'
      subst last'
      have alone := alone_of_final own final quiet
      obtain rfl : y' = y := by
        unfold Conn.proto Conn.log at first
        rw [show z.toConn.carried = _ from carried, entries_append, proj_append, reopenCarried_proj] at first
        injection first with first; injection first with first; exact first.symm
      have none_ := (carried_streams reads named (List.mem_of_getElem? at_)).2
      rw [show z.carried = _ from carried, reopenCarried, entries_append, receivedStream_append, List.append_eq_nil_iff] at none_
      refine ⟨[.came x'.seg], by rw [marks]; simp [restart, reopens], ?_, by simp [alone], .inl alone⟩
      rw [show z.carried = _ from carried, reopenCarried, entries_append, gists_append,
        gists_calm fun e => calm_of_silent (settingsCarried_proj _) none_.1]
      simp [entries, gists, gist, process]
      exact congrArg (·.segment) arrival
    · exact carried.elim

/-- Connections that have not begun have no gist and no restart on record. -/
private theorem later_calm {n : Nat} : ∀ (later : List (Inc M)) (j : Nat), (cs nm).drop j = later →
    (∀ i y, j ≤ i → (cs nm)[i]? = some y → Unbegun (logTo (cs nm) i y n)) →
    ∀ e ∈ (later.flatMap (·.own)).take (n - startAt (cs nm) j), Calm e
  | [], _, _, _ => by simp
  | y :: later, j, are, none_ => by
    have there : (cs nm)[j]? = some y := by rw [← List.head?_drop, are]; rfl
    have others := later_calm later (j + 1) (by rw [← List.tail_drop, are]; rfl) fun i y' le => none_ i y' (Nat.le_of_succ_le le)
    rw [next_at there, ← Nat.sub_sub] at others
    rw [List.flatMap_cons, List.take_append]
    refine fun e here => (List.mem_append.mp here).elim (fun own => ?_) (others e)
    by_cases placed : startAt (cs nm) j ≤ n
    · obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 y (List.mem_of_getElem? there)
      have none_ := none_ j y (Nat.le_refl j) there
      obtain ⟨after, begins⟩ := log_begins (cs nm) j y n
      unfold logTo at none_ begins
      rw [ite_eq_left placed] at none_ begins
      exact calm_of_unbegun trace begins.symm none_ (List.mem_append_right _ own)
    · rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero] at own
      cases own

/-- **The connection in place has the gists of the record from its last restart on**, unless that one sent it back to LISTEN and nothing came
since. -/
theorem log_gists {k : Nat} (at_ : (cs nm)[k]? = some z) {before after : List (Ev M)}
    (events : (subLog nm log).map Tagged.ev = before ++ after)
    (opens : ∀ k e, ((subLog nm log).map Tagged.ev)[k]? = some e → e.isOpen = true → k = 0) (place : InPlace (cs nm) k z before.length)
    (live : since before ≠ [] ∨ receivedStream (entries z.log) ≠ []) {m : Nat} (within : m ≤ before.length) :
    gists (logTo (cs nm) k z m) = if ∀ e ∈ before.drop m, mark e = none then since (before.take m) else [] := by
  have placed := start_of_begun place.1
  have calm := later_calm reads named _ (k + 1) rfl place.2
  obtain ⟨took, early⟩ := taken_over reads named at_ place.1 opens
  have is := congrArg (List.take before.length) events
  rw [List.take_left, record_around reads named at_, List.take_append, List.take_append, List.take_of_length_le placed] at is
  rw [next_at at_, ← Nat.sub_sub] at calm
  change ((cs nm).take k).flatMap (·.own) ++ (z.own.take (before.length - startAt (cs nm) k) ++
    List.take (before.length - startAt (cs nm) k - z.own.length) _) = _ at is
  have unmarked : ∀ e ∈ z.own.take (before.length - startAt (cs nm) k), mark e = none := by
    intro e here
    by_contra marked
    obtain ⟨g, marks⟩ := Option.ne_none_iff_exists'.mp marked
    obtain ⟨u, v, cut⟩ := List.append_of_mem here
    have own : z.own = u ++ e :: (v ++ z.own.drop (before.length - startAt (cs nm) k)) := by
      conv_lhs => rw [← List.take_append_drop (before.length - startAt (cs nm) k) z.own, cut]
      simp
    have inside := List.mem_of_getElem? at_
    obtain ⟨ended_, quiet, ⟨back, rfl⟩ | again⟩ := next_of_mark reads named inside own marks
    · have none_ := none_of_listens reads named inside back
      refine live.elim (fun some_ => some_ ?_) fun some_ => some_ none_
      have silent : ∀ x ∈ v ++ z.own.drop (before.length - startAt (cs nm) k), Calm x := fun x => calm_of_silent quiet (by
        unfold Conn.log at none_
        rw [own, List.append_cons, ← List.append_assoc, entries_append, receivedStream_append, List.append_eq_nil_iff] at none_
        exact none_.2)
      have behind := fun x here => (List.mem_append.mp here).elim (fun here => silent x (List.mem_append_left _ here)) (calm x)
      rw [← is, cut, List.append_assoc, List.cons_append, List.append_cons, ← List.append_assoc,
        since_append _ fun x here => (behind x here).1, ← List.append_assoc, since_mark marks, gists_calm behind]
      rfl
    · have record := reads.1 nm named
      obtain ⟨c, next⟩ : ∃ c, (cs nm)[k + 1]? = some c := by
        by_contra none_
        have last : (cs nm).getLast? = some z := by
          rw [List.getLast?_eq_getElem?, ← at_]
          have := (List.getElem?_eq_some_iff.mp at_).1
          have : (cs nm).length ≤ k + 1 := by
            by_contra long
            exact none_ ⟨_, List.getElem?_eq_getElem (Nat.lt_of_not_le long)⟩
          congr 1; omega
        rcases record.2.2.2.2.1 z last ended_ with h | h <;> cases again.symm.trans h
      obtain ⟨_, ⟨-, how, carried⟩, -⟩ := follows_at none _ k z c record.2.1 at_ next
      have start : c.start = .reopened := how.elim (·.trans again) fun h => nomatch again.symm.trans h.1
      rw [show c.toConn.start = .reopened from start] at carried
      obtain ⟨x, y, m, final, process, carried⟩ := carried
      have whole := congrArg List.length own
      rw [alone_of_final own final quiet, List.length_append, List.length_singleton] at whole
      have short := congrArg List.length cut
      rw [List.length_take, List.length_append, List.length_cons] at short
      refine (place.2 (k + 1) c (Nat.lt_succ_self k) next (.received y m) ?_).2 y m rfl process
      unfold logTo
      rw [ite_eq_left (by rw [next_at at_]; omega), show c.carried = _ from carried, reopenCarried]
      simp [entries_append, entries]
  by_cases before_ : m < startAt (cs nm) k
  · rw [logTo, ite_eq_right (Nat.not_le_of_lt before_)]
    split
    · next none_ =>
      rw [← is] at none_ ⊢
      rw [List.take_append_of_le_length (Nat.le_of_lt before_)]
      exact (early m before_ fun e here => none_ e (by
        rw [List.drop_append_of_le_length (Nat.le_of_lt before_)]; exact List.mem_append_left _ here)).symm
    · rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt before_)
    rw [logTo, ite_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left, entries_append, gists_append, ← took, ite_eq_left]
    · conv_rhs => rw [← is, show ∀ l, List.take (startAt (cs nm) k + m) (_ ++ l) = _ ++ l.take m from fun _ => List.take_length_add_append m,
        List.take_append]
      rw [since_append, entries_append, gists_append, List.take_take, Nat.min_eq_left (by omega),
        gists_calm (es := List.take _ (List.take _ (List.flatMap _ _))) fun x here => calm x (List.mem_of_mem_take here), List.append_nil]
      exact fun x here => (List.mem_append.mp here).elim (fun own => unmarked x (List.mem_of_mem_take own))
        fun rest => (calm x (List.mem_of_mem_take rest)).1
    · intro e here
      rw [← is, show ∀ l, List.drop (startAt (cs nm) k + m) (_ ++ l) = l.drop m from fun _ => List.drop_length_add_append m] at here
      exact (List.mem_append.mp (List.mem_of_mem_drop here)).elim (unmarked e) fun rest => (calm e rest).1

end TcpLayerReceiveGives
