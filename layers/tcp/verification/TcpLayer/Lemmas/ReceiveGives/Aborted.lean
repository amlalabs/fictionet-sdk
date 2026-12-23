import RfcFormTcpAborted
import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Base
import TcpLayer.Lemmas.ReceiveGives.Again
import TcpLayer.Lemmas.ReceiveGives.Cut
import TcpLayer.Lemmas.ReceiveGives.Quiet

/-! # No RECEIVE gives octets after the application's ABORT

* `no_receive_unopened`: a log that starts afresh gives nothing before its OPEN (RFC 9293 3.10.3, CLOSED STATE:
  "error: connection does not exist").
* `no_receive_first`: a record has no RECEIVE before its first OPEN.
* `no_receive_aborted`: after an ABORT with no OPEN since, in any reading of a longer log (3.9.1.6: "This command
  causes all pending SENDs and RECEIVES to be aborted, the TCB to be removed"). The RECEIVE is either in the log of
  the ABORT, which is over by then, or in a later one, which starts afresh. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool}

/-- A log that starts afresh and has no OPEN stays at its start. -/
private theorem start_of_unopened (reads : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂) {k : Nat} {z : Inc M}
    (atZ : ys[k]? = some z) (fresh : z.start = .fresh) {u v : List (Ev M)} (own : z.own = u ++ v)
    (noOpen : ∀ e ∈ u, e.isOpen = false) : isStartPhase (proj (entries u)) = true := by
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have log : entries z.log = entries u ++ entries v := by
    unfold Conn.log
    rw [carried_nil_of_fresh reads atZ fresh, own, List.nil_append, entries_append]
  have shape := trace.1
  have valid := trace.valid_trace
  have syns := trace.syn_requires_open
  rw [log] at shape valid syns
  rw [fresh] at syns
  rw [proj_append] at valid
  have valid := TcpLayerCookieTrace.validTraceUntimed_take (proj (entries u)).length valid
  rw [List.take_left] at valid
  refine start_of_no_open (fun e member => shape e (List.mem_append_left _ member)) valid (fun pe member => ?_)
    (fun t c member => ?_) _ [] (List.append_nil _).symm
  · obtain ⟨before, e⟩ := pe
    obtain ⟨after, split⟩ := SendStream.prefixes_split member
    exact syns (before, e) (by rw [split, List.append_assoc]; exact mem_prefixes_split before e _)
  · refine noOpen _ (user_entry_mem (fun rebuilt => ?_) member)
    exact rebuilt_call_not_mem reads atZ (by
      unfold Conn.log; rw [own]; exact List.mem_append_right _ (List.mem_append_left _ rebuilt))

/-- Before its OPEN a log that starts afresh gives nothing. -/
theorem no_receive_unopened (reads : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂) {k : Nat} {z : Inc M}
    (atZ : ys[k]? = some z) (fresh : z.start = .fresh) {u v : List (Ev M)} {t : Nat} {d : Bytes}
    (own : z.own = u ++ .entry (.user t (.receive d)) :: v) (noOpen : ∀ e ∈ u, e.isOpen = false) : False := by
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have start := start_of_unopened reads atZ fresh own noOpen
  have rule := trace.user_calls_state (entries u, .user t (.receive d)) (by
    unfold Conn.log
    rw [carried_nil_of_fresh reads atZ fresh, own, List.nil_append, entries_append]
    exact mem_prefixes_split _ _ _)
  rcases rule with ⟨live, -⟩ | ⟨-, some_⟩
  · unfold connectionLive at live
    rw [fresh] at live
    simp only [Start.isReopened, Bool.false_and, Bool.or_false, Bool.and_eq_true] at live
    obtain ⟨e, member, opens⟩ := List.any_eq_true.mp live.1
    cases e with
    | user t c =>
      have := noOpen _ (user_entry_mem (fun rebuilt => rebuilt_call_not_mem reads atZ (by
        unfold Conn.log; rw [own]; exact List.mem_append_right _ (List.mem_append_left _ rebuilt))) member)
      cases c <;> simp_all [Entry.openCall, Ev.isOpen]
    | _ => cases opens
  · rw [rcvdData_of_start start] at some_
    exact absurd some_ (Nat.not_lt_zero _)

/-- After a log that is followed by one that starts afresh, with no OPEN since. -/
private theorem no_receive_later (reads : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂) {k : Nat} {z : Inc M}
    (atZ : ys[k]? = some z) (next : ∀ b, nextStart z.toConn b = .fresh) {m rest : List (Ev M)} {t : Nat} {d : Bytes}
    (split : ((ys.drop (k + 1)).map fun z => z.own).flatten = m ++ .entry (.user t (.receive d)) :: rest)
    (noOpen : ∀ e ∈ m, e.isOpen = false) : False := by
  obtain ⟨i, w, u, v, atW, own, front, -⟩ := locate split
  rw [List.getElem?_drop] at atW
  have size := (List.getElem?_eq_some_iff.mp atW).1
  have fresh : ∀ n, n ≤ i → ∀ w, ys[k + 1 + n]? = some w → w.start = .fresh := by
    intro n
    induction n with
    | zero =>
      intro _ w atW
      obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none _ _ z w reads.2.1 atZ atW
      exact how.elim (·.trans (next b)) fun h => (nomatch h.1.symm.trans (next b))
    | succ n ih =>
      intro le w atW
      have atN : ys[k + 1 + n]? = some ys[k + 1 + n] := List.getElem?_eq_getElem (by omega)
      have freshN := ih (by omega) _ atN
      have start := start_of_unopened reads atN freshN (List.append_nil _).symm fun e member => noOpen e (by
        rw [front]
        refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ?_, member⟩)
        refine List.mem_of_getElem? (i := n) ?_
        rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
        exact atN)
      obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 _ (List.mem_of_getElem? atN)
      have quiet : isStartPhase ys[k + 1 + n].proto = true := by
        unfold Conn.proto Conn.log
        rw [carried_nil_of_fresh reads atN freshN, List.nil_append]
        exact start
      obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none _ _ _ w reads.2.1 atN atW
      have after := nextStart_of_start trace.valid_trace quiet b
      exact how.elim (·.trans after) fun h => (nomatch h.1.symm.trans after)
  exact no_receive_unopened reads atW (fresh i (Nat.le_refl _) w atW) own
    fun e member => noOpen e (by rw [front]; exact List.mem_append_right _ member)

/-- A record has no RECEIVE before its first OPEN. -/
theorem no_receive_first {between more : List (Tagged M)} {x : Tagged M}
    (reads : RecReads cfgOf secret tolPpm cfg (between ++ x :: more) ys s₂ h₂)
    (noOpen : ∀ e ∈ between.map Tagged.ev, e.isOpen = false) {t : Nat} {d : Bytes}
    (receive : x.ev = .entry (.user t (.receive d))) : False := by
  have events := reads.2.2.2.2.2.1
  rw [List.map_append, List.map_cons, receive] at events
  cases ys with
  | nil => simp at events
  | cons w ys =>
    have at₀ : (w :: ys)[0]? = some w := rfl
    have fresh := (first_of_recReads reads at₀).1
    rw [List.map_cons, List.flatten_cons] at events
    have past (m : List (Ev M)) (long : between.map Tagged.ev = w.own ++ m)
        (rest : (ys.map fun z => z.own).flatten = m ++ .entry (.user t (.receive d)) :: more.map Tagged.ev) :
        False := by
      obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 w List.mem_cons_self
      have start := start_of_unopened reads at₀ fresh (List.append_nil _).symm fun e member =>
        noOpen e (by rw [long]; exact List.mem_append_left _ member)
      have quiet : isStartPhase w.proto = true := by
        unfold Conn.proto Conn.log
        rw [carried_nil_of_fresh reads at₀ fresh, List.nil_append]
        exact start
      exact no_receive_later reads at₀ (nextStart_of_start trace.valid_trace quiet) rest
        fun e member => noOpen e (by rw [long]; exact List.mem_append_right _ member)
    rcases List.append_eq_append_iff.mp events.symm with ⟨m, long, rest⟩ | ⟨m, long, rest⟩
    · exact past m long rest
    · cases m with
      | nil => exact past [] (by simpa using long.symm) rest.symm
      | cons z m =>
        obtain ⟨rfl, -⟩ := List.cons.inj rest
        exact no_receive_unopened reads at₀ fresh long noOpen

private theorem proj_length (us vs : List (Ev M)) :
    (proj (entries (us ++ vs))).length = (proj (entries us)).length + (proj (entries vs)).length := by
  rw [entries_append, proj_append, List.length_append]

private theorem pevs_length (zs : List (Inc M)) :
    (proj (entries (zs.map fun z => z.own).flatten)).length = (zs.map pevs).flatten.length := by
  rw [proj_entries_flatten]

theorem no_receive_aborted {before since between more : List (Tagged M)} {x y : Tagged M} {t t' : Nat} {d : Bytes}
    (one : RecReads cfgOf secret tolPpm cfg (before ++ x :: since) xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg ((before ++ x :: since) ++ (between ++ y :: more)) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (over : ∀ c, xs.getLast? = some c → ended c.proto = true)
    (abort : x.ev = .entry (.user t .abort)) (noOpen : ∀ e ∈ since, e.ev.isOpen = false)
    (noOpen' : ∀ e ∈ between.map Tagged.ev, e.isOpen = false) (receive : y.ev = .entry (.user t' (.receive d))) : False := by
  have all₁ := one.2.2.2.2.2.1
  have all₂ := two.2.2.2.2.2.1
  rw [List.map_append, List.map_cons, abort] at all₁
  rw [List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.map_append, List.map_append,
    List.map_cons, abort, receive, ← List.append_assoc (since.map _)] at all₂
  obtain ⟨j, w, uw, vw, atW, ownW, frontW, -⟩ := locate all₁.symm
  obtain ⟨k, z, u, v, atZ, own, front, back⟩ := locate all₂.symm
  obtain ⟨_, _, _, traceW⟩ := one.2.2.2.2.2.2.2.2 w (List.mem_of_getElem? atW)
  obtain ⟨_, _, _, traceZ⟩ := two.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have sizeW := (List.getElem?_eq_some_iff.mp atW).1
  have noOpen' : ∀ e ∈ since.map Tagged.ev ++ between.map Tagged.ev, e.isOpen = false := fun e member => by
    refine (List.mem_append.mp member).elim (fun member => ?_) (noOpen' e)
    obtain ⟨y, inside, rfl⟩ := List.mem_map.mp member
    exact noOpen y inside
  have logZ : Entry.user t .abort ∈ entries z.log := by
    unfold Conn.log; rw [own, entries_append, entries_append]; simp [entries]
  -- In a log after the one with the ABORT.
  have later (m : List (Ev M)) (sub : ∀ e ∈ m, e ∈ since.map Tagged.ev ++ between.map Tagged.ev)
      (is : ((ys.drop (k + 1)).map fun z => z.own).flatten =
        m ++ .entry (.user t' (.receive d)) :: more.map Tagged.ev) : False := by
    have size : k + 1 < ys.length := by
      by_contra other
      rw [List.drop_eq_nil_of_le (by omega)] at is
      exact absurd is (by simp)
    have aborts : AbortCallOk (entries z.log) := by
      have ok := traceZ
      unfold EndpointTraceUntimed at ok
      repeat (first | exact ok.1 | replace ok := ok.2)
    exact no_receive_later two atZ
      (nextStart_of_aborted traceZ.1 traceZ.user_calls_state aborts logZ (ended_of_lt_pred two.2.1 atZ size)) is
      fun e member => noOpen' e (sub e member)
  rcases List.append_eq_append_iff.mp back with ⟨m, long, rest⟩ | ⟨m, long, rest⟩
  · cases m with
    | nil => exact later [] (fun _ h => by cases h) (by simpa using rest.symm)
    | cons e m =>
      obtain ⟨rfl, -⟩ := List.cons.inj rest
      -- In the log of the ABORT: every protocol event of that log is before the RECEIVE, so it is over.
      have ends {i : Nat} {q : Inc M} (atQ : xs[i]? = some q) : ended q.proto = true := by
        have := (List.getElem?_eq_some_iff.mp atQ).1
        by_cases last : i + 1 < xs.length
        · exact ended_of_lt_pred one.2.1 atQ last
        · exact over q (by rw [List.getLast?_eq_getElem?, show xs.length - 1 = i by omega]; exact atQ)
      have fronts (i : Nat) (le : i ≤ j + 1) :
          ((xs.take i).map pevs).flatten.length = ((ys.take i).map pevs).flatten.length := by
        by_cases inner : i < xs.length
        · rw [front_events one two cleanReopen cleanListen i inner]
        · obtain rfl : i = j + 1 := by omega
          obtain ⟨q, _, ext, atQ, -, -, -, same, none_, -⟩ :=
            align_longer one two cleanReopen cleanListen atW (proto_ne_nil_of_ended (ends atW))
          rw [none_ (ends atW), List.append_nil] at same
          rw [front_succ atW, front_succ atQ, front_events one two cleanReopen cleanListen j (by omega), same]
      have liveW : ended (proj (entries w.carried ++ entries uw)) = false := by
        have rule := traceW.user_calls_state (entries w.carried ++ entries uw, .user t .abort) (by
          unfold Conn.log
          rw [ownW, entries_append, entries_append, ← List.append_assoc]
          exact mem_prefixes_split _ _ _)
        change connectionLive _ _ _ = true at rule
        unfold connectionLive at rule
        simpa using ((Bool.and_eq_true _ _).mp rule).2
      have partW : pevs w = proj (entries uw) ++ proj (entries vw) := by
        unfold pevs; rw [ownW, entries_append, proj_append]; rfl
      have moreW : 0 < (proj (entries vw)).length := by
        refine List.length_pos_of_ne_nil fun none_ => ?_
        have whole := ends atW
        rw [proto_eq_carried_append_pevs, partW, none_, List.append_nil, ← proj_append, liveW] at whole
        cases whole
      have place : k ≤ j := by
        by_contra other
        have a := congrArg (fun q => (proj (entries q)).length) (front.symm.trans frontW)
        simp only [proj_length, pevs_length] at a
        have b := front_le ys (show j + 1 ≤ k by omega)
        rw [← fronts _ (Nat.le_refl _), front_succ atW, partW, List.length_append] at b
        omega
      have atQ : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
      obtain ⟨z', p, ext, atZ', -, rel, eq, -, none_, -⟩ :=
        align_longer one two cleanReopen cleanListen atQ (proto_ne_nil_of_ended (ends atQ))
      rw [atZ] at atZ'
      obtain rfl := Option.some.inj atZ'
      rw [none_ (ends atQ), List.append_nil] at eq
      have overZ : ended z.proto = true := by rw [eq, ← ended_protoRel rel]; exact ends atQ
      have total := congrArg (fun q => (proj (entries q)).length) all₁
      rw [front] at total
      simp only [proj_length, pevs_length] at total
      have reach := front_le xs (show k + 1 ≤ xs.length by omega)
      rw [List.take_length, fronts _ (by omega), front_succ atZ, ← total] at reach
      have skip : proj (entries (.entry (.user t .abort) :: since.map Tagged.ev)) =
        proj (entries (since.map Tagged.ev)) := rfl
      rw [skip] at reach
      have partZ : pevs z = (proj (entries u) ++ proj (entries (since.map Tagged.ev ++ between.map Tagged.ev))) ++ proj (entries m) := by
        unfold pevs; rw [own, long, entries_append, proj_append, List.append_assoc (proj _)]
        congr 1
        change proj (entries ((since.map Tagged.ev ++ between.map Tagged.ev) ++ _ :: m)) = _
        rw [entries_append, proj_append]; rfl
      have noMore : proj (entries m) = [] := by
        rw [partZ, List.length_append, List.length_append, entries_append (since.map _), proj_append,
          List.length_append] at reach
        exact List.length_eq_zero_iff.mp (by omega)
      have prefix_ : entries z.log = (entries z.carried ++ entries u ++ .user t .abort ::
          entries (since.map Tagged.ev ++ between.map Tagged.ev)) ++ .user t' (.receive d) :: entries m := by
        unfold Conn.log
        rw [own, long, entries_append, entries_append]
        change _ ++ (_ ++ .user t .abort :: entries ((since.map Tagged.ev ++ between.map Tagged.ev) ++ _ :: m)) = _
        rw [entries_append]
        simp [entries]
      have shut : ended (proj (entries z.carried ++ entries u ++ .user t .abort ::
          entries (since.map Tagged.ev ++ between.map Tagged.ev))) = true := by
        have whole : z.proto = proj (entries z.carried ++ entries u ++ .user t .abort ::
            entries (since.map Tagged.ev ++ between.map Tagged.ev)) := by
          unfold Conn.proto
          rw [prefix_, proj_append]
          change _ ++ proj (entries m) = _
          rw [noMore, List.append_nil]
        rw [← whole]; exact overZ
      have rule := traceZ.user_calls_state (_, .user t' (.receive d)) (by
        rw [prefix_]; exact mem_prefixes_split _ _ _)
      rcases rule with ⟨live, -⟩ | ⟨held, -⟩
      · unfold connectionLive at live
        rw [shut, Bool.not_true, Bool.and_false] at live
        cases live
      · unfold heldAfterEnd at held
        rw [List.any_eq_true.mpr ⟨.user t .abort, by simp, rfl⟩, Bool.not_true, Bool.and_false] at held
        cases held
  · exact later m (fun e member => by rw [long]; exact List.mem_append_right _ member) rest

end TcpLayerReceiveGives
