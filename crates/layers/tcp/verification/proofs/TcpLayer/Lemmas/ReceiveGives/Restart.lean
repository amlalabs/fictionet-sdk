import TcpLayer.Lemmas.ReceiveGives.Gist
import TcpLayer.Lemmas.ReceiveGives.InOneCall

/-! # Where a name starts again

A SYN that reopens the connection, and what sends it back to LISTEN, are on record as such (`restart`): the connection's log ends there and
the next one follows (RFC 9293 3.6.1, 3.10.7.4). `since` keeps the gists of a record from its last restart on; a reopening SYN is the
first of them. While a log is where no SYN has come or gone it has no gist and no restart (`calm_of_start`), so also while the
connection has not begun (`calm_of_unbegun`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- What the next log takes over as gists, when the event restarts the name. -/
def restart : Event → Option (List Gist)
  | .received x => if x.d.action = .reopen then some [.came x.seg] else if x.d.action = .toListen then some [] else none
  | .closed _ .toListenTimeout | .closed _ (.hardIcmp true) => some []
  | _ => none

/-- The same of an event of the record. -/
def mark (e : Ev M) : Option (List Gist) := (entries [e]).head?.bind fun x => x.event?.bind restart

/-- The gists of a record from its last restart on. -/
def since (es : List (Ev M)) : List Gist := es.foldl (fun held e => (mark e).getD (held ++ gists (entries [e]))) []

/-- The event neither restarts the name nor has a gist. -/
def Calm (e : Ev M) : Prop := mark e = none ∧ gists (entries [e]) = []

theorem since_mark {e : Ev M} {g : List Gist} (is : mark e = some g) (before : List (Ev M)) : since (before ++ [e]) = g := by
  simp [since, is]

theorem since_append (before : List (Ev M)) {more : List (Ev M)} (none_ : ∀ e ∈ more, mark e = none) :
    since (before ++ more) = since before ++ gists (entries more) := by
  induction more using List.reverseRecOn with
  | nil => simp [entries, gists]
  | append_singleton more e ih =>
    rw [← List.append_assoc, entries_append, gists_append, ← List.append_assoc, ← ih fun x here => none_ x (List.mem_append_left _ here)]
    conv_lhs => rw [since, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, none_ e (List.mem_append_right _ List.mem_cons_self), Option.getD_none]
    rfl

theorem gists_calm {es : List (Ev M)} (calm : ∀ e ∈ es, Calm e) : gists (entries es) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun x here => ?_
  obtain ⟨e, inside, of_⟩ := mem_entries.mp here
  exact List.filterMap_eq_nil_iff.mp (calm e inside).2 x of_

theorem entries_one (e : Ev M) : entries [e] = [] ∨ ∃ x, entries [e] = [x] := by
  cases e <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem ended_of_restart {p : List Event} {w : Event} {g : List Gist} (is : restart w = some g) : ended (p ++ [w]) = true := by
  rw [ended_snoc]
  cases w with
  | received x => unfold restart at is; grind
  | closed => simp
  | _ => cases is

/-- An entry where no SYN has come or gone. -/
private theorem calm_at_start {net : Network} {a : Agreed} {front after : List (Entry M)} {x : Entry M} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (front ++ x :: after) reopened staleOffer handedOff cookie)
    (start : isStartPhase (proj (front ++ [x])) = true) : gist x = none ∧ x.event?.bind restart = none := by
  have before : isStartPhase (proj front) = true := isStartPhase_prefix (proj_append .. ▸ start)
  have shaped := trace.1 x (List.mem_append_right _ List.mem_cons_self)
  have ok {w : Event} (is : x.event? = some w) : EventOk net (cfgOf secret) a (proj front, w) :=
    trace.events_ok _ (by
      rw [show proj (front ++ x :: after) = proj front ++ w :: proj after by simp [proj, is]]
      exact mem_withPrefix_split ..)
  have waits : phase a (proj front) = .start := eq_of_beq ((phase_eq_start_iff _ _).trans before)
  have noPeer : ¬ (peerSyn (proj front)).isSome = true := by
    rw [Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp before).1]; nofun
  cases x with
  | wire w =>
    refine ⟨rfl, ?_⟩
    cases w with
    | sent | received => exact shaped.elim
    | closed t cause =>
      have close : CloseOk a (proj front) t cause := (ok rfl).2.2.2.2.2.2
      cases cause with
      | toListenTimeout => cases waits.symm.trans (relistens_phase_passive close).1
      | hardIcmp => rcases close with h | h <;> cases waits.symm.trans h
      | _ => rfl
    | _ => rfl
  | sent y m =>
    refine ⟨?_, rfl⟩
    have rules := (ok rfl).sent_rules
    by_cases reset : y.seg.header.flags.rst = true
    · simp [gist, reset]
    by_cases syn : y.seg.header.flags.syn = true
    · have ours := ((Bool.and_eq_true _ _).mp start).2
      simp [ourSyns, proj, Entry.event?, txs, Event.tx?, List.filterMap_append, Segment.isSyn, syn] at ours
    · have synced_ := (rules.2.2.2.2.2.2.1 (Bool.eq_false_of_not_eq_true syn) (Bool.eq_false_of_not_eq_true reset)).1
      unfold synced at synced_
      rw [waits] at synced_
      cases synced_
  | received y m =>
    have process : y.d.action ≠ .process := fun process => by
      have syn := SendStream.isSyn_of_process_of_peerSyn_none (ok rfl) noPeer process
      have peer := ((Bool.and_eq_true _ _).mp start).1
      simp [peerSyn, proj, Entry.event?, rxs, Event.rx?, List.filterMap_append, syn, process] at peer
    have action := (ok rfl).recv_ok.action
    refine ⟨by simp [gist, process], ?_⟩
    have reopen : y.d.action ≠ .reopen := fun is => noPeer (by
      split at action
      · rw [is] at action; cases action
      · exact (TcpLayerTopRecoverable.actionOk_reopen_facts action is).2.1)
    have listen : y.d.action ≠ .toListen := fun is => by
      split at action
      · rw [is] at action; cases action
      · cases waits.symm.trans (actionOk_toListen _ _ _ _ action is).1
    simp [Entry.event?, restart, reopen, listen]
  | user t call =>
    cases call with
    | receive d =>
      have most := (trace.receive_data (front, .user t (.receive d)) (mem_prefixes_split _ _ _)).1
      dsimp only at most
      rw [rcvdData_of_start before] at most
      simp [gist, List.eq_nil_of_length_eq_zero (by omega : d.length = 0), Entry.event?]
    | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- **Where no SYN has come or gone there is no gist and no restart.** -/
theorem calm_of_start {net : Network} {a : Agreed} {tr after : List (Entry M)} {es : List (Ev M)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (split : tr = entries es ++ after) (start : isStartPhase (proj (entries es)) = true) {e : Ev M}
    (inside : e ∈ es) : Calm e := by
  obtain ⟨u, v, cut⟩ := List.append_of_mem inside
  rw [cut, ← List.singleton_append, entries_append, entries_append] at split start
  unfold Calm mark
  rcases entries_one e with shows | ⟨x, shows⟩ <;> rw [shows]
  · exact ⟨rfl, rfl⟩
  · rw [shows] at split start
    have calm := calm_at_start (front := entries u) (x := x) (after := entries v ++ after) (by rw [split] at trace; simpa using trace)
      (isStartPhase_prefix (q := proj (entries v)) (by rw [← proj_append]; simpa using start))
    exact ⟨calm.2, by simp [gists, calm.1]⟩

/-- **A connection that has not begun has no gist and no restart.** -/
theorem calm_of_unbegun {net : Network} {a : Agreed} {tr after : List (Entry M)} {es : List (Ev M)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (split : tr = entries es ++ after) (none_ : Unbegun (entries es)) {e : Ev M} (inside : e ∈ es) : Calm e :=
  calm_of_start trace split (start_stays trace (before := []) rfl rfl split none_) inside

/-- A connection without an OPEN begins only reopened. -/
theorem unbegun_of_no_open {net : Network} {a : Agreed} {tr more after : List (Entry M)} {handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr false staleOffer handedOff cookie) (split : tr = more ++ after)
    (none_ : ∀ e ∈ more, e.openCall = false) : Unbegun more := by
  induction more using List.reverseRecOn generalizing after with
  | nil => exact List.forall_mem_nil _
  | append_singleton more e ih =>
    have old := ih (after := e :: after) (by rw [split]; simp) fun x here => none_ x (List.mem_append_left _ here)
    refine old.append fun x here => ?_
    obtain rfl := List.mem_singleton.mp here
    refine ⟨none_ x (List.mem_append_right _ here), fun r m is process => ?_⟩
    have split' : tr = more ++ x :: after := by rw [split]; simp
    have start := start_stays trace (before := []) rfl rfl (after := x :: after) split' old
    have rule := trace.syn_requires_open (more, x) (split' ▸ mem_prefixes_split _ x after)
    rw [is] at rule
    have unopened : more.any Entry.openCall = false :=
      List.any_eq_false.mpr fun e here => by rw [none_ e (List.mem_append_left _ here)]; nofun
    have never {f : UserCall → Option Bool} (reads : ∀ t c, f c ≠ none → (Entry.user t c : Entry M).openCall = true) :
        lastCall more f = none := by
      by_contra some_
      obtain ⟨b, is⟩ := Option.ne_none_iff_exists'.mp some_
      obtain ⟨t, call, here, read⟩ := lastCall_some is
      exact Bool.false_ne_true (unopened.symm.trans (List.any_eq_true.mpr ⟨_, here, reads t call (by rw [read]; nofun)⟩))
    rcases rule.1 (eq_of_beq ((phase_eq_start_iff _ _).trans start)) process with passive | ⟨h, -⟩ | active
    · unfold listening at passive
      rw [never fun t c some_ => by cases c <;> first | rfl | exact (some_ rfl).elim] at passive
      cases passive
    · cases h
    · unfold activeOpening openedActively at active
      rw [never fun t c some_ => by cases c <;> first | rfl | exact (some_ rfl).elim] at active
      cases active

end TcpLayerReceiveGives
