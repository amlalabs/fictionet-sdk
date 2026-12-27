import RfcFormTcpAborted
import TcpLayer.Lemmas.Calls.PastListen

/-! # The logs of a record after the user's ABORT

After the ABORT a connection log takes no segment and ends as the ABORT's (`AbortCallOk`, RFC 9293 3.10.5: "Delete the
TCB, enter CLOSED state, and return"), so what follows starts afresh. Without an OPEN such a log stays in `Phase.start`,
and none after it is live. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream

set_option autoImplicit false

namespace TcpLayerCalls

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

private theorem mem_prefixes {α : Type} (before after : List α) (e : α) : (before, e) ∈ prefixes (before ++ e :: after) := by
  rw [List.append_cons]
  refine prefixes_append _ _ ?_
  rw [prefixes_append_singleton]
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem event_ok {net : Network} {a : Agreed} {before after : List Event} {e : Event}
    (valid : ValidTraceUntimed cfgOf secret net tolPpm a (before ++ e :: after)) :
    EventOk net (cfgOf secret) a (before, e) := by
  refine valid.2.2.2.2.2.2.2.2.2.2 (before, e) ?_
  rw [List.append_cons]
  refine withPrefix_append_mem ?_
  rw [Progress.withPrefix_append]
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem lastCall_none {α : Type} {tr : List (Entry Message)} (none_ : tr.any Entry.openCall = false)
    (f : UserCall → Option α) (other : ∀ t c, Entry.openCall (.user t c : Entry Message) = false → f c = none) :
    lastCall tr f = none := by
  unfold lastCall
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]
  intro e mem
  have no := List.any_eq_false.mp none_ e (List.mem_reverse.mp mem)
  cases e with
  | user t c => exact other t c (Bool.eq_false_iff.mpr no)
  | _ => rfl

private theorem not_active {tr : List (Entry Message)} (none_ : tr.any Entry.openCall = false) : openedActively tr = false := by
  unfold openedActively
  rw [lastCall_none none_ _ fun _ c no => by cases c <;> first | rfl | cases no]
  rfl

private theorem not_listening {tr : List (Entry Message)} (none_ : tr.any Entry.openCall = false) : listening tr = false := by
  unfold listening
  rw [lastCall_none none_ _ fun _ c no => by cases c <;> first | rfl | cases no]
  rfl

/-- What a log without an OPEN has of the peer's SYN and this side's: neither. -/
private def Bare (p : List Event) : Prop :=
  peerSyn p = none ∧ ourSyns p = [] ∧ ∀ x, .received x ∈ p → x.d.action = .replyRst ∨ x.d.action = .dropSilent

private theorem Bare.start {a : Agreed} {p : List Event} (bare : Bare p) : phase a p = .start := by
  simp [phase, established, bare.1, bare.2.1]

private theorem bare_snoc {p : List Event} {e : Event} (bare : Bare p)
    (recv : ∀ x, e = .received x → x.d.action = .replyRst ∨ x.d.action = .dropSilent)
    (sent : ∀ x, e = .sent x → x.seg.isSyn = false) : Bare (p ++ [e]) := by
  obtain ⟨peer, ours, taken⟩ := bare
  refine ⟨?_, ?_, fun x mem => ?_⟩
  · unfold peerSyn at peer ⊢
    rw [show rxs (p ++ [e]) = rxs p ++ rxs [e] by simp [rxs, List.filterMap_append], List.find?_append, peer]
    cases e with
    | received x => rcases recv x rfl with is | is <;> simp [rxs, Event.rx?, is]
    | _ => rfl
  · unfold ourSyns at ours ⊢
    rw [show txs (p ++ [e]) = txs p ++ txs [e] by simp [txs, List.filterMap_append], List.map_append, List.filter_append, ours]
    cases e with
    | sent x => simp [txs, Event.tx?, sent x rfl]
    | _ => rfl
  · rcases List.mem_append.mp mem with old | new
    · exact taken x old
    · exact recv x (List.mem_singleton.mp new).symm

private theorem start_action {net : Network} {lcfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (ok : RecvOk net lcfg a p x) (start : phase a p = .start) :
    x.d.action = .replyRst ∨ x.d.action = .dropSilent ∨ x.d.action = .process := by
  have action := ok.action
  split at action
  · exact .inr (.inl action)
  · unfold ActionOk at action
    simp only [start] at action
    split_ifs at action <;> grind

/-- A log that no OPEN began, and that is no reopened one, has no SYN of either side. -/
private theorem bare_of_no_open {net : Network} {a : Agreed} {tr : List (Entry Message)}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr false staleOffer handedOff cookie)
    (none_ : tr.any Entry.openCall = false) : Bare (proj tr) := by
  suffices ∀ before after, tr = before ++ after → Bare (proj before) from this tr [] (List.append_nil _).symm
  intro before
  induction before using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨rfl, rfl, fun _ no => by cases no⟩
  | append_singleton before e ih =>
    intro after split
    rw [List.append_assoc, List.singleton_append] at split
    have bare := ih _ split
    have none₁ : before.any Entry.openCall = false := by
      rw [split, List.any_append, Bool.or_eq_false_iff] at none_; exact none_.1
    have valid := trace.valid_trace
    have opens := trace.syn_requires_open (before, e) (split ▸ mem_prefixes before after e)
    rw [split, proj_append] at valid
    rw [proj_append]
    cases shows : e.event? with
    | none => rw [show proj [e] = [] by simp [proj, shows], List.append_nil]; exact bare
    | some event =>
      rw [show proj [e] = [event] by simp [proj, shows]]
      have ok : EventOk net (cfgOf secret) a (proj before, event) := by
        rw [show proj (e :: after) = event :: proj after by simp [proj, shows]] at valid
        exact event_ok valid
      refine bare_snoc bare (fun x is => ?_) fun x is => ?_
      · subst is
        obtain ⟨m, rfl⟩ : ∃ m, e = .received x m := by
          have shape := trace.1 e (split ▸ List.mem_append_right _ List.mem_cons_self)
          cases e with
          | wire w => cases Option.some.inj shows; exact shape.elim
          | received y m => cases Option.some.inj shows; exact ⟨m, rfl⟩
          | user t call => cases call <;> cases shows
          | _ => cases shows
        rcases start_action ok.2.2.2.2.2.2 bare.start with is | is | is
        · exact .inl is
        · exact .inr is
        · rcases opens.1 bare.start is with no | ⟨no, _⟩ | no
          · rw [not_listening none₁] at no; cases no
          · cases no
          · unfold activeOpening at no; rw [not_active none₁] at no; cases no
      · subst is
        obtain ⟨m, rfl⟩ : ∃ m, e = .sent x m := by
          have shape := trace.1 e (split ▸ List.mem_append_right _ List.mem_cons_self)
          cases e with
          | wire w => cases Option.some.inj shows; exact shape.elim
          | sent y m => cases Option.some.inj shows; exact ⟨m, rfl⟩
          | user t call => cases call <;> cases shows
          | _ => cases shows
        by_contra syn
        have syn := Bool.eq_true_of_not_eq_false syn
        have rules : SendRules net (cfgOf secret) a (proj before) x := ok.2.2.2.2.2.2.2.1
        have noAck : x.seg.header.flags.ack = false := by
          by_contra ack
          have early := (rules.2.2.2.2.2.1 syn (Bool.eq_true_of_not_eq_false ack)).1
          rw [bare.1] at early
          cases early
        have := opens (by unfold Segment.isInitialSyn; rw [noAck]; simpa [Segment.isSyn] using syn)
        rw [not_active none₁] at this
        cases this

/-- The log after one that no OPEN began starts afresh. -/
private theorem next_of_bare {c : Conn Message} {net : Network}
    (valid : ValidTraceUntimed cfgOf secret net tolPpm c.agreed c.proto) (bare : Bare c.proto)
    (prior : ∀ before e, c.proto = before ++ [e] → Bare before) : nextStart c = .fresh := by
  unfold nextStart
  cases last : c.proto.getLast? with
  | none => rfl
  | some e =>
    obtain ⟨before, split⟩ := List.getLast?_eq_some_iff.mp last
    have ok : EventOk net (cfgOf secret) c.agreed (before, e) := event_ok (after := []) (split ▸ valid)
    have start := (prior before e split).start (a := c.agreed)
    cases e with
    | received x =>
      rcases bare.2.2 x (split ▸ List.mem_append_right _ (List.mem_singleton_self _)) with is | is <;> simp [is]
    | closed t why =>
      have rule : CloseOk c.agreed before t why := ok.2.2.2.2.2.2
      cases why with
      | toListenTimeout => simp [CloseOk, relistens, start] at rule
      | hardIcmp passive => simp [CloseOk, start] at rule
      | _ => rfl
    | _ => rfl

private theorem bare_front {before after : List Event} (bare : Bare (before ++ after)) : Bare before := by
  refine ⟨TcpLayerTopHandshakeHostLog.peerSyn_none_of_append bare.1, ?_, fun x mem => bare.2.2 x (List.mem_append_left _ mem)⟩
  have ours := bare.2.1
  unfold ourSyns at ours ⊢
  rw [show txs (before ++ after) = txs before ++ txs after by simp [txs, List.filterMap_append], List.map_append,
    List.filter_append, List.append_eq_nil_iff] at ours
  exact ours.1

/-- The last of the logs from one that starts afresh, when none of them takes an OPEN, is not live. -/
private theorem last_not_live {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool} :
    ∀ (zs : List (Inc Message)) (z : Inc Message) (b : Option (Conn Message)), Linked b ((z :: zs).map Inc.toConn) →
      (∀ w ∈ z :: zs, w.Ok cfgOf secret tolPpm cfg (s w) (h₀ w) ∧ (entries w.own).any Entry.openCall = false) →
      z.start = .fresh → z.carried = [] → ∀ last, (z :: zs).getLast? = some last →
      connectionLive last.agreed (entries last.log) last.start.isReopened = false := by
  intro zs
  induction zs with
  | nil =>
    intro z b _ all fresh carried last is
    obtain rfl : z = last := by simpa using is
    have quiet := (all z List.mem_cons_self).2
    unfold connectionLive Conn.log
    rw [carried, List.nil_append, quiet, fresh]
    rfl
  | cons d rest ih =>
    intro z b linked all fresh carried last is
    obtain ⟨⟨net, -, -, trace⟩, quiet⟩ := all z List.mem_cons_self
    have log : z.log = z.own := by unfold Conn.log; rw [carried, List.nil_append]
    rw [fresh, log] at trace
    have bare : Bare z.proto := by
      have := bare_of_no_open trace quiet
      rwa [← log] at this
    have valid := trace.valid_trace
    rw [← log] at valid
    have next : nextStart z.toConn b = .fresh := next_of_bare valid bare fun before e split => bare_front (split ▸ bare)
    obtain ⟨-, how, carry⟩ := linked.1
    have freshD : d.start = .fresh := (how.resolve_right fun h => by cases next.symm.trans h.1).trans next
    rw [show d.toConn.start = .fresh from freshD] at carry
    exact ih d _ linked.2 (fun w mem => all w (List.mem_cons_of_mem _ mem)) freshD carry last
      (by simpa [List.getLast?_cons_cons] using is)

/-- The logs of a record with an ABORT and no OPEN after it: the last has the ABORT or is not live. -/
theorem last_after_abort {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool} {t : Nat}
    {after : List (Ev Message)} (none_ : (entries after).any Entry.openCall = false) :
    ∀ (zs : List (Inc Message)) (b : Option (Conn Message)) (before : List (Ev Message)), Linked b (zs.map Inc.toConn) →
      (∀ w ∈ zs, w.Ok cfgOf secret tolPpm cfg (s w) (h₀ w)) →
      (zs.map fun z => z.own).flatten = before ++ .entry (.user t .abort) :: after → ∀ last, zs.getLast? = some last →
      (entries last.log).any Entry.abortCall = true ∨
        connectionLive last.agreed (entries last.log) last.start.isReopened = false := by
  intro zs
  induction zs with
  | nil => intro _ _ _ _ _ last is; cases is
  | cons z rest ih =>
    intro b before linked all split last is
    rw [List.map_cons, List.flatten_cons, List.append_eq_append_iff] at split
    have inside : ∀ mid, z.own = before ++ .entry (.user t .abort) :: mid → Entry.user t .abort ∈ entries z.log := by
      intro mid own
      unfold Conn.log
      rw [own, Uniq.entries_append, Uniq.entries_append]
      simp [entries]
    rcases split with ⟨before', rfl, split⟩ | ⟨mid, own, split⟩
    · cases rest with
      | nil => simp at split
      | cons d rest =>
        exact ih _ before' linked.2 (fun w mem => all w (List.mem_cons_of_mem _ mem)) split last
          (by simpa [List.getLast?_cons_cons] using is)
    · cases mid with
      | nil =>
        cases rest with
        | nil => simp at split
        | cons d rest =>
          exact ih _ [] linked.2 (fun w mem => all w (List.mem_cons_of_mem _ mem)) (by simpa using split.symm) last
            (by simpa [List.getLast?_cons_cons] using is)
      | cons first mid =>
        rw [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, split⟩ := split
        have aborted := inside mid own
        cases rest with
        | nil =>
          obtain rfl : z = last := by simpa using is
          exact .inl (List.any_eq_true.mpr ⟨_, aborted, rfl⟩)
        | cons d rest =>
          refine .inr ?_
          obtain ⟨over, how, carry⟩ := linked.1
          obtain ⟨net, -, -, ok⟩ := all z List.mem_cons_self
          have aborts : AbortCallOk (entries z.log) := by
            have ok := ok
            unfold EndpointTraceUntimed at ok
            repeat (first | exact ok.1 | replace ok := ok.2)
          have next := Uniq.nextStart_of_aborted ok.1 ok.user_calls_state aborts aborted over b
          have freshD : d.start = .fresh := (how.resolve_right fun h => by cases next.symm.trans h.1).trans next
          rw [show d.toConn.start = .fresh from freshD] at carry
          refine last_not_live (s := s) (h₀ := h₀) rest d _ linked.2 (fun w mem => ⟨all w (List.mem_cons_of_mem _ mem), ?_⟩)
            freshD carry last (by simpa [List.getLast?_cons_cons] using is)
          rw [split, Uniq.entries_append, List.any_append, Bool.or_eq_false_iff] at none_
          refine Bool.eq_false_iff.mpr fun some_ => ?_
          obtain ⟨e, mem', isOpen⟩ := List.any_eq_true.mp some_
          obtain ⟨front, back, cut⟩ := List.append_of_mem mem
          refine List.any_eq_false.mp none_.2 e ?_ isOpen
          rw [cut, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, Uniq.entries_append, Uniq.entries_append]
          exact List.mem_append_right _ (List.mem_append_left _ mem')

end TcpLayerCalls

