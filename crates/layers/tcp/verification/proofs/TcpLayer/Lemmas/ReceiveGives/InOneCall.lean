import TcpLayer.Lemmas.ReceiveGives.Carried
import TcpLayer.Lemmas.ReceiveGives.Quiet

/-! # The octets of one call are on the log that the call found

A name of TCP may have several connections, one after the other. While no segment comes and no OPEN passes (`Still`), a connection that
only begins has no octet yet, given or received (`none_at_start`): RFC 9293 takes no SEND before the OPEN or in LISTEN (3.10.2), and a
RECEIVE gives what arrivals brought (3.10.7.4). So all octets of a call are on the log of the connection that was there before it
(`streams_of_call`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- The event is no arrival and no OPEN. -/
def Still (e : Ev M) : Prop := e.isOpen = false ∧ e.isRebuilt = false ∧ ∀ x m, e ≠ .entry (.received x m)

private theorem still_entry {es : List (Ev M)} (still : ∀ e ∈ es, Still e) {e : Entry M} (listed : e ∈ entries es) :
    e.openCall = false ∧ ∀ x m, e ≠ .received x m := by
  obtain ⟨v, inside, of_⟩ := mem_entries.mp listed
  obtain ⟨noOpen, whole, noArrival⟩ := still v inside
  cases v with
  | entry e' =>
    obtain rfl := List.mem_singleton.mp of_
    refine ⟨?_, fun x m is => noArrival x m (is ▸ rfl)⟩
    cases e with
    | user _ call => cases call <;> first | rfl | cases noOpen
    | _ => rfl
  | dropped => cases of_
  | reset =>
    obtain rfl := List.mem_singleton.mp of_
    exact ⟨rfl, by simp⟩
  | rebuilt => cases whole

private theorem no_arrival {tr : List (Entry M)} (shape : ShapeOk tr) (none_ : ∀ e ∈ tr, ∀ x m, e ≠ .received x m) (x : Rx) :
    .received x ∉ proj tr := fun member => by
  obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp member
  have shaped := shape e listed
  cases e with
  | received x' m => exact none_ _ listed x' m rfl
  | wire => cases is; exact shaped
  | user _ call => cases call <;> cases is
  | _ => cases is

private theorem actively_stays {before more : List (Entry M)} (none_ : ∀ e ∈ more, e.openCall = false) :
    openedActively (before ++ more) = openedActively before := by
  unfold openedActively
  rw [lastCall_append, show lastCall more _ = none from ?_, Option.none_or]
  unfold lastCall
  rw [List.filterMap_eq_nil_iff.mpr ?_]; · rfl
  intro e member
  have := none_ e (List.mem_reverse.mp member)
  cases e with
  | user _ call => cases call <;> first | rfl | cases this
  | _ => rfl

private theorem start_snoc {p : List Event} {w : Event} (start : isStartPhase p = true) (noArrival : ∀ x, w ≠ .received x)
    (noSyn : ∀ x, w = .sent x → x.seg.isSyn = false) : isStartPhase (p ++ [w]) = true := by
  have peer : peerSyn (p ++ [w]) = peerSyn p := by
    unfold peerSyn
    rw [show rxs (p ++ [w]) = rxs p ++ rxs [w] from List.filterMap_append, show rxs [w] = [] from ?_, List.append_nil]
    cases w <;> first | rfl | exact (noArrival _ rfl).elim
  have ours : ourSyns (p ++ [w]) = ourSyns p := by
    unfold ourSyns
    rw [show txs (p ++ [w]) = txs p ++ txs [w] from List.filterMap_append, List.map_append, List.filter_append,
      show ((txs [w]).map (·.seg)).filter (·.isSyn) = [] from ?_, List.append_nil]
    cases w <;> first | rfl | simp [txs, Event.tx?, noSyn _ rfl]
  unfold isStartPhase
  rwa [peer, ours]

/-- While no segment comes and no OPEN passes, a connection that no active OPEN opened sends no SYN: an initial one is sent "for an
active OPEN" alone, and a <SYN,ACK> answers a SYN (RFC 9293 3.10.1, 3.10.7.2). -/
private theorem start_stays {net : Network} {a : Agreed} {tr before after : List (Entry M)} {reopened handedOff cookie : Bool}
    {staleOffer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (start : isStartPhase (proj before) = true) (passive : openedActively before = false) {more : List (Entry M)}
    (split : tr = before ++ more ++ after) (still : ∀ e ∈ more, e.openCall = false ∧ ∀ x m, e ≠ .received x m) :
    isStartPhase (proj (before ++ more)) = true := by
  induction more using List.reverseRecOn generalizing after with
  | nil => rwa [List.append_nil]
  | append_singleton more e ih =>
    have old := ih (after := e :: after) (by rw [split]; simp) fun e here => still e (List.mem_append_left _ here)
    have stays := (actively_stays fun e here => (still e (List.mem_append_left _ here)).1).trans passive
    have split' : tr = (before ++ more) ++ e :: after := by rw [split]; simp
    have shaped := trace.1 e (split' ▸ List.mem_append_right _ List.mem_cons_self)
    have opens := trace.syn_requires_open (before ++ more, e) (split' ▸ mem_prefixes_split _ e after)
    rw [← List.append_assoc, proj_append]
    have ok {w : Event} (is : e.event? = some w) : EventOk net (cfgOf secret) a (proj (before ++ more), w) :=
      trace.events_ok _ (by
        rw [split', show proj (before ++ more ++ e :: after) = proj (before ++ more) ++ w :: proj after by simp [proj, is]]
        exact mem_withPrefix_split ..)
    generalize before ++ more = front at old stays opens ok
    cases shows : e.event? with
    | none => rw [show proj [e] = [] by simp [proj, shows], List.append_nil]; exact old
    | some event =>
      rw [show proj [e] = [event] by simp [proj, shows]]
      refine start_snoc old (fun x is => ?_) fun x is => ?_ <;> subst is
      · exact no_arrival (tr := [e]) (by simpa [ShapeOk] using shaped)
          (by simpa using (still e (List.mem_append_right _ List.mem_cons_self)).2) x (by simp [proj, shows])
      · obtain ⟨m, rfl⟩ : ∃ m, e = .sent x m := by
          cases e with
          | wire w => cases Option.some.inj shows; exact shaped.elim
          | sent y m => cases Option.some.inj shows; exact ⟨m, rfl⟩
          | user t call => cases call <;> cases shows
          | _ => cases shows
        by_contra syn
        have syn := Bool.eq_true_of_not_eq_false syn
        have rules : SendRules net (cfgOf secret) a (proj front) x := (ok rfl).2.2.2.2.2.2.2.1
        have noAck : x.seg.header.flags.ack = false := by
          by_contra ack
          have early := (rules.2.2.2.2.2.1 syn (Bool.eq_true_of_not_eq_false ack)).1
          rw [Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp old).1] at early
          cases early
        have active := opens (by unfold Segment.isInitialSyn; rw [noAck]; simpa [Segment.isSyn] using syn)
        cases stays.symm.trans active

variable {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)} {nm : Nat} {z : Inc M}
  (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
include reads named

/-- A log that begins afresh or in LISTEN took over no segment and no active OPEN. -/
private theorem carried_start {k : Nat} (at_ : (cs nm)[k]? = some z) (fromStart : z.start.isReopened = false) :
    isStartPhase (proj (entries z.carried)) = true ∧ openedActively (entries z.carried) = false := by
  have record := reads.1 nm named
  cases k with
  | zero => rw [(first_of_recReads record at_).2]; exact ⟨rfl, rfl⟩
  | succ k =>
    obtain ⟨b, before⟩ : ∃ b, (cs nm)[k]? = some b :=
      ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)⟩
    obtain ⟨_, ⟨-, how, carried⟩, -⟩ := follows_at none _ k b z record.2.1 before at_
    have inside := List.mem_of_getElem? before
    split at carried
    · rw [carried]; exact ⟨rfl, rfl⟩
    · next start =>
      obtain ⟨front, after, split⟩ := List.append_of_mem inside
      obtain ⟨-, passive, -⟩ := TcpLayerTopRecoverable.listen_start_facts reads named split
        (TcpLayerTopRecoverable.carried_not_ended reads named b inside) (how.elim (·.symm.trans start) And.left)
      rw [listenCarried_eq] at carried
      rw [carried, entries_append, proj_append, settingsCarried_proj, List.append_nil]
      refine ⟨startPrefix_start _ _, (actively_stays fun e listed => ?_).trans passive⟩
      obtain ⟨v, inside, of_⟩ := mem_entries.mp listed
      have set := (List.mem_filter.mp inside).2
      cases v with
      | entry e' | rebuilt e' =>
        obtain rfl := List.mem_singleton.mp of_
        cases e with
        | user _ call => cases call <;> first | rfl | cases set
        | _ => rfl
      | dropped | reset => cases set
    · next start => cases (congrArg Start.isReopened start).symm.trans fromStart
    · exact carried.elim

/-- **A connection that only begins has no octet yet**: no SEND is taken and a RECEIVE gives nothing. -/
theorem none_at_start {k : Nat} (at_ : (cs nm)[k]? = some z) (fromStart : z.start.isReopened = false) {u v : List (Ev M)}
    (own : z.own = u ++ v) (still : ∀ e ∈ u, Still e) :
    sendStream (entries u) = [] ∧ receivedStream (entries u) = [] := by
  have record := reads.1 nm named
  have inside := List.mem_of_getElem? at_
  obtain ⟨_, _, _, trace⟩ := record.2.2.2.2.2.2.2.2 z inside
  have shape : ShapeOk (entries u) := fun e listed => trace.1 e (by
    unfold Conn.log
    rw [own, entries_append, entries_append]
    exact List.mem_append_right _ (List.mem_append_left _ listed))
  constructor
  · refine sendStream_nil fun t d urgent push member => ?_
    obtain ⟨front, after, cut⟩ := List.append_of_mem member
    obtain ⟨phase, passive⟩ := carried_start reads named at_ fromStart
    have whole : entries z.log = entries z.carried ++ front ++ .user t (.send d urgent push) :: (after ++ entries v) := by
      unfold Conn.log
      rw [own, entries_append, entries_append, cut]
      simp
    have started := start_stays trace phase passive whole fun e listed => still_entry still (cut ▸ List.mem_append_left _ listed)
    have active := active_of_send (whole ▸ trace.user_calls_state) started
    rw [actively_stays fun e listed => (still_entry still (cut ▸ List.mem_append_left _ listed)).1, passive] at active
    cases active
  · unfold receivedStream
    refine List.flatten_eq_nil_iff.mpr fun d member => ?_
    obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp member
    cases e with
    | user t call =>
      cases call with
      | receive =>
        cases is
        have event := user_entry_mem (fun rebuilt => by cases (still _ rebuilt).2.1) listed
        obtain ⟨front, after, cut⟩ := List.append_of_mem event
        exact no_octets_at_start record at_ (u := front) (v := after ++ v)
          (by rw [own, cut, List.append_assoc, List.cons_append])
          (no_arrival (fun e here => shape e (by rw [cut, entries_append]; exact List.mem_append_left _ here))
            fun e here => (still_entry (fun e here => still e (cut ▸ List.mem_append_left _ here)) here).2)
      | _ => cases is
    | _ => cases is

#print axioms none_at_start

end TcpLayerReceiveGives
