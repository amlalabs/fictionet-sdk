import RfcFormTcpDataPutOff
import RfcFormTcpHeldRebuilt
import TcpLayer.Lemmas.Late.LogBefore
import TcpLayer.Lemmas.Late.PutOffInLog
import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.ReceiveGives.LastLog

/-! # A half-open connection takes no second SYN before it has answered

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. The last connection of `xs` took a SYN and has sent nothing. In
`tl₂`, one call, a segment gives it back to LISTEN or a new one takes a SYN, but not both (`no_syn_while_open`): R2, which gives
it back too, comes three minutes after the layer below put its answer off (`put_off_of_timeout`), and then the new connection
would not wait for as long. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives (Stays cut next_start later_not_fresh begun_not_fresh)

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {tl tl₁ tl₂ : List (Tagged Message)} {xs ys zs : List (Inc Message)}
  {s s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h h₁ h₂ : Inc Message → Bool}

/-- `zs` reads the events `tl` of a record that the code wrote. -/
structure CodeRead (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (tl : List (Tagged Message))
    (zs : List (Inc Message)) (s : Inc Message → Nat → List (Option Bool)) (h : Inc Message → Bool) : Prop where
  reads : RecReads cfgOf secret tolPpm tcpEndpointConfig tl zs s h
  stays : Stays tl
  cleanReopen : AllReopenClean zs
  cleanListen : AllListenStartClean zs
  openFirst : OpenFirst tl
  passiveFirst : PassiveFirst tl
  noPassiveIcmp : ActiveNoPassiveIcmp tl
  timer : TimerOpen tl
  text : TextPutOff tl
  /-- A hard ICMP error ends a passive OPEN only for a segment that went. -/
  quoted : ∀ z ∈ zs, ∀ q t, z.proto = q ++ [.closed t (.hardIcmp true)] → ourSyns q ≠ []

private theorem none_before {a : Agreed} {p q : List Event} (none_ : ourSyns (p ++ q) = []) : (sndState a p).iss = none := by
  rw [ourSyns_append] at none_
  exact SendStream.iss_none_of_ourSyns_nil _ (List.append_eq_nil_iff.mp none_).1

/-- R2 gives a passive OPEN back to LISTEN three minutes after the layer below put its first segment off. -/
theorem put_off_of_timeout {net : Network} {a : Agreed} {before after : List (Entry Message)} {t : Nat} {reopened handed cookie : Bool}
    {offer : Nat → List (Option Bool)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a
      (before ++ .wire (.closed t .toListenTimeout) :: after) reopened offer handed cookie)
    (unsent : ourSyns (proj before) = []) (syns : ∀ t seq, .lowerDeferred t seq false ∉ before) :
    ∃ since seq syn, .lowerDeferred since seq syn ∈ before ∧ since + 180001 ≤ t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, timeouts, -⟩ := id trace
  have rule := timeouts before.length t .toListenTimeout (.inr rfl) (by simp)
  rw [List.take_left] at rule
  simp only [reduceCtorEq, false_and, or_false] at rule
  obtain ⟨j, te, y, r2, response, expired, -, waits, limit, hit, -⟩ := rule
  have less : j < before.length := by
    unfold inResponse at response
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp response).1
  have early := trace.2.1 j before.length less _ _ expired (List.getElem?_append_right (Nat.le_refl _) |>.trans (by rw [Nat.sub_self]; rfl))
  rw [List.take_append_of_le_length less] at waits limit hit
  have part := (List.take_append_drop (j + 1) before).symm
  obtain ⟨since, seq, syn, put, long⟩ := put_off_of_r2 (tr := before.take (j + 1))
    (none_before (by rwa [part, proj_append] at unsent)) (fun t seq here => syns t seq (List.mem_of_mem_take here)) waits limit hit
  exact ⟨since, seq, syn, List.mem_of_mem_take put, long.trans early⟩

/-- The entry of a log that is its last protocol event. -/
private theorem last_entry {l : List (Entry Message)} {q : List Event} {e : Event} (is : proj l = q ++ [e]) :
    ∃ u v w, l = u ++ v :: w ∧ proj u = q ∧ v.event? = some e := by
  obtain ⟨u, rest, rfl, front, last⟩ := List.filterMap_eq_append_iff.mp is
  obtain ⟨quiet, v, w, rfl, none_, shows, -⟩ := List.filterMap_eq_cons_iff.mp last
  exact ⟨u ++ quiet, v, w, by simp, by unfold proj; rw [List.filterMap_append, front, List.filterMap_eq_nil_iff.mpr none_,
    List.append_nil], shows⟩

/-- What the layer below put off is an event of the log itself. -/
private theorem put_off_own (r : CodeRead cfgOf secret tolPpm tl zs s h) {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z)
    {t : Nat} {seq : UInt32} {syn : Bool} (put : .lowerDeferred t seq syn ∈ entries z.log) :
    .entry (.lowerDeferred t seq syn) ∈ z.own := by
  rcases TcpLayerReceiveGives.mem_entries.mp put with ⟨v, inside, of_⟩
  have is : v = .entry (.lowerDeferred t seq syn) := by
    cases v with
    | entry e => simp [entries] at of_; rw [of_]
    | rebuilt e =>
      simp [entries] at of_
      obtain ⟨_, _, bad⟩ | ⟨_, _, bad⟩ := rebuilt_segment_of_reads r.reads atZ (of_ ▸ inside) <;> cases bad
    | _ => simp [entries] at of_
  rw [is] at inside
  exact (List.mem_append.mp inside).resolve_left fun carried => by
    cases carried_no_timer r.reads r.cleanListen r.openFirst r.passiveFirst r.noPassiveIcmp r.timer _ _ atZ _ carried

/-- R2 gives a connection of the record back to LISTEN three minutes after the layer below put its first segment off. -/
private theorem long_put_off (r : CodeRead cfgOf secret tolPpm tl zs s h) {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z)
    {q : List Event} {t : Nat} (last : z.proto = q ++ [.closed t .toListenTimeout]) (unsent : ourSyns z.proto = []) :
    ∃ since seq syn, .lowerDeferred since seq syn ∈ entries z.log ∧ since + 180001 ≤ t := by
  obtain ⟨_, _, _, trace⟩ := r.reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  obtain ⟨u, v, w, split, events, shows⟩ := last_entry last
  obtain rfl : v = .wire (.closed t .toListenTimeout) := by
    cases v with
    | wire e => cases shows; rfl
    | user _ call => cases call <;> cases shows
    | _ => cases shows
  have text (t seq) : .lowerDeferred t seq false ∉ u := fun put => by
    have own := put_off_own r atZ (split ▸ List.mem_append_left _ put)
    obtain ⟨front, rest, is⟩ := List.append_of_mem own
    obtain ⟨x, sent, syn⟩ := syn_before_text r.reads r.cleanListen r.text atZ is rfl
    have : x.seg ∈ ourSyns z.proto := by
      rw [proto_eq_carried_append_pevs, show pevs z = proj (entries front) ++ proj (entries (_ :: rest)) by
        unfold pevs; rw [is, entries_append, proj_append]]
      simp only [ourSyns, txs, List.mem_filter, List.mem_map, List.mem_filterMap]
      exact ⟨⟨x, ⟨.sent x, List.mem_append_right _ (List.mem_append_left _ sent), rfl⟩, rfl⟩, syn⟩
    simp [unsent] at this
  have none_ : ourSyns q = [] := by
    rw [last, ourSyns_append] at unsent
    exact (List.append_eq_nil_iff.mp unsent).1
  obtain ⟨since, seq, syn, put, long⟩ := put_off_of_timeout (split ▸ trace) (events ▸ none_) text
  exact ⟨since, seq, syn, split ▸ List.mem_append_left _ put, long⟩

/-- The last connection of `ys` took a SYN before the events `tl₂`. Then it was the last one of `xs`, and what the layer below
put off of it then is on its log. -/
theorem open_before (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂) {c : Inc Message} (last : ys.getLast? = some c)
    (live : ended c.proto = false) {v : Ev Message} {rx : Rx} (syn : v ∈ c.own) (shows : rx ∈ rxs (proj (entries [v])))
    (is : rx.seg.isSyn = true ∧ rx.d.action = .process) (before : v ∉ tl₂.map Tagged.ev) :
    ∃ c₀, xs.getLast? = some c₀ ∧ ended c₀.proto = false ∧ (peerSyn c₀.proto).isSome = true ∧ c₀.proto <+: c.proto ∧
      ∀ since seq syn, .lowerDeferred since seq syn ∈ entries c₀.log → .lowerDeferred since seq syn ∈ entries c.log := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  have events := two.reads.2.2.2.2.2.1
  rw [List.map_append, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton] at events
  obtain ⟨a, taken, own⟩ : ∃ a, tl₁.map Tagged.ev = (front.map fun z => z.own).flatten ++ a ∧ c.own = a ++ tl₂.map Tagged.ev := by
    rcases List.append_eq_append_iff.mp events with ⟨a, -, late⟩ | ⟨a, taken, own⟩
    · exact (before (late ▸ List.mem_append_right _ syn)).elim
    · exact ⟨a, taken, own⟩
  have inside := (List.mem_append.mp (own ▸ syn)).resolve_right before
  have now_ : current (front ++ [c]) tl₁.length = some (c, c.carried ++ a) := by
    rw [show tl₁.length = (tl₁.map Tagged.ev).length from (List.length_map _).symm, taken, List.length_append, current_in_last,
      own, List.take_left' rfl]
  have known : (peerSyn (proj (entries (c.carried ++ a)))).isSome = true := by
    obtain ⟨u, w, rfl⟩ := List.append_of_mem inside
    unfold peerSyn
    refine List.find?_isSome.mpr ⟨rx, ?_, by simp [is.1, is.2]⟩
    rw [List.append_cons, ← List.append_assoc, ← List.append_assoc, entries_append, entries_append, proj_append, proj_append]
    simp only [rxs, List.filterMap_append, List.mem_append] at shows ⊢
    exact .inl (.inr shows)
  obtain ⟨c₀, last₀, proto, ⟨rest, whole⟩, size⟩ := events_before one.reads two.reads two.stays one.cleanReopen one.cleanListen
    two.cleanListen last live now_ fun none_ => by simp [none_, peerSyn, rxs] at known
  have more : c.proto = c₀.proto ++ proj (entries rest) := by rw [proto, ← proj_append, ← entries_append, whole]; rfl
  obtain ⟨front₁, front₂, tail, log₀, log, ⟨none_, -⟩, -, -⟩ := log_before one.reads two.reads one.stays two.stays one.cleanReopen
    one.cleanListen two.cleanListen one.openFirst two.openFirst one.passiveFirst two.passiveFirst one.noPassiveIcmp
    two.noPassiveIcmp one.timer two.timer last₀ last size live now_
  refine ⟨c₀, last₀, TcpLayerTopTimersTickReads.ended_of_ended_append_false (more ▸ live), proto ▸ known, ⟨_, more.symm⟩,
    fun since seq syn put => ?_⟩
  rw [log₀, entries_append] at put
  rw [← whole, log, entries_append, entries_append]
  exact List.mem_append_left _ (List.mem_append_right _ ((List.mem_append.mp put).resolve_left fun here => nomatch none_.no_timer _ here))

theorem no_syn_while_open (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂) {now : Nat}
    (times : ∀ e ∈ entries (tl₂.map Tagged.ev), (∀ tx more, e ≠ .sent tx more) → e.time = now)
    (quiet : ourSyns (proj (entries (tl₂.map Tagged.ev))) = [])
    (single : (rxs (proj (entries (tl₂.map Tagged.ev)))).length ≤ 1) {c₀ c : Inc Message}
    (last₀ : xs.getLast? = some c₀) (live₀ : ended c₀.proto = false) (known : (peerSyn c₀.proto).isSome = true)
    (last : ys.getLast? = some c)
    (begun : c.start.isReopened = false → (entries c.log).any Entry.openCall = true)
    (waits : ourSyns c.proto = [] → ourSyns c₀.proto = [] ∧ ∀ o, deferredRtoOrigin c₀.agreed (entries c₀.log) = some o →
      ∃ o', deferredRtoOrigin c.agreed (entries c.log) = some o' ∧ o'.time = o.time) :
    ∀ x ∈ rxs (proj (entries (tl₂.map Tagged.ev))), x.d.action = .process → x.seg.header.flags.ack = true := by
  intro x inside process
  have at₀ : xs[xs.length - 1]? = some c₀ := by rwa [← List.getLast?_eq_getElem?]
  have proto₀ : c₀.proto = pevs c₀ := by
    rw [proto_eq_carried_append_pevs, carried_quiet one.reads one.stays one.cleanListen at₀, List.nil_append]
  obtain ⟨y, p, ext, mine, later, atY, -, rel, whole, own, -, -, laterIs, told, events, -⟩ :=
    cut one.reads two.reads one.cleanReopen one.cleanListen last₀ fun none_ => by simp [proto₀, none_, peerSyn, rxs] at known
  have rest : ext ++ proj (entries later) = proj (entries (tl₂.map Tagged.ev)) := by
    have := congrArg (fun l => proj (entries l)) told
    simp only [entries_append, proj_append, events] at this
    rw [show proj (entries y.own) = pevs c₀ ++ ext from own, List.append_assoc] at this
    exact List.append_cancel_left this
  have from_ {e} (here : e ∈ ext) := rest ▸ List.mem_append_left (proj (entries later)) here
  rw [← rest, show ∀ a b, rxs (a ++ b) = rxs a ++ rxs b from fun _ _ => List.filterMap_append] at inside single
  rcases List.mem_append.mp inside with mine_ | next
  · -- The same connection has the SYN of its peer already.
    obtain ⟨_, _, _, trace⟩ := two.reads.2.2.2.2.2.2.2.2 y (List.mem_of_getElem? atY)
    obtain ⟨_, received, is⟩ := List.mem_filterMap.mp mine_
    obtain ⟨before, after, split⟩ := List.append_of_mem received
    cases ‹Event› <;> cases is
    rw [split, ← List.append_assoc] at whole
    have ok := trace.events_ok _ (whole ▸ mem_withPrefix_split _ _ _)
    exact TcpLayerPeerFirstSyn.ack_of_processed (peerSyn_isSome_mono _ _ (peerSyn_isSome_protoRel rel ▸ known)) ok.recv_ok process
  exfalso
  have atEnd : xs.length - 1 + 1 = xs.length := Nat.sub_add_cancel (List.length_pos_of_mem (List.mem_of_getElem? at₀))
  have more : xs.length < ys.length := Nat.lt_of_not_le fun small => by
    rw [laterIs, List.drop_eq_nil_of_le small] at next
    cases next
  have atC : ys[ys.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have ownC : c.own ∈ (ys.drop xs.length).map fun z => z.own := List.mem_map_of_mem (List.mem_of_getElem?
    (List.getElem?_drop.trans (by rw [show xs.length + (ys.length - 1 - xs.length) = ys.length - 1 by omega]; exact atC)))
  rw [← rest, ourSyns_append] at quiet
  have ⟨quietY, quietC⟩ := List.append_eq_nil_iff.mp quiet
  have unsent : ourSyns c.proto = [] := by
    rw [proto_eq_carried_append_pevs, carried_quiet two.reads two.stays two.cleanListen atC, List.nil_append]
    obtain ⟨u, v, parts⟩ := List.append_of_mem ownC
    rw [laterIs, parts, List.flatten_append, List.flatten_cons, entries_append, entries_append, proj_append, proj_append,
      ourSyns_append, ourSyns_append] at quietC
    exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp quietC).2).1
  obtain ⟨unsent₀, waits⟩ := waits unsent
  have unsentY : ourSyns y.proto = [] := by rw [whole, ourSyns_append, ← ourSyns_protoRel rel, unsent₀, quietY]; rfl
  have over := ended_of_lt_pred two.reads.2.1 atY (by omega)
  obtain ⟨ext, e, is⟩ := List.eq_nil_or_concat ext |>.resolve_left fun none_ => by
    rw [whole, none_, List.append_nil, ← ended_protoRel rel, live₀] at over
    cases over
  rw [List.concat_eq_append] at is
  subst is
  have last_ : y.proto = (p ++ ext) ++ [e] := by rw [whole, List.append_assoc]
  have atW : ys[xs.length - 1 + 1]? = some (ys[xs.length]) := by rw [atEnd]; exact List.getElem?_eq_getElem more
  have listens := (next_start two.reads two.stays atY atW).resolve_left (later_not_fresh two.reads two.openFirst two.passiveFirst
    last (begun_not_fresh two.reads two.openFirst two.passiveFirst begun) atW)
  rcases nextStart_listen_cases _ _ listens with ⟨q, z, is, -⟩ | ⟨q, t, is⟩ | ⟨q, t, is⟩ <;>
    obtain ⟨rfl, same⟩ := List.append_inj' (last_.symm.trans is) rfl <;> cases same
  · -- One segment gave it back to LISTEN, so no other one came.
    have := List.length_pos_of_mem next
    have : 0 < (rxs (ext ++ [.received z])).length := by simp [rxs, Event.rx?]
    rw [List.length_append] at single
    omega
  · -- R2 did.
    have ended_ : t = now := by
      obtain ⟨v, inside, shows⟩ := List.mem_filterMap.mp (from_ (e := .closed t .toListenTimeout) (by simp))
      cases v with
      | wire e => cases shows; exact times _ inside (by simp)
      | user _ call => cases call <;> cases shows
      | _ => cases shows
    have late {since seq syn} {l : List (Ev Message)} (part : ∀ v ∈ l, v ∈ tl₂.map Tagged.ev)
        (put : .entry (.lowerDeferred since seq syn) ∈ l) : since = now :=
      times (.lowerDeferred since seq syn) (TcpLayerReceiveGives.mem_entries.mpr ⟨_, part _ put, List.mem_singleton.mpr rfl⟩) (by simp)
    obtain ⟨since, seq, syn, put, long⟩ := long_put_off two atY last_ unsentY
    rcases List.append_eq_append_iff.mp told with ⟨m, short, -⟩ | ⟨m, ownY, parts⟩
    · have := congrArg (fun l => (proj (entries l)).length) short
      simp only [entries_append, proj_append, events, List.length_append] at this
      rw [show proj (entries y.own) = _ from own] at this
      simp only [List.length_append, List.length_singleton] at this
      omega
    have put := put_off_own two atY put
    rw [ownY] at put
    rcases List.mem_append.mp put with put | put
    · obtain ⟨front₁, front₂, tail, log₀, logY, -, ⟨none_, -⟩, -⟩ := log_before_at one.reads two.reads one.stays two.stays
        one.cleanReopen one.cleanListen two.cleanListen one.openFirst two.openFirst one.passiveFirst two.passiveFirst
        one.noPassiveIcmp two.noPassiveIcmp one.timer two.timer last₀ atEnd.symm atY (i := mine.length) (by
          have parts := two.reads.2.2.2.2.2.1
          rw [List.map_append, ← List.take_append_drop (xs.length - 1) ys, List.drop_eq_getElem_cons (by omega),
            (List.getElem?_eq_some_iff.mp atY).2, atEnd, List.map_append, List.flatten_append, List.map_cons,
            List.flatten_cons, ← laterIs, told, ← List.append_assoc] at parts
          rw [ownY, List.take_left' rfl]
          exact List.append_cancel_right parts)
      rw [ownY, List.take_left' rfl] at logY
      have put : .entry (.lowerDeferred since seq syn) ∈ front₂ ++ tail := logY ▸ List.mem_append_right _ put
      have put₀ : .lowerDeferred since seq syn ∈ entries c₀.log := by
        rw [log₀, entries_append]
        refine List.mem_append_right _ (TcpLayerReceiveGives.mem_entries.mpr ⟨_, (List.mem_append.mp put).resolve_left fun here => ?_,
          List.mem_singleton.mpr rfl⟩)
        cases none_.no_timer _ (TcpLayerReceiveGives.mem_entries.mpr ⟨_, here, List.mem_singleton.mpr rfl⟩)
      obtain ⟨_, _, _, trace₀⟩ := one.reads.2.2.2.2.2.2.2.2 c₀ (List.mem_of_getLast? last₀)
      obtain ⟨o, origin₀, early⟩ := origin_of_put_off (SendStream.iss_none_of_ourSyns_nil _ unsent₀) trace₀.2.1 live₀ put₀
      obtain ⟨o', origin, same⟩ := waits o origin₀
      have := late (fun v here => ?_) (put_off_own two atC (origin_logged (SendStream.iss_none_of_ourSyns_nil _ unsent) origin))
      · omega
      · rw [parts, laterIs]
        exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, ownC, here⟩)
    · have := late (fun v here => parts ▸ List.mem_append_left _ here) put
      omega
  · -- An ICMP error did.
    rw [last_, ourSyns_append] at unsentY
    exact two.quoted y (List.mem_of_getElem? atY) _ t last_ (List.append_eq_nil_iff.mp unsentY).1

end TcpLayerLate
