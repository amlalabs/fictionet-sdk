import RfcFormTcpEndedReadings
import RfcFormTcpHeldEveryReading

/-! # A hard ICMP error puts no closed connection back in LISTEN

Where one ends a log toward LISTEN, the record's last event is the error, for a segment in flight (`error_of_hardIcmp`), and the
user has not called CLOSE before (`unclosed_of_hardIcmp`; `HardIcmpCloseOk`; RFC 9293 3.10.4: in SYN-RECEIVED the FIN is queued, so
the user has let the connection go). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerHandshakeStays

variable {M : Type}

/-- The error ends a connection that is being opened: a hard one, but no "fragmentation needed" of IPv4, which tells of the path
(RFC 1191 6.4). -/
def Fatal (e : IcmpError M) : Prop := e.hard = true ∧ (e.ipv6 = true ∨ e.code ≠ 4)

/-- The event of a log that is its last protocol event. -/
private theorem split_last {q : List Event} {e : Event} (l : List (Ev M)) (is : proj (entries l) = q ++ [e]) :
    ∃ u v w, l = u ++ v :: w ∧ proj (entries u) = q ∧ proj (entries [v]) = [e] := by
  induction l using List.reverseRecOn with
  | nil => simp [entries, proj] at is
  | append_singleton l v ih =>
    rw [entries_append, proj_append] at is
    have one : proj (entries [v]) = [] ∨ ∃ e', proj (entries [v]) = [e'] := by
      cases v <;> simp only [entries, proj, List.filterMap_cons, List.filterMap_nil] <;> first | (split <;> simp) | simp
    rcases one with none_ | ⟨e', one⟩
    · rw [none_, List.append_nil] at is
      obtain ⟨u, v', w, rfl, rest⟩ := ih is
      exact ⟨u, v', w ++ [v], by simp, rest⟩
    · rw [one] at is
      obtain ⟨front, same⟩ := List.append_inj' is rfl
      exact ⟨l, v, [], rfl, front, one.trans same⟩

/-- Only the host logs the end of a connection. -/
private theorem wire_closed {net : Network} {v : Ev M} {t : Nat} {cause : CloseCause} (ok : v.Ok net)
    (shows : proj (entries [v]) = [.closed t cause]) : v = .entry (.wire (.closed t cause)) := by
  cases v with
  | entry e | rebuilt e =>
    cases e with
    | user _ call => cases call <;> cases shows
    | wire _ => cases shows; first | rfl | exact ok.elim
    | _ => cases shows
  | _ => cases shows

private theorem current_at : ∀ {zs : List (Inc M)} {k : Nat} {z : Inc M}, zs[k]? = some z → ∀ i, i < z.own.length →
    current zs (((zs.take k).map fun z => z.own).flatten.length + i) = some (z, z.carried ++ z.own.take i)
  | [z], 0, _, rfl, i, _ => by simp [current]
  | z :: w :: rest, 0, _, rfl, i, inside => by simp [current, inside]
  | z :: w :: rest, k + 1, _, at_, i, inside => by
    have later := current_at (zs := w :: rest) at_ i inside
    simp only [current, List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append]
    rw [ite_eq_right (by omega), ← later]
    congr 1
    omega

/-- An event of a connection stands in the log, and there the record is in that connection. -/
theorem event_at {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)} {nm : Nat} {s : Inc M → Nat → List (Option Bool)} {h : Inc M → Bool}
    (record : RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm) s h) {k : Nat} {z : Inc M}
    (atZ : (cs nm)[k]? = some z) {u w : List (Ev M)} {v : Ev M} (split : z.own = u ++ v :: w) :
    ∃ i x, log[i]? = some (.conn nm x) ∧ x.ev = v ∧
      (subLog nm (log.take i)).map Tagged.ev = (((cs nm).take k).map fun z => z.own).flatten ++ u ∧
      current (cs nm) (subLog nm (log.take i)).length = some (z, z.carried ++ u) := by
  have told : (subLog nm log).map Tagged.ev =
      (((cs nm).take k).map fun z => z.own).flatten ++ u ++
        v :: (w ++ (((cs nm).drop (k + 1)).map fun z => z.own).flatten) := by
    obtain ⟨size, is⟩ := List.getElem?_eq_some_iff.mp atZ
    rw [record.2.2.2.2.2.1]
    conv_lhs => rw [← List.take_append_drop k (cs nm), List.drop_eq_getElem_cons size, is]
    simp [split]
  obtain ⟨x, atX, is⟩ : ∃ x, (subLog nm log)[(((cs nm).take k).map fun z => z.own).flatten.length + u.length]? = some x ∧
      x.ev = v := by
    rw [← Option.map_eq_some_iff, ← List.getElem?_map, told]
    simp
  obtain ⟨i, atI, len⟩ := subLog_index atX
  refine ⟨i, x, atI, is, ?_, ?_⟩
  · obtain ⟨inside, there⟩ := List.getElem?_eq_some_iff.mp atI
    have parts : subLog nm log = subLog nm (log.take i) ++ x :: subLog nm (log.drop (i + 1)) := by
      conv_lhs => rw [← List.take_append_drop i log, List.drop_eq_getElem_cons inside, there, subLog_append]
      simp [subLog]
    rw [parts, List.map_append] at told
    exact (List.append_inj told (by simp [len])).1
  rw [len, current_at atZ _ (by rw [split]; simp), split, List.take_left]

section Host

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)} {nm k t : Nat} {z : Inc M}

/-- The error is the record's last event before, and quotes a segment in flight. The user has not called CLOSE. -/
theorem error_of_hardIcmp (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (atZ : (cs nm)[k]? = some z) {u w : List (Ev M)} (split : z.own = u ++ .entry (.wire (.closed t (.hardIcmp true))) :: w) :
    (∃ front e, (((cs nm).take k).map fun z => z.own).flatten ++ u = front ++ [.entry (.icmp t e)] ∧ Fatal e ∧
      e.seqInFlight z.agreed (proj (entries (z.carried ++ u))) = true) ∧
      closeRequestedIn (proj (entries (z.carried ++ u))) = false := by
  obtain ⟨i, x, atI, is, record, there⟩ := event_at (reads.1 nm named) atZ split
  have rule := reads.2.1 i _ atI
  simp only [EvOk, is] at rule
  obtain ⟨x', e, c, evs, last, is', now, -, -, hard, other, flight, passive, -⟩ := rule
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (there.symm.trans now))
  obtain ⟨front, before⟩ := List.getLast?_eq_some_iff.mp last
  exact ⟨⟨front.map Tagged.ev, e, by rw [← record, before]; simp [is'], ⟨hard, other⟩, flight⟩,
    by simpa using ((Bool.and_eq_true _ _).mp passive).2⟩

/-- The user has not called CLOSE. -/
theorem unclosed_of_hardIcmp (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (inside : z ∈ cs nm) {q : List Event} (last : z.proto = q ++ [.closed t (.hardIcmp true)])
    (clean : AllListenStartClean (cs nm)) : closeRequestedIn q = false := by
  have record := reads.1 nm named
  obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨net, -, evs, trace⟩ := record.2.2.2.2.2.2.2.2 z inside
  have whole := (proto_eq_carried_append_pevs z).symm.trans last
  -- The log took the error itself: what it carries over did not end.
  have mine : pevs z ≠ [] := fun none_ => by
    have going := (carried_first record atZ fun h => carried_proj_nil record clean atZ (.inr h)).2
    rw [none_, List.append_nil] at whole
    rw [whole] at going
    simp [ended, Progress.withPrefix_append] at going
  obtain ⟨front, e, own⟩ := List.eq_nil_or_concat (pevs z) |>.resolve_left mine
  rw [List.concat_eq_append] at own
  rw [own, ← List.append_assoc] at whole
  obtain ⟨before, is⟩ := List.append_inj' whole rfl
  obtain rfl := List.singleton_inj.mp is
  obtain ⟨u, v, w, split, events, shows⟩ := split_last z.own own
  obtain rfl := wire_closed (evs v (by rw [split]; simp)) shows
  have unclosed := (error_of_hardIcmp reads named atZ split).2
  rwa [entries_append, proj_append, events, before] at unclosed

end Host

end TcpLayerHandshakeStays
