import RfcFormTcpEndedReadings
import RfcFormTcpHeldEveryReading

/-! # A hard ICMP error puts no closed connection back in LISTEN

`quoted_of_hardIcmp`: where one ends a log toward LISTEN, the user has not called CLOSE before (`HardIcmpCloseOk`; RFC
9293 3.10.4: in SYN-RECEIVED the FIN is queued, so the user has let the connection go). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerHandshakeStays

variable {M : Type}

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

/-- The error quotes a segment in flight, and the user has not called CLOSE. -/
theorem quoted_of_hardIcmp {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log) {z : Inc M}
    (inside : z ∈ cs nm) {q : List Event} {t : Nat} (last : z.proto = q ++ [.closed t (.hardIcmp true)])
    (clean : AllListenStartClean (cs nm)) :
    (∃ e : IcmpError M, e.seqInFlight z.agreed q = true) ∧ closeRequestedIn q = false := by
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
  obtain rfl := wire_closed (evs v (by rw [split]; simp)) shows
  have rule := reads.2.1 i _ atI
  simp only [EvOk, is] at rule
  obtain ⟨_, e, c, evs', -, -, now, -, -, -, -, flight, passive, -⟩ := rule
  rw [len, current_at atZ _ (by rw [split]; simp)] at now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj now)
  rw [split, List.take_left, entries_append, proj_append, events, before] at flight passive
  exact ⟨⟨e, flight⟩, by simpa using ((Bool.and_eq_true _ _).mp passive).2⟩

end TcpLayerHandshakeStays
