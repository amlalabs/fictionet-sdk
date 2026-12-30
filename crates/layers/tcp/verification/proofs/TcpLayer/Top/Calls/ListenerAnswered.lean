import TcpLayer.Top.Calls.ListenersNumbered
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Top.Calls.DialHolds
import TcpLayer.Top.Calls.EndRules

/-! # The SYN,ACK of a listener's connection

`SynsNumbered.answers`: a connection of a name that no active OPEN has took one SYN, and the SYN that it sent has the number that
`SynNumbered` says for that SYN, with the clock's microseconds when the host logged it. -/

open Machines Machines.Calls TcpLayerCookie TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerLate TcpLayerTopInv
open TcpLayerReceiveGives (logTo startAt)
open TcpLayerTopHandshakeHostLog (totalOwn)

set_option autoImplicit false

namespace TcpTop

variable {config : TcpHostConfig} {key : Std.Array U8 32#usize} {deviceMtu : U32} {micros : Nat → U64} {log : List (HostEv Msg)}
  {cs : Nat → List (Inc Msg)} {nm k : Nat} {c : Inc Msg} {tx : Tx} {more : SendMore}

/-- A name whose connection sent a segment and has no active OPEN on its log was never dialled. -/
private theorem not_dialled (rules : RecordRules log)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig log cs none)
    (at_ : (cs nm)[k]? = some c) (passive : ∀ t here b route, .user t (.openActive here b route) ∉ entries c.log)
    (inside : .entry (.sent tx more) ∈ c.own) : NotDialled log nm := fun x there pair dials => by
  have opened := mem_subLog_of_entry there
  have named := mem_names_of_conn_mem there
  obtain ⟨d, rest, split, whole, events⟩ := logs_split reads named
  cases k with
  | zero =>
    obtain rfl : d = c := by simpa [split] using at_
    obtain ⟨_, t, b, route, rfl⟩ := dials
    have first := TcpLayerTopJoin.open_of_first reads (rules.first nm) opened (by rw [split]; rfl : (cs nm)[0]? = some d)
    exact passive _ _ _ _ (TcpLayerReceiveGives.mem_entries.mpr ⟨_, whole ▸ List.mem_of_getElem? first, List.mem_singleton_self _⟩)
  | succ k =>
    obtain ⟨before, after, own⟩ := List.append_of_mem inside
    obtain ⟨front, back, parts⟩ := List.append_of_mem (List.mem_of_getElem? (l := rest) (by simpa [split] using at_))
    have place : ((subLog nm log).map Tagged.ev)[d.own.length + (totalOwn front + before.length)]? = some (.entry (.sent tx more)) := by
      rw [events, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, parts, List.map_append,
        List.flatten_append, totalOwn, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
        List.map_cons, List.flatten_cons, own]
      simp
    rw [List.getElem?_map] at place
    obtain ⟨y, there, is⟩ := Option.map_eq_some_iff.mp place
    have := segment_in_first reads rules dials opened split events there (.inl ⟨_, _, is⟩)
    omega

/-- **The SYN of a connection without an active OPEN has the number that `SynNumbered` says for the SYN `rx` that it took.** The log of
the connection shows no SYN of the peer where the host's record is `before`, and `rx` where it is `upTo`; so the record got `rx` between
the two, at `q`. -/
theorem SynsNumbered.answers (numbered : SynsNumbered config key none deviceMtu micros log) (rules : RecordRules log)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig log cs none) (named : nm ∈ names log)
    (at_ : (cs nm)[k]? = some c) (passive : ∀ t here b route, .user t (.openActive here b route) ∉ entries c.log) {seg : Segment}
    (syn : seg ∈ ourSyns c.proto) {before upTo : List (HostEv Msg)} (early : before <+: log) (late : upTo <+: log)
    (unknown : peerSyn (proj (logTo (cs nm) k c (subLog nm before).length)) = none) {rx : Rx}
    (known : peerSyn (proj (logTo (cs nm) k c (subLog nm upTo).length)) = some rx) :
    ∃ q x m, before.length ≤ q ∧ q < upTo.length ∧ log[q]? = some (.conn nm x) ∧ x.ev = .entry (.received rx m) ∧
      ∃ now : U64, now.val = rx.t ∧
        SynNumbered config key none deviceMtu log nm q rx c.pair (TcpEffect.isnTime now (micros q)).val seg.header.seq := by
  have record := reads.1 nm named
  have : NoCookieKey none := ⟨rfl⟩
  have member := List.mem_of_getElem? at_
  obtain ⟨_, _, _, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  have quiet := fun rx m carried => carried_lives reads named (rules.stays nm) at_ (e := .received rx m) carried
  obtain ⟨u, rx', m, q, tx, more, w, own, rfl, unheard, initial, process, later⟩ := syn_answers trace quiet passive
    (TcpLayerCookie.own_rebuilt_false_keyless (cookieKey := none) reads named member) syn
  have notDialled := not_dialled (tx := tx) (more := more) rules reads at_ passive (by rw [own]; simp)
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
  have split : cs nm = (cs nm).take k ++ c :: (cs nm).drop (k + 1) := by rw [← is, ← List.drop_eq_getElem_cons, List.take_append_drop]
  -- The two events on the log of the host.
  obtain ⟨i, x, xIs, ⟨atX, -⟩, countX⟩ := place_in_log record.ownEvents split (j := u.length) (e := .entry (.received rx' m))
    (by rw [own]; simp)
  obtain ⟨j, y, yIs, yLog, countY⟩ := place_in_log record.ownEvents split (j := u.length + 1 + q.length) (e := .entry (.sent tx more))
    (by rw [own, List.getElem?_append_right (by omega)]; simp [Nat.add_assoc, Nat.add_comm 1])
  have lt : i < j := by
    by_contra late
    have := count_mono nm log (Nat.le_of_not_lt late)
    omega
  obtain ⟨insideY, isY⟩ := List.getElem?_eq_some_iff.mp yLog.1
  have before_ : log = log.take j ++ .conn nm y :: log.drop (j + 1) := by rw [← isY, List.getElem_cons_drop, List.take_append_drop]
  obtain ⟨pair, ends, front, z, after, rx₀, splitJ, taken, last, now, time, number⟩ := numbered nm _ y _ tx more before_ yIs
    (List.mem_filter.mp syn).2 notDialled
  obtain rfl := Option.some.inj (ends.symm.trans ((yLog.tag reads (by rwa [List.length_take_of_le inside.le])).2.1 (by rw [yIs]; rfl)))
  have atI : (front ++ .conn nm z :: after)[i]? = some (.conn nm x) := by rw [← splitJ, List.getElem?_take_of_lt lt, atX]
  -- The last SYN front ours is the one that the connection took.
  obtain less | same | later_ := Nat.lt_trichotomy front.length i
  · rw [List.getElem?_append_right less.le, List.getElem?_cons, ite_eq_right (by omega)] at atI
    exact (last x (List.mem_of_getElem? atI) rx' ⟨⟨m, xIs⟩, initial, process⟩).elim
  · subst same
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at atI
    cases atI
    obtain ⟨⟨_, zIs⟩, -⟩ := taken
    cases xIs.symm.trans zIs
    have start : startAt (cs nm) k = totalOwn ((cs nm).take k) := congrArg List.length List.flatMap_def
    have shown := syn_shown (zs := cs nm) (k := k)
      (fun e there => trace.1 e (TcpLayerTopJoin.entries_append _ _ ▸ List.mem_append_left _ there)) quiet own unheard initial process
    rw [shown, start] at unknown known
    obtain ⟨past, same⟩ := Option.ite_none_right_eq_some.mp known
    cases same
    have fresh := fun reached => Option.some_ne_none _ ((ite_eq_left reached).symm.trans unknown)
    refine ⟨_, x, m, ?_, ?_, atX, xIs, now, time, number.grows (List.take_prefix _ _)⟩
    · by_contra lt
      have := count_mono nm log (Nat.succ_le_of_lt (Nat.lt_of_not_le lt))
      rw [count_succ atX, countX, ← List.prefix_iff_eq_take.mp early] at this
      exact fresh this
    · by_contra lt
      have := count_mono nm log (Nat.le_of_not_lt lt)
      rw [countX, ← List.prefix_iff_eq_take.mp late] at this
      exact Nat.not_lt.mpr this past
  · exfalso
    have within : front.length < j := by
      have := congrArg List.length splitJ
      rw [List.length_take, List.length_append, List.length_cons] at this
      omega
    have atZ : log[front.length]? = some (.conn nm z) := by rw [← List.getElem?_take_of_lt within, splitJ]; simp
    have least := count_mono nm log (Nat.succ_le_of_lt later_)
    have most := count_mono nm log (Nat.succ_le_of_lt within)
    rw [count_succ atX] at least
    rw [count_succ atZ] at most
    obtain ⟨n, count⟩ := Nat.exists_eq_add_of_le (show (subLog nm (log.take i)).length + 1 ≤ _ from least)
    have event : ((cs nm).map fun z => z.own).flatten[(subLog nm (log.take front.length)).length]? = some z.ev := by
      rw [← record.ownEvents, List.getElem?_map, in_record atZ]; rfl
    rw [split, List.map_append, List.flatten_append, List.getElem?_append_right (by omega), List.map_cons, List.flatten_cons, own,
      List.append_assoc, List.getElem?_append_right (by omega), List.cons_append, List.getElem?_cons, ite_eq_right (by omega),
      List.append_assoc, List.getElem?_append_left (by omega)] at event
    obtain ⟨⟨m', zIs⟩, initial', process'⟩ := taken
    exact nomatch initial'.symm.trans (later _ (List.mem_append_left _ (List.mem_of_getElem? event)) rx₀ m' zIs process')

#print axioms SynsNumbered.answers

end TcpTop
