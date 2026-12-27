import TcpLayer.Lemmas.Handshake.Listen.SynTrace.HostReadsSnocListenSyn

/-!
# A record's log in LISTEN opened by several events: the earlier readings

A record `nm` in LISTEN (its last log `inc` has no protocol event and only
entries its LISTEN clauses allow) takes several events at once and its last
log becomes `opened inc p a evs`: read at the pair `p` and agreement `a` of
the connection it opens, with the events `evs` appended (a cookie open, RFC
4987 §3.6: the rebuilt <SYN>, the rebuilt <SYN,ACK>, the <ACK> and its
reactions).

Every reading of the host's log before the events is the same with the new
log: the record held there is the one in LISTEN or an earlier one, and a log
with no protocol event reads alike at any pair and agreement.

* `current_opened_left`, `current_opened_right`: the record's log after its
  first `k` own events.
* `stateOf_opened`, `recordAt_opened_pre`, `tsForNewAt_opened_pre`,
  `hardIcmp_opened_pre`, `kept_opened_pre`, `donor_opened_pre`: the
  readings of every prefix of the log before the events.
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeHostLog (totalOwn totalOwn_append totalOwn_cons totalOwn_nil
  current_append_left current_append_right subLog_length_take_le)
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk listen_proto_take_nil
  openedActively_false_of_listenClean entry_before_last_listen entries_append_ev)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieHost

variable {M : Type}

/-- The last log `inc` of a record in LISTEN, read at the pair `p` and
agreement `a` of the connection it opens, with the events `evs` appended. -/
def opened (inc : Inc M) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (evs : List (Ev M)) : Inc M :=
  { inc with pair := p, agreed := a, own := inc.own ++ evs }

@[simp] theorem opened_pair (inc : Inc M) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (evs : List (Ev M)) : (opened inc p a evs).pair = p := rfl

@[simp] theorem opened_agreed (inc : Inc M) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (evs : List (Ev M)) : (opened inc p a evs).agreed = a := rfl

@[simp] theorem opened_start (inc : Inc M) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (evs : List (Ev M)) : (opened inc p a evs).start = inc.start := rfl

@[simp] theorem opened_carried (inc : Inc M) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (evs : List (Ev M)) : (opened inc p a evs).carried = inc.carried := rfl

@[simp] theorem opened_own (inc : Inc M) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (evs : List (Ev M)) : (opened inc p a evs).own = inc.own ++ evs := rfl

theorem opened_log (inc : Inc M) (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed)
    (evs : List (Ev M)) : (opened inc p a evs).log = inc.log ++ evs := by
  show inc.carried ++ (inc.own ++ evs) = (inc.carried ++ inc.own) ++ evs
  rw [List.append_assoc]

/-! ## The record's log after its first `k` own events -/

theorem current_opened_left (init : List (Inc M)) (inc : Inc M)
    (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed) (evs : List (Ev M)) {k : Nat}
    (hk : k < totalOwn init) :
    current (init ++ [opened inc p a evs]) k = current (init ++ [inc]) k := by
  rw [current_append_left _ _ hk, current_append_left _ _ hk]

theorem current_opened_right (init : List (Inc M)) (inc : Inc M)
    (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed) (evs : List (Ev M)) {k : Nat}
    (hge : totalOwn init ≤ k) (hle : k ≤ totalOwn (init ++ [inc])) :
    current (init ++ [opened inc p a evs]) k =
        some (opened inc p a evs, inc.carried ++ inc.own.take (k - totalOwn init)) ∧
      current (init ++ [inc]) k = some (inc, inc.carried ++ inc.own.take (k - totalOwn init)) := by
  have hkle : k - totalOwn init ≤ inc.own.length := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hle; omega
  rw [current_append_right _ _ (by simp) hge, current_append_right _ _ (by simp) hge]
  simp [current, opened, List.take_append_of_le_length hkle]

/-- The record's log in LISTEN read after any of its own events: the same
`stateOf` at any pair and agreement, and with events appended. -/
theorem stateOf_opened {bound : conn.Bound} (init : List (Inc M)) (inc : Inc M)
    (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed) (evs : List (Ev M))
    (hproto : inc.proto = []) (hent : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [opened inc p a evs]) k aw = stateOf (init ++ [inc]) k aw := by
  by_cases hlt : k < totalOwn init
  · unfold stateOf
    rw [current_opened_left init inc p a evs hlt]
  · obtain ⟨h1, h2⟩ := current_opened_right init inc p a evs (by omega) hk
    unfold stateOf
    rw [h1, h2]
    have hp0 := listen_proto_take_nil inc hproto (k - totalOwn init)
    have hno_act : activeOpen (inc.carried ++ inc.own.take (k - totalOwn init)) = false := by
      apply openedActively_false_of_listenClean (bound := bound)
      intro e he
      apply hent e
      have hsub : entries (inc.carried ++ inc.own.take (k - totalOwn init)) ⊆ entries inc.log := by
        intro x hx
        unfold Conn.log
        rw [entries_append_ev, List.mem_append] at hx ⊢
        rcases hx with h1 | h2
        · exact Or.inl h1
        · right
          have hsp : inc.own = inc.own.take (k - totalOwn init) ++ inc.own.drop (k - totalOwn init) :=
            (List.take_append_drop _ _).symm
          rw [hsp, entries_append_ev]; exact List.mem_append_left _ h2
      exact hsub he
    simp only [hp0]
    simp [ended, phase, withPrefix, withPrefixAux, established, peerSyn, ourSyns, ourFinSeq, rxs, txs,
      hno_act]

/-! ## The readings of every prefix of the log before the events -/

section Prefix

variable {log : List (HostEv M)} {cs cs' : Nat → List (Inc M)} {nm : Nat}
  {init : List (Inc M)} {inc : Inc M} {p : Lookup.Pair AddressesRoutes.Address} {a : Agreed}
  {evs : List (Ev M)}

theorem le_total_pre (htot : (subLog nm log).length = totalOwn (init ++ [inc])) (k : Nat) :
    (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
  rw [← htot]; exact subLog_length_take_le nm log k

theorem recordAt_opened_pre {bound : conn.Bound}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a evs])
    (hother : ∀ n, n ≠ nm → cs' n = cs n)
    (hproto : inc.proto = []) (hent : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (htot : (subLog nm log).length = totalOwn (init ++ [inc])) (k n : Nat) :
    recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
  unfold recordAt
  by_cases hn : n = nm
  · subst n
    rw [hcs', hcs]
    exact stateOf_opened init inc p a evs hproto hent (le_total_pre htot k) _
  · rw [hother n hn]

theorem tsForNewAt_opened_pre
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a evs])
    (hother : ∀ n, n ≠ nm → cs' n = cs n)
    (htot : (subLog nm log).length = totalOwn (init ++ [inc])) (k n : Nat) :
    tsForNewAt cs' (log.take k) n = tsForNewAt cs (log.take k) n := by
  unfold tsForNewAt
  by_cases hn : n = nm
  · subst n
    rw [hcs', hcs]
    by_cases early : (subLog nm (log.take k)).length < totalOwn init
    · rw [current_opened_left init inc p a evs early]
    · obtain ⟨h1, h2⟩ := current_opened_right init inc p a evs (by omega) (le_total_pre htot k)
      rw [h1, h2]
      rfl
  · rw [hother n hn]

theorem hardIcmp_opened_pre
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a evs])
    (hother : ∀ n, n ≠ nm → cs' n = cs n) (hproto : inc.proto = [])
    (htot : (subLog nm log).length = totalOwn (init ++ [inc])) (k n t : Nat) (passive : Bool)
    (old : HardIcmpCloseOk cs (log.take k) n t passive) :
    HardIcmpCloseOk cs' (log.take k) n t passive := by
  obtain ⟨tag, error, c, es, last, tagEq, readCurrent, tcp, quote, hard, code, inflight, opened', close⟩ := old
  refine ⟨tag, error, c, es, last, tagEq, ?_, tcp, quote, hard, code, inflight, opened', close⟩
  by_cases hn : n = nm
  · subst n
    rw [hcs']
    rw [hcs] at readCurrent
    by_cases early : (subLog nm (log.take k)).length < totalOwn init
    · rw [current_opened_left init inc p a evs early]
      exact readCurrent
    · obtain ⟨-, h2⟩ := current_opened_right init inc p a evs (by omega) (le_total_pre htot k)
      rw [h2] at readCurrent
      simp only [Option.some.injEq, Prod.mk.injEq] at readCurrent
      obtain ⟨rfl, rfl⟩ := readCurrent
      rw [listen_proto_take_nil _ hproto] at inflight
      simp [IcmpError.seqInFlight, sndState, withPrefix, withPrefixAux, SndState.init] at inflight
  · rw [hother n hn]; exact readCurrent

theorem keptAt_opened_pre
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a evs])
    (hother : ∀ n, n ≠ nm → cs' n = cs n) (hproto : inc.proto = [])
    (htot : (subLog nm log).length = totalOwn (init ++ [inc])) (k n : Nat) :
    keptAt cs' (log.take k) n = keptAt cs (log.take k) n := by
  unfold keptAt
  by_cases hn : n = nm
  · subst n
    rw [hcs', hcs]
    by_cases early : (subLog nm (log.take k)).length < totalOwn init
    · rw [current_opened_left init inc p a evs early]
    · obtain ⟨h1, h2⟩ := current_opened_right init inc p a evs (by omega) (le_total_pre htot k)
      rw [h1, h2]
      have hp0 := listen_proto_take_nil inc hproto ((subLog nm (log.take k)).length - totalOwn init)
      have e : ∀ b : Agreed, phase b (proj (entries (inc.carried ++
          inc.own.take ((subLog nm (log.take k)).length - totalOwn init)))) = .start := by
        intro b; rw [hp0]; rfl
      cases awaitsAt nm (log.take k) <;> simp [e]
  · rw [hother n hn]

theorem kept_opened_pre
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a evs])
    (hother : ∀ n, n ≠ nm → cs' n = cs n) (hproto : inc.proto = [])
    (htot : (subLog nm log).length = totalOwn (init ++ [inc])) (k : Nat) :
    kept cs' (log.take k) = kept cs (log.take k) := by
  unfold kept
  apply List.flatMap_congr
  intro n _
  exact keptAt_opened_pre hcs hcs' hother hproto htot k n

/-- A hand-off close of the record was in an earlier log than the one in
LISTEN: the log read there is the same. -/
theorem donor_opened_pre {bound : conn.Bound}
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a evs])
    (hother : ∀ n, n ≠ nm → cs' n = cs n)
    (hflat : (subLog nm log).map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten)
    (hent : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (i n : Nat) (tag : Tagged M) (t : Nat) (atTag : log[i]? = some (.conn n tag))
    (closes : tag.ev = .entry (.wire (.closed t .handOff))) :
    (current (cs' n) (subLog n (log.take i)).length).map
        (fun q => (q.1.pair, q.1.agreed, entries q.2)) =
      (current (cs n) (subLog n (log.take i)).length).map
        (fun q => (q.1.pair, q.1.agreed, entries q.2)) := by
  by_cases same : n = nm
  · subst n
    have before := entry_before_last_listen hflat hent atTag closes id
    rw [hcs', hcs, current_opened_left init inc p a evs before]
  · rw [hother n same]

end Prefix

end TcpLayerCookieHost
