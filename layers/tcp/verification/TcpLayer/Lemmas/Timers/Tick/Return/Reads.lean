import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
/-! # Phase 4 (`TcpLayerTopTimersTickReturnReads`): an R2 return to LISTEN or TIME-WAIT is read

A passive (or TIME-WAIT reopened) SYN-RECEIVED row whose R2 timer runs out logs, for its record,
the quiet entries `E` of the tick (the R1 negative advice and report, the expiry) and then the
deletion `.wire (.closed t .toListenTimeout)`. The record's last log `c` ends with all of them
(`endInc c E t`), and the record starts its next log: `c_new`, in LISTEN or the resumed
TIME-WAIT (`hostReads_append_reincarnate`).

The one-event step `TcpLayerTopTimersTickShared.hostReads_snoc_reincarnate` cannot be applied
after the quiet entries: the log with the expiry at R2 and no deletion after it owes the deletion,
so it is not a correct log of the record on its own. This module appends all the events at once,
as `TcpLayerTopTimersTickReads.hostReads_append_entries` does for a tick that ends no log.

* `endInc c E t`: `c` extended by the entries of `E` and the deletion.
* `csEnd cs nm pre d next`: the record's logs `pre ++ d :: next`, every other record's as in `cs`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast total total_cons names_append subLog_append
  subLog_take_length_le mem_subLog subLog_of_mem incAt_append key current_cons_ne current_last
  stateOf_congr evOk_congr)
open TcpLayerTopTimersTickShared (csReincarnate current_key_reincarnate current_reincarnate_new
  incAt_pair_reincarnate incAt_reincarnate_new linked_append_reincarnate
  pairsLinked_append_reincarnate hostPrefixAt_snoc_self awaitsOverlap_comm stateOf_listening_eq
  mem_names_of_listening nextStart_toListenTimeout_reopened nextStart_toListenTimeout_listen)
open TcpLayerTopTimersTickReads

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickReturnReads

/-- The deletion an R2 return logs. -/
abbrev closedTL (t : Nat) : Entry Msg := .wire (.closed t .toListenTimeout)

/-- The record's last log extended by the whole closing response. -/
def endIncWith (c : Inc Msg) (E : List (Entry Msg)) (last : Entry Msg) : Inc Msg :=
  extendMany c ((E ++ [last]).map Ev.entry)

/-- The record's last log `c` ended by the quiet entries `E` and the deletion at `t`. -/
def endInc (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) : Inc Msg :=
  extendMany c ((E ++ [closedTL t]).map Ev.entry)

/-- The record `nm`'s logs `pre ++ d :: next`; every other record's as in `cs`. -/
def csEnd (cs : Nat → List (Inc Msg)) (nm : Nat) (pre : List (Inc Msg)) (d : Inc Msg)
    (next : List (Inc Msg)) : Nat → List (Inc Msg) :=
  fun n => if n = nm then pre ++ d :: next else cs n

theorem endInc_eq (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    endInc c E t = extendLast (extendMany c (E.map Ev.entry)) (.entry (closedTL t)) := by
  simp [endInc, extendMany, extendLast, List.append_assoc]

theorem endInc_own_length (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    (endInc c E t).own.length = c.own.length + E.length + 1 := by
  simp [endInc, extendMany]; omega

theorem endInc_start (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    (endInc c E t).start = c.start := rfl

theorem endInc_pair (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    (endInc c E t).pair = c.pair := rfl

/-- The tagged host events of the entries `E` and the deletion. -/
theorem endTags_ev (p : Pair AddressesRoutes.Address) (E : List (Entry Msg)) (t : Nat) :
    ((E ++ [closedTL t]).map (tickTag p)).map (·.ev) = (E ++ [closedTL t]).map Ev.entry :=
  tickTag_ev p _

theorem quiet_closedTL (t : Nat) : QuietEntry (closedTL t) := trivial

private theorem endIncWith_eq (c : Inc Msg) (E : List (Entry Msg)) (last : Entry Msg) :
    endIncWith c E last = extendLast (extendMany c (E.map Ev.entry)) (.entry last) := by
  simp [endIncWith, extendMany, extendLast, List.append_assoc]

private theorem endIncWith_own_length (c : Inc Msg) (E : List (Entry Msg)) (last : Entry Msg) :
    (endIncWith c E last).own.length = c.own.length + E.length + 1 := by
  simp [endIncWith, extendMany]; omega

/-- The record's key part way through the entries, at most all of `E`: what it is in the log
extended by the entries so far. -/
private theorem current_key_endIncWith_mid (pre : List (Inc Msg)) (c c_new : Inc Msg)
    (E : List (Entry Msg)) (last : Entry Msg) (j : Nat) (hj : j ≤ E.length) :
    (current (pre ++ [endIncWith c E last, c_new]) (total pre + c.own.length + j)).map key =
      (current (pre ++ [extendMany c ((E.take j).map Ev.entry)])
        (total pre + c.own.length + j)).map key := by
  rw [endIncWith_eq, current_key_reincarnate _ c_new _ pre _ (by rw [extendMany_own_length]; simp; omega)]
  have hsplit : E.map Ev.entry = (E.take j).map Ev.entry ++ (E.drop j).map Ev.entry := by
    rw [← List.map_append, List.take_append_drop]
  rw [hsplit, ← extendMany_append]
  apply current_key_extendMany
  rw [extendMany_own_length]; simp; omega

theorem current_key_endInc_mid (pre : List (Inc Msg)) (c c_new : Inc Msg)
    (E : List (Entry Msg)) (t j : Nat) (hj : j ≤ E.length) :
    (current (pre ++ [endInc c E t, c_new]) (total pre + c.own.length + j)).map key =
      (current (pre ++ [extendMany c ((E.take j).map Ev.entry)])
        (total pre + c.own.length + j)).map key :=
  current_key_endIncWith_mid pre c c_new E (closedTL t) j hj

private theorem current_key_endIncWith_old (pre : List (Inc Msg)) (c c_new : Inc Msg)
    (E : List (Entry Msg)) (last : Entry Msg) (k : Nat) (hk : k ≤ total pre + c.own.length) :
    (current (pre ++ [endIncWith c E last, c_new]) k).map key = (current (pre ++ [c]) k).map key := by
  rw [endIncWith_eq, current_key_reincarnate _ c_new _ pre _ (by rw [extendMany_own_length]; omega)]
  exact current_key_extendMany c _ pre k hk

/-- Ending the selected record does not change the records held before the
appended events. -/
theorem recordAt_endIncWith_before {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    {nm : Nat} {pre : List (Inc Msg)} {c next : Inc Msg}
    (hcs : cs nm = pre ++ [c])
    (position : (subLog nm L).length ≤ total pre + c.own.length)
    (E : List (Entry Msg)) (last : Entry Msg) (n : Nat) :
    recordAt (csEnd cs nm pre (endIncWith c E last) [next]) L n = recordAt cs L n := by
  unfold recordAt
  by_cases selected : n = nm
  · subst n
    rw [show csEnd cs nm pre (endIncWith c E last) [next] nm =
      pre ++ [endIncWith c E last, next] by simp [csEnd], hcs]
    exact stateOf_congr _ (current_key_endIncWith_old pre c next E last _ position)
  · rw [show csEnd cs nm pre (endIncWith c E last) [next] n = cs n by simp [csEnd, selected]]

theorem current_key_endInc_old (pre : List (Inc Msg)) (c c_new : Inc Msg)
    (E : List (Entry Msg)) (t k : Nat) (hk : k ≤ total pre + c.own.length) :
    (current (pre ++ [endInc c E t, c_new]) k).map key = (current (pre ++ [c]) k).map key :=
  current_key_endIncWith_old pre c c_new E (closedTL t) k hk

theorem current_endInc_new (pre : List (Inc Msg)) (c c_new : Inc Msg) (E : List (Entry Msg))
    (t : Nat) :
    current (pre ++ [endInc c E t, c_new]) (total pre + c.own.length + E.length + 1) =
      some (c_new, c_new.carried) := by
  have h := current_reincarnate_new (extendMany c (E.map Ev.entry)) c_new (.entry (closedTL t)) pre
  rw [extendMany_own_length, List.length_map] at h
  rw [endInc_eq, ← h]
  congr 1
  omega

private theorem incAt_pair_endIncWith (pre : List (Inc Msg)) (c c_new : Inc Msg) (E : List (Entry Msg))
    (last : Entry Msg) (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [endIncWith c E last, c_new]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [endIncWith_eq, incAt_pair_reincarnate pre _ c_new _ k (by rw [extendMany_own_length]; omega)]
  exact incAt_pair_extendMany pre c _ k hk

theorem incAt_pair_endInc (pre : List (Inc Msg)) (c c_new : Inc Msg) (E : List (Entry Msg))
    (t k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [endInc c E t, c_new]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair :=
  incAt_pair_endIncWith pre c c_new E (closedTL t) k hk

private theorem incAt_endIncWith_new (pre : List (Inc Msg)) (c c_new : Inc Msg) (E : List (Entry Msg))
    (last : Entry Msg) (j : Nat) (hj : j < E.length + 1) :
    incAt (pre ++ [endIncWith c E last, c_new]) (total pre + c.own.length + j) = some (endIncWith c E last) := by
  rw [incAt_append]
  have h : ¬ total pre + c.own.length + j < total pre := by omega
  have h2 : total pre + c.own.length + j - total pre < (endIncWith c E last).own.length := by
    rw [endIncWith_own_length]; omega
  simp only [h, ↓reduceIte, incAt, h2]

theorem incAt_endInc_new (pre : List (Inc Msg)) (c c_new : Inc Msg) (E : List (Entry Msg))
    (t j : Nat) (hj : j < E.length + 1) :
    incAt (pre ++ [endInc c E t, c_new]) (total pre + c.own.length + j) = some (endInc c E t) :=
  incAt_endIncWith_new pre c c_new E (closedTL t) j hj

/-- The host log after the events of the record up to and including the `j`-th entry. -/
private theorem take_endTagsWith (p : Pair AddressesRoutes.Address) (E : List (Entry Msg)) (last : Entry Msg) (j : Nat)
    (hj : j ≤ E.length) :
    ((E ++ [last]).map (tickTag p)).take j = (E.take j).map (tickTag p) := by
  rw [List.map_append, List.take_append_of_le_length (by simp; omega), List.map_take]

theorem take_endTags (p : Pair AddressesRoutes.Address) (E : List (Entry Msg)) (t j : Nat)
    (hj : j ≤ E.length) :
    ((E ++ [closedTL t]).map (tickTag p)).take j = (E.take j).map (tickTag p) :=
  take_endTagsWith p E (closedTL t) j hj

section Step

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- **An R2 return, read.** Record `nm`'s logs are `pre ++ [c]`, `c` for the pair `p`. Its
events for the quiet entries `E` and the deletion `.wire (.closed t .toListenTimeout)`, all at a
time `t` no earlier than any event of `L`, end `c` (`endInc c E t`), and the record's next log
`c_new` (no own events yet, not ended, for `c`'s pair, in LISTEN or the resumed TIME-WAIT)
follows it. The host keeps reading the log, given that the ended and the next log meet the
connection's rules and the reopen rules (`hokEnd`, `hok_new`, `hre`), that the next log
returns to LISTEN only where no other record listens on an overlapping bound (`hunblocked`,
`hnew_listen`), and that the record then holds no TCB it did not hold before (`htcb`). -/
theorem hostReads_append_reincarnate_entries_of_mid_tcbs {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} {p : Pair AddressesRoutes.Address} (hp : p = c.pair)
    (E : List (Entry Msg)) (last : Entry Msg)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (entryTime : ∀ e ∈ E ++ [last], e.time = t)
    (entryTag : ∀ e ∈ E ++ [last], TagOk p (tickTag p e))
    (entryNoOpen : ∀ e ∈ E ++ [last], (tickTag p e).ev.openCall = none)
    (midTcbs : ∀ j, j ≤ E.length → ∀ q,
      q ∈ (stateOf (pre ++ [extendMany c ((E.take j).map Ev.entry)])
        (total pre + c.own.length + j) (awaitsAt nm L)).tcbs →
      q ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn) (endIncWith c E last).toConn c_new.toConn)
    (hchoice : nextStart (endIncWith c E last).toConn = .listen →
      let blocked := ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw
      (c_new.start = .fresh ↔ blocked) ∧ (c_new.start = .listen ↔ ¬ blocked))
    (entryOk : ∀ j x, ((E ++ [last]).map (tickTag p))[j]? = some x →
      EvOk (csEnd cs nm pre (endIncWith c E last) [c_new])
        (L ++ (((E ++ [last]).map (tickTag p)).take j).map (HostEv.conn nm))
        (.conn nm x))
    (hnew_listen : ∀ w ∈ (stateOf (pre ++ [endIncWith c E last, c_new])
        (total pre + c.own.length + E.length + 1) (awaitsAt nm L)).listening,
      ¬ otherListenerAt cs L nm w)
    (htcb : ∀ q, q ∈ (stateOf (pre ++ [endIncWith c E last, c_new])
        (total pre + c.own.length + E.length + 1) (awaitsAt nm L)).tcbs →
      q ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hokEnd : (endIncWith c E last).Ok cfgOf secret tolPpm cfg)
    (hok_new : c_new.Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [endIncWith c E last, c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ ((E ++ [last]).map (tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre (endIncWith c E last) [c_new]) := by
  subst hp
  set cE := endIncWith c E last with hcE
  set Ez : List (Entry Msg) := E ++ [last] with hEz
  set zs : List (Tagged Msg) := Ez.map (tickTag c.pair) with hzs
  set cs' := csEnd cs nm pre cE [c_new] with hcs'
  have hzs_len : zs.length = E.length + 1 := by simp [hzs, hEz]
  have hzt : ∀ x ∈ zs, x.ev.time = some t := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    simp [tickTag, Ev.time, entryTime e he]
  have hnopen : ∀ x ∈ zs, x.ev.isOpen = false := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact isOpen_eq_false_of_openCall (entryNoOpen e he)
  have hzev : zs.map (·.ev) = Ez.map Ev.entry := tickTag_ev c.pair Ez
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [cE, c_new] := by simp [hcs', csEnd]
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [hcs', csEnd, h]
  have hsub : ∀ n, subLog n (L ++ zs.map (HostEv.conn nm)) =
      subLog n L ++ (if nm = n then zs else []) := fun n => subLog_append_map_conn n nm L zs
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]
    simp [total]
  have hold_nm : recordAt cs L nm =
      stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L) := by
    unfold recordAt; rw [hcs, hlen]
  -- records at prefixes of `L` read the same
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply stateOf_congr
      apply current_key_endIncWith_old
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply current_key_endIncWith_old
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have htakeL : ∀ i, i ≤ L.length → (L ++ zs.map (HostEv.conn nm)).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ zs.map (HostEv.conn nm))[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ zs.map (HostEv.conn nm))[i]? = some e → ¬ i < L.length →
      ∃ x ∈ zs, e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega), List.getElem?_map] at he
    cases hxi : zs[i - L.length]? with
    | none => rw [hxi] at he; cases he
    | some x =>
      rw [hxi] at he
      simp only [Option.map_some, Option.some.injEq] at he
      exact ⟨x, List.mem_of_getElem? hxi, he.symm⟩
  have htakeNew : ∀ i, L.length ≤ i → (L ++ zs.map (HostEv.conn nm)).take i =
      L ++ (zs.take (i - L.length)).map (HostEv.conn nm) := by
    intro i hi
    rw [List.take_append, List.take_of_length_le hi]
    simp
  -- records part way through the new events
  have hrecNew : ∀ j n, n ≠ nm →
      recordAt cs' (L ++ (zs.take j).map (HostEv.conn nm)) n = recordAt cs L n := by
    intro j n hn
    unfold recordAt
    rw [hcs'ne n hn, subLog_append_map_conn,
      awaitsAt_append_noOpen n nm L _ (fun x hx => hnopen x (List.mem_of_mem_take hx))]
    have hne : ¬ nm = n := fun h => hn h.symm
    simp [hne]
  have hrecMid : ∀ j, j ≤ E.length →
      recordAt cs' (L ++ (zs.take j).map (HostEv.conn nm)) nm =
        stateOf (pre ++ [extendMany c ((E.take j).map Ev.entry)]) (total pre + c.own.length + j)
          (awaitsAt nm L) := by
    intro j hj
    unfold recordAt
    rw [hcs'nm, subLog_append_map_conn,
      awaitsAt_append_noOpen nm nm L _ (fun x hx => hnopen x (List.mem_of_mem_take hx))]
    simp only [↓reduceIte]
    rw [List.length_append, List.length_take, hlen, hzs_len]
    have hk : total pre + c.own.length + min j (E.length + 1) = total pre + c.own.length + j := by
      omega
    rw [hk]
    exact stateOf_congr _ (current_key_endIncWith_mid pre c c_new E last j hj)
  have hrecEnd : recordAt cs' (L ++ zs.map (HostEv.conn nm)) nm =
      stateOf (pre ++ [cE, c_new]) (total pre + c.own.length + E.length + 1) (awaitsAt nm L) := by
    unfold recordAt
    rw [hcs'nm, hsub, awaitsAt_append_noOpen nm nm L zs hnopen]
    simp only [↓reduceIte]
    rw [List.length_append,
      hlen, hzs_len]
    have hk : total pre + c.own.length + (E.length + 1) = total pre + c.own.length + E.length + 1 := by
      omega
    rw [hk]
  -- what the record holds part way through
  have hzs_take_mid : ∀ j, j ≤ E.length → zs.take j = (E.take j).map (tickTag c.pair) := by
    intro j hj
    rw [hzs, hEz]
    exact take_endTagsWith c.pair E last j hj
  have holdT : ∀ j n q, q ∈ (recordAt cs' (L ++ (zs.take j).map (HostEv.conn nm)) n).tcbs →
      q ∈ (recordAt cs L n).tcbs := by
    intro j n q hq
    by_cases hn : n = nm
    · subst hn
      rw [hold_nm]
      by_cases hjE : j ≤ E.length
      · rw [hrecMid j hjE] at hq
        exact midTcbs j hjE q hq
      · have htk : zs.take j = zs := List.take_of_length_le (by rw [hzs_len]; omega)
        rw [htk, hrecEnd] at hq
        exact htcb q hq
    · rw [hrecNew j n hn] at hq; exact hq
  have holdL : ∀ j, j ≤ E.length → ∀ n w,
      w ∈ (recordAt cs' (L ++ (zs.take j).map (HostEv.conn nm)) n).listening →
      w ∈ (recordAt cs L n).listening := by
    intro j hj n w hw
    by_cases hn : n = nm
    · subst hn
      rw [hrecMid j hj] at hw
      rw [hold_nm]
      refine listening_extendMany_sub pre c ((E.take j).map Ev.entry) (awaitsAt n L) ?_ w
        (by rwa [List.length_map, List.length_take, show min j E.length = j by omega])
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact isOpen_eq_false_of_openCall
        (entryNoOpen e' (List.mem_append_left _ (List.mem_of_mem_take he')))
    · rw [hrecNew j n hn] at hw; exact hw
  -- the other records' listeners after the quiet entries
  have hotherE (aw : Lookup.Awaits AddressesRoutes.Address) :
      otherListenerAt cs' (L ++ (zs.take E.length).map (HostEv.conn nm)) nm aw ↔
        otherListenerAt cs L nm aw := by
    constructor
    · rintro ⟨n', hn', hne', aw', hmem', hov⟩
      have hn'L : n' ∈ names L := by
        rcases mem_names_append_map_conn hn' with h | h
        · exact h
        · exact absurd h hne'
      exact ⟨n', hn'L, hne', aw', by rwa [hrecNew _ n' hne'] at hmem', hov⟩
    · rintro ⟨n', hn', hne', aw', hmem', hov⟩
      have named : n' ∈ names (L ++ (zs.take E.length).map (HostEv.conn nm)) := by
        rw [names_append]
        exact List.mem_append_left _ hn'
      exact ⟨n', named, hne', aw', by rwa [hrecNew _ n' hne'], hov⟩
  refine ⟨?_, ?_⟩
  · -- every record's events are read by its logs
    intro n hn
    by_cases hnn : n = nm
    · subst hnn
      rw [hsub, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨cE, [c_new], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [cE, c_new], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        simp only [List.map_cons, List.map_nil] at hR2 ⊢
        have hfol' : Follows (match (pre.map Inc.toConn).getLast? with
            | some z => some z | none => none) cE.toConn c_new.toConn := by
          rw [List.getLast?_map]
          cases hgl : pre.getLast?.map Inc.toConn <;> simpa [hgl] using hfol
        exact linked_append_reincarnate c.toConn cE.toConn c_new.toConn rfl rfl rfl none
          (pre.map Inc.toConn) hR2 hfol'
      · refine pairsLinked_append_reincarnate c cE c_new rfl rfl ?_ hpair_new pre hR3
        intro h0
        have := congrArg List.length h0
        rw [hcE, endIncWith_own_length] at this
        simp at this
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact absurd hdend (by rw [hnot_end_new]; decide)
      · rw [List.map_append, hR6, hzev]
        simp [hcE, endIncWith, extendMany, hown_new, hEz]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, pairwise_times_const Ev.time (t := t) (fun a ha => ?_), ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          exact hzt x hx
        · intro a ha b hb ta tb hta htb
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
          rw [hzt x hx] at htb
          cases htb
          exact ht _ (mem_subLog hy) ta hta
      · intro k y hk
        by_cases hkl : k < (subLog n L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_endIncWith pre c c_new E last k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [endIncWith c E last, c_new]) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hj : k - (subLog n L).length < zs.length := (List.getElem?_eq_some_iff.1 hk).1
          have hy : y ∈ zs := List.mem_of_getElem? hk
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
          refine ⟨cE, ?_, entryTag e he⟩
          have hk' : k = total pre + c.own.length + (k - (subLog n L).length) := by omega
          rw [hk']
          exact incAt_endIncWith_new pre c c_new E last _ (by rw [← hzs_len]; exact hj)
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact hokEnd
          · exact hok_new
    · have hnL : n ∈ names L := by
        rcases mem_names_append_map_conn hn with h | h
        · exact h
        · exact absurd h hnn
      rw [hsub, hcs'ne n hnn]
      have hne : ¬ nm = n := fun h => hnn h.symm
      simp only [hne, ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- `EvOk`
      intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i)
          (fun n => tsForNewAt_eq_of_current_key (hcurr i n)) (hcurr i) e]
        exact hev i e he
      · rw [htakeNew i (by omega)]
        rw [List.getElem?_append_right (by omega), List.getElem?_map] at he
        cases atTag : zs[i - L.length]? with
        | none => rw [atTag] at he; cases he
        | some x =>
          rw [atTag, Option.map_some, Option.some.injEq] at he
          subst e
          exact entryOk _ _ atTag
    · -- MUST-41
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · obtain ⟨x, hx, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        obtain ⟨e', he'', rfl⟩ := List.mem_map.1 hx
        have hc := entryNoOpen e' he''
        rw [hla] at hc
        simp [Ev.openCall] at hc
    · -- MUST-42
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n
        rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk
          subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩
          rw [ha, hp]
          exact hrest
      · obtain ⟨_, _, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ q hne hq₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hq₁ ⊢
        rw [hrecAt] at hq₁ ⊢
        exact huniq i n₁ n₂ q hne hq₁
      · rw [htakeNew i (by omega)] at hq₁ ⊢
        have hu := huniq L.length n₁ n₂ q hne
        rw [List.take_length] at hu
        intro hq₂
        exact hu (holdT _ n₁ q hq₁) (holdT _ n₂ q hq₂)
    · -- an active OPEN takes no other record's TCB
      intro i n y t0 l b r q he hcl hq n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)] at hq ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r q he hcl ?_ n' hn'
        rcases hq with hq | ⟨d, hd, hdq⟩
        · exact Or.inl hq
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd
            rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                rw [← subLog_append, List.take_append_drop]
              have hdrop : (L.drop i)[0]? = L[i]? := by simp
              rw [he] at hdrop
              have hne_d : subLog n (L.drop i) ≠ [] := by
                intro h0
                have := subLog_of_mem (List.mem_of_getElem? hdrop)
                rw [h0] at this; cases this
              have := List.length_pos_of_ne_nil hne_d
              rw [hsplit, List.length_append] at hlen
              omega
            have hmap := incAt_pair_endIncWith pre c c_new E last _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdq⟩
          · rw [hcs'ne n hn] at hd
            exact ⟨d, hd, hdq⟩
      · obtain ⟨x, hx, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨e', he'', rfl⟩ := List.mem_map.1 hx
        have hc := entryNoOpen e' he''
        rw [hcl] at hc
        simp [Ev.openCall] at hc
    · -- listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at haw₁ haw₂
        rw [hrecAt] at haw₁ haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · rw [htakeNew i (by omega)] at haw₁ haw₂
        have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
        rw [List.take_length] at hu
        by_cases hjE : i - L.length ≤ E.length
        · exact hu (holdL _ hjE n₁ aw₁ haw₁) (holdL _ hjE n₂ aw₂ haw₂)
        · -- all the events: the record's next log may listen
          have htk : zs.take (i - L.length) = zs := List.take_of_length_le (by rw [hzs_len]; omega)
          rw [htk] at haw₁ haw₂
          have hsame : ∀ n, n ≠ nm → recordAt cs' (L ++ zs.map (HostEv.conn nm)) n = recordAt cs L n := by
            intro n hn
            have h0 := hrecNew zs.length n hn
            rwa [List.take_length] at h0
          have hfree : ∀ n aw, n ≠ nm → aw ∈ (recordAt cs' (L ++ zs.map (HostEv.conn nm)) n).listening →
              ∀ w, ¬ otherListenerAt cs L nm w → awaitsOverlap aw w = false := by
            intro n aw hn haw w hnb
            rw [hsame n hn] at haw
            cases hov : awaitsOverlap aw w
            · rfl
            · exact absurd ⟨n, mem_names_of_listening haw, hn, aw, haw, hov⟩ hnb
          by_cases h₁ : n₁ = nm
          · rw [h₁, hrecEnd] at haw₁
            rw [awaitsOverlap_comm]
            exact hfree n₂ aw₂ (fun h => hne (h₁.trans h.symm)) haw₂ aw₁ (hnew_listen aw₁ haw₁)
          · by_cases h₂ : n₂ = nm
            · rw [h₂, hrecEnd] at haw₂
              exact hfree n₁ aw₁ h₁ haw₁ aw₂ (hnew_listen aw₂ haw₂)
            · rw [hsame n₁ h₁] at haw₁
              rw [hsame n₂ h₂] at haw₂
              exact hu haw₁ haw₂
    · -- `ToListenOk`
      intro n hn idx d hget hend hns
      have hnL : n ∈ names L := by
        rcases mem_names_append_map_conn hn with h | rfl
        · exact h
        · exact hnm
      have hrec_n := hrec n hnL
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ zs.map (HostEv.conn nm)) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ zs.map (HostEv.conn nm)) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L (zs.map (HostEv.conn nm)) k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrecAt m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrecAt m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [cE, c_new]).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega),
              List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
              (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs,
              List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun y => y.own).flatten.length ≤
                (pre.map fun y => y.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            have htot : (pre.map fun y => y.own).flatten.length = total pre := by simp [total]
            omega
          have h0 := htoListen n hnL idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [cE, c_new])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 =>
              rw [h2] at h0
              exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [cE, c_new])[idx + 1]? = some cE := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          by_cases hidx_eq : idx = pre.length
          · subst hidx_eq
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have hawE : awaitsAt n (L ++ (zs.take E.length).map (HostEv.conn n)) = awaitsAt n L :=
              awaitsAt_append_noOpen n n L _ (fun x hx => hnopen x (List.mem_of_mem_take hx))
            have blocked :
                (∃ aw, awaitsAt n (L ++ (zs.take E.length).map (HostEv.conn n)) = some aw ∧
                  otherListenerAt cs' (L ++ (zs.take E.length).map (HostEv.conn n)) n aw) ↔
                (∃ aw, awaitsAt n L = some aw ∧ otherListenerAt cs L n aw) := by
              rw [hawE]
              constructor <;> rintro ⟨aw, haw, hoth⟩
              · exact ⟨aw, haw, (hotherE aw).mp hoth⟩
              · exact ⟨aw, haw, (hotherE aw).mpr hoth⟩
            have choice := hchoice hns
            have htk2 : (pre ++ [cE, c_new]).take (pre.length + 1) = pre ++ [cE] := by
              rw [show pre ++ [cE, c_new] = (pre ++ [cE]) ++ [c_new] by simp,
                List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
            have hk : (pre ++ [cE]).foldl (fun acc y => acc + y.own.length) 0 =
                (subLog n (L ++ (zs.take E.length).map (HostEv.conn n))).length + 1 := by
              rw [foldl_own_length_eq, subLog_append_map_conn]
              simp only [↓reduceIte]
              rw [List.length_append,
                List.length_take, hlen, hzs_len]
              have h1 : ((pre ++ [cE]).map fun y => y.own).flatten.length =
                  total pre + cE.own.length := by
                simp [total]
              have h2 : cE.own.length = c.own.length + E.length + 1 := endIncWith_own_length c E last
              omega
            have hget2 : (pre ++ [cE, c_new])[pre.length + 1]? = some c_new := by simp
            have hzsplit : zs = zs.take E.length ++ [tickTag c.pair last] := by
              rw [hzs_take_mid E.length (le_refl _), List.take_length, hzs, hEz, List.map_append]
              rfl
            have hpref : hostPrefixAt n (L ++ zs.map (HostEv.conn n))
                ((subLog n (L ++ (zs.take E.length).map (HostEv.conn n))).length + 1) =
                L ++ (zs.take E.length).map (HostEv.conn n) := by
              have hsnoc : L ++ zs.map (HostEv.conn n) = (L ++ (zs.take E.length).map (HostEv.conn n)) ++
                  [HostEv.conn n (tickTag c.pair last)] := by
                conv_lhs => rw [hzsplit]
                simp
              rw [hsnoc]
              exact hostPrefixAt_snoc_self n _ _
            dsimp only
            rw [htk2, hk, hget2, hpref]
            exact ⟨choice.1.trans blocked.symm, choice.2.trans (not_congr blocked.symm)⟩
          · have hidx1 : idx = pre.length + 1 := by omega
            subst hidx1
            rw [List.getElem?_append_right (by omega)] at hget
            simp at hget
            subst hget
            rw [hnot_end_new] at hend; cases hend
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
            (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hnL idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · -- host-wide times
      rw [List.pairwise_append]
      refine ⟨htime, pairwise_times_const HostEv.time (t := t) (fun a ha => ?_), ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact hzt x hx
      · intro a ha b hb ta tb hta htb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
        have htb' : tb = t := by
          simp only [HostEv.time] at htb
          rw [hzt x hx] at htb; exact (Option.some.inj htb).symm
        subst htb'
        exact ht a ha ta hta

theorem hostReads_append_reincarnate_entries {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} {p : Pair AddressesRoutes.Address} (hp : p = c.pair)
    (E : List (Entry Msg)) (last : Entry Msg)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (entryTime : ∀ e ∈ E ++ [last], e.time = t)
    (entryTag : ∀ e ∈ E ++ [last], TagOk p (tickTag p e))
    (entryNoOpen : ∀ e ∈ E ++ [last], (tickTag p e).ev.openCall = none)
    (entryNoPacket : ∀ e ∈ E, ∀ ev, e.event? = some ev →
      (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn) (endIncWith c E last).toConn c_new.toConn)
    (hchoice : nextStart (endIncWith c E last).toConn = .listen →
      let blocked := ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw
      (c_new.start = .fresh ↔ blocked) ∧ (c_new.start = .listen ↔ ¬ blocked))
    (entryOk : ∀ j x, ((E ++ [last]).map (tickTag p))[j]? = some x →
      EvOk (csEnd cs nm pre (endIncWith c E last) [c_new])
        (L ++ (((E ++ [last]).map (tickTag p)).take j).map (HostEv.conn nm))
        (.conn nm x))
    (hnew_listen : ∀ w ∈ (stateOf (pre ++ [endIncWith c E last, c_new])
        (total pre + c.own.length + E.length + 1) (awaitsAt nm L)).listening,
      ¬ otherListenerAt cs L nm w)
    (htcb : ∀ q, q ∈ (stateOf (pre ++ [endIncWith c E last, c_new])
        (total pre + c.own.length + E.length + 1) (awaitsAt nm L)).tcbs →
      q ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hokEnd : (endIncWith c E last).Ok cfgOf secret tolPpm cfg)
    (hok_new : c_new.Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [endIncWith c E last, c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ ((E ++ [last]).map (tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre (endIncWith c E last) [c_new]) := by
  refine hostReads_append_reincarnate_entries_of_mid_tcbs hR hnm hcs hp E last ht entryTime
    entryTag entryNoOpen ?_ hpair_new hown_new hnot_end_new hfol hchoice entryOk hnew_listen htcb
    hokEnd hok_new hre
  intro j hj q hq
  refine tcbs_extendMany_sub pre c ((E.take j).map Ev.entry) (awaitsAt nm L) ?_ ?_ q
    (by rwa [List.length_map, List.length_take, Nat.min_eq_left hj])
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact isOpen_eq_false_of_openCall
      (entryNoOpen e' (List.mem_append_left _ (List.mem_of_mem_take he')))
  · intro ev hev
    obtain ⟨e, member, projected⟩ := mem_proj_entries_map hev
    exact entryNoPacket e (List.mem_of_mem_take member) ev projected

theorem hostReads_append_reincarnate {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} {p : Pair AddressesRoutes.Address} (hp : p = c.pair) (E : List (Entry Msg))
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hEt : ∀ e ∈ E, e.time = t)
    (hEq : ∀ e ∈ E, QuietEntry e)
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn) (endInc c E t).toConn c_new.toConn)
    (hnew_fresh : c_new.start ≠ .fresh)
    (hunblocked : c_new.start = .listen →
      ∀ aw, awaitsAt nm L = some aw → ¬ otherListenerAt cs L nm aw)
    (hnew_listen : ∀ w ∈ (stateOf (pre ++ [endInc c E t, c_new])
        (total pre + c.own.length + E.length + 1) (awaitsAt nm L)).listening,
      ¬ otherListenerAt cs L nm w)
    (htcb : ∀ q, q ∈ (stateOf (pre ++ [endInc c E t, c_new])
        (total pre + c.own.length + E.length + 1) (awaitsAt nm L)).tcbs →
      q ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hokEnd : (endInc c E t).Ok cfgOf secret tolPpm cfg)
    (hok_new : c_new.Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [endInc c E t, c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ ((E ++ [closedTL t]).map (tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre (endInc c E t) [c_new]) := by
  subst hp
  have quiet : ∀ e ∈ E ++ [closedTL t], QuietEntry e := by
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hEq e he
    · exact quiet_closedTL t
  have entryTime : ∀ e ∈ E ++ [closedTL t], e.time = t := by
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hEt e he
    · rfl
  refine hostReads_append_reincarnate_entries hR hnm hcs rfl E (closedTL t) ht
    entryTime (fun e he => tagOk_tickTag (quiet e he))
    (fun e he => openCall_tickTag (quiet e he)) ?_ hpair_new hown_new hnot_end_new
    hfol ?_ ?_ hnew_listen htcb hokEnd hok_new hre
  · intro e he
    exact nonTxRx_of_quiet hokEnd quiet e (List.mem_append_left _ he)
  · intro hns
    rw [endIncWith_eq] at hns
    have hnreop : c.start ≠ .reopened := by
      intro h
      rw [nextStart_toListenTimeout_reopened (c := extendMany c (E.map Ev.entry)) h] at hns
      cases hns
    have next := hfol.2.1
    rw [endInc_eq, nextStart_toListenTimeout_listen
      (c := extendMany c (E.map Ev.entry)) hnreop] at next
    have listen : c_new.start = .listen := by
      rcases next with h | ⟨_, h⟩
      · exact h
      · exact absurd h hnew_fresh
    have noConflict : ¬ ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw := by
      rintro ⟨aw, haw, other⟩
      exact hunblocked listen aw haw other
    exact ⟨⟨fun h => (hnew_fresh h).elim, fun h => absurd h noConflict⟩,
      ⟨fun _ => noConflict, fun _ => listen⟩⟩
  · intro j x atTag
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atTag)
    exact evOk_tickTag (quiet e he) nm _ _

end Step

#print axioms hostReads_append_reincarnate

end TcpLayerTopTimersTickReturnReads
