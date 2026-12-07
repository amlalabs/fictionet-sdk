import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Shared.HostReadsSnocReincarnate

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast total total_cons names_append subLog_append
  subLog_take_length_le mem_subLog subLog_of_mem incAt_append key current_cons_ne current_last
  stateOf_congr evOk_congr)
open TcpLayerTopTimersTickShared (nextStart_toListenTimeout_reopened
  nextStart_toListenTimeout_listen)
open TcpLayerTopTimersTickReads

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickReturnReads

section Step

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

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
    (hchoice : nextStart (endIncWith c E last).toConn = .listen → c_new.start = .listen)
    (entryOk : ∀ j x, ((E ++ [last]).map (tickTag p))[j]? = some x →
      EvOk (csEnd cs nm pre (endIncWith c E last) [c_new])
        (L ++ (((E ++ [last]).map (tickTag p)).take j).map (HostEv.conn nm))
        (.conn nm x) (cfgOf secret).dropListenSynFin)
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
    entryTag entryNoOpen ?_ hpair_new hown_new hnot_end_new hfol hchoice entryOk htcb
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
    hfol ?_ ?_ htcb hokEnd hok_new hre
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
    rcases next with h | ⟨_, h⟩
    · exact h
    · exact absurd h hnew_fresh
  · intro j x atTag
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atTag)
    exact evOk_tickTag (quiet e he) nm _ _

theorem hostReads_append_reincarnate_quiet {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} {p : Pair AddressesRoutes.Address} (hp : p = c.pair)
    (E : List (Entry Msg)) (last : Entry Msg)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hEt : ∀ e ∈ E ++ [last], e.time = t)
    (hEq : ∀ e ∈ E ++ [last], QuietEntry e)
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn) (endIncWith c E last).toConn c_new.toConn)
    (hchoice : nextStart (endIncWith c E last).toConn = .listen → c_new.start = .listen)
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
  refine hostReads_append_reincarnate_entries hR hnm hcs rfl E last ht
    hEt (fun e he => tagOk_tickTag (hEq e he))
    (fun e he => openCall_tickTag (hEq e he)) ?_ hpair_new hown_new hnot_end_new
    hfol hchoice ?_ htcb hokEnd hok_new hre
  · intro e he
    exact nonTxRx_of_quiet hokEnd hEq e (List.mem_append_left _ he)
  · intro j x atTag
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atTag)
    exact evOk_tickTag (hEq e he) nm _ _

end Step

#print axioms hostReads_append_reincarnate

end TcpLayerTopTimersTickReturnReads
