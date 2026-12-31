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

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast total total_cons names_append subLog_append
  subLog_take_length_le mem_subLog subLog_of_mem incAt_append key current_cons_ne current_last
  stateOf_congr evOk_congr)
open TcpLayerTopTimersTickReads

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickReturnReads

section Step

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem hostReads_append_reincarnate_entries {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} {p : Pair AddressesRoutes.Address} (hp : p = c.pair)
    (E : List (Entry Msg)) (last : Entry Msg)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (entryTime : ∀ e ∈ E ++ [last], e.time = t)
    (entryTag : ∀ e ∈ E ++ [last], TagOk p (tickTag p e))
    (entryNoOpen : ∀ e ∈ E ++ [last], (tickTag p e).ev.openCall = none)
    (entryNoPacket : ∀ e ∈ E ++ [last], ∀ ev, e.event? = some ev →
      (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn) (endIncWith c E last).toConn c_new.toConn)
    (hchoice : nextStart (endIncWith c E last).toConn = .listen → c_new.start = .listen)
    (entryOk : ∀ j x, ((E ++ [last]).map (tickTag p))[j]? = some x →
      EvOk (cfgOf secret).host.mmsSAtOpen (csEnd cs nm pre (endIncWith c E last) [c_new])
        (L ++ (((E ++ [last]).map (tickTag p)).take j).map (HostEv.conn nm))
        (.conn nm x) (cfgOf secret).host.dropListenSynFin)
    (htcb : ∀ q, q ∈ (stateOf (pre ++ [endIncWith c E last, c_new])
        (total pre + c.own.length + E.length + 1) (awaitsAt nm L)).tcbs →
      q ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E ++ [last])
    {offer : Nat → List (Option Bool)}
    (hokEnd : (endIncWith c E last).Ok (ownConfig cfgOf nm) secret tolPpm cfg offer (hostHandedOff L cs nm c))
    (hok_new : c_new.Ok (ownConfig cfgOf nm) secret tolPpm cfg)
    (hre : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [endIncWith c E last, c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ ((E ++ [last]).map (tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre (endIncWith c E last) [c_new]) cookies := by
  refine hostReads_append_reincarnate_entries_of_mid_tcbs hR hnm hcs hp E last ht entryTime
    entryTag entryNoOpen ?_ hpair_new hown_new hnot_end_new hfol hchoice entryOk htcb
    complete ordinary ?_ ?_ hokEnd hok_new hre
  · intro j hj q hq
    refine tcbs_extendMany_sub (hnoR := fun e he en h => by
        subst h; obtain ⟨_, _, h⟩ := List.mem_map.mp he; cases h)
      pre c ((E.take j).map Ev.entry) (awaitsAt nm L) ?_ ?_ q
      (by rwa [List.length_map, List.length_take, Nat.min_eq_left hj])
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact isOpen_eq_false_of_openCall
        (entryNoOpen e' (List.mem_append_left _ (List.mem_of_mem_take he')))
    · intro ev hev
      obtain ⟨e, member, projected⟩ := mem_proj_entries_map hev
      exact entryNoPacket e (List.mem_append_left _ (List.mem_of_mem_take member)) ev projected
  · apply TcpLayerTopRecoverable.HandoffIssChange.of_eq
    change (sndState c.agreed (extendMany c ((E ++ [last]).map Ev.entry)).proto).iss = _
    rw [proto_extendMany, sndState_append_nonTxRx]
    intro ev member
    obtain ⟨e, he, event⟩ := mem_proj_entries_map member
    exact entryNoPacket e he ev event
  · intro i r m after read
    have appended : entries (endIncWith c E last).log = entries c.log ++ entries ((E ++ [last]).map Ev.entry) := by
      rw [endIncWith, extendMany_log, Uniq.entries_append]
    rw [appended, List.getElem?_append_right after] at read
    rcases mem_entries (List.mem_of_getElem? read) with member | fromRebuilt | ⟨_, _, _, wrong⟩
    · obtain ⟨e, he, same⟩ := List.mem_map.mp member
      obtain rfl := Ev.entry.inj same
      exact False.elim ((entryNoPacket (.received r m) he (.received r) rfl).2 r rfl)
    · obtain ⟨_, _, same⟩ := List.mem_map.mp fromRebuilt
      cases same
    · cases wrong

theorem hostReads_append_reincarnate {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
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
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E)
    {offer : Nat → List (Option Bool)}
    (hokEnd : (endInc c E t).Ok (ownConfig cfgOf nm) secret tolPpm cfg offer (hostHandedOff L cs nm c))
    (hok_new : c_new.Ok (ownConfig cfgOf nm) secret tolPpm cfg)
    (hre : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [endInc c E t, c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ ((E ++ [closedTL t]).map (tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre (endInc c E t) [c_new]) cookies := by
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
    hfol ?_ ?_ htcb complete ?_ hokEnd hok_new hre
  · exact nonTxRx_of_quiet hokEnd quiet
  · intro _
    have choose : nextStart (endInc c E t).toConn (pre.getLast?.map Inc.toConn) = .listen := by
      apply nextStart_of_listen_timeout
      rw [endInc_eq, TcpLayerTopRecoverable.proto_extendLast_eq]
      change (_ ++ [Event.closed t .toListenTimeout]).getLast? = _
      exact List.getLast?_concat
    have next := hfol.2.1.resolve_right (fun ready => hnew_fresh ready.2)
    exact next.trans choose
  · intro j x atTag
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atTag)
    exact evOk_tickTag (quiet e he) nm _ _
  · intro u mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ordinary u earlier
    · cases List.mem_singleton.mp last

theorem hostReads_append_reincarnate_quiet {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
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
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E ++ [last])
    {offer : Nat → List (Option Bool)}
    (hokEnd : (endIncWith c E last).Ok (ownConfig cfgOf nm) secret tolPpm cfg offer (hostHandedOff L cs nm c))
    (hok_new : c_new.Ok (ownConfig cfgOf nm) secret tolPpm cfg)
    (hre : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [endIncWith c E last, c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ ((E ++ [last]).map (tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre (endIncWith c E last) [c_new]) cookies := by
  subst hp
  refine hostReads_append_reincarnate_entries hR hnm hcs rfl E last ht
    hEt (fun e he => tagOk_tickTag (hEq e he))
    (fun e he => openCall_tickTag (hEq e he)) ?_ hpair_new hown_new hnot_end_new
    hfol hchoice ?_ htcb complete ordinary hokEnd hok_new hre
  · exact nonTxRx_of_quiet hokEnd hEq
  · intro j x atTag
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atTag)
    exact evOk_tickTag (hEq e he) nm _ _

end Step

#print axioms hostReads_append_reincarnate

end TcpLayerTopTimersTickReturnReads
