import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Data.General.Go.Reads.Reopens
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.OnTime.ExtendOwn
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.Loss.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # The host's reading after a `.process` arrival (`TcpLayerTopDataGeneralGoReads`)

A `.process` arrival on record `nm`, whose last connection log is `inc`,
logs `procEv nm inc.pair x m` (the `.received x m` entry) and then `rest`,
the host events of the burst's reactions `es` (`ReactEntry`: an RTT sample,
a report, a congestion step, `cwndReduced`, a loss detection), every one at
`x.t`. The record's last log becomes `procInc inc (.received x m :: es)`.

`hostReads_proc_burst`: the host still reads its events with that log, given
the host reading before (`HostReads`), the record's last log live and past
`Phase.start`, the segment fitting the log's pair and dispatched to its TCB,
and the endpoint rules of the extended log (`EndpointTraceUntimed`, which
`TcpLayerTopDataProcBurst.proc_rx_react_burst_ok` and `loss_detected_burst_ok`
give). It holds in every row state where those hold (ESTABLISHED,
FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING, LAST-ACK, SYN-SENT,
SYN-RECEIVED).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRecoverable (total current_last)
open TcpLayerTopDataOnTime (extendOwn)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries entries_map_entry)
open TcpLayerTopDataGeneralGoReadsAppend (hostReads_append_live stateOf_live)
open TcpLayerTopDataGeneralGoReadsReopens (incReopens_extendOwn_live)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoReads

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A reaction a `.process` arrival logs after its `.received` entry: an RTT
sample, a report, a congestion step, a `cwndReduced`, a loss detection. -/
def ReactEntry (e : Entry Msg) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t r, e = .report t r) ∨ (∃ t c, e = .congestion t c) ∨
    (∃ t, e = .wire (.cwndReduced t)) ∨ (∃ t y, e = .lossDetected t y)

/-- A reaction as a record event: it names no pair and opens nothing. -/
def reactTag (e : Entry Msg) : Tagged Msg := ⟨none, none, .entry e⟩

/-- A reaction's record event fits any pair, opens nothing, and meets the
host's arrival rules anywhere. -/
theorem reactTag_ok {mmsS : TcpProtoSpec.IpVersion → Nat} {p : Pair Address} {e : Entry Msg} (he : ReactEntry e) :
    TagOk p (reactTag e) ∧ (reactTag e).ev.isOpen = false ∧ (reactTag e).ev.openCall = none ∧
      ∀ (cs₀ : Nat → List (Inc Msg)) P nm d, EvOk mmsS cs₀ P (.conn nm (reactTag e)) d := by
  rcases he with ⟨t, r, rfl⟩ | ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩ <;>
    exact ⟨⟨fun q h => by simp [reactTag] at h, fun h => by simp [reactTag, Ev.addressed] at h,
      fun lp rp la h => by simp [reactTag, Ev.ends] at h, trivial⟩, rfl, rfl,
      fun _ _ _ _ => by simp [EvOk, reactTag]⟩

/-- The protocol events of the `.received x m` entry and the reactions: the
`.received x` and `cwndReduced`s, all at `x.t`. -/
theorem mem_proj_burst {x : Rx} {m : RecvMore} {ys : List (Entry Msg)}
    (hys : ∀ e ∈ ys, (e = .received x m ∨ ReactEntry e) ∧ e.time = x.t) :
    ∀ ev ∈ proj ys, (ev = .received x ∨ ∃ t, ev = .cwndReduced t) ∧ ev.time = x.t := by
  intro ev hev
  obtain ⟨a, ha, hae⟩ := List.mem_filterMap.mp hev
  obtain ⟨hk, hat⟩ := hys a ha
  rcases hk with rfl | ⟨t, r, rfl⟩ | ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩ <;>
    simp only [Entry.event?, Option.some.injEq, reduceCtorEq] at hae
  · subst hae; exact ⟨Or.inl rfl, rfl⟩
  · subst hae; exact ⟨Or.inr ⟨t, rfl⟩, hat⟩

theorem ended_append_burst {p q : List Event} {x : Rx} (hact : x.d.action = .process)
    (hp : ended p = false) (hq : ∀ e ∈ q, e = .received x ∨ ∃ t, e = .cwndReduced t) :
    ended (p ++ q) = false := by
  induction q using List.reverseRecOn with
  | nil => simpa using hp
  | append_singleton q e ih =>
    rw [← List.append_assoc, Uniq.ended_snoc,
      ih (fun e' he' => hq e' (List.mem_append_left _ he'))]
    rcases hq e (List.mem_append_right _ List.mem_cons_self) with rfl | ⟨t, rfl⟩
    · simp [hact]
    · rfl

theorem phase_append_ne_start {a : Agreed} {p q : List Event} (h : phase a p ≠ .start) :
    phase a (p ++ q) ≠ .start := by
  intro h'
  have h1 : Uniq.isStartPhase (p ++ q) = true := by
    rw [← Uniq.phase_eq_start_iff a, h']; simp
  have h2 := Uniq.phase_eq_start_iff a p
  rw [Uniq.isStartPhase_prefix h1] at h2
  exact h (by simpa using h2)

theorem sndState_iss_snoc_received (a : Agreed) (p : List Event) (r : Rx) :
    (sndState a (p ++ [.received r])).iss = (sndState a p).iss := by
  unfold sndState
  rw [Uniq.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold sndStep
  cases h : (withPrefix p).foldl (sndStep a) SndState.init with
  | mk iss una nxt wnd wl1 wl2 =>
    dsimp only
    split_ifs <;> rfl

theorem sndState_iss_append_burst (a : Agreed) (p : List Event) {q : List Event} {x : Rx}
    (hq : ∀ e ∈ q, e = .received x ∨ ∃ t, e = .cwndReduced t) :
    (sndState a (p ++ q)).iss = (sndState a p).iss := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q e ih =>
    rw [← List.append_assoc]
    have ih' := ih (fun e' he' => hq e' (List.mem_append_left _ he'))
    rcases hq e (List.mem_append_right _ List.mem_cons_self) with rfl | ⟨t, rfl⟩
    · rw [sndState_iss_snoc_received, ih']
    · rw [TcpLayerTopDataRfcLoss.sndState_snoc_cwndReduced, ih']

/-- **The host's reading after a `.process` arrival.** Record `nm`'s logs are
`init ++ [inc]`, its last log live and past `Phase.start`. The arrival logs
`procEv nm inc.pair x m` and then `rest`, whose host events are the
reactions `es` of record `nm` at `x.t`. Given the segment fits `inc.pair`
and was dispatched to its TCB, and the extended log meets the untimed
endpoint rules, the host reads its events with `inc` extended by
`.received x m :: es`. -/
theorem hostReads_proc_burst {rb : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {rest : List (CallsEv Msg)} {es : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (hend : ended inc.proto = false)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hact : x.d.action = .process)
    (hes : ∀ e ∈ es, ReactEntry e ∧ e.time = x.t)
    (hrest : toHostLog rest = es.map fun e => HostEv.conn nm (reactTag e))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (rb nm) deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs nm inc)
        (hostHandedOff (toHostLog l) cs nm inc) (inc.own.any Ev.isRebuilt)) :
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: rest))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) (tcpCookieTags cookieKey) := by
  let y0 : Tagged Msg := ⟨some inc.pair, none, .entry (.received x m)⟩
  have hxs_ev : (y0 :: es.map reactTag).map Tagged.ev = (Entry.received x m :: es).map Ev.entry := by
    simp [y0, reactTag, List.map_map, Function.comp_def]
  have hlog : toHostLog (l ++ procEv nm inc.pair x m :: rest) =
      toHostLog l ++ (y0 :: es.map reactTag).map (HostEv.conn nm) := by
    rw [toHostLog_append]
    show toHostLog l ++ (HostEv.conn nm y0 :: toHostLog rest) = _
    rw [hrest]
    simp [List.map_map, Function.comp_def]
  have hinc' : procInc inc (Entry.received x m :: es) =
      extendOwn inc ((y0 :: es.map reactTag).map Tagged.ev) := by
    rw [hxs_ev]; rfl
  have hP : proj (entries ((y0 :: es.map reactTag).map Tagged.ev)) =
      proj (Entry.received x m :: es) := by
    rw [hxs_ev, entries_map_entry]
  have hburst : ∀ e ∈ Entry.received x m :: es, (e = .received x m ∨ ReactEntry e) ∧ e.time = x.t := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr (hes e he).1, (hes e he).2⟩
  have hPev : ∀ ev ∈ proj (Entry.received x m :: es),
      (ev = .received x ∨ ∃ t, ev = .cwndReduced t) ∧ ev.time = x.t :=
    mem_proj_burst hburst
  -- the record's logs before the arrival
  obtain ⟨-, hR2, hR3, hR4, -, hR6, -, -, hR9⟩ := hR.1 nm hnm
  rw [hcs] at hR2 hR3 hR4 hR6 hR9
  have hlen : (subLog nm (toHostLog l)).length = total init + inc.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]; simp [total]
  obtain ⟨net, hnet, hown, -⟩ := hR9 inc (List.mem_append_right _ (List.mem_singleton_self _))
  rw [hlog, hinc']
  refine hostReads_append_live (notRebuilt := fun y hy en h => by
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [y0] at h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        simp [reactTag] at h)
    hR hnm hcs (t := x.t) (List.cons_ne_nil _ _) htime ?_ ?_ ?_ ?_
    ?_ ?_ ?_ complete ?_ ?_ ?_
  · -- times
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      simp [reactTag, Ev.time, (hes e he).2]
  · -- the events fit `inc.pair`
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨fun q h => (Option.some.inj h).symm, fun _ => rfl, fun lp rp la h => ?_, trivial⟩
      simp only [y0, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact hfits
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact (reactTag_ok (mmsS := fun _ => 0) (hes e he).1).1
  · -- no OPEN
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact (reactTag_ok (mmsS := fun _ => 0) (p := inc.pair) (hes e he).1).2.1
  · -- no OPEN call
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact (reactTag_ok (mmsS := fun _ => 0) (p := inc.pair) (hes e he).1).2.2.1
  · -- the `.received` entry went to the record's TCB
    intro y hy
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    have hpair : pairOf inc.pair x = inc.pair := by
      unfold pairOf
      cases hp_eq : inc.pair with
      | mk ls rs =>
        cases ls with
        | mk la lp =>
          cases rs with
          | mk ra rp =>
            simp only [hp_eq] at hfits ⊢
            rw [hfits.1, hfits.2.1]
    have hholds : Holds cs (toHostLog l) nm (.tcb inc.pair) := by
      unfold Holds recordAt
      rw [hcs, hlen, stateOf_live _ (current_last inc init) hend hph]
    exact ⟨.tcb inc.pair, by rw [hpair]; exact hdispatch, hholds, fun _ h => by cases h⟩
  · -- the reactions meet the arrival rules anywhere
    intro y hy cs₀ P
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact (reactTag_ok (p := inc.pair) (hes e he).1).2.2.2 cs₀ P nm _
  · -- the log stays live
    intro j _
    have htk : ((Entry.received x m :: es).map Ev.entry).take j =
        ((Entry.received x m :: es).take j).map Ev.entry := by simp
    rw [hxs_ev, htk, TcpLayerTopRecoverable.entries_append, entries_map_entry, Uniq.proj_append]
    have hq : ∀ e ∈ proj ((Entry.received x m :: es).take j),
        e = .received x ∨ ∃ t, e = .cwndReduced t :=
      fun e he => (mem_proj_burst (fun e' he' => hburst e' (List.mem_of_mem_take he')) e he).1
    exact ⟨ended_append_burst hact hend hq, phase_append_ne_start hph⟩
  · apply TcpLayerTopRecoverable.HandoffIssChange.of_eq
    rw [← hinc']
    show (sndState inc.agreed (proj (entries (procInc inc (Entry.received x m :: es)).log))).iss = _
    rw [procInc_entries, Uniq.proj_append]
    exact sndState_iss_append_burst inc.agreed inc.proto (fun e he => (hPev e he).1)
  · -- the extended log meets the connection's rules
    let tail := (y0 :: es.map reactTag).map Tagged.ev
    let after := extendOwn inc tail
    let suffix := (y0 :: es.map reactTag).map (HostEv.conn nm)
    let cs' := Function.update cs nm (init ++ [after])
    have updated : cs' nm = init ++ [after] := by simp [cs']
    have currentFrame (i n : Nat) :
        (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
          (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
      by_cases same : n = nm
      · subst n
        rw [updated, hcs]
        apply TcpLayerTopDataGeneralGoReadsAppend.current_key_extendOwn
        rw [← hlen]
        exact TcpLayerTopRecoverable.subLog_take_length_le nm (toHostLog l) i
      · simp [cs', same]
    have listeningFrame (i n : Nat) :
        (recordAt cs' ((toHostLog l).take i) n).listening =
          (recordAt cs ((toHostLog l).take i) n).listening :=
      congrArg (·.listening) (TcpLayerTopRecoverable.stateOf_congr _ (currentFrame i n))
    have before : after.Ok (tcpLocalConfigOf (rb nm) deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
      rw [show after = procInc inc (Entry.received x m :: es) from hinc'.symm]
      refine ⟨net, hnet, fun e he => ?_, ?_⟩
      · rcases List.mem_append.mp he with he | he
        · exact hown e he
        · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
          rcases (hburst en hen).1 with rfl | hre
          · trivial
          · rcases hre with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
      · rw [procInc_entries]
        exact (htr net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_append fun e member => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl).symm
    have reads := hR.1 nm hnm
    have handed := incOk_replace_handedOff_extendLast (suf := suffix) (tail' := [])
      hcs updated (by simp) reads.ownEvents rfl rfl rfl rfl reads.incOk before complete
      (by
        intro j donor tag time y outside found closes _
        rw [List.getElem?_append_right outside] at found
        obtain ⟨tag', member, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
        obtain rfl := (HostEv.conn.inj same).2
        rcases List.mem_cons.mp member with rfl | member
        · cases closes
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
          rcases (hes e he).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases closes)
      (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n))
      (fun i _ n _ => listeningFrame i n)
    obtain ⟨net', hn, events, trace⟩ := handed
    have timestamp := timestampOfferOkWith_extendLast (suf := suffix) hcs updated reads.ownEvents
      rfl rfl rfl rfl rfl
      (fun d member => by obtain ⟨_, _, _, tr⟩ := reads.incOk d member; exact tr.timestampOfferOk)
      (fun i _ n _ => ⟨listeningFrame i n, TcpLayerTopRecoverable.tsForNewAt_eq_of_current_key (currentFrame i n)⟩)
      trace.timestampOfferOk (by
        intro i r extra beyond found cond
        have entriesEq : entries after.log = entries inc.log ++ Entry.received x m :: es := by
          rw [show after = procInc inc (Entry.received x m :: es) from hinc'.symm, procInc_entries]
        rw [entriesEq, List.getElem?_append_right beyond] at found
        rcases List.mem_cons.mp (List.mem_of_getElem? found) with same | reaction
        · obtain ⟨rfl, rfl⟩ := Entry.received.inj same
          have noDrop : isTwSynDrop after.agreed (proj ((entries after.log).take i)) r = false := by
            simp [isTwSynDrop, hact]
          simpa [noDrop] using trace.timestampOfferOk.2 i r extra (by rw [entriesEq, List.getElem?_append_right beyond]; exact found) cond
        · rcases (hes _ reaction).1 with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq)
    exact ⟨net', hn, events, trace.replace_timestampOfferOk timestamp⟩
  · -- `IncReopens` of the extended logs
    have hq : ∀ e ∈ proj (entries ((y0 :: es.map reactTag).map Tagged.ev)),
        e = .received x ∨ ∃ t, e = .cwndReduced t := by
      rw [hP]; exact fun e he => (hPev e he).1
    refine incReopens_extendOwn_live hR4 hR2 hR3 (t := x.t) ?_ ?_ ?_ ?_ ?_ ?_
    · intro d hd ev hev
      exact TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR htime hnm d
        (by rw [hcs]; exact List.mem_append_left _ hd) ev hev
    · rw [hP]; exact fun e he => (hPev e he).2
    · intro z hz
      rcases hq _ (List.mem_of_getLast? hz) with h | ⟨t, h⟩
      · rw [Event.received.injEq] at h
        rw [h, hact]; decide
      · cases h
    · intro t0 hz
      rcases hq _ (List.mem_of_getLast? hz) with h | ⟨t, h⟩ <;> cases h
    · exact sndState_iss_append_burst inc.agreed inc.proto hq
    · intro net' hnet'
      rw [← hinc']
      show ValidTraceUntimed _ _ _ _ _ (proj (entries (procInc inc (Entry.received x m :: es)).log))
      rw [procInc_entries]
      exact (htr net' hnet').2.2.2.2.1

#print axioms hostReads_proc_burst

end TcpLayerTopDataGeneralGoReads
