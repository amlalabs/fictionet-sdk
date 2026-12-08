import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Scoreboard

/-! # A record's log ends and the next one starts: host reading, clock, queues

For the step `EndNextStep` (`TcpLayerTopHandshakeSynRecvEndNextDefs`): the
SYN-RECEIVED row at `at_` takes an arrival that ends its record's log
(`RxAction.toListen`) and the slot now holds the same record in LISTEN or
TIME-WAIT, whose log is the next one `d`.

* `endNext_hostReads`: the host log with the arrival reads as the record's
  logs `init ++ [ended, d]` (`HostReads`).
* `endNext_clock`: `ClockInv` after the step.
* `endNext_queue`: `HostQueueInv` after the step (no reset owed, no report
  queued: the ring, the owed resets and the pending reports are unchanged).
* `endNext_names`, `endNext_matchOther`: the records named and the other
  slots' `RowMatchesInc` do not change.
* Slot bookkeeping: `endNext_slot_rel`, `endNext_slot_fwd`, `endNext_slot_at`,
  `endNext_other_id_ne`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}

private theorem some_ok_inj {α : Type} {a b : α}
    (h : (Result.ok (some a) : Result (Option α)) = Result.ok (some b)) : a = b := by
  have := congrArg Result.match h
  simpa using this

/-! ## Slots -/

theorem endNext_slot_at (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d) :
    SlotSome mem s' at_ row' := by
  obtain ⟨n, hn, hlt, _⟩ := H.slot
  exact ⟨n, by rw [H.count]; exact hn, hlt, H.at_row⟩

theorem endNext_slot_rel (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d) :
    ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
  intro i r0 ⟨n, hn, hlt, hr⟩
  by_cases hi : i = at_
  · subst hi; rw [H.at_row] at hr; exact Or.inl ⟨rfl, (some_ok_inj hr).symm⟩
  · rw [H.other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← H.count]; exact hn, hlt, hr⟩

theorem endNext_slot_fwd (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d) :
    ∀ i r0, SlotSome mem s i r0 → (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
  intro i r0 ⟨n, hn, hlt, hr⟩
  by_cases hi : i = at_
  · subst hi; obtain ⟨_, _, _, hr0⟩ := H.slot; rw [hr0] at hr
    exact Or.inl ⟨rfl, (some_ok_inj hr).symm⟩
  · exact Or.inr ⟨hi, n, by rw [H.count]; exact hn, hlt, by rw [H.other i hi]; exact hr⟩

theorem endNext_slot_old_eq (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    {r0 : conn.Conn Bf Rn} (hs : SlotSome mem s at_ r0) : r0 = row := by
  obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := H.slot
  rw [hr0] at hr1; exact (some_ok_inj hr1).symm

theorem endNext_recId (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d) :
    slotRecordId at_ row' = slotRecordId at_ row := by
  simp only [slotRecordId, H.generation]

theorem endNext_other_id_ne (_H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d) :
    ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ slotRecordId at_ row := by
  intro i r0 hi heq
  have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
      { row := at_, generation := row.generation } := tcpNameId_inj heq
  exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)

/-! ## The host log -/

/-- A TCB a record holds is the pair of the log it is in. -/
theorem tcbs_stateOf_sub {cs0 : List (Inc Msg)} {k : Nat}
    {aw : Option (Lookup.Awaits AddressesRoutes.Address)} {c : Inc Msg} {l0 : List (Ev Msg)}
    (hcur : current cs0 k = some (c, l0)) (p : Lookup.Pair AddressesRoutes.Address)
    (hp : p ∈ (stateOf cs0 k aw).tcbs) : p = c.pair := by
  unfold stateOf at hp
  rw [hcur] at hp
  dsimp only at hp
  by_cases h1 : ended (proj (entries l0)) = true
  · simp [h1] at hp
  · by_cases h2 : (phase c.agreed (proj (entries l0)) == .start) = true
    · by_cases h3 : listens l0 = true
      · cases aw <;> simp [h1, h2, h3] at hp
      · by_cases h4 : activeOpen l0 = true
        · simpa [h1, h2, h3, h4] using hp
        · simp [h1, h2, h3, h4] at hp
    · simpa [h1, h2] using hp

theorem endNext_toHostLog (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) :
    toHostLog (l ++ [endEv nm p x m]) =
      toHostLog l ++ [.conn nm ⟨some p, none, .entry (.received x m)⟩] := by
  rw [toHostLog_append]; rfl

theorem endNext_names (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d) :
    ∀ n, n ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) ↔
      n ∈ names (toHostLog l) := by
  intro n
  rw [endNext_toHostLog, TcpLayerTopHandshakeHostLog.names_append, List.mem_append]
  simp only [names, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ H.match0.in_names), Or.inl⟩

/-- The record holds the pair of its SYN-RECEIVED log before the arrival. -/
theorem endNext_holds (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs) :
    (recordAt cs (toHostLog l) (slotRecordId at_ row)).tcbs = [inc.pair] := by
  have hrec := hR.1 _ H.match0.in_names
  rw [H.cs_nm] at hrec
  have hlen : (subLog (slotRecordId at_ row) (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have := congrArg List.length hrec.2.2.2.2.2.1
    simpa [totalOwn] using this
  unfold recordAt
  rw [H.cs_nm, hlen]
  unfold stateOf
  rw [current_append_right init [inc] (by simp) (by rw [totalOwn_append]; omega)]
  have hk : totalOwn (init ++ [inc]) - totalOwn init = inc.own.length := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
  rw [hk]
  simp only [current, List.take_length]
  have hnot_end : ¬ (ended (proj (entries (inc.carried ++ inc.own))) = true) := by
    change ended inc.proto ≠ true; rw [H.match0.not_ended]; decide
  have hph : phase inc.agreed (proj (entries (inc.carried ++ inc.own))) = .synReceived := by
    change phase inc.agreed inc.proto = _
    rw [H.match0.phase_eq]; simp [rowPhase, H.syn_recv]
  simp [hnot_end, hph]

open TcpLayerTopTimersTickReads (extendMany tickTag) in
open TcpLayerTopTimersTickReturnReads (endIncWith hostReads_append_reincarnate_entries_of_mid_tcbs) in
theorem endNext_hostReads (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hclk : ClockInv mem laws config.receive_bytes key s l) :
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
      (endCs cs (slotRecordId at_ row) init inc x m d) := by
  let nm := slotRecordId at_ row
  let entry : Entry Msg := .received x m
  have named := H.match0.in_names
  have oldRecord := H.cs_nm
  have oldReads := hR.1 nm named
  have oldLength := TcpLayerTopRecoverable.subLog_length_last hR named oldRecord
  have sameEnd : endIncWith inc [] entry = endInc inc x m := rfl
  have endEntries : entries (endInc inc x m).log = entries inc.log ++ [entry] := by
    change entries (inc.carried ++ (inc.own ++ [.entry entry])) = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
    rfl
  have tuple : HasFourTuple row.state := by rw [H.syn_recv]; trivial
  have phaseBefore : phase inc.agreed inc.proto = .synReceived := by
    rw [H.match0.phase_eq]
    simp [rowPhase, H.syn_recv]
  have outsideTimeWait : timeWait inc.agreed inc.proto = false := by
    have reading := (H.match0.state_sync tuple).1
    rwa [H.syn_recv] at reading
  have endedRead : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    obtain ⟨oldNet, oldNetwork, _, oldTrace⟩ :=
      oldReads.incOk inc (by rw [oldRecord]; simp)
    obtain ⟨net, network, events, trace⟩ := H.inc1_ok
    have sameNet : oldNet = net := Option.some.inj (oldNetwork.symm.trans network)
    subst oldNet
    have notSent : ∀ tx more, entry ≠ .sent tx more := by
      intro tx more equal
      dsimp only [entry] at equal
      cases equal
    have offers := timestampOfferOkWith_snoc
      (e := entry) (fun tx more equal => (notSent tx more equal).elim)
      (fun rx more equal timing => by
        rcases timing with wait | ⟨starts, _, _⟩
        · rw [show proj (entries inc.log) = inc.proto from rfl, outsideTimeWait] at wait
          cases wait
        · rw [show proj (entries inc.log) = inc.proto from rfl, phaseBefore] at starts
          cases starts) oldTrace.timestampOfferOk
    have isn := oldTrace.isnClockDrivenOk.snoc_nonSend notSent
    rw [← endEntries] at offers isn
    exact ⟨net, network, events, (trace.replace_timestampOfferOk offers).replace_isnClockDrivenOk isn⟩
  have timeBefore : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ x.t := by
    intro e member t stamp
    have bound := hclk.host_time_le e member t stamp
    rw [H.xt]
    exact (hclk.clock_eq ▸ bound).trans (Nat.le_max_right _ _)
  have heldBefore := endNext_holds H hR
  have oldTcbs : (stateOf (init ++ [inc])
      (TcpLayerTopRecoverable.total init + inc.own.length) (awaitsAt nm (toHostLog l))).tcbs = [inc.pair] := by
    simpa only [recordAt, oldRecord, oldLength] using heldBefore
  have nonprocess : x.d.action ≠ .process := by rw [H.act]; nofun
  have notSilent : x.d.action ≠ .dropSilent := by rw [H.act]; nofun
  have result := hostReads_append_reincarnate_entries_of_mid_tcbs
    (c_new := d) (p := inc.pair) hR named oldRecord rfl [] entry timeBefore
    (by intro e member; simp only [List.nil_append, List.mem_singleton] at member; subst e; rfl)
    (by
      intro e member
      simp only [List.nil_append, List.mem_singleton] at member
      subst e
      unfold TagOk Fits tickTag
      refine ⟨fun q shape => (Option.some.inj shape).symm, fun _ => rfl, ?_, trivial⟩
      intro lp rp la shape
      simp only [Ev.ends, Option.some.injEq, Prod.mk.injEq] at shape
      obtain ⟨rfl, rfl, rfl⟩ := shape
      exact H.fits)
    (by intro e member; simp only [List.nil_append, List.mem_singleton] at member; subst e; rfl)
    (by
      intro j bound q member
      have : j = 0 := Nat.eq_zero_of_le_zero bound
      subst j
      simpa only [List.take_zero, List.map_nil, extendMany, List.append_nil, Nat.add_zero] using member)
    H.d_pair H.d_own H.d_not_ended (sameEnd.symm ▸ H.follows)
    (by rw [sameEnd]; exact H.to_end)
    (by
      intro j tag atTag
      have bound := (List.getElem?_eq_some_iff.mp atTag).1
      have : j = 0 := by simpa only [List.nil_append, List.length_map, List.length_singleton,
        Nat.lt_one_iff] using bound
      subst j
      simp only [List.nil_append, List.map_cons, List.map_nil, List.getElem?_cons_zero,
        Option.some.injEq] at atTag
      subst tag
      simp only [List.take_zero, List.map_nil, List.append_nil, List.nil_append, sameEnd]
      have oldCount : (subLog nm (toHostLog l)).length ≤
          TcpLayerTopRecoverable.total init + inc.own.length := Nat.le_of_eq oldLength
      have records := TcpLayerTopTimersTickReturnReads.recordAt_endIncWith_before
        (next := d) oldRecord oldCount [] entry
      have sameHeld : held (TcpLayerTopTimersTickReturnReads.csEnd cs nm init
          (endIncWith inc [] entry) [d]) (toHostLog l) = held cs (toHostLog l) :=
        held_eq_of_recordAt (fun n _ => records n)
      have pair : pairOf inc.pair x = inc.pair := by unfold pairOf; rw [H.fits.1, H.fits.2.1]
      rw [sameEnd] at records sameHeld
      dsimp only [nm] at records sameHeld
      simp only [EvOk, tickTag, entry]
      rw [sameHeld, pair]
      refine ⟨.tcb inc.pair, H.dispatch, ?_, fun _ impossible => by cases impossible⟩
      change (recordAt _ (toHostLog l) (slotRecordId at_ row)).tcbs = [inc.pair]
      rw [records, heldBefore])
    (by
      intro q member
      rw [oldTcbs]
      have currentNext := TcpLayerTopTimersTickShared.current_reincarnate_new inc d (.entry entry) init
      have pair := tcbs_stateOf_sub currentNext q member
      simpa only [List.mem_singleton, H.d_pair] using pair)
    complete
    (by intro t member; simp only [List.nil_append, List.mem_singleton, entry] at member; cases member)
    (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
      rw [sameEnd]
      change (sndState inc.agreed (proj (entries (endInc inc x m).log))).iss = _
      rw [endEntries, Uniq.proj_append]
      change (sndState inc.agreed (inc.proto ++ [.received x])).iss = _
      rw [TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ nonprocess]))
    (by
      intro i rx more appended read
      rw [sameEnd, endEntries, List.getElem?_append_right appended] at read
      have equal := List.mem_singleton.mp (List.mem_of_getElem? read)
      have received := (Entry.received.inj equal).1
      subst rx
      simp only [isTwSynDrop, notSilent, decide_false, Bool.and_false])
    (sameEnd.symm ▸ endedRead) H.d_ok (sameEnd.symm ▸ H.reopens)
  rw [endNext_toHostLog]
  exact result

/-! ## `ClockInv` -/

private theorem latest_le_clock (l0 : List (CallsEv Msg)) (now0 : U64) :
    (tcpHostForm config.receive_bytes key).latest l0 ≤
      (tcpHostForm config.receive_bytes key).clock l0 now0 :=
  Nat.le_max_right _ _

private theorem latest_append_eq {E B U W D : Type} (r : Rfc E B U W D) (l0 es : List E) :
    r.latest (l0 ++ es) = max (r.latest l0) (r.latest es) := by
  induction l0 with
  | nil => simp [Rfc.latest]
  | cons a t ih =>
    simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]

private theorem latest_snoc_at {l0 : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hle : (tcpHostForm config.receive_bytes key).latest l0 ≤ t)
    (ht : ev.time = some t) :
    (tcpHostForm config.receive_bytes key).latest (l0 ++ [ev]) = t := by
  rw [latest_append_eq]
  have h1 : (tcpHostForm config.receive_bytes key).latest [ev] = t := by
    simp [Rfc.latest, tcpHostForm, HostCalls.form, ht]
  rw [h1]
  exact Nat.max_eq_right hle

private theorem time_le_clock_of_mem {l0 : List (CallsEv Msg)} {e : CallsEv Msg} {te : Nat}
    (now0 : U64) (he : e ∈ l0) (ht : e.time = some te) :
    te ≤ (tcpHostForm config.receive_bytes key).clock l0 now0 :=
  Nat.le_trans (HostCalls.latest_ge_of_mem he ht) (latest_le_clock l0 now0)

private theorem nonDecreasing_snoc {l0 : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hnd : NonDecreasing l0)
    (hle : ∀ e ∈ l0, ∀ te, e.time = some te → te ≤ t)
    (ht : ∀ te, ev.time = some te → te = t) :
    NonDecreasing (l0 ++ [ev]) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb ta tb hta htb
  simp only [List.mem_singleton] at hb; subst hb
  rw [ht tb htb]
  exact hle a ha ta hta

theorem endNext_clock (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hclk : ClockInv mem laws config.receive_bytes key s l) :
    ClockInv mem laws config.receive_bytes key s'
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  set r := tcpHostForm config.receive_bytes key
  set t := r.clock l now
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val
    rw [Rfc.clock, ← hclk.clock_eq]
  have hle_l : r.latest l ≤ t := latest_le_clock (config := config) (key := key) l now
  have hev_time : (endEv (slotRecordId at_ row) inc.pair x m).time = some t := by
    simp only [endEv, CallsEv.time, HostEv.time, Ev.time, Entry.time, H.xt]; rfl
  have hlat1 : r.latest (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) = t :=
    latest_snoc_at (config := config) hle_l hev_time
  have hnd : NonDecreasing (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
    refine nonDecreasing_snoc (t := t) hclk.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem
        (config := config) (key := key) now he0 hte) ?_
    intro te hte
    rw [hev_time] at hte; exact (Option.some.inj hte).symm
  refine hclk.frame [.log, .clock, .rows] ?_ ?_
  · clock_same
    case key => exact H.key_eq
    case clockLe => rw [H.clk]; omega
    case owed => exact H.owed
    case owedLen => exact H.owed_len
    case owedStart => exact H.owed_start
    case turn => exact H.turn
    case count => exact H.count
    case deferredMask => exact H.deferred_mask
    case deferredAt => exact H.deferred_at
  · clock_rest
    case clock_lt_far => rw [H.clk]; exact hclk.call_max_lt_far now
    case non_decreasing => exact hnd
    case clock_eq => rw [H.clk, hlat1, ht_val]
    case host_time_le =>
      intro e0 he0 ta hta
      rw [endNext_toHostLog, List.mem_append] at he0
      rcases he0 with he0 | he0
      · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [H.clk]; omega)
      · simp only [List.mem_singleton] at he0; subst he0
        simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
        rw [← hta, H.xt]; change t ≤ s'.clock.val; rw [ht_val, H.clk]
    case row_now_le =>
      intro i r0 hs'
      rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact H.now_le
      · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [H.clk]; omega)
    case row_ecn_hold_clock =>
      intro i r0 hs'
      rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · rcases H.next_state with listens | waits
        · intro four
          rw [listens] at four
          exact four.elim
        · exact EcnHoldClock.of_time_wait waits
      · exact (hclk.row_ecn_hold_clock i r0 old).clock_mono (by rw [H.clk]; exact Nat.le_max_right _ _)
    case row_fresh_isn =>
      intro i r0 hs'
      rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · rcases H.next_state with listens | waits
        · exact FreshIsnClock.of_state_eq listens ⟨nofun, nofun⟩
        · exact FreshIsnClock.of_time_wait waits
      · exact (hclk.row_fresh_isn i r0 old).clock_mono (by rw [H.clk]; exact Nat.le_max_right _ _)

/-! ## `HostQueueInv` -/

theorem endNext_queue (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hRows : RowsInv mem laws config key s cs l)
    (hq : HostQueueInv mem laws s l) :
    HostQueueInv mem laws s' (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  have hne_cl : row.state ≠ .Closed := by rw [H.syn_recv]; intro h; cases h
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row H.slot hne_cl
  have howed_l' : owedState (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    obtain ⟨ost, host, -⟩ := hq.owed_match
    rw [show owedFrom OwedState.empty l = some ost from host]
    simp [owedFrom, HostCalls.owedStep, endEv, noDeferredReply]
  have hprs_l' : pendingReports (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) =
      pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
    rw [show pendingReportsFrom [] l = some prs from hprs]
    simp [pendingReportsFrom, reportsStep, endEv]
  have hrpr : rowPendingReports row' = rowPendingReports row := by
    exact H.reports_kept.2.2
  have hrec' := endNext_recId H
  obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq.owed_match
  obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq.pending_reports_match
  refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [H.owed_len]; exact hlen_ost,
      fun k hk => by rw [H.owed, H.owed_start]; exact hrep_ost k (by rw [← H.owed_len]; exact hk),
      hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nm0 entry hmem
    obtain ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi, hrid, hrst0, hom⟩ := hab_fwd nm0 entry hmem
    rcases endNext_slot_fwd H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi'⟩
    · rw [hlive_rst] at hrst0; cases hrst0
    · exact ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi', hrid, hrst0, hom⟩
  · intro i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi hrst0
    rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · rw [H.reset, hlive_rst] at hrst0; cases hrst0
    · exact hab_bwd i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi0 hrst0
  · rintro ⟨i, r0, hsi, hne0, hdef_ne⟩
    rw [H.deferred_mask]
    rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · exact hq.deferred_rows_sync ⟨i, row, H.slot, hne_cl, H.deferred_bit hdef_ne⟩
    · exact hq.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef_ne⟩
  · intro i r0 hsi hne0 hdef_ne
    rw [H.deferred_at]
    rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · rw [hrec']
      exact List.mem_append_left _ (hq.deferred_row_logged i row H.slot hne_cl (H.deferred_bit hdef_ne))
    · exact List.mem_append_left _ (hq.deferred_row_logged i r0 hsi0 hne0 hdef_ne)
  · intro i r0 hsi hne0 hdef_ne
    rw [H.deferred_at]
    rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · exact H.tw_live hdef_ne
    · exact hq.deferred_tw_live i r0 hsi0 hne0 hdef_ne
  · intro hdo; rw [H.owed_len]; exact hq.deferred_owed_imp (by rw [← H.deferred_mask]; exact hdo)
  · rw [H.deferred_mask]; exact hq.deferred_mask_bits
  · intro hdm0; rw [H.deferred_at]; exact hq.deferred_at_far (by rw [← H.deferred_mask]; exact hdm0)
  · intro hro i r0 hsi
    have hro0 : s.reports_owed = false := by rw [← H.reports_owed]; exact hro
    rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · rw [H.reports_kept.2.1]; exact hq.reports_owed_sound hro0 i row H.slot
    · exact hq.reports_owed_sound hro0 i r0 hsi0
  · intro hadv i r0 hsi
    have hadv0 : s.advice_owed = false := by rw [← H.advice_owed]; exact hadv
    rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · rw [H.negative_advice]; exact hq.advice_owed_sound hadv0 i row H.slot
    · exact hq.advice_owed_sound hadv0 i r0 hsi0
  · refine ⟨prs, by rw [hprs_l']; exact hprs, hnodup_prs, fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
    · rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
      · rw [hrpr, H.reports_kept.2.1]; exact hpend_iff i row H.slot
      · exact hpend_iff i r0 hsi0
    · rw [hprs_iff nm0 rp]
      constructor
      · rintro ⟨i, r0, hsi, hrid, hrp⟩
        rcases endNext_slot_fwd H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi'⟩
        · exact ⟨i, row', endNext_slot_at H, by rw [hrec']; exact hrid, by rw [hrpr]; exact hrp⟩
        · exact ⟨i, r0, hsi', hrid, hrp⟩
      · rintro ⟨i, r0, hsi, hrid, hrp⟩
        rcases endNext_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
        · exact ⟨i, row, H.slot, by rw [← hrec']; exact hrid, by rw [← hrpr]; exact hrp⟩
        · exact ⟨i, r0, hsi0, hrid, hrp⟩

/-! ## The other slots -/

theorem endNext_matchOther (H : EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d) :
    ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws)
        (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) (slotRecordId i r0) r0 inc0 := by
  intro i r0 inc0 hne_i hm0
  have hne_id : slotRecordId at_ row ≠ slotRecordId i r0 := (endNext_other_id_ne H i r0 hne_i).symm
  have hsub_eq : subLog (slotRecordId i r0)
        (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) =
      subLog (slotRecordId i r0) (toHostLog l) := by
    rw [endNext_toHostLog, TcpLayerTopHandshakeHostLog.subLog_append]
    simp [subLog, hne_id]
  exact { hm0 with
    in_names := (endNext_names H _).mpr hm0.in_names
    listen_sync := fun hlis => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
      refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
      rw [endNext_toHostLog,
        TcpLayerTopDataRfc.awaitsAt_snoc_nonOpen (slotRecordId i r0) (slotRecordId at_ row) _ _ rfl]
      exact h4
    syn_recv_listen_carried := fun hs hop => by
      have h := hm0.syn_recv_listen_carried hs hop
      dsimp only at h ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      refine ⟨h1, h2, h3, h4, ?_, h6, h7⟩
      rw [endNext_toHostLog,
        TcpLayerTopDataRfc.awaitsAt_snoc_nonOpen (slotRecordId i r0) (slotRecordId at_ row) _ _ rfl]
      exact h5 }

end TcpLayerTopHandshakeSynRecvEndNextHost
