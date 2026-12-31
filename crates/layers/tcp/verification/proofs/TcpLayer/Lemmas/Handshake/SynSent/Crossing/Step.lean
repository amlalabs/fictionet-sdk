import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Host.ArriveProcessStepRel
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # SYN-SENT: a crossing `<SYN>` (simultaneous open), the host step

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without RST and
without ACK moves the connection to SYN-RECEIVED. The arrival is processed:
the record's log gains `.received x m`, and the incarnation's `Agreed` becomes
the one the peer's SYN fixes (`a'`).

`synSent_crossing_step_rel`: the host step of such an arrival, through
`TcpLayerTopDataGeneralProcHost.arrive_process_step_rel` with no further
events. It discharges the step's ACK deadlines (`crossing_acks`: before the
peer's SYN no arrival was processed, so no earlier arrival needs an ACK, and the
new one is due only `ackDelayMs` after the call's clock) and the SYN option
agreement (`crossing_syns`: our SYNs are those of the SYN-SENT log). Two inputs
are named: the record's `HostReads` after the event with the new `Agreed` (`hR'`, the host-reads step that
appends a received entry and changes the `Agreed` on a non-LISTEN record), and
the per-slot clauses of the row the arrival leaves (`hok`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- An arrival that is not processed needs no ACK (RFC 9293 section 3.8.6.3:
only taken segments are acknowledged). -/
theorem needsAck_np (a : Agreed) (q : List Event) (r : Rx) (hne : r.d.action ≠ .process) :
    needsAck a q r = false := by
  have hb : (r.d.action == .process) = false := beq_false_of_ne hne
  unfold needsAck Rx.taken
  simp [hb]

theorem rx_mem_of_getElem? {p : List Event} {i : Nat} {r : Rx}
    (h : p[i]? = some (.received r)) : r ∈ rxs p := by
  unfold rxs
  exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h, rfl⟩

/-- The ACK deadlines after a processed arrival `x` on a log where no arrival
was processed, at the arrival's own clock. -/
theorem crossing_acks {M : Type} (log : List (CallsEv M)) (nm : Nat) (a : Agreed)
    {p : List Event} (hnp : NoProc p) (x : Rx) (t : Nat) (hxt : x.t = t) :
    AckDeadlinesOkCalls log nm a (p ++ [Event.received x]) ∧
    ∀ idx r, (p ++ [Event.received x])[idx]? = some (Event.received r) →
      needsAck a ((p ++ [Event.received x]).take idx) r = true → r.t + ackDelayMs ≤ t →
      ∃ k tx, idx < k ∧ k < (p ++ [Event.received x]).length ∧
        (p ++ [Event.received x])[k]? = some (Event.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((p ++ [Event.received x]).take idx) r tx = true := by
  have hold : ∀ idx r, idx < p.length → (p ++ [Event.received x])[idx]? = some (Event.received r) →
      needsAck a ((p ++ [Event.received x]).take idx) r = false := by
    intro idx r hlt hget
    rw [List.getElem?_append_left hlt] at hget
    exact needsAck_np a _ r (hnp r (rx_mem_of_getElem? hget))
  have hidx : ∀ idx r, (p ++ [Event.received x])[idx]? = some (Event.received r) →
      needsAck a ((p ++ [Event.received x]).take idx) r = true → idx = p.length ∧ r = x := by
    intro idx r hget hna
    have hlen : idx < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hget).1
      simpa using this
    by_cases hlt : idx < p.length
    · rw [hold idx r hlt hget] at hna; cases hna
    · have heq : idx = p.length := by omega
      subst heq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hget
      exact ⟨rfl, hget.symm⟩
  refine ⟨?_, ?_⟩
  · intro i j r hij hget hna hdue
    obtain ⟨rfl, rfl⟩ := hidx i r hget hna
    obtain ⟨e, he, -⟩ := hdue
    have := (List.getElem?_eq_some_iff.mp he).1
    simp at this
    omega
  · intro idx r hget hna hdue
    obtain ⟨rfl, rfl⟩ := hidx idx r hget hna
    unfold ackDelayMs at hdue
    omega

/-- The SYN option agreement after a received segment on a SYN-SENT log: our
SYNs are unchanged. -/
theorem crossing_syns {p : List Event} (hnp : NoProc p) (x : Rx)
    (hours : crossingSyns p = false →
      ∀ s1 ∈ ourSyns p, ∀ s2 ∈ ourSyns p, s1.wsValues.isEmpty = s2.wsValues.isEmpty) :
    crossingSyns (p ++ [.received x]) = false →
      ∀ s1 ∈ ourSyns (p ++ [.received x]), ∀ s2 ∈ ourSyns (p ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
  intro _
  have hcross : crossingSyns p = false := by
    unfold crossingSyns
    have hrx : (rxs p).any (fun r => r.seg.isInitialSyn && r.d.action == .process) = false := by
      rw [List.any_eq_false]
      intro r hr
      simp [beq_false_of_ne (hnp r hr)]
    rw [hrx, Bool.and_false]
  rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  exact hours hcross

/-- The record's last log after the crossing `<SYN>`: the processed arrival
appended, under the `Agreed` `a'` the peer's SYN fixes. -/
def crossingInc (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) : Inc Msg :=
  { TcpLayerTopDataGeneralGoLog.procInc inc [.received x m] with agreed := a' }

/-- A segment without the ACK bit acknowledges nothing. -/
theorem acksNew_of_no_ack (a : Agreed) (p : List Event) {x : Rx} (noAck : x.seg.header.flags.ack = false) :
    acksNew a p x = false := by
  have same (u : UInt32) : lt32 u u = false := TcpLayerTopHandshakePreEstRxTrace.lt32_self_false u
  unfold acksNew sndState
  rw [withPrefix_snoc_inv, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, sndStep, noAck, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> exact same _

theorem crossingInc_entries (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    entries (crossingInc inc a' x m).log = entries inc.log ++ [.received x m] :=
  TcpLayerTopDataGeneralGoLog.procInc_entries inc [.received x m]

theorem crossingInc_proto (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (crossingInc inc a' x m).proto = inc.proto ++ [.received x] := by
  show proj (entries (crossingInc inc a' x m).log) = proj (entries inc.log) ++ [.received x]
  rw [crossingInc_entries, TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
  rfl

variable {M Bf Rn Rw Ow : Type}

/-- The host step of a crossing `<SYN>` on a SYN-SENT row whose SYN was sent:
the row `row'` the native arrival writes back, the record's last log
`crossingInc inc a' x m`. -/
theorem synSent_crossing_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {a' : Agreed}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (values : TcpLayerTopInv.FirstOf a' x.seg)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    -- Named: the record's reads after the event, with the new `Agreed`.
    (hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [procEv (slotRecordId at_ row) inc.pair x m]))
      (Function.update cs (slotRecordId at_ row) (init ++ [crossingInc inc a' x m])) (tcpCookieTags cookieKey))
    -- Host-state update on `s'` (`take_general_synSent_crossing`):
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (row'.reports.pending || (row.reports.pending || s.reports_owed)))
    (hs'_adv : s'.advice_owed = (row.retrans.negative_advice_owed || s.advice_owed))
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    -- The row after the arrival (`arrive_syn_sent_crossing_facts` and its frame):
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hst' : row'.state = .SynReceived)
    (hnow' : row'.now.val = s'.clock.val)
    (step : TcpEffect.TimerStep row' { row with now := row'.now })
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrep_row : row'.reports = row.reports)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    -- Named: every per-slot clause for the row after the arrival.
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu s'
      (l ++ [procEv (slotRecordId at_ row) inc.pair x m]) at_ row' (crossingInc inc a' x m))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let es := [procEv (slotRecordId at_ row) inc.pair x m]
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hps : peerSyn inc.proto = none :=
    TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hst hmatch0
  have hinc_mem : inc ∈ cs (slotRecordId at_ row) := by rw [hcs_nm]; simp
  obtain ⟨net0, -, -, htr0⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnp : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
      htr0.events_ok hps
  have hproto := crossingInc_proto inc a' x m
  have hpending : row'.reports.pending = row.reports.pending := by rw [hrep_row]
  have hrows_rep : rowPendingReports row' = rowPendingReports row := by
    unfold rowPendingReports; rw [hrep_row]
  have hrep_eq : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending) := by
    rw [hs'_rep, hpending]
    cases row.reports.pending <;> cases s.reports_owed <;> rfl
  have hadv_eq : s'.advice_owed = s.advice_owed := by
    rw [hs'_adv]
    cases hro : s.advice_owed with
    | true => exact Bool.or_true _
    | false =>
      have := hrel.host_queue.advice_owed_sound hro at_ row hslot
      rw [this]; rfl
  have notInherited : row.reopen.from_tw ≠ true := by
    intro inherited
    have active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
      ⟨hslot, by rw [hst]; nofun, by rw [hcs_nm]; simp, hmatch0⟩
    obtain ⟨synReceived, _, _⟩ := hRows.reopen_saved_sync at_ row inc active inherited
    rw [hst] at synReceived
    cases synReceived
  rw [← waitedRow_syn ((hok.syn_una_iss_sync (by rw [hst']; trivial)).1 (.inr hst'))] at hs'_at
  refine TcpLayerTopDataGeneralProcHost.arrive_process_step_rel (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) (rest := []) (urg := none)
    (handoffIssued := fun inherited => (notInherited inherited).elim)
    (pawsKept := hok.paws (by rw [hst']; trivial) (by rw [hst']; nofun))
    (agreedKept := fun seen => by rw [hps] at seen; cases seen)
    (takesFirst := fun none_ => by rw [hproto]; exact .of_arrival none_ values)
    (refused := fun _ other => absurd hst' other)
    (step := step) (burst := ⟨[], crossingInc_entries _ _ _ _, fun _ h0 => nomatch h0⟩)
    (closing := fun _ => TcpLayerTopInv.TwLive.of_ne (by rw [hst']; intro h0; cases h0))
    (cs' := Function.update cs (slotRecordId at_ row) (init ++ [crossingInc inc a' x m]))
    (inc' := crossingInc inc a' x m)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hxt hb
    (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0) (fun _ h0 => by cases h0)
    (by simp) (fun n hn => by simp [hn]) hR' rfl ?_ ?_
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hrep_eq hadv_eq hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hgen hends (by rw [hst']; intro h0; cases h0)
    (by rw [hst']; intro h0; cases h0) hnow' hdef' (fun _ => ⟨hpending, hrows_rep⟩)
    (fun _ h0 => by cases h0) hadv_row hok
  · rw [hproto]
    exact crossing_syns hnp x hmatch0.our_syns_ws.1
  · intro _
    rw [hproto]
    exact (fun h => ⟨h.1, fun idx r hi hn hle => Or.inl (h.2 idx r hi hn hle)⟩)
      (crossing_acks _ _ _ hnp x _ hxt)

#print axioms synSent_crossing_step_rel

end TcpLayerTopHandshakeSynSentCrossingStep
