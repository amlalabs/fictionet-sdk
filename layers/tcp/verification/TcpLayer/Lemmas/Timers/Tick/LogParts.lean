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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickLogParts`): one record's log grows

Pieces for `TcpLayerTopTimersTickFrameLog`: the host log `l` grows by events `es`
that the host reads as non-OPEN events of one record `nm` (`toHostLog es =
xs.map (HostEv.conn nm)`). Every other record keeps its events and its OPEN
bindings, so its rows keep matching their logs (`rmi_append_conns`), its slot facts
carry over (`slotInv_append_other`), and the facts of its ended logs carry over
(`closedIncOk_append`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickFrameRe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The facts `RowsInv` asks of every log of a record (`reopen_no_syn_data`,
`listen_start_clean`, `all_syns_ws`). -/
def IncFacts (inc : Inc Msg) : Prop :=
  (∀ y m, (inc.start = .reopened ∧
    inc.carried.getLast? = some (.entry (.received y m))) →
    y.d.queued = [] ∧ y.seg.header.flags.fin = false) ∧
  (TcpProtoSpec.nextStart inc.toConn = .listen →
    TcpProtoSpec.proj (TcpProtoSpec.entries
      (TcpProtoSpec.startPrefix inc.agreed inc.log)) = []) ∧
  (TcpProtoSpec.crossingSyns inc.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty))

end TcpLayerTopTimersTickFrameRe

namespace TcpLayerTopTimersTickLogParts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem ClosedIncOk.of_ended {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {net : Network}
    (endedNow : ended inc.proto = true) (route : network inc.pair = some net)
    (replies : owedReplies inc.agreed inc.proto = [])
    (aborts : pendingAbort inc.agreed inc.proto = false)
    (done : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (resends : RetransmittedOnExpiry inc.agreed (entries inc.log))
    (opened : ActiveOpenSentOk net inc.agreed (entries inc.log))
    (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) →
      AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧ FinishedAckOkCalls l nm inc.agreed inc.proto) :
    ClosedIncOk config key cookieKey deviceMtu l nm inc :=
  ⟨endedNow, ⟨net, route, replies, aborts, fun _ => endedNow, done,
    fun _ => Or.inr endedNow, fun _ => endedNow, resends, opened⟩, timed⟩

theorem awaitsAt_append_conns (n nm : Nat) (L : List (HostEv Msg)) :
    ∀ (xs : List (Tagged Msg)), (∀ x ∈ xs, x.ev.isOpen = false) →
      awaitsAt n (L ++ xs.map (HostEv.conn nm)) = awaitsAt n L
  | [], _ => by simp
  | x :: xs, hx => by
    have h1 := awaitsAt_append_conns n nm (L ++ [HostEv.conn nm x]) xs
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    rw [List.append_assoc] at h1
    simp only [List.singleton_append] at h1
    rw [List.map_cons, h1]
    exact TcpLayerTopRecoverable.awaitsAt_snoc n nm x L (hx x List.mem_cons_self)

theorem subLog_append_conns_ne {n nm : Nat} (hne : n ≠ nm) (L : List (HostEv Msg))
    (xs : List (Tagged Msg)) :
    subLog n (L ++ xs.map (HostEv.conn nm)) = subLog n L := by
  rw [TcpLayerTopRecoverable.subLog_append]
  have : subLog n (xs.map (HostEv.conn nm)) = [] := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hne' : ¬ nm = n := fun h => hne h.symm
      simp only [List.map_cons, subLog, hne', ↓reduceIte]
      exact ih
  rw [this, List.append_nil]

theorem names_subset_append (L M : List (HostEv Msg)) {n : Nat} (h : n ∈ names L) :
    n ∈ names (L ++ M) := by
  rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ h

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A row keeps matching its log when the host log grows by non-OPEN events of a
record `nm`, unless it is a LISTEN row of `nm` itself. -/
theorem rmi_append_conns
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm n : Nat} {xs : List (Tagged Msg)}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hhost : toHostLog es = xs.map (HostEv.conn nm))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hlisten : row.state = .Listen → n ≠ nm)
    (hm : RowMatchesInc deviceMtu lwB lwE l n row inc) :
    RowMatchesInc deviceMtu lwB lwE (l ++ es) n row inc := by
  have hL : toHostLog (l ++ es) = toHostLog l ++ xs.map (HostEv.conn nm) := by
    rw [toHostLog_append, hhost]
  have haw : awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := by
    rw [hL]; exact awaitsAt_append_conns n nm _ xs hxopen
  exact
    { hm with
      in_names := by rw [hL]; exact names_subset_append _ _ hm.in_names
      listen_sync := fun hlis => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hlis
        have hsub : subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := by
          rw [hL]; exact subLog_append_conns_ne (hlisten hlis) _ _
        exact ⟨h1, h2, h3, by rw [haw]; exact h4, h5, by rw [hsub]; exact h6⟩
      passive_binding_sync := by rw [haw]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun h1 h2 => by
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hm.syn_recv_listen_carried h1 h2
        exact ⟨c1, c2, c3, c4, by rw [haw]; exact c5, c6⟩ }

/-- Back from the grown log: own events at a time no earlier than the log's latest
keep recoverability as it was before them. -/
theorem recoverable_back_list {receiveBytes : Usize} {key' : Std.Array U8 32#usize} {t : Nat} :
    ∀ (es l : List (CallsEv Msg)),
      (∀ e ∈ es, (tcpHostForm receiveBytes deviceMtu key' (tcpCookieTags cookieKey)).Own e) →
      (∀ e ∈ es, e.time = some t) →
      (tcpHostForm receiveBytes deviceMtu key' (tcpCookieTags cookieKey)).latest l ≤ t →
      (tcpHostForm receiveBytes deviceMtu key' (tcpCookieTags cookieKey)).Recoverable (l ++ es)
        ((tcpHostForm receiveBytes deviceMtu key' (tcpCookieTags cookieKey)).latest (l ++ es)) →
      (tcpHostForm receiveBytes deviceMtu key' (tcpCookieTags cookieKey)).Recoverable l ((tcpHostForm receiveBytes deviceMtu key' (tcpCookieTags cookieKey)).latest l)
  | [], l, _, _, _, h => by simpa using h
  | e :: rest, l, hown, htime, hle, h => by
    have hle' : (tcpHostForm receiveBytes deviceMtu key' (tcpCookieTags cookieKey)).latest (l ++ [e]) ≤ t := by
      rw [TcpLayerTopTimersReset.latest_append,
        TcpLayerTopTimersReset.latest_singleton _ _ t (htime e List.mem_cons_self)]
      omega
    have h1 := recoverable_back_list rest (l ++ [e])
      (fun x hx => hown x (List.mem_cons_of_mem _ hx))
      (fun x hx => htime x (List.mem_cons_of_mem _ hx)) hle'
      (by simpa [List.append_assoc] using h)
    exact TcpLayerTopTimersReset.recoverable_back_of_own (hown e List.mem_cons_self)
      (htime e List.mem_cons_self) hle h1

theorem closedIncOk_append {l es : List (CallsEv Msg)} {n : Nat} {inc : Inc Msg}
    (hback : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l))
    (h : ClosedIncOk config key cookieKey deviceMtu l n inc) : ClosedIncOk config key cookieKey deviceMtu (l ++ es) n inc := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun hrec => by
    obtain ⟨ha, hf⟩ := h3 (hback hrec)
    exact ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
      TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩

/-- The slot facts of a row of another record carry over to the grown log. -/
theorem slotInv_append_other_mono {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {nm : Nat} {xs : List (Tagged Msg)} {clk clk' : U64} {ro ro' ao ao' : Bool}
    {j : Usize} {r : conn.Conn Bf Rn}
    (hhost : toHostLog es = xs.map (HostEv.conn nm))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hne : slotRecordId j r ≠ nm)
    (hcs : cs' (slotRecordId j r) = cs (slotRecordId j r))
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao j r)
    (hclk : clk.val ≤ clk'.val) (hro : ro = true → ro' = true) (hao : ao = true → ao' = true) :
    SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) clk' ro' ao' j r := by
  have h0 := TcpLayerTopTimersTickFrame.slotInv_host_mono h hclk hro hao
  have hrmi : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r) r inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId j r) r inc :=
    fun inc hm => rmi_append_conns hhost hxopen (fun _ => hne) hm
  have hback : ∀ inc, ActiveAt deviceMtu laws cs' (l ++ es) j r inc → ActiveAt deviceMtu laws cs l j r inc := by
    intro inc ⟨hst, hlast, _⟩
    rw [hcs] at hlast
    exact ⟨hst, hlast, rmi_last_of_slot h hst hlast⟩
  refine
    { h0 with
      slot_wf := ?_
      reopen_saved_sync := fun inc ha htw => h0.reopen_saved_sync inc (hback inc ha) htw
      rto_floor := fun inc ha => h0.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha => h0.persist_floor inc (hback inc ha)
      persist_at_una := fun inc ha => h0.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h0.time_wait_exact inc (hback inc ha)
      owed_conn_replies := fun inc ha => h0.owed_conn_replies inc (hback inc ha)
      active_open_syn_due := fun inc ha => h0.active_open_syn_due inc (hback inc ha)
      ack_deadline_armed := fun inc idx rx ha hrx hneed hnot => by
        obtain ⟨b1, b2, b3, hr⟩ := h0.ack_deadline_armed inc idx rx (hback inc ha) hrx hneed hnot
        refine ⟨b1, b2, b3, ?_⟩
        rcases hr with ha1 | ⟨hb1, hb2, hdef | hc⟩ | hc1
        · exact Or.inl ha1
        · exact Or.inr (Or.inl ⟨hb1, hb2,
            Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr hc⟩)
        · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun inc t0 ha => h0.unacked_rto_armed inc t0 (hback inc ha)
      unacked_retransmit_armed := fun inc ha => h0.unacked_retransmit_armed inc (hback inc ha)
      zwp_armed := fun inc b ha => h0.zwp_armed inc b (hback inc ha)
      fin_queued_progress := fun inc ha => h0.fin_queued_progress inc (hback inc ha)
      fin_queued_ready := fun inc ha => h0.fin_queued_ready inc (hback inc ha)
      unsent_progress := fun inc ha => h0.unsent_progress inc (hback inc ha)
      pending_report_pullable := fun inc ha => h0.pending_report_pullable inc (hback inc ha) }
  have hli := h0.slot_wf.listener
  have hft := h0.slot_wf.connected
  refine { h0.slot_wf with
      listener := fun hl => ?_
      connected := fun hf => ?_ }
  · obtain ⟨a, inc, b, hm, c⟩ := hli hl
    exact ⟨a, inc, by rw [hcs]; exact b, hrmi inc hm, c⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, by rw [hcs]; exact b,
      hrmi inc hm, c⟩

theorem slotInv_append_other {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {nm : Nat} {xs : List (Tagged Msg)} {clk clk' : U64} {ro ro' ao ao' : Bool}
    {j : Usize} {r : conn.Conn Bf Rn}
    (hhost : toHostLog es = xs.map (HostEv.conn nm))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hne : slotRecordId j r ≠ nm)
    (hcs : cs' (slotRecordId j r) = cs (slotRecordId j r))
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao j r)
    (hclk : clk' = clk) (hro : ro = true → ro' = true) (hao : ao = true → ao' = true) :
    SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) clk' ro' ao' j r := by
  exact slotInv_append_other_mono hhost hxopen hne hcs h
    (Nat.le_of_eq (congrArg UScalar.val hclk.symm)) hro hao

end

end TcpLayerTopTimersTickLogParts
