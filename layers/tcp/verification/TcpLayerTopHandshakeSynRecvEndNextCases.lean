import TcpLayerTopHandshakeSynRecvEndNextRel
import TcpLayerTopHandshakeSynRecvEndNextArrive
import TcpLayerTopHandshakeSynRecvEndNextListenSlot
import TcpLayerTopHandshakeSynRecvEndNextRestoreSlot

/-! # A SYN-RECEIVED row's `toListen` arrival: the two `TcpTopRel` steps

RFC 9293 §3.10.7.4 (second and fourth checks), RFC 6191 and §3.6.1 MAY-2.

* `arrive_toListen_listen_step_rel`: a passive SYN-RECEIVED row goes back to
  LISTEN (`arrive.Conn.listen_again`); the record's next log is `listenNext`.
* `arrive_toListen_restore_step_rel`: a SYN-RECEIVED row reopened from
  TIME-WAIT goes back to TIME-WAIT (`arrive.Conn.restore_time_wait`); the next
  log is `resumedNext`, the TIME-WAIT log without the SYN that reopened it.

Both conclude `TcpTopRel`, `At` and `OnTime` after the arrival's host event.
The next log's ACK deadlines: none for the LISTEN log (`listenNext_ack`); the
TIME-WAIT log's own for the resumed one (`resumedNext_ack`), from the closed
TIME-WAIT log's deadlines and its ACKs.

The hypotheses after `hrecv` are the open items on the board (Worker 2, 18:05,
18:15 and 18:27): the invariant facts `TcpLayerTopInv` does not keep yet and
the fields `restore_time_wait` does not set yet.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvEndNextHost
open TcpLayerTopHandshakeSynRecvEndNextRows TcpLayerTopHandshakeSynRecvToListen
open TcpLayerTopHandshakeSynRecvResumed TcpLayerTopHandshakeSynRecvEndNextListen
open TcpLayerTopHandshakeSynRecvEndNextListenSlot TcpLayerTopHandshakeSynRecvEndNextResumed
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot TcpLayerTopHandshakeSynRecvEndNextRel
open TcpLayerTopHandshakeSynRecvEndNextArrive TcpLayerTopDataKept TcpLayerTopDataRfc
open TcpLayerTopDataRelOnTime

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextCases

/-! ## The next log's ACK deadlines -/

theorem listenNext_ack {l : List (CallsEv Msg)} {nm t : Nat} (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (hP : (listenNext inc x m).proto = []) :
    AckDeadlinesOkCalls l nm (listenNext inc x m).agreed (listenNext inc x m).proto ∧
    ∀ idx r, (listenNext inc x m).proto[idx]? = some (.received r) →
      needsAck (listenNext inc x m).agreed ((listenNext inc x m).proto.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (listenNext inc x m).proto.length ∧
        (listenNext inc x m).proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx (listenNext inc x m).agreed
          ((listenNext inc x m).proto.take idx) r tx = true) ∨
      AckDeferredBelow l nm r := by
  rw [hP]
  exact ⟨fun i _ _ _ hi => by simp at hi, fun idx _ hidx => by simp at hidx⟩

/-- The resumed TIME-WAIT log meets its ACK deadlines: every arrival in it that
needs an ACK has one (`hnoack`), and the TIME-WAIT log before the reopening
SYN met its deadlines (`hprev`). -/
theorem resumedNext_ack {l l' : List (CallsEv Msg)} {nm t : Nat} (prev inc : Inc Msg)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hsub : ∀ e ∈ l, e ∈ l')
    (hprev : AckDeadlinesOkCalls l nm prev.agreed prev.proto)
    (hnoack : ∀ idx rx, prev.proto.dropLast[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck prev.agreed (prev.proto.dropLast.take idx) rx = true →
      ∃ k tx, idx < k ∧ prev.proto.dropLast[k]? = some (.sent tx) ∧
        TcpProtoSpec.acksRx prev.agreed (prev.proto.dropLast.take idx) rx tx = true) :
    AckDeadlinesOkCalls l' nm (resumedNext prev inc).agreed (resumedNext prev inc).proto ∧
    ∀ idx r, (resumedNext prev inc).proto[idx]? = some (.received r) →
      needsAck (resumedNext prev inc).agreed ((resumedNext prev inc).proto.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (resumedNext prev inc).proto.length ∧
        (resumedNext prev inc).proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx (resumedNext prev inc).agreed
          ((resumedNext prev inc).proto.take idx) r tx = true) ∨
      AckDeferredBelow l' nm r := by
  have hP : (resumedNext prev inc).proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hA : (resumedNext prev inc).agreed = prev.agreed := rfl
  rw [hP, hA]
  set p := prev.proto.dropLast with hp_def
  have hsplit : prev.proto = p ++ [prev.proto.getLast?.getD (.received y)] := by
    have hne : prev.proto ≠ [] := by
      intro h0
      have : prev.proto.dropLast = (proj (entries prev.log)).dropLast := rfl
      have hpl := proj_entries_dropLast_rx prev.log y my hlast
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
      have : proj (entries prev.log) = proj (entries ys) ++ [.received y] := by
        rw [hys, Uniq.entries_append, Uniq.proj_append]; simp [entries, proj, Entry.event?]
      have h1 : prev.proto = proj (entries prev.log) := rfl
      rw [h1, this] at h0; simp at h0
    rw [hp_def, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact (List.dropLast_append_getLast hne).symm
  have hget : ∀ {k : Nat}, k < p.length → prev.proto[k]? = p[k]? := by
    intro k hk; rw [hsplit]; exact List.getElem?_append_left hk
  have htake : ∀ {k : Nat}, k ≤ p.length → prev.proto.take k = p.take k := by
    intro k hk; rw [hsplit]; exact List.take_append_of_le_length hk
  have hdead : ∀ i j r, i < j → j < p.length → p[i]? = some (.received r) →
      needsAck prev.agreed (p.take i) r = true →
      (∃ e, p[j]? = some e ∧ r.t + ackDelayMs ≤ e.time) →
      (∃ k t, i < k ∧ k < j ∧ p[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx prev.agreed (p.take i) r t = true) ∨
      AckDeferredBelow l' nm r := by
    intro i j r hij hjl hi hneeds ⟨e, he, hle⟩
    have hil : i < p.length := Nat.lt_trans hij hjl
    rcases hprev i j r hij (by rw [hget hil]; exact hi) (by rw [htake (Nat.le_of_lt hil)]; exact hneeds)
        ⟨e, by rw [hget hjl]; exact he, hle⟩ with ⟨k, tx, hik, hkj, hk, htx, hacks⟩ | hdb
    · left
      exact ⟨k, tx, hik, hkj, by rw [← hget (Nat.lt_trans hkj hjl)]; exact hk, htx,
        by rw [← htake (Nat.le_of_lt hil)]; exact hacks⟩
    · exact Or.inr (ackDeferredBelow_mono hsub hdb)
  refine ⟨?_, ?_⟩
  · intro i j r hij hi hneeds hd
    obtain ⟨e, he, hle⟩ := hd
    have hjl : j < p.length := (List.getElem?_eq_some_iff.mp he).1
    exact hdead i j r hij hjl hi hneeds ⟨e, he, hle⟩
  · intro idx r hidx hneeds _
    obtain ⟨k, tx, hik, hk, hacks⟩ := hnoack idx r hidx hneeds
    have hkl : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
    by_cases htx : tx.t < r.t + ackDelayMs
    · exact Or.inl ⟨k, tx, hik, hkl, hk, htx, hacks⟩
    · rcases hdead idx k r hik hkl hidx hneeds ⟨.sent tx, hk, by simp only [Event.time]; omega⟩ with
        ⟨k', tx', hik', hk'k, hk', htx', hacks'⟩ | hdb
      · exact Or.inl ⟨k', tx', hik', Nat.lt_trans hk'k hkl, hk', htx', hacks'⟩
      · exact Or.inr hdb


/-! ## The steps -/

/-- A passive SYN-RECEIVED row's `toListen` arrival returns it to LISTEN. -/
theorem arrive_toListen_listen_step_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some (listenRow row rs)))
    (hrs : rs.from_tw = false ∧ rs.tw_at_far = false)
    -- Open items (board, Worker 2, 18:05 and 18:15 / 18:27).
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false)
    (hawait : awaitsAt (slotRecordId at_ row)
        (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩)
    (hnres : inc.start.isResumed = false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  obtain ⟨h1, h2, h3⟩ := endNext_inc1 hR hRows hrel.clock_inv hslot hst (Or.inl hop) hcs_nm hm hact
    hxt hfits hretRoute hrecv
  have H := endNextStep_listen rs hR hRows hrel.clock_inv hslot hst hop htw hcs_nm hm hact hxt hfits
    hdispatch h1 h2 h3 hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother hat hrs
    hlisten hawait hnres
  exact endNext_step_rel H hrel hR hRows hNB hDue hb
    (fun _ => listenNext_ack inc x m (listenNext_proto hm hst hop htw x m))

/-- A SYN-RECEIVED row reopened from TIME-WAIT takes a `toListen` arrival and
returns to TIME-WAIT. -/
theorem arrive_toListen_restore_step_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some (restoredRow row tws mask w)))
    -- `restore_time_wait_spec`.
    (hw : w.val = row.reopen.saved.time_wait_at.val)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    -- Open items (board, Worker 2, 18:05 and 18:27).
    (hnres : inc.start.isResumed = false)
    (hshifts : row.reopen.saved.agreed.send_shift.val ≤ 14 ∧ row.reopen.saved.agreed.receive_shift.val ≤ 14)
    (hka : row.reopen.saved.keep_alive_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.keep_alive_ms.val ∧ row.reopen.saved.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut : row.reopen.saved.user_timeout_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.user_timeout_ms.val ∧ row.reopen.saved.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hmss : row.reopen.saved.agreed.receive_mss.val + 20 ≤ 1480)
    (hopen : ∀ pre prev, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
      phase prev.agreed prev.proto.dropLast = .synchronized ∧
      (sndState prev.agreed prev.proto.dropLast).synAcked = true ∧
      owedReplies prev.agreed prev.proto.dropLast = [] ∧
      (∀ idx rx, prev.proto.dropLast[idx]? = some (.received rx) →
        TcpProtoSpec.needsAck prev.agreed (prev.proto.dropLast.take idx) rx = true →
        ∃ k tx, idx < k ∧ prev.proto.dropLast[k]? = some (.sent tx) ∧
          TcpProtoSpec.acksRx prev.agreed (prev.proto.dropLast.take idx) rx tx = true) ∧
      (∀ t, row.now.val ≤ t →
        bytesSent prev.proto.dropLast t = bytesSent prev.proto.dropLast row.now.val) ∧
      (TcpProtoSpec.crossingSyns prev.proto.dropLast = false →
        (∀ s1 ∈ TcpProtoSpec.ourSyns prev.proto.dropLast, ∀ s2 ∈ TcpProtoSpec.ourSyns prev.proto.dropLast,
          s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
        (∀ s1 ∈ TcpProtoSpec.peerSyns prev.proto.dropLast, ∀ s2 ∈ TcpProtoSpec.peerSyns prev.proto.dropLast,
          s1.wsValues.isEmpty = s2.wsValues.isEmpty)) ∧
      (row.recv.unacknowledged.val ≤ (ackAllowance prev.agreed prev.proto.dropLast).1 ∧
        ((ackAllowance prev.agreed prev.proto.dropLast).2 = true → row.recv.unacknowledged = 0#u8)) ∧
      ((restoredRow row tws mask w).probes_unanswered.val ≤
          keepAlivesUnanswered prev.agreed prev.proto.dropLast ∧
        ((restoredRow row tws mask w).idle = conn.Idle.On →
          (∀ r ∈ (rxs prev.proto.dropLast).filter (fun r => r.d.action == .process),
            r.t ≤ (restoredRow row tws mask w).last_heard.val) ∧
          (∀ r ∈ (rxs prev.proto.dropLast).filter (fun r => r.d.action == .process),
            r.t ≤ (restoredRow row tws mask w).keep_alive_from.val) ∧
          (∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 →
            t0 ≤ (restoredRow row tws mask w).keep_alive_from.val))))
    (hcold : ColdMaskSound (restoredRow row tws mask w))
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) (restoredRow row tws mask w))
    (hkao : row.keep_alive_owed = conn.KeepAlive.No) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  set nm := slotRecordId at_ row with hnm_def
  have hne_cl : row.state ≠ .Closed := by rw [hst]; intro h0; cases h0
  have hact_row : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hm⟩
  obtain ⟨_, _, hreop, pre, prev, hcs_pp, hsv⟩ := savedTw_of_rowsInv hRows hact_row hftw
  have hinit : init = pre ++ [prev] := by
    have h0 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by rw [← hcs_nm, hcs_pp]; simp
    exact List.append_cancel_right h0
  subst hinit
  obtain ⟨hphase, hsynAcked, howedR, hnoack, hsent, hsyns, hunack, halive⟩ := hopen pre prev hcs_pp
  obtain ⟨h1, h2, h3⟩ := endNext_inc1 hR hRows hrel.clock_inv hslot hst (Or.inr hftw) hcs_nm hm hact
    hxt hfits hretRoute hrecv
  have H := endNextStep_restore tws mask w hR hRows hrel.clock_inv hslot hst hcs_pp hreop hsv hm hact
    hxt hfits hdispatch h1 h2 h3 hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother hat
    hw hmask hnres hshifts hka hut hphase hsynAcked howedR hnoack hsent hmss hsyns hcold hsack hkao
    hunack halive
  -- The TIME-WAIT log ended with the SYN that reopened it, and met its ACK deadlines.
  have hlk : Linked none ((pre ++ [prev, inc]).map Inc.toConn) := by
    have := (hR.1 nm hm.in_names).2.1
    rw [hcs_pp] at this
    exact this
  have hfol : Follows ((pre.getLast?.map Inc.toConn).or none) prev.toConn inc.toConn :=
    linked_last_follows none pre prev inc hlk
  obtain ⟨y, _, my, hlast, _⟩ : ∃ y z my, prev.log.getLast? = some (.entry (.received y my)) ∧
      inc.carried = [.entry (.received z my)] := by
    have h3' := hfol.2.2
    rw [show inc.toConn.start = .reopened from hreop] at h3'
    exact h3'
  have hprev_mem : prev ∈ cs nm := by rw [hcs_pp]; simp
  have hprev_end : ended prev.proto = true := by
    have hlk' : Linked none (((pre ++ [prev]) ++ [inc]).map Inc.toConn) := by simpa using hlk
    exact TcpLayerTopHandshakeSynRecvEndNextRows.linked_init_ended hlk' prev (by simp)
  have hno_prev : ¬ ActiveRowOwns mem laws s l nm prev := by
    rintro ⟨_, _, _, _, _, hm0⟩
    rw [hm0.not_ended] at hprev_end; cases hprev_end
  have hsub : ∀ e ∈ l, e ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
  refine endNext_step_rel H hrel hR hRows hNB hDue hb (fun hrec => ?_)
  have hrec_l : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l) :=
    recoverable_of_ge hrec (Nat.le_max_right _ _)
  have hprevAck := ((hRows.closed_inc_ended nm hm.in_names prev hprev_mem hno_prev).2.2 hrec_l).1
  exact resumedNext_ack prev inc y my hlast hsub hprevAck hnoack

#print axioms arrive_toListen_listen_step_rel
#print axioms arrive_toListen_restore_step_rel

end TcpLayerTopHandshakeSynRecvEndNextCases
