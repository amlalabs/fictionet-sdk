import TcpLayerTopRowReads
import TcpLayerTopHandshakeSynSentCrossingRow
import TcpLayerTopCloseArriveSpec
import TcpLayerTopHandshakeSynSentAgreedBase

/-! # Producers of the awaited-crossing row reads (`TcpLayerTopRowReadsAwaited`)

The two `RowReads` clauses of a SYN-RECEIVED row awaiting the crossing SYN,ACK
of a simultaneous open (RFC 9293 section 3.10.7.3, SYN-SENT fourth check;
section 3.5, figure 8):

* `awaited_syns` (`AwaitedSyns`): the log's two initial SYNs are the row's
  (`PeerSynIrs`, `OurSynIss`);
* `reopened_settled` (`ReopenedSettled`): a row reopened from TIME-WAIT awaits
  no crossing SYN,ACK.

Producers:

* the SYN-SENT crossing step (`awaitedSyns_of_crossing`,
  `reopenedSettled_of_crossing`): a bare SYN moves a SYN-SENT row to
  SYN-RECEIVED with IRS := SEG.SEQ, ISS and SND.MAX kept, and the log gains
  the processed SYN, the first the log processed;
* the TIME-WAIT reopen step (`reopen_not_awaited`, `reopenedSettled_of_reopen`,
  `awaitedSyns_of_reopen`): `reopen_from_time_wait` starts a fresh incarnation,
  whose crossing marker is `Settled` (RFC 9293 section 3.6.1, RFC 6191);

and frames over the steps a SYN-RECEIVED row takes while it keeps its IRS, ISS
and SND.MAX: arrivals that process no initial SYN (`peerSynIrs_append`),
transmissions without SYN (`ourSynIss_append_noSyn`), and a retransmitted
SYN,ACK that stays within SND.MAX - ISS (`ourSynIss_snoc_synAck`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerTopRowReadsAwaited

section logs
variable {Bf Rn : Type}

theorem txs_append (xs ys : List Event) : txs (xs ++ ys) = txs xs ++ txs ys := by
  unfold txs; rw [List.filterMap_append]

/-! ## Frames over the log -/

/-- Arrivals that process no initial SYN keep the peer's first processed initial SYN. -/
theorem peerSynIrs_append {row row' : conn.Conn Bf Rn} {p q : List Event}
    (old : PeerSynIrs row p) (irs : row'.recv.irs = row.recv.irs)
    (hq : ∀ r ∈ rxs q, (r.seg.isInitialSyn && r.d.action == .process) = false) :
    PeerSynIrs row' (p ++ q) := by
  intro theirs h
  have hnone : (rxs q).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simp [hq r hr]
  rw [TcpLayerTopHandshakeSynSentAgreedBase.rxs_append', List.find?_append, hnone,
    Option.or_none] at h
  rw [irs]
  exact old theirs h

/-- Transmissions without SYN keep our first initial SYN and the span of its copies. -/
theorem ourSynIss_append_noSyn {row row' : conn.Conn Bf Rn} {p q : List Event}
    (old : OurSynIss row p) (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (hq : ∀ t ∈ txs q, t.seg.isSyn = false) : OurSynIss row' (p ++ q) := by
  have hnone : (txs q).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro t ht
    have hs := hq t ht
    unfold Segment.isSyn at hs
    simp [Segment.isInitialSyn, hs]
  have hfilter : ∀ s : UInt32,
      (txs q).filter (fun t => t.seg.isSyn && t.seg.header.seq == s) = [] := by
    intro s
    rw [List.filter_eq_nil_iff]
    intro t ht
    simp [hq t ht]
  intro ours h
  rw [txs_append, List.find?_append, hnone, Option.or_none] at h
  rw [txs_append, List.filter_append, hfilter, List.append_nil, iss, smax]
  exact old ours h

/-- A retransmitted SYN,ACK (a SYN that is not an initial one) whose span fits
SND.MAX - ISS keeps our first initial SYN and the span of its copies. -/
theorem ourSynIss_snoc_synAck {row row' : conn.Conn Bf Rn} {p : List Event} {t : Tx}
    (old : OurSynIss row p) (iss : row'.send.iss = row.send.iss)
    (smax : row.send.max.val ≤ row'.send.max.val)
    (notInit : t.seg.isInitialSyn = false)
    (len : t.seg.isSyn = true → t.seg.header.seq = UInt32.ofNat row.send.iss.val →
      t.seg.segLen ≤ row'.send.max.val - row'.send.iss.val) :
    OurSynIss row' (p ++ [.sent t]) := by
  have htx : txs (p ++ [.sent t]) = txs p ++ [t] := by
    rw [txs_append]; simp [txs, Event.tx?]
  intro ours h
  rw [htx, List.find?_append] at h
  have hnone : [t].find? (·.seg.isInitialSyn) = none := by simp [notInit]
  rw [hnone, Option.or_none] at h
  obtain ⟨hseq, hfold⟩ := old ours h
  refine ⟨by rw [iss]; exact hseq, ?_⟩
  rw [htx, List.filter_append, List.foldl_append, iss]
  rw [iss] at len
  have hle : row.send.max.val - row.send.iss.val ≤ row'.send.max.val - row.send.iss.val := by omega
  by_cases hin : (t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq) = true
  · have hf : [t].filter (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq) = [t] := by
      simp only [List.filter_cons, hin, ↓reduceIte, List.filter_nil]
    rw [hf, List.foldl_cons, List.foldl_nil]
    rw [Bool.and_eq_true, beq_iff_eq] at hin
    have ht := len hin.1 (hin.2.trans hseq)
    exact Nat.max_le.mpr ⟨Nat.le_trans hfold hle, ht⟩
  · have hf : [t].filter (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq) = [] := by
      simp only [List.filter_cons, hin, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
    rw [hf, List.foldl_nil]
    exact Nat.le_trans hfold hle

/-- A SYN-RECEIVED step whose log gains no processed initial SYN and no SYN of ours, on a
row that keeps its state, marker, IRS, ISS and SND.MAX (a dropped or challenged arrival, an
ACK this end sends) keeps `awaited_syns`. -/
theorem awaitedSyns_append {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {q : List Event}
    (old : AwaitedSyns row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (irs : row'.recv.irs = row.recv.irs) (iss : row'.send.iss = row.send.iss)
    (smax : row'.send.max = row.send.max) (hproto : inc'.proto = inc.proto ++ q)
    (hrx : ∀ r ∈ rxs q, (r.seg.isInitialSyn && r.d.action == .process) = false)
    (htx : ∀ t ∈ txs q, t.seg.isSyn = false) : AwaitedSyns row' inc' := by
  have hsyns : ourSyns (inc.proto ++ q) = ourSyns inc.proto := by
    unfold ourSyns
    rw [txs_append, List.map_append, List.filter_append]
    have hnil : (List.map (·.seg) (txs q)).filter (·.isSyn) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      simp [htx t ht]
    rw [hnil, List.append_nil]
  have passive : passiveOpen inc'.proto = passiveOpen inc.proto := by
    unfold passiveOpen
    rw [hproto, hsyns]
  refine awaitedSyns_of_same old state marker passive (fun syns => ?_)
  rw [hproto]
  exact ⟨peerSynIrs_append syns.1 irs hrx, ourSynIss_append_noSyn syns.2 iss smax htx⟩

end logs

/-! ## The SYN-SENT crossing step -/

section crossing
variable {Bf Rn : Type}

/-- The crossing `<SYN>` is the first SYN the log processes: on a SYN-SENT log
that processed nothing (`NoProc`), it carries the new row's IRS. -/
theorem peerSynIrs_snoc_crossing {row : conn.Conn Bf Rn} {p : List Event} {x : Rx}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc p) (hact : x.d.action = .process)
    (hinit : x.seg.isInitialSyn = true) (hirs : x.seg.header.seq = UInt32.ofNat row.recv.irs.val) :
    PeerSynIrs row (p ++ [.received x]) := by
  intro theirs h
  have hnone : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simp [beq_false_of_ne (hnp r hr)]
  have hx : rxs [Event.received x] = [x] := by simp [rxs, Event.rx?]
  rw [TcpLayerTopHandshakeSynSentAgreedBase.rxs_append', List.find?_append, hnone,
    Option.none_or, hx] at h
  have hpx : ([x] : List Rx).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = some x := by
    simp [hinit, hact]
  rw [hpx] at h
  obtain rfl := Option.some.inj h
  exact hirs

/-- **`awaited_syns` at the SYN-SENT crossing step.** The SYN-SENT row `row`
whose SYN went with its ISS (`ours`) takes a bare SYN `x` (the log's first
processed one): the SYN-RECEIVED row `after` has IRS = SEG.SEQ and keeps ISS
and SND.MAX (`arrive_syn_sent_crossing_facts`), against the log that gained `x`
(`crossingInc_proto`). -/
theorem awaitedSyns_of_crossing {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {sg : arrive.Seg}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hact : x.d.action = .process) (hinit : x.seg.isInitialSyn = true)
    (hseq : x.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hirs : after.incarnation.recv.irs.val = seq.CYCLE.val + sg.seq.val)
    (hiss : after.incarnation.send.iss = row.incarnation.send.iss)
    (hmax : after.incarnation.send.max = row.incarnation.send.max)
    (ours : OurSynIss row inc.proto) : AwaitedSyns after inc' := by
  have hcycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  refine awaitedSyns_of_syns ?_ ?_
  · rw [hproto]
    refine peerSynIrs_snoc_crossing hnp hact hinit ?_
    rw [hseq]
    show UInt32.ofNat sg.seq.val = UInt32.ofNat after.incarnation.recv.irs.val
    rw [hirs, TcpLayerArrive.ofNat32_eq, hcycle]
    omega
  · rw [hproto]
    refine ourSynIss_of_same ours hiss hmax ?_
    rw [txs_append]
    simp [txs, Event.tx?]

/-- **`reopened_settled` at the SYN-SENT crossing step**: the active open's row is not
reopened from TIME-WAIT (`crossing_syn_recv_fields`'s `htw`). -/
theorem reopenedSettled_of_crossing {after : conn.Conn Bf Rn}
    (htw : after.reopen.from_tw = false) : ReopenedSettled after :=
  reopenedSettled_of_not_from_tw htw

/-- **`awaited_open` at the SYN-SENT crossing step.** A SYN-SENT log that
processed nothing (`NoProc`) and whose SYNs are all initial, with some SYN
sent, takes the bare SYN `x` (processed, initial): the log is the crossing's.
The row half (no send shift without scaling) is the native agreement's
(`TcpLayerTopHandshakeSynSentCrossingCompose.send_shift_off_after_active_crossing`). -/
theorem awaitedOpen_of_crossing {after : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hinit : x.seg.isInitialSyn = true)
    (hours : ∀ s ∈ ourSyns inc.proto, s.isInitialSyn = true) (hsent : ourSyns inc.proto ≠ [])
    (hshift : after.agreed.scaling = .Off → after.agreed.send_shift.val = 0) :
    AwaitedOpen after inc' := by
  intro _ _
  refine ⟨?_, hshift⟩
  rw [hproto]
  have hos : ourSyns (inc.proto ++ [.received x]) = ourSyns inc.proto := by
    unfold ourSyns
    rw [txs_append]
    simp [txs, Event.tx?]
  refine ⟨?_, ?_, ?_⟩
  · unfold passiveOpen
    rw [hos]
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hsent
    simp only [Bool.not_eq_false']
    exact List.any_eq_true.mpr ⟨s, hs, hours s hs⟩
  · intro r hr hp
    rw [TcpLayerTopHandshakeSynSentAgreedBase.rxs_append'] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact absurd hp (hnp r hr)
    · have hx : rxs [Event.received x] = [x] := by simp [rxs, Event.rx?]
      rw [hx, List.mem_singleton] at hr
      subst hr
      exact hinit
  · intro s hs
    rw [hos] at hs
    exact hours s (List.mem_of_mem_head? hs)

end crossing

/-! ## The TIME-WAIT reopen step -/

section reopen
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `reopen_from_time_wait` leaves awaits no crossing SYN,ACK: its cold send
state is `SendCold::EMPTY` (but the timestamp offset), whose marker is `Settled`. -/
theorem reopen_not_awaited (lwB : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.incarnation.send_cold.crossing ≠ .Awaited := by
  obtain ⟨d, hd, facts⟩ :=
    TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  rw [h] at hd
  obtain rfl := TcpLayerArrive.ok_inj hd
  have hsc := facts.send_cold
  change c'.send_cold.crossing ≠ .Awaited
  rw [hsc]
  simp [conn.SendCold.EMPTY]

/-- **`reopened_settled` at the TIME-WAIT reopen step.** -/
theorem reopenedSettled_of_reopen (lwB : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    ReopenedSettled c' :=
  reopenedSettled_of_not_awaited (reopen_not_awaited iR iM eR eM lwB c c' decoded seg ends now h)

/-- **`awaited_syns` at the TIME-WAIT reopen step**, against any log. -/
theorem awaitedSyns_of_reopen (lwB : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c')
    (inc : Inc Msg) : AwaitedSyns c' inc :=
  awaitedSyns_of_not_awaited (reopen_not_awaited iR iM eR eM lwB c c' decoded seg ends now h)

end reopen

end TcpLayerTopRowReadsAwaited

#print axioms TcpLayerTopRowReadsAwaited.peerSynIrs_append
#print axioms TcpLayerTopRowReadsAwaited.ourSynIss_append_noSyn
#print axioms TcpLayerTopRowReadsAwaited.ourSynIss_snoc_synAck
#print axioms TcpLayerTopRowReadsAwaited.awaitedSyns_append
#print axioms TcpLayerTopRowReadsAwaited.peerSynIrs_snoc_crossing
#print axioms TcpLayerTopRowReadsAwaited.awaitedSyns_of_crossing
#print axioms TcpLayerTopRowReadsAwaited.reopenedSettled_of_crossing
#print axioms TcpLayerTopRowReadsAwaited.reopen_not_awaited
#print axioms TcpLayerTopRowReadsAwaited.reopenedSettled_of_reopen
#print axioms TcpLayerTopRowReadsAwaited.awaitedSyns_of_reopen
#print axioms TcpLayerTopRowReadsAwaited.awaitedOpen_of_crossing
