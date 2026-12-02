import TcpLayerTopHandshakeSynRecvCrossingRowLog
import TcpLayerTopHandshakeSynRecvCrossingRowNative

/-! # The SYN-RECEIVED crossing SYN,ACK: the final row's match

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: the SYN-RECEIVED
row awaiting the first SYN,ACK crossing its SYN answers it with an ACK (owed),
settles the crossing marker, and takes the options the crossed initial SYNs
left open (`crossing_syn_ack`). The record's last log gains the SYN,ACK as a
`.replyAck` arrival and is read from then on under the `Agreed` value `a'` it
completes (`crossingInc inc a' x m`).

* `finalRow row eff k`: the row the arrival leaves, an update of the row
  before it (the clock moved to `eff`, an ACK owed, the challenge counter and
  cold mask, and what `crossing_syn_ack` takes: `Took`).
* `RowFacts`: the facts of that update and of the decision the fields read.
* `crossingChanged`, `finalRow_parts`: the row parts the step changes, and
  that it keeps every other one.
* One theorem per field `rowMatchesInc_step` leaves (`crossingNeeds`), then
  `finalRow_rowMatchesInc`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataArriveRfcCore
open TcpLayerTopAgreedSameBase (Same)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentCrossingFields (crossingInc_agreed crossingInc_start)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvCrossingRowLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCrossingRowFields

/-! ## The final row -/

/-- What the step writes besides the clock and the owed ACK: the challenge
counter, the cold mask, and what `crossing_syn_ack` takes. -/
structure Took where
  ch : conn.ChallengeLimit
  mask : U8
  ts : U32
  sm : U64
  ss : U8
  rsh : U8
  st : conn.Stamps
  sc : conn.Scaling
  cmss : U64
  ccwnd : U64
  kact : Bool
  tsat : U64
  ecn : conn.Ecn
  ece : Bool

/-- The row the crossing SYN,ACK leaves. -/
def finalRow {Bf Rn : Type} (row : conn.Conn Bf Rn) (eff : U64) (k : Took) : conn.Conn Bf Rn :=
  { row with
    now := eff
    owes := true
    incarnation := { row.incarnation with
      ack_owed := true
      challenge := k.ch
      cold_mask := k.mask
      ts_recent := k.ts
      agreed := { row.incarnation.agreed with
        send_mss := k.sm, send_shift := k.ss, receive_shift := k.rsh, stamps := k.st,
        scaling := k.sc, ecn := k.ecn }
      congestion := { row.incarnation.congestion with mss := k.cmss, cwnd := k.ccwnd }
      karn := { row.incarnation.karn with active := k.kact }
      ecn := { row.incarnation.ecn with ece_owed := k.ece }
      recv_cold := { row.incarnation.recv_cold with ts_recent_at := k.tsat }
      send_cold := { row.incarnation.send_cold with crossing := .Settled } } }

/-- `crossing_syn_ack` turns window scaling on: it is off, the SYN,ACK carries
a Window Scale option. -/
def WsOn {Bf Rn : Type} (row : conn.Conn Bf Rn) (x : Rx) : Prop :=
  row.agreed.scaling = .Off ∧ (!x.seg.wsValues.isEmpty) = true

/-- On a SYN,ACK, `crossing_syn_ack`'s ECN test is the RFC 3168 section 6.1.1
"non-ECN-setup SYN-ACK" (any ECE and CWR other than ECE set, CWR clear). -/
theorem ecnTurnsOff_iff {sg : arrive.Seg} {sgm : Segment}
    (hf : sgm.header.flags = Flags.ofNat sg.flags.val) (hsa : sgm.isSynAck = true) :
    TcpLayerTopHandshakeSynRecvCrossingRowNative.EcnTurnsOff sg ↔ sgm.isNonEcnSetup = true := by
  unfold TcpLayerTopHandshakeSynRecvCrossingRowNative.EcnTurnsOff Segment.isNonEcnSetup
    Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck Segment.isInitialSyn
  unfold Segment.isSynAck at hsa ⊢
  unfold Segment.isSyn
  rw [hf] at hsa ⊢
  revert hsa
  cases (Flags.ofNat sg.flags.val).syn <;> cases (Flags.ofNat sg.flags.val).ack <;>
    cases (Flags.ofNat sg.flags.val).ece <;> cases (Flags.ofNat sg.flags.val).cwr <;> decide

/-- The facts of the step the fields read. -/
structure RowFacts {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn)
    (x : Rx) (eff : U64) (k : Took) : Prop where
  state : row.state = .SynReceived
  sent : row.send.iss.val < row.send.max.val
  una : row.send.una = row.send.iss
  now : row.now.val ≤ eff.val
  ts_keep : k.st = row.agreed.stamps ∧ k.ts = row.incarnation.ts_recent ∧
    k.tsat = row.recv_cold.ts_recent_at ∧ k.kact = row.karn.active ∧
    k.sm = row.agreed.send_mss ∧ k.cmss = row.congestion.mss
  ws_on : WsOn row x → k.sc = .On ∧ k.ss.val ≤ 14 ∧ k.rsh.val ≤ 14 ∧
    k.rsh.val = tcpShiftFor (lwB.view row.recv_buffer.storage).length
  ws_off : ¬ WsOn row x → k.sc = row.agreed.scaling ∧ k.ss = row.agreed.send_shift ∧
    k.rsh = row.agreed.receive_shift
  ecn_off : x.seg.isNonEcnSetup = true → k.ecn = .Off ∧ k.ece = false
  ecn_keep : x.seg.isNonEcnSetup = false → k.ecn = row.agreed.ecn ∧ k.ece = row.ecn.ece_owed
  /-- The crossing SYN,ACK leaves the congestion window as it was. -/
  cwnd_keep : k.ccwnd = row.congestion.cwnd
  ws_shift : WsOn row x → ∃ sc ∈ x.seg.wsValues, k.ss.val = effectiveShift sc
  /-- The crossing SYN,ACK keeps the `COLD_LIMITED` bit (the marked row's, `refresh_cold_mask`). -/
  limited : k.mask.val &&& conn.COLD_LIMITED.val = row.cold_mask.val &&& conn.COLD_LIMITED.val

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The parts of the row the step changes. -/
def crossingChanged : List Part :=
  [.agreed, .ecnState, .ackOwed, .tsRecent, .recvColdTs, .congestion, .karn, .crossing]

theorem finalRow_parts (row : conn.Conn Bf Rn) (eff : U64) (k : Took) (hnow : row.now.val ≤ eff.val) :
    ∀ p, p ∉ crossingChanged → p.Same row (finalRow row eff k) := by
  intro p hp
  cases p
  all_goals first
    | exact absurd (by decide) hp
    | exact hnow
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | rfl

/-- The fields `rowMatchesInc_step` leaves to the step: those that read a
changed part or a group of log observers the arrival does not keep. -/
def crossingNeeds : List Fld :=
  Fld.all.filter (Fld.Needs crossingChanged crossingKept [] false .SynReceived .SynReceived)

theorem crossingNeeds_eq :
    crossingNeeds =
      [.no_owed_rst, .syn_recv_passive, .syn_recv_listen_carried, .agreed_scaling_sync,
        .agreed_sack_sync, .repair_sack_sync, .snd_sync, .unsent_syn_no_syns, .agreed_sync, .our_syns_ws,
        .ts_sync, .cong_sync, .cubic_sync, .ecn_sync,
        .owed_sync, .receive_mss_ok, .syn_ack_peer_sync, .ecn_setup_syn_ack,
        .ack_allowance_sync, .ack_owed_read, .retrans_sync, .probe_at_sync, .last_send_rto, .karn_sync, .crossing_offers,
        .syn_recv_crossing_offer, .syn_unacked_syn_acks, .syn_ack_ts_stamps, .syn_ack_ts_offer,
        .unacked_rx_le, .stream_closed] := by
  decide

end

#print axioms finalRow_parts
#print axioms crossingNeeds_eq

/-! ## The fields -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {eff : U64} {k : Took} {rs : ReceiveState}

theorem f_no_owed_rst (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.no_owed_rst.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  refine no_owed_rst_snoc_nonProcessReply a' inc.proto x L.nonProc ?_
  rw [← TcpLayerTopAgreedSameUserCommon.owedReplies_same _ _ L.same]
  exact hm.no_owed_rst

theorem f_syn_recv_passive (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynReceived) (hne : x.d.action ≠ .process) :
    Fld.syn_recv_passive.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _
  rw [passiveOpen_snoc_nonProcess _ _ hne]
  exact hm.syn_recv_passive hst

theorem f_syn_recv_listen_carried (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynReceived) (hpass : passiveOpen inc.proto = false) :
    Fld.syn_recv_listen_carried.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds]
  intro _ hop _
  have h := (hm.syn_recv_passive hst).mpr (Or.inl hop)
  rw [hpass] at h
  cases h

theorem f_agreed_sack_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.agreed_sack_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro hft hne htw
  rw [TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr L.ne),
    TcpLayerTopInv.ourSyns_snoc_nonSent_keep _ _ (fun _ h => by cases h)]
  exact hm.agreed_sack_sync hft hne htw

theorem f_agreed_scaling_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k) :
    Fld.agreed_scaling_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro hft hne
  obtain ⟨old, oldShift, oldTs⟩ := hm.agreed_scaling_sync hft hne
  rw [L.peerSyns']
  refine ⟨?_, fun hon => ?_, fun hst => ?_⟩
  · rw [List.any_append]
    have hx : ([x.seg].any fun s => !s.wsValues.isEmpty) = !x.seg.wsValues.isEmpty := by simp
    rw [hx]
    show k.sc = .On ↔ _
    by_cases hw : WsOn row x
    · rw [(F.ws_on hw).1, hw.2]
      simp
    · obtain ⟨hsc, -, -⟩ := F.ws_off hw
      rw [hsc]
      cases hs : row.agreed.scaling with
      | On =>
        rw [hs] at old
        have := old.mp rfl
        rw [this]
        simp
      | Off =>
        have hws : (!x.seg.wsValues.isEmpty) = false := by
          cases h : (!x.seg.wsValues.isEmpty)
          · rfl
          · exact absurd ⟨hs, h⟩ hw
        rw [hs] at old
        rw [hws, Bool.or_false]
        exact old
  · change k.sc = .On at hon
    by_cases hw : WsOn row x
    · obtain ⟨sc, hsc, hv⟩ := F.ws_shift hw
      exact ⟨x.seg, List.mem_append_right _ (List.mem_singleton_self _), sc, hsc, hv⟩
    · obtain ⟨hsc, hss, -⟩ := F.ws_off hw
      rw [hsc] at hon
      obtain ⟨ps, hps, sc, hsc', hv⟩ := oldShift hon
      refine ⟨ps, List.mem_append_left _ hps, sc, hsc', ?_⟩
      show k.ss.val = _
      rw [hss]; exact hv
  · change k.st = .On at hst
    rw [F.ts_keep.1] at hst
    rw [List.any_append, oldTs hst, Bool.true_or]

/-- `snd_sync`: the arrival is not processed, so the send state and the
peer's initial SYN are as before, and the row's send side is untouched. -/
theorem f_snd_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.snd_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  have hsnd := (crossingKept_keptTo (nm := nm) (l := l) (m := m) L .snd (by decide)).1
  simp only [Fld.holds]
  rw [hsnd, crossingInc_proto, peerSyn_snoc_nonProcess _ _ L.ne]
  exact hm.snd_sync

theorem f_unsent_syn_no_syns (F : RowFacts lwB row x eff k) :
    Fld.unsent_syn_no_syns.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds]
  intro _ hmax
  have := F.sent
  exact absurd hmax (by show row.send.max.val ≠ row.send.iss.val; omega)

theorem f_agreed_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k)
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = k.rsh.val)
    (ha_s : a'.sndShift = k.ss.val)
    (ha_ts : a'.tsOk = (match k.st with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true) (hest : established inc.agreed inc.proto = false) :
    Fld.agreed_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro hft hne
  obtain ⟨a1, -, -, -, -, -⟩ := hm.agreed_sync hft hne
  refine ⟨?_, ha_r, ha_s, ha_ts, ha_paws, fun h => ?_⟩
  · have hnet : (finalRow row eff k).ends.network = row.ends.network := rfl
    have hsm' : (finalRow row eff k).agreed.send_mss = k.sm := rfl
    have hst' : (finalRow row eff k).agreed.stamps = k.st := rfl
    rw [hnet, hsm', hst', ha_mss]
    obtain ⟨hs, -, -, -, hsm, -⟩ := F.ts_keep
    rw [hs, hsm]
    exact a1
  · rw [L.established', hest] at h
    cases h

theorem f_our_syns_ws (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.our_syns_ws.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro hc
  rw [crossingSyns_snoc_nonProcess _ _ L.ne] at hc
  rw [TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received]
  exact hm.our_syns_ws hc

/-- A crossing SYN,ACK comes after crossed initial SYNs (`crossingSynAckTests` finds both). -/
theorem crossingSyns_of_crossingSynAck {p : List Event} {y : Rx} (h : crossingSynAck p y = true) :
    crossingSyns p = true := by
  unfold crossingSynAck crossingSynAckTests at h
  unfold crossingSyns
  cases ho : (txs p).find? (·.seg.isInitialSyn) with
  | none => rw [ho] at h; simp at h
  | some o =>
    cases ht : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
    | none => rw [ho, ht] at h; simp at h
    | some t =>
      have ho' := List.find?_some ho
      have hom := List.mem_of_find?_eq_some ho
      have ht' := List.find?_some ht
      have htm := List.mem_of_find?_eq_some ht
      rw [Bool.and_eq_true]
      refine ⟨?_, List.any_eq_true.mpr ⟨t, htm, ht'⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨o.seg, ?_, ho'⟩
      unfold ourSyns
      rw [List.mem_filter]
      refine ⟨List.mem_map_of_mem hom, ?_⟩
      unfold Segment.isInitialSyn at ho'
      unfold Segment.isSyn
      simp only [Bool.and_eq_true] at ho'
      exact ho'.1

theorem f_syn_unacked_syn_acks (L : CrossingLogFacts inc a' x rs) :
    Fld.syn_unacked_syn_acks.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _ _ _ hc
  rw [crossingSyns_snoc_nonProcess _ _ L.ne, crossingSyns_of_crossingSynAck L.cross] at hc
  cases hc

theorem f_cong_sync (L : CrossingLogFacts inc a' x rs) (hest : established inc.agreed inc.proto = false) :
    Fld.cong_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ h
  rw [L.established', hest] at h
  cases h

theorem f_last_send_rto (L : CrossingLogFacts inc a' x rs) (hest : established inc.agreed inc.proto = false) :
    Fld.last_send_rto.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ h
  rw [L.established', hest] at h
  cases h

theorem f_owed_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (hrn : x.d.rcvNxt = UInt32.ofNat row.recv.next.val)
    (hwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824) :
    Fld.owed_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro hft r hr
  rw [owedReplies_snoc_replyAck _ _ _ L.act, List.mem_append, List.mem_singleton,
    ← TcpLayerTopAgreedSameUserCommon.owedReplies_same _ _ L.same] at hr
  rcases hr with hr0 | rfl
  · rcases hm.owed_sync hft r hr0 with ⟨n, rfl, -, hle⟩ | ⟨rfl, -⟩ | ⟨rfl, hn⟩
    · exact Or.inl ⟨n, rfl, rfl, hle⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, hn⟩)
  · refine Or.inl ⟨x.d.rcvNxt, rfl, rfl, ?_, ?_⟩
    · show le32 x.d.rcvNxt (UInt32.ofNat row.recv.next.val) = true
      rw [hrn]
      simp [le32]
    · show (UInt32.ofNat row.recv.next.val - x.d.rcvNxt).toNat +
        (row.recv.edge.val - row.recv.next.val) < 2147483648
      rw [hrn]
      exact TcpLayerTopInv.owedWindow_self _ _ hwin

theorem f_receive_mss_ok (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.receive_mss_ok.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds]
  intro hft
  exact hm.receive_mss_ok hft

theorem f_syn_ack_peer_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.syn_ack_peer_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro hft hs hu
  rw [peerSyn_snoc_nonProcess _ _ L.ne]
  exact hm.syn_ack_peer_sync hft hs hu

theorem f_ecn_setup_syn_ack (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k) :
    Fld.ecn_setup_syn_ack.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro hft he hu
  have he1 : k.ecn = .On := he
  have he' : row.agreed.ecn = .On := by
    cases hn : x.seg.isNonEcnSetup
    · rw [← (F.ecn_keep hn).1]; exact he1
    · rw [(F.ecn_off hn).1] at he1; cases he1
  rw [L.peerSyns', List.any_append, hm.ecn_setup_syn_ack hft he' hu, Bool.true_or]

theorem f_ack_allowance_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.ack_allowance_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro hft hne
  have halw : ackAllowance a' (inc.proto ++ [.received x]) =
      if (ackAllowance inc.agreed inc.proto).2 then (1, false)
      else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
    rw [TcpLayerTopAgreedSameUserCommon.ackAllowance_same _ _ L.same]
    unfold ackAllowance
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [halw]
  have hle0 := (hm.ack_allowance_sync hft hne).1
  show row.recv.unacknowledged.val ≤ _ ∧ _ ∧ _
  split_ifs with hb
  · have hz := (hm.ack_allowance_sync hft hne).2.1 hb
    rw [hz]
    exact ⟨by decide, (fun h => by cases h), fun _ => Or.inl (by decide)⟩
  · exact ⟨by omega, (fun h => by cases h), fun _ => Or.inl (by omega)⟩

theorem f_ack_owed_read :
    Fld.ack_owed_read.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ _ _ h0
  have := ackAllowance_snoc_received_pos a' inc.proto x
  omega

theorem f_crossing_offers (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k) (hest : established inc.agreed inc.proto = false) :
    Fld.crossing_offers.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro hft _ hcs hset
  have hcs0 : crossingSyns inc.proto = true := by
    rwa [crossingSyns_snoc_nonProcess _ _ L.ne] at hcs
  have hset0 : crossingOptionsSettled inc.proto = false := by
    unfold crossingOptionsSettled at hset ⊢
    rw [crossingAckSeen_snoc_nonProcess _ _ L.ne, TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received,
      L.peerSyns', List.any_append] at hset
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hset ⊢
    refine ⟨hset.1, ?_⟩
    rcases hset.2 with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  obtain ⟨o1, o2⟩ := hm.crossing_offers hft hest hcs0 hset0
  rw [TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received, L.peerSyns', List.any_append]
  refine ⟨o1, fun hon => ?_⟩
  obtain ⟨hs, -⟩ := F.ts_keep
  have hon' : row.agreed.stamps = .On := by rw [← hs]; exact hon
  obtain ⟨p1, p2⟩ := o2 hon'
  exact ⟨by rw [p1, Bool.true_or], p2⟩

/-- `ts_sync`: the crossed SYN,ACK leaves Timestamps as the peer's SYN
decided them (RFC 7323 section 3.2); on, the timestamp state stays (the
SYN,ACK is not processed, so it records no TS.Recent, RFC 7323 section 4.3). -/
theorem f_ts_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k)
    (ha_paws : a'.pawsEnabled = true)
    (hts_now : tsOkNow inc.agreed inc.proto = TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff })
    (hts_some : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      (tsState inc.agreed inc.proto).isSome = true)
    (hts_sync : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      ∀ tc, tsState inc.agreed inc.proto = some tc →
        TcpLayerTopDataGeneralRx.TsSync { row with now := eff } tc)
    (hinv : x.d.invalidate = TcpLayerTopDataGeneralRx.rxInv { row with now := eff } x.seg) :
    Fld.ts_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro hft hon
  have hnow := F.now
  -- On before it: the SYN,ACK is not processed.
  obtain ⟨hs, hts, hat, -, -, -⟩ := F.ts_keep
  have hon0 : row.agreed.stamps = .On := by rw [← hs]; exact hon
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hm.ts_sync hft hon0
  have hon1 : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true := by
    show (match row.agreed.stamps with | .On => true | .Off => false) = true
    rw [hon0]
  have hsame_ts : tsState a' inc.proto = tsState inc.agreed inc.proto :=
    (TcpLayerTopAgreedSameBase.tsState_agreed_same _ _ _ L.same).symm
  refine ⟨fun _ => TcpLayerTopDataArriveRfcCore.tsState_isSome_snoc_nonProcess _ _ _ L.ne
      (by rw [hsame_ts]; exact p1 (by rw [F.state]; intro h; cases h)),
    p2, by show row.send_cold.ts_bytes_at.val ≤ eff.val; omega,
    fun t0 => by simp only [bytesSent_snoc_rx]; exact p4 t0,
    by simp only [bytesSent_snoc_rx]; exact p5,
    fun t0 ht0 => by simp only [bytesSent_snoc_rx]; exact p6 t0 ht0, ?_⟩
  intro tc htc
  obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (p1 (by rw [F.state]; intro h; cases h))
  obtain ⟨-, -, -, -, q5, q6⟩ := p7 tc0 htc0
  have hT' := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay a' inc.proto { row with now := eff }
    (finalRow row eff k) x L.peer ha_paws
    (by rw [← TcpLayerTopAgreedSameRttFns.tsOkNow_same' _ _ L.same]; exact hts_now)
    (fun h => by rw [hsame_ts]; exact hts_some h)
    (fun h tc1 htc1 => by rw [hsame_ts] at htc1; exact hts_sync h tc1 htc1)
    hinv L.ne hts rfl hat (Nat.le_refl _) hon1 tc htc
  exact ⟨hT'.1, hT'.2.1, hT'.2.2.1, hT'.2.2.2, q5, q6⟩

/-- `ecn_sync`: the SYN,ACK takes no CE mark and is not processed, so CWR and
the reaction history stay; it adds a peer SYN, which can only clear the
"required" test (RFC 3168 section 6.1.1); the "may mark" test is the named
input `hmay`. A non-ECN-setup SYN,ACK turns ECN off and clears the owed
ECN-Echo (RFC 3168 section 6.1.1); then the log may not mark, does not
require ECN, and, by `hquiet` (the awaited row read), owes no ECN-Echo and
has sent no ECT. -/
theorem f_ecn_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k) (hce : x.d.ceHonored = false)
    (hmay : ecnMayMark (inc.proto ++ [.received x]) = true → ecnMayMark inc.proto = true)
    (hquiet : row.ecn.ece_owed = false ∧ ectEver inc.proto = false) :
    Fld.ecn_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto, crossingInc_entries]
  intro hft
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, reduction⟩ := hm.ecn_sync hft
  have hS := L.same_entries
  have hne := L.ne
  have hect : ectEver (inc.proto ++ [.received x]) = ectEver inc.proto := by
    unfold ectEver; rw [txs_snoc_received]
  have hreq : ecnRequired (inc.proto ++ [.received x]) = true → ecnRequired inc.proto = true := by
    unfold ecnRequired
    rw [txs_snoc_received, L.peerSyns', List.any_append]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
    exact fun h => ⟨h.1, h.2.1⟩
  have hece : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open, hce]
    have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
    simp [h1]
  have hcwr : cwrPending a' (inc.proto ++ [.received x]) = cwrPending inc.agreed inc.proto := by
    rw [TcpLayerTopAgreedSameEventCommon.cwrPending_agreed _ _ L.same]
    unfold cwrPending
    rw [withPrefix_snoc, List.foldl_append]
    rfl
  have hred : reducedThisWindow a' (entries inc.log ++ [.received x m]) =
      reducedThisWindow inc.agreed (entries inc.log) := by
    rw [(cong_observers_snoc_nonProcess a' (entries inc.log) x m hne).2.2.2.2.2,
      ← TcpLayerTopAgreedSameCongFns.reducedThisWindow_eqA _ _ hS]
  have offset := (lro_snoc_received a' (entries inc.log) x m).trans
    (TcpLayerTopAgreedSameCongFns.lastReductionOffset_eqA _ _ hS).symm
  have sent := (stream_calls_snoc_rx a' (entries inc.log) x m).2.2.1.trans
    (TcpLayerTopAgreedSameCongFns.sentNew_eqA _ _ hS).symm
  have acked := (ackedStreamOffset_snoc_nonProcess a' inc.proto x hne).trans
    (TcpLayerTopAgreedSameCongFns.ackedStreamOffset_eqA _ _ L.same).symm
  have h1to4 : (ectEver inc.proto = true → k.ecn = .On) ∧
      (ecnMayMark (inc.proto ++ [.received x]) = true → k.ecn = .On) ∧
      (ecnRequired (inc.proto ++ [.received x]) = true →
        (peerSyn (inc.proto ++ [.received x])).isSome = true → k.ecn = .On) ∧
      (eceOn inc.proto = true ↔ k.ece = true) := by
    cases hn : x.seg.isNonEcnSetup
    · obtain ⟨hk1, hk2⟩ := F.ecn_keep hn
      rw [hk1, hk2]
      exact ⟨e1, fun h => e2 (hmay h),
        fun h g => e3 (hreq h) (by rw [peerSyn_snoc_nonProcess _ _ L.ne] at g; exact g), e4⟩
    · obtain ⟨hk1, hk2⟩ := F.ecn_off hn
      have hmayF : ecnMayMark (inc.proto ++ [.received x]) = false := by
        unfold ecnMayMark
        rw [L.peerSyns']
        simp [List.any_append, hn]
      have hreqF : ecnRequired (inc.proto ++ [.received x]) = false := by
        unfold ecnRequired
        rw [L.peerSyns']
        simp [List.any_append, hn]
      rw [hk1, hk2]
      refine ⟨fun h => absurd h (by rw [hquiet.2]; simp), fun h => absurd h (by rw [hmayF]; simp),
        fun h => absurd h (by rw [hreqF]; simp), ⟨fun h => ?_, fun h => absurd h (by simp)⟩⟩
      have h' := e4.mp h
      rw [hquiet.1] at h'
      exact h'
  rw [hect, hece, hcwr, hred]
  refine ⟨h1to4.1, h1to4.2.1, h1to4.2.2.1, h1to4.2.2.2, e5, e6, e7, ?_,
    reductionWindow_keep reduction offset sent acked rfl rfl rfl rfl (fun g => by
      -- ECN on after the SYN,ACK was on before it (a non-ECN-setup one turns it off)
      rcases g with he | hs
      · left
        have he1 : k.ecn = .On := he
        cases hn : x.seg.isNonEcnSetup
        · rw [← (F.ecn_keep hn).1]; exact he1
        · rw [(F.ecn_off hn).1] at he1; cases he1
      · exact Or.inr hs) rfl⟩
  intro hntw i x0 m0 hi hpr hec hmay0 hred0 c hc hcw hnote
  have hlti : i < (entries inc.log).length := by
    by_contra hge
    have hlen : i < (entries inc.log ++ [Entry.received x m]).length := by
      by_contra hge'
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge')] at hi; cases hi
    have heq : i = (entries inc.log).length := by simp at hlen; omega
    subst heq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hi
    injection hi with hx_eq _
    subst hx_eq; exact hne hpr
  rw [getElem?_snoc_lt hlti] at hi
  rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hmay0 hred0 hc
  rw [← TcpLayerTopAgreedSameCongFns.reducedThisWindow_take _ _ hS] at hred0
  rw [TcpLayerTopDataUserHelpers.rtoAtReaction_snoc_nonReact _ _ _ _ i hlti rfl]
  have hrto : rtoAtReaction tcpEndpointConfig.rto a' (entries inc.log) i =
      rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i := by
    unfold rtoAtReaction
    rw [TcpLayerTopAgreedSameRttFns.rtoAfter_same _ _ _ (TcpLayerTopAgreedSameUserCommon.same_take hS _)]
  rw [hrto]
  exact e9 hntw i x0 m0 hi hpr hec hmay0 hred0 c hc hcw
    (fun j hij hjlt e' hj => hnote j hij (by simp; omega) e' (by rw [getElem?_snoc_lt hjlt]; exact hj))

/-- `retrans_sync`: the SYN,ACK is not processed and sends nothing, so the
stall, probe and R1 report history at SND.UNA stays (RFC 9293 section 3.8.3). -/
theorem f_retrans_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (hiu : row.send.iss.val ≤ row.send.una.val)
    (hspan : row.send.max.val - row.send.una.val ≤ 1073741826) :
    Fld.retrans_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_entries]
  intro hft hlt
  have hS := L.same_entries
  have hne := L.ne
  have hlt0 : row.send.una.val < row.send.max.val := hlt
  have hss := hm.snd_sync hft (by omega)
  have hout : outstanding (sndState a' (proj (entries inc.log)))
      (UInt32.ofNat (finalRow row eff k).send.una.val) = true := by
    have h0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
      TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hss.1]; rfl) hss.2.1 hss.2.2.1 hlt0 hspan
    rw [TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _ L.same] at h0
    exact h0
  have hrr := retrans_rto_snoc_nonProcess tcpEndpointConfig.rto a' (entries inc.log) x m hne
  obtain ⟨r1, r2, r3, r4⟩ := hm.retrans_sync hft hlt0
  have hsndA : sndState a' (proj (entries inc.log ++ [Entry.received x m])) =
      sndState a' (proj (entries inc.log)) := by
    rw [TcpLayerTopDataRfcRx.proj_snoc_received]
    exact L.snd'.trans (TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _ L.same)
  rw [hrr.1 _ hout, TcpLayerTopInv.rtoProbeSince_snoc_received_np a' _ x m _ hne hsndA (hrr.2.1 _ hout),
    ← TcpLayerTopAgreedSameUserTimers.stalledSince_same _ _ hS,
    TcpLayerTopInv.rtoProbeSince_congr
      (TcpLayerTopAgreedSameUserTimers.deferredRtoOrigin_same _ _ hS).symm
      (TcpLayerTopAgreedSameUserTimers.probeTransmissions_same _ _ hS _).symm]
  refine ⟨r1, r2, r3, fun hrad hrep => ?_⟩
  rw [(settings_observers_snoc_rx tcpEndpointConfig (entries inc.log) x m L.nonProc).2.2.2.2.2.1] at hrep
  obtain ⟨kk, tk, hsame, hreach, hk⟩ := r4 hrad hrep
  have hkl : kk < (entries inc.log).length := hsame.elim (·.1) (·.1)
  refine ⟨kk, tk, TcpLayerTopFrame.sameR1Stall_snoc_of_stall (hrr.2.2.1 _ kk hout)
      (fun r mm e hp => hne ((Entry.received.inj e).1 ▸ hp.2))
      (by unfold earliestOutstanding; rw [hsndA])
      (TcpLayerTopFrame.deferredRtoOrigin_snoc_rx_np a' _ x m hne hsndA) (fun _ => hrr.1 _ hout)
      ((TcpLayerTopAgreedSameRttRules.sameR1Stall_same _ _ hS _ _ _).mp hsame), ?_,
    by rw [getElem?_snoc_lt hkl]; exact hk⟩
  rw [take_snoc_of_le (Nat.le_of_lt hkl),
    ← TcpLayerTopAgreedSameUserTimers.thresholds_same _ _ _
      (TcpLayerTopAgreedSameUserCommon.same_take hS kk),
    ← TcpLayerTopAgreedSameUserTimers.reached_same _ _
      (TcpLayerTopAgreedSameUserCommon.same_take hS kk)]
  exact hreach

/-- `karn_sync`: Timestamps turned on drop the Karn marker (RFC 7323 section
4.1: RTTM replaces Karn's sample), and the clause off Timestamps says nothing;
otherwise the marker and the log's one-transmission segments stay, the
SYN,ACK sending nothing (RFC 6298 section 3). -/
theorem f_karn_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k) :
    Fld.karn_sync.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_entries]
  intro hft
  have hS := L.same_entries
  obtain ⟨hst, -, -, hka, -⟩ := F.ts_keep
  obtain ⟨hk1, hk2, hk3⟩ := hm.karn_sync hft
  have hkact : (finalRow row eff k).karn.active = row.karn.active := hka
  have hstamps : (finalRow row eff k).agreed.stamps = row.agreed.stamps := hst
  rw [hkact, hstamps]
  refine ⟨fun hact_k => ?_, fun hoff hfa i s n hilt hi hss hso y hy1 hy2 hocc => ?_,
    fun hk3a => hk3 hk3a⟩
  · obtain ⟨h1, h2, i, s, n, hilt, hi, ht, hss, hso, hocc⟩ := hk1 hact_k
    have hso' := (TcpLayerTopAgreedSameRttRules.sentOnce_same _ _ hS i s).mp hso
    refine ⟨h1, h2, i, s, n, by simp; omega, by rw [getElem?_snoc_lt hilt]; exact hi, ht,
      by rw [take_snoc_of_le (Nat.le_of_lt hilt),
          ← TcpLayerTopAgreedSameUserCommon.streamSend_same _ _
            (TcpLayerTopAgreedSameUserCommon.same_take hS i)]; exact hss, ?_, hocc⟩
    unfold sentOnce at hso' ⊢
    intro j hjlt hji z mz hj hss' y hy hall
    have hjlt' : j < (entries inc.log).length :=
      (lt_length_of_getElem?_snoc_ne hj (fun heq => by cases heq)).1
    rw [getElem?_snoc_lt hjlt'] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hjlt')] at hss'
    exact hso' j hjlt' hji z mz hj hss' y hy (fun l0 hl1 hl2 => by
      have := hall l0 hl1 hl2
      rwa [take_snoc_of_le (by omega)] at this)
  · have hlt_i : i < (entries inc.log).length :=
      (lt_length_of_getElem?_snoc_ne hi (fun heq => by cases heq)).1
    rw [getElem?_snoc_lt hlt_i] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt_i),
      ← TcpLayerTopAgreedSameUserCommon.streamSend_same _ _
        (TcpLayerTopAgreedSameUserCommon.same_take hS i)] at hss
    have hso0 : sentOnce a' (entries inc.log) i s := by
      intro j hjlt hji z mz hj hss' y0 hy0 hall
      exact hso j (by simp; omega) hji z mz (by rw [getElem?_snoc_lt hjlt]; exact hj)
        (by rw [take_snoc_of_le (Nat.le_of_lt hjlt)]; exact hss') y0 hy0 (fun l0 hl1 hl2 => by
          rw [take_snoc_of_le (by omega)]; exact hall l0 hl1 hl2)
    have hso1 := (TcpLayerTopAgreedSameRttRules.sentOnce_same _ _ hS i s).mpr hso0
    rcases hk2 hoff hfa i s n hlt_i hi hss hso1 y hy1 hy2 hocc with
      ⟨kk, t, r, hik, hkl, hk⟩ | ⟨kk, e0, hik, hkl, hk, hmatch_e⟩
    · exact Or.inl ⟨kk, t, r, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk⟩
    · refine Or.inr ⟨kk, e0, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
      cases e0 with
      | sent z mz =>
        obtain ⟨y', hy'⟩ := hmatch_e
        refine ⟨y', ?_⟩
        rw [take_snoc_of_le (Nat.le_of_lt hkl),
          ← TcpLayerTopAgreedSameUserCommon.retransmits_same _ _
            (TcpLayerTopAgreedSameUserCommon.same_take hS kk)]
        exact hy'
      | _ => exact hmatch_e

/-- `unacked_rx_le` after the crossing SYN,ACK: the state, RCV.NXT and the right edge stay; the
arrival is a reply (not taken), and every prefix of the log before it reads the same under the
new `Agreed` (`Same`). -/
theorem f_unacked_rx_le (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc lwB lwE l nm row inc) :
    Fld.unacked_rx_le.holds lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  show UnackedRxLe row.state row.recv.next.val row.recv.edge.val (crossingInc inc a' x m).agreed
    (crossingInc inc a' x m).proto
  rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
  change UnackedRxLe row.state row.recv.next.val row.recv.edge.val a' (inc.proto ++ [.received x])
  have htk : x.taken = false := by simp [TcpProtoSpec.Rx.taken, L.act]
  intro hft
  obtain ⟨hS0, hU⟩ := hm.unacked_rx_le hft
  refine ⟨fun hs r hr => ?_, fun idx rx q hlt hidx hn hra hno => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hS0 hs r hr
    · simp only [List.mem_singleton, TcpProtoSpec.Event.received.injEq] at hr
      subst hr
      exact htk
  · by_cases hi : idx < inc.proto.length
    · have htake : (inc.proto ++ [TcpProtoSpec.Event.received x]).take idx = inc.proto.take idx :=
        List.take_append_of_le_length (Nat.le_of_lt hi)
      rw [htake] at hn hra hno
      rw [List.getElem?_append_left hi] at hidx
      have hSi := TcpLayerTopAgreedSameBase.same_take_base L.same idx
      have eSt := TcpLayerTopAgreedSameBase.receiveState_agreed_same _ _ _ hSi
      have eAr := TcpLayerTopAgreedSameBase.receiveArrival_agreed_same _ _ hSi
      have hn' : TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true := by
        unfold TcpProtoSpec.needsAck at hn ⊢
        rw [eAr, eSt]; exact hn
      have hra' : TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
          (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q := by
        rw [eAr, eSt]; exact hra
      refine hU idx rx q hi hidx hn' hra' (fun k t hik hk hkt => ?_)
      have h0 := hno k t hik (by rw [List.length_append]; omega)
        (by rw [List.getElem?_append_left hk]; exact hkt)
      unfold TcpProtoSpec.acksRx at h0 ⊢
      rw [eAr, eSt]; exact h0
    · exfalso
      have hidx' : idx = inc.proto.length := by simp at hlt; omega
      subst hidx'
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, TcpProtoSpec.Event.received.injEq] at hidx
      subst hidx
      have := needsAck_taken hn
      rw [htk] at this
      cases this

/-- The match of the row the crossing SYN,ACK leaves, against the record's
last log read under `a'`. -/
theorem finalRow_rowMatchesInc (L : CrossingLogFacts inc a' x rs)
    (hm : RowMatchesInc lwB lwE l nm row inc) (F : RowFacts lwB row x eff k)
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = k.rsh.val)
    (ha_s : a'.sndShift = k.ss.val)
    (ha_ts : a'.tsOk = (match k.st with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true) (hest : established inc.agreed inc.proto = false)
    (hpass : passiveOpen inc.proto = false)
    (hrn : x.d.rcvNxt = UInt32.ofNat row.recv.next.val)
    (hts_now : tsOkNow inc.agreed inc.proto = TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff })
    (hts_some : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      (tsState inc.agreed inc.proto).isSome = true)
    (hts_sync : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      ∀ tc, tsState inc.agreed inc.proto = some tc →
        TcpLayerTopDataGeneralRx.TsSync { row with now := eff } tc)
    (hinv : x.d.invalidate = TcpLayerTopDataGeneralRx.rxInv { row with now := eff } x.seg)
    (hwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hspan : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hce : x.d.ceHonored = false)
    (hmay : ecnMayMark (inc.proto ++ [.received x]) = true → ecnMayMark inc.proto = true)
    (hquiet : row.ecn.ece_owed = false ∧ ectEver inc.proto = false) :
    RowMatchesInc lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  refine rowMatchesInc_step hm crossingChanged (finalRow_parts row eff k F.now) ⟨rfl, rfl⟩
    crossingKept (crossingKept_keptTo L) [] (fun _ h => absurd h List.not_mem_nil) false
    (fun h => absurd h Bool.false_ne_true) ?_
  intro f hf
  have hmem : f ∈ crossingNeeds := by
    rw [crossingNeeds, List.mem_filter]
    refine ⟨Fld.mem_all f, ?_⟩
    have h1 : (finalRow row eff k).state = .SynReceived := F.state
    rw [F.state, h1] at hf
    exact hf
  rw [crossingNeeds_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f_no_owed_rst L hm
  · exact f_syn_recv_passive hm F.state (isNonProcessReply_ne_process L.nonProc)
  · exact f_syn_recv_listen_carried hm F.state hpass
  · exact f_agreed_scaling_sync L hm F
  · exact f_agreed_sack_sync (eff := eff) (k := k) L hm
  · exact hm.repair_sack_sync
  · exact f_snd_sync L hm
  · exact f_unsent_syn_no_syns F
  · exact f_agreed_sync L hm F ha_mss ha_r ha_s ha_ts ha_paws hest
  · exact f_our_syns_ws L hm
  · exact f_ts_sync L hm F ha_paws hts_now hts_some hts_sync hinv
  · exact f_cong_sync L hest
  · intro _ _ active
    change row.cc.cubic.epoch_active = true at active
    have old := hm.cubic_sync (by rw [F.state]; trivial)
      (by rw [F.state]; exact nofun) active
    have opened := old.1
    rw [hest] at opened
    cases opened
  · exact f_ecn_sync L hm F hce hmay hquiet
  · exact f_owed_sync L hm hrn hwin
  · exact f_receive_mss_ok hm
  · exact f_syn_ack_peer_sync L hm
  · exact f_ecn_setup_syn_ack L hm F
  · exact f_ack_allowance_sync L hm
  · exact f_ack_owed_read
  · exact f_retrans_sync L hm (Nat.le_of_eq (by rw [F.una])) hspan
  · have hk : (finalRow row eff k).retrans.probe_at = row.retrans.probe_at :=
      finalRow_parts row eff k F.now .probeAt (by decide)
    have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync
      (Or.inr (show row.state = .SynReceived from F.state))
    exact TcpLayerTopFrame.probeAt_far (hk.trans hfar)
  · exact f_last_send_rto L hest
  · exact f_karn_sync L hm F
  · exact f_crossing_offers L hm F hest
  · intro _ hcr
    exact (hcr rfl).elim
  · exact f_syn_unacked_syn_acks L
  · exact TcpLayerTopInv.syn_ack_ts_stamps_of_same hm
      ((show (finalRow row eff k).state = .SynReceived from F.state).trans F.state.symm)
      F.ts_keep.1
      (by rw [crossingInc_proto, TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received])
  · exact TcpLayerTopInv.syn_ack_ts_offer_of_append hm
      ((show (finalRow row eff k).state = .SynReceived from F.state).trans F.state.symm)
      F.ts_keep.1 rfl rfl
      (by rw [crossingInc_proto, TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received])
      (by
        rw [crossingInc_proto]
        exact TcpLayerTopInv.peerInitialSyn_snoc_of (fun y hy => by
          cases hy
          simp [isNonProcessReply_ne_process L.nonProc]))
      ⟨_, crossingInc_entries inc a' x m⟩
  · exact f_unacked_rx_le L hm
  · -- no congestion state before the crossing (never established); the crossing reply is no
    -- processed arrival, so TIME-WAIT status carries over it
    show StreamClosed _ _ (entries (crossingInc inc a' x m).log)
    rw [crossingInc_entries]
    exact StreamClosed.noCong_snoc hnoCong (TcpLayerTopStreamClosed.twLive_append _ _ _ (by
      intro e he r hr
      rw [List.mem_singleton] at he
      subst he
      simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hr
      subst hr
      exact isNonProcessReply_ne_process L.nonProc))
      (by rw [TcpLayerTopStreamClosed.established_agreed _ inc.agreed]; exact hest)

end

#print axioms f_no_owed_rst
#print axioms f_agreed_sync
#print axioms f_crossing_offers
#print axioms f_ts_sync
#print axioms f_ecn_sync
#print axioms f_retrans_sync
#print axioms f_karn_sync
#print axioms finalRow_rowMatchesInc

end TcpLayerTopHandshakeSynRecvCrossingRowFields
