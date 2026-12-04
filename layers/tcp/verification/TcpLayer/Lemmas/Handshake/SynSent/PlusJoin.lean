import TcpLayer.Lemmas.Row.Recovery.R1.Agreed
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus
import TcpLayer.Lemmas.Handshake.SynSent.Est.React
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Calm
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Seat
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx
import TcpLayer.Lemmas.ClockFrame
/-! # The SYN-SENT arrival over the carried relation, unsent and due arms included

`connected_synSent_plus` proves `ConnectedHandshakeArrival ... .SynSent` over
`TcpTopInvPlus` with the unsent active-OPEN `SYN-SENT` slice (`send.max ≤ send.iss`,
both quiet and due-timer) discharged unconditionally from `SynSentFresh.unsent_ts_offer`,
the unheld deferred-expiry receipt (`SelectedDeferredTickReceiptPlus`), and the row reads
(`RowReads.seat_reads`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentPlusJoin

/-- The crossing `<SYN>`'s row clauses, from the row records. -/
theorem crossingRowOk_of_records : TcpLayerTopHandshakeSynSentCrossingArrive.CrossingRowOk :=
  TcpLayerTopHandshakeSynSentCrossingCompose.crossingRowOk_of
    TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
    TcpLayerTopHandshakeSynSentCrossingCompose.crossingSynSentExtra_of_records

/-! ## Section 1: Unsent `SYN-SENT` row & log facts and `controlOnly` bridges -/

private theorem send_buf_len_le_u64_sub_limit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM} {row : conn.Conn Bf Rn}
    (hRing : RingWf lwB row.send_buffer) :
    row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val := by
  have hle : row.send_buffer.len.val ≤ Usize.max / 2 := Nat.le_trans hRing.2.1 hRing.1
  have husize : Usize.max ≤ U64.max := by
    rw [Usize.max_def, U64.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, U64.numBits, h]
  have hu64 : U64.max = 2 ^ 64 - 1 := by
    rw [U64.max_def]; simp [U64.numBits, UScalarTy.numBits]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  omega

private theorem unsent_synSent_send_eqs {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key s cs l)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent) (unsent : row.send.max.val ≤ row.send.iss.val) :
    row.send.max = row.send.iss ∧ row.send.una = row.send.iss ∧
      row.send.next = row.send.iss ∧ row.send.una = row.send.max := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have issUna := ((rows.slot_wf slot row selected).connected four).iss_le_una
  have unaNext := ((rows.slot_wf slot row selected).connected four).una_le_next
  have nextMax := ((rows.slot_wf slot row selected).connected four).next_le_max
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega),
    UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

private theorem unsent_synSent_log_facts {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (state : row.state = .SynSent) (maxIss : row.send.max = row.send.iss) :
    ourSyns inc.proto = [] ∧ peerSyn inc.proto = none ∧
      phase inc.agreed inc.proto = .start ∧ listens inc.log = false ∧
      activeOpen inc.log = true ∧ activeOpening (entries inc.log) = true := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have noSyns : ourSyns inc.proto = [] :=
    (matched.unsent_syn_no_syns four (congrArg UScalar.val maxIss)).1
  have noPeer : peerSyn inc.proto = none :=
    TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have phaseStart : phase inc.agreed inc.proto = .start := by
    have hp := matched.phase_eq
    unfold rowPhase at hp
    rw [state] at hp
    have hnot : ¬ row.send.iss.val < row.send.max.val := by rw [maxIss]; exact Nat.lt_irrefl _
    simpa only [hnot, ↓reduceIte] using hp
  have listensFalse : listens inc.log = false := (matched.live_sync four).2 state
  have openCall : (entries inc.log).any Entry.openCall = true := by
    have hcl := (matched.live_sync four).1
    unfold connectionLive at hcl
    have hpE : phase inc.agreed (proj (entries inc.log)) = .start := phaseStart
    rw [hpE] at hcl
    simp only [bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hcl
    exact hcl.1
  have actOpen : activeOpen inc.log = true :=
    TcpLayerTopHandshakeSynSentFolded.activeOpen_of_openCall_not_listens openCall listensFalse
  have actOpening : activeOpening (entries inc.log) = true := by
    unfold activeOpening
    change activeOpen inc.log && !ended inc.proto &&
      (peerSyn inc.proto).isNone && (ourSyns inc.proto).isEmpty = true
    simp [actOpen, matched.not_ended, noPeer, noSyns]
  exact ⟨noSyns, noPeer, phaseStart, listensFalse, actOpen, actOpening⟩

private theorem unsent_ts_offer_eq_setting {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (activeCur : row.send_cold.active_ts_offer = .Current) :
    TcpLayerUser.connSynTimestampOffer row =
      tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    TcpLayerUser.connSynTimestampOffer row =
      timestampOfferNow inc.agreed (entries inc.log) := by
  have heq : TcpLayerUser.connSynTimestampOffer row =
      tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened := by
    unfold TcpLayerUser.connSynTimestampOffer
    have hcur : row.incarnation.send_cold.active_ts_offer = .Current := activeCur
    rw [hcur]
    exact matched.settings_reads.1
  exact ⟨heq, heq⟩

private theorem zeroMss_mss_head_and_noSendRoom {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (spec : Segment)
    (hpath : 12 < row.send_cold.path_mss.val)
    (optionsRep : TcpSegmentRfc.Rep decoded.options spec.options)
    (zero : arrive.Conn.send_mss_for bR bM eR eM row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64) :
    (∃ m, spec.mssValues.head? = some m ∧
      m + 20 ≤ synHdrSize (tsUsedWith (TcpLayerUser.connSynTimestampOffer row) spec)) ∧
    noSendRoom (tsUsedWith (TcpLayerUser.connSynTimestampOffer row) spec) spec = true := by
  have hval := TcpLayerTier1.send_mss_for_val bR bM eR eM row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) 0#u64 zero
  change (0 : Nat) = _ at hval
  have hown : 12 < TcpLayerTier1.ownMss row.incarnation.ends.network := by
    cases row.incarnation.ends.network <;> simp [TcpLayerTier1.ownMss, conn.MSS_V4, conn.MSS_V6]
  have hpath' : 12 < row.incarnation.send_cold.path_mss.val := hpath
  have hts_eq : core.option.Option.is_some decoded.options.timestamps = !spec.tsValues.isEmpty := by
    have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = spec.tsValues.head? :=
      optionsRep.ts
    cases hd : decoded.options.timestamps <;> cases hv : spec.tsValues
    · rfl
    · rw [hd, hv] at hts; cases hts
    · rw [hd, hv] at hts; cases hts
    · rfl
  cases hmss : decoded.options.mss with
  | none =>
    exfalso
    rw [hmss] at hval
    have hpeer : 12 < TcpLayerTier1.peerSendMss row.incarnation.ends.network none := by
      cases row.incarnation.ends.network <;>
        simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
    have hopts : (if TcpLayerUser.connSynTimestampOffer row &&
        core.option.Option.is_some decoded.options.timestamps then 12 else 0) ≤ 12 := by
      split <;> omega
    omega
  | some m =>
    rw [hmss] at hval
    have hp : TcpLayerTier1.peerSendMss row.incarnation.ends.network (some m) = m.val := rfl
    rw [hp] at hval
    have hopts : (if TcpLayerUser.connSynTimestampOffer row &&
        core.option.Option.is_some decoded.options.timestamps then 12 else 0) ≤ 12 := by
      split <;> omega
    have hm_le : m.val ≤ (if TcpLayerUser.connSynTimestampOffer row &&
        core.option.Option.is_some decoded.options.timestamps then 12 else 0) := by
      omega
    have hhead : spec.mssValues.head? = some m.val := by
      have hm0 := optionsRep.mss
      rw [hmss] at hm0
      exact hm0.symm
    have hhdr : m.val + 20 ≤ synHdrSize (tsUsedWith (TcpLayerUser.connSynTimestampOffer row) spec) := by
      unfold synHdrSize tsUsedWith
      rw [← hts_eq]
      omega
    refine ⟨⟨m.val, hhead, hhdr⟩, ?_⟩
    unfold noSendRoom
    exact List.any_eq_true.mpr ⟨m.val, List.mem_of_mem_head? hhead, decide_eq_true hhdr⟩

private theorem mem_withPrefixAux_split (p q : List Event) (x : Event) :
    ∀ acc, (acc ++ p, x) ∈ withPrefixAux acc (p ++ x :: q) := by
  induction p with
  | nil => intro acc; simp [withPrefixAux]
  | cons a rest ih =>
    intro acc
    simp only [List.cons_append, withPrefixAux]
    exact List.mem_cons_of_mem _ (by simpa [List.append_assoc] using ih (acc ++ [a]))

private theorem fin_not_sent_of_unsent_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hState : row.state = .SynSent)
    (hMaxIss : row.send.max = row.send.iss) :
    ∀ at', row.send.fin ≠ conn.Fin.Sent at' := by
  intro at' hfin
  have four : HasFourTuple row.state := by rw [hState]; trivial
  have hof := (hm.fin_sent_iff four).1 at' hfin
  have hph := hm.phase_eq
  simp only [rowPhase, hState, hMaxIss, Nat.lt_irrefl, ↓reduceIte] at hph
  have hpsNone : (peerSyn inc.proto).isSome = false := by
    unfold phase at hph
    cases hps : (peerSyn inc.proto).isSome
    · rfl
    · exfalso
      cases hest : established inc.agreed inc.proto <;> simp [hps, hest, hof] at hph
  have hNoSyns : ourSyns inc.proto = [] :=
    (hm.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss)).1
  unfold ourFinSeq at hof
  obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
  have htxMem : tx ∈ txs inc.proto := List.mem_of_find?_eq_some hfind
  have htxPred := List.find?_some hfind
  have hRstF : tx.seg.header.flags.rst = false := by
    cases hr : tx.seg.header.flags.rst <;> simp_all
  have hSynF : tx.seg.header.flags.syn = false := by
    cases hsy : tx.seg.header.flags.syn with
    | false => rfl
    | true =>
      exfalso
      have hmem : tx.seg ∈ ourSyns inc.proto := by
        unfold ourSyns
        rw [List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨tx, htxMem, rfl⟩, hsy⟩
      rw [hNoSyns] at hmem; cases hmem
  have hEvMem : Event.sent tx ∈ inc.proto := by
    unfold txs at htxMem
    obtain ⟨ev, hev, hEq⟩ := List.mem_filterMap.mp htxMem
    cases ev with
    | sent t => cases hEq; exact hev
    | _ => cases hEq
  obtain ⟨p, q, hSplit⟩ := List.append_of_mem hEvMem
  have hPreMem : (p, Event.sent tx) ∈ withPrefix inc.proto := by
    rw [hSplit]; unfold withPrefix
    simpa using mem_withPrefixAux_split p q (.sent tx) []
  have hSendOk := (hEvOk (p, .sent tx) hPreMem).2.2.2.2.2.2
  have hSynced : synced inc.agreed p = true :=
    (hSendOk.2.1.2.2.2.2.2.2.1 hSynF hRstF).1
  have hpsP : (peerSyn p).isSome = true := by
    unfold synced phase established at hSynced
    cases hp : (peerSyn p).isSome
    · cases he : (ourSyns p).isEmpty <;> simp [hp, he] at hSynced
    · rfl
  obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hpsP
  unfold peerSyn at hrx
  have hrxMem : rx ∈ rxs p := List.mem_of_find?_eq_some hrx
  have hrxPred := List.find?_some hrx
  have hrxMemAll : rx ∈ rxs inc.proto := by
    rw [hSplit]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hrxMem
  have hpsSome : (peerSyn inc.proto).isSome = true := by
    unfold peerSyn; rw [Option.isSome_iff_ne_none]; intro hnone
    exact absurd hrxPred (by simpa using List.find?_eq_none.mp hnone rx hrxMemAll)
  rw [hpsNone] at hpsSome; cases hpsSome

private theorem no_reset_of_process {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (i : Usize)
    (row : conn.Conn Bf Rn) (sg : arrive.Seg)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (hst : row.state = .SynSent) (huna : row.send.una.val < 2 ^ 62)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (acceptable : ((sg.flags &&& arrive.ACK) != 0#u8) = true →
      ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
        ((ack <= row.send.iss) || (ack > row.send.max)) = false) :
    Tcp.row_would_owe_reset mem s i sg = ok false := by
  obtain ⟨ack, lifted, native⟩ :=
    TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem s i row sg read hst huna
  rw [native]
  by_cases ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte, acceptable ackSet ack lifted]
  · simp only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte]

private theorem reached_false {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR)) :
    seq.reached row.timers.wake clock = ok false := by
  unfold seq.reached
  apply congrArg ok
  apply Bool.eq_false_iff.mpr
  intro due
  exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (ok_inj readB)

/-- On an unsent `SYN-SENT` row whose first-segment handoff is `.Deferred`, every
non-`<RST>` arrival for that row satisfies `controlOnly` via `earliestRtoPosition`. -/
private theorem synSent_unsent_deferred_controlOnly {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (deferred : row.retrans.first_handoff = .Deferred)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rowsPlus, _, _⟩ := H.witness
  have rows := rowsPlus.1
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, _, unaMax⟩ := unsent_synSent_send_eqs rows selected state unsent
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, _, hpos, _⟩ :=
    ((rowsPlus.recovery selected last).handoff_sync four unaMax).1 deferred
  have hEarliest : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
    rw [hpos]; rfl
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (ok_inj readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := ok_inj read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noReset] at nativeRst
  have noRstSpec : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (ok_inj nativeRst).symm
  obtain ⟨input, readBelow, dataRead, _⟩ :=
    below_transport_eq h proto dg addr network data
  have parsed : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact (TcpLayerTopCloseArriveCommon.received_netSwap wire).2.2.2.2.2.1.symm
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [readBelow]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [parsed]; exact noRstSpec,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pairEq ▸ local_, pairEq ▸ remote,
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [localPort],
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [remotePort],
    Or.inr (Or.inr (Or.inl hEarliest))⟩)⟩

/-- On an unsent `SYN-SENT` row, an incoming bare `<SYN>` leaving effective send MSS `0`
satisfies `controlOnly` via `synSentSynNeedsReset`. -/
private theorem synSent_unsent_zeroMss_controlOnly {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rowsPlus, _, _⟩ := H.witness
  have rows := rowsPlus.1
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨maxIss, _, _, _⟩ := unsent_synSent_send_eqs rows selected state unsent
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, phaseStart, _, actOpen, _⟩ := unsent_synSent_log_facts matched state maxIss
  have activeCur : row.send_cold.active_ts_offer = .Current :=
    ((rowsPlus.reads selected last).syn_sent state).unsent_ts_offer maxIss
  have tsOfferEq := (unsent_ts_offer_eq_setting matched activeCur).2
  have pathRoom : 12 < row.send_cold.path_mss.val :=
    TcpLayerTopHandshakeSynSentProcess.pathRoomOk_of_plus H selected state
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (ok_inj readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨src', dst', net', bytes', _, _, input, addr', netRead', dataRead',
    _, _, inputBytes, inputLocal, _, _, pairNet, below, _, _⟩ :=
    TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addr] at addr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addr')
  rw [network] at netRead'; obtain rfl := Option.some.inj (ok_inj netRead')
  rw [data] at dataRead'; obtain rfl := ok_inj dataRead'
  obtain ⟨spec, received, header, optionsRep, _, _, _, _, _, _, _, flagSpec, _, _, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack seg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst seg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn seg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.SYN))
  have ackOff : spec.header.flags.ack = false := wireAck.trans noAck
  have rstOff : spec.header.flags.rst = false := wireRst.trans noReset
  have synOn : spec.header.flags.syn = true := wireSyn.trans synSet
  have initSyn : spec.isInitialSyn = true := by
    simp [Segment.isInitialSyn, synOn, ackOff]
  obtain ⟨⟨m, mssHead, mssSmall⟩, _⟩ :=
    zeroMss_mss_head_and_noSendRoom row decoded spec pathRoom optionsRep zero
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  have tsForNewEq : tsForNewAt cs (toHostLog l) nm = TcpLayerUser.connSynTimestampOffer row := by
    unfold tsForNewAt
    rw [currentRow]
    exact tsOfferEq.symm
  have accepted : (⟨tcpToAddr src, tcpToAddr dst, input, spec⟩ : HostForm.Arriving).Accepted :=
    ⟨TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net), pairNet _ _, by
      rw [inputBytes]; exact received⟩
  have pairArrEq : inc.pair = (⟨tcpToAddr src, tcpToAddr dst, input, spec⟩ : HostForm.Arriving).pair := by
    rw [← pairEq]
    have hpL : (endsToPair row.ends).localSocket.port = spec.header.dstPort := by
      unfold endsToPair; rw [destPort, ← localPort]
    have hpR : (endsToPair row.ends).remoteSocket.port = spec.header.srcPort := by
      unfold endsToPair; rw [sourcePort, ← remotePort]
    cases hp : endsToPair row.ends with | mk ls rs =>
    cases ls; cases rs
    simp only [hp] at local_ remote hpL hpR
    subst local_ remote hpL hpR
    rfl
  rw [below]
  exact HostCalls.controlOnly_of_synSentSynNeedsReset reads
    ⟨spec, nm, inc, inc.log, inputLocal, accepted, initSyn, rstOff, matched.in_names, currentRow,
      matched.not_ended, phaseStart, actOpen, pairArrEq, m, mssHead, by rw [tsForNewEq]; exact mssSmall⟩

/-! ## Section 2: Virtual seating on `base` and `arrive_row_with` for unsent bare `<SYN>` -/

private theorem rel_invs_of_slot_update_in_cs {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hro : s'.reports_owed = s.reports_owed)
    (hao : s'.advice_owed = s.advice_owed)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrmi : ∀ inc, inc ∈ cs (slotRecordId at_ row) →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l s.clock s.reports_owed
      s.advice_owed at_ row →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cs l s'.clock s'.reports_owed
        s'.advice_owed at_ row')
    (hdtw : ∀ da, TcpLayerTopInv.DeferredTwLive da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive da row' := by dtw_step) :
    TcpTopRel mem laws config key s' l h ∧ RowsInv mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l := by
  have hall : ∀ j r, SlotSome mem s' j r →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cs l s'.clock s'.reports_owed
        s'.advice_owed j r := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact hnew (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue
        hRows hnb hdue hslot)
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      have hs0 : SlotSome mem s j r := ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩
      exact TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue
          hRows hnb hdue hs0) hup.clock
        (fun hr => by rw [hro]; exact hr) (fun ha => by rw [hao]; exact ha)
  have hback : ∀ j r, SlotSome mem s' j r →
      ∃ r0, SlotSome mem s j r0 ∧ r.generation = r0.generation ∧ r.state = r0.state ∧
        r.ends = r0.ends ∧ r.bound = r0.bound ∧ r.reset = r0.reset ∧
        r.reports.pending = r0.reports.pending ∧ rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ da, TcpLayerTopInv.DeferredTwLive da r0 → r.state ≠ .Closed →
          (r.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → TcpLayerTopInv.DeferredTwLive da r) := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row, hslot, hgen, hstate, hends, hbound, hreset, hpend, hpendR, hdef, hdtw⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      exact ⟨r, ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ h _ _ => h⟩
  have hfwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ r, SlotSome mem s' j r ∧ slotRecordId j r = slotRecordId j r0 ∧ r.state = r0.state ∧
        r.reset = r0.reset ∧ r.reports.pending = r0.reports.pending ∧
        rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ inc, inc ∈ cs (slotRecordId j r0) →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r inc) := by
    intro j r0 hs0
    by_cases hji : j = at_
    · subst hji
      obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      obtain ⟨_, _, _, hread0⟩ := hslot
      rw [hread0] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row', ⟨cnt, hup.count.trans hcnt, hlt, hup.at_row⟩,
        by simp [slotRecordId, hgen], hstate, hreset, hpend, hpendR, hdef, hrmi⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      exact ⟨r0, ⟨cnt, hup.count.trans hcnt, hlt, (hup.other j hji).trans hread⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ hm => hm⟩
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hClk' : ClockInv mem laws config.receive_bytes key s' l := by
    refine hci.frame [.rows] ?_ ?_
    · clock_same
      case key => exact hup.key_eq
      case clock => exact hup.clock
      case clockLe => rw [hup.clock]
      case owed => exact hup.owed
      case owedLen => exact hup.owed_len
      case owedStart => exact hup.owed_start
      case turn => exact hup.turn
      case count => exact hup.count
      case deferredMask => exact hup.deferred_mask
      case deferredAt => exact hup.deferred_at
    · clock_rest
      case row_now_le => exact fun j r hs => (hall j r hs).row_now_le
      case row_ecn_hold_clock => exact fun j r hs => (hall j r hs).row_ecn_hold_clock
      case row_fresh_isn => exact fun j r hs => (hall j r hs).row_fresh_isn
  have hQ' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, h1, h2, h3, h4, h5⟩ := hq.owed_match
        refine ⟨ost, host, by rw [hup.owed_len]; exact h1,
          fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact h2 k hk,
          h3, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hs0, hidr, hrs, hm⟩ := h4 nm entry hmem
          obtain ⟨r, hs, hid', _, hreset', _⟩ := hfwd j r0 hs0
          exact ⟨j, r, ends, sq, tos, hop, tp, tv, te, hs, by rw [hid']; exact hidr,
            by rw [hreset']; exact hrs, hm⟩
        · intro j r ends sq tos hop tp tv te hs hrs
          obtain ⟨r0, hs0, hgen', _, _, _, hreset', _⟩ := hback j r hs
          rw [hreset'] at hrs
          have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
          rw [hid']
          exact h5 j r0 ends sq tos hop tp tv te hs0 hrs
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        obtain ⟨r0, hs0, _, hst', _, _, _, _, _, hdef', _⟩ := hback j r hs
        rw [hup.deferred_mask]
        exact hq.deferred_rows_sync ⟨j, r0, hs0, by rw [← hst']; exact hst,
          by rw [← hdef']; exact hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, hgen', hst', _, _, _, _, _, hdef', _⟩ := hback j r hs
        have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
        rw [hup.deferred_at, hid']
        exact hq.deferred_row_logged j r0 hs0 (by rw [← hst']; exact hst)
          (by rw [← hdef']; exact hbit)
      deferred_tw_live := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, -, hst', _, _, _, _, _, hdef', hdtw'⟩ := hback j r hs
        rw [hup.deferred_at]
        exact hdtw' _ (hq.deferred_tw_live j r0 hs0 (by rw [← hst']; exact hst)
          (by rw [← hdef']; exact hbit)) hst hbit
      deferred_owed_imp := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.owed_len]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hup.deferred_mask]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at]; exact hq.deferred_at_far hm
      reports_owed_sound := fun h0 j r hs => (hall j r hs).reports_owed_sound h0
      advice_owed_sound := fun h0 j r hs => (hall j r hs).advice_owed_sound h0
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hp2, hp3⟩ := hq.pending_reports_match
        refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rp => ?_⟩
        · obtain ⟨r0, hs0, _, _, _, _, _, hp', hpr', _⟩ := hback j r hs
          rw [hp', hpr']; exact hp2 j r0 hs0
        · rw [hp3 nm rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            obtain ⟨r, hs, hid', _, _, _, hpr', _⟩ := hfwd j r0 hs0
            exact ⟨j, r, hs, by rw [hid']; exact hidr, by rw [hpr']; exact hr⟩
          · rintro ⟨j, r, hs, hidr, hr⟩
            obtain ⟨r0, hs0, hgen', _, _, _, _, _, hpr', _⟩ := hback j r hs
            have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
            exact ⟨j, r0, hs0, by rw [← hid']; exact hidr, by rw [← hpr']; exact hr⟩ }
  have hRows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by rw [hup.count]; exact hRows.count_ok
      gen_mono := fun j r g hs hg => by
        obtain ⟨r0, hs0, hgen', _⟩ := hback j r hs
        rw [hgen']; exact hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r hs => (hall j r hs).cold_mask_sound
      live_no_reset := fun j r hs => (hall j r hs).live_no_reset
      live_no_close_report := fun j r hs => (hall j r hs).live_no_close_report
      est_fin_none := fun j r hs => (hall j r hs).est_fin_none
      est_recv_fin := fun j r hs => (hall j r hs).est_recv_fin
      rx_shift_eq := fun j r hs => (hall j r hs).rx_shift_eq
      retrans_limits_wf := fun j r hs => (hall j r hs).retrans_limits_wf
      syn_una_iss_sync := fun j r hs => (hall j r hs).syn_una_iss_sync
      ts_offset_sync := fun j r hs => (hall j r hs).ts_offset_sync
      receive_shift_sync := fun j r hs => (hall j r hs).receive_shift_sync
      pre_sync_clean := fun j r hs => (hall j r hs).pre_sync_clean
      send_max_le_buf := fun j r hs => (hall j r hs).send_max_le_buf
      reopen_no_syn_data := hRows.reopen_no_syn_data
      listen_start_clean := hRows.listen_start_clean
      all_syns_ws := hRows.all_syns_ws
      slot_wf := fun j r hs => (hall j r hs).slot_wf
      closed_inc_ended := fun nm hnm inc hinc hno => by
        apply hRows.closed_inc_ended nm hnm inc hinc
        rintro ⟨j, r0, hs0, hst0, hidr, hm⟩
        obtain ⟨r, hs, hid', hst', _, _, _, _, hrm⟩ := hfwd j r0 hs0
        subst hidr
        exact hno ⟨j, r, hs, by rw [hst']; exact hst0, hid', hrm inc hinc hm⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, _, hst1, he1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, _⟩ := hback j r2 hs2
        rw [he1, he2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hf1)
          (by rw [← hst2]; exact hf2)
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp => by
        obtain ⟨r10, hs10, _, hst1, he1, hb1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, hb2, _⟩ := hback j r2 hs2
        rw [hb1, hb2]
        rw [he1, he2] at hp
        exact hRows.unique_listen i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hl1)
          (by rw [← hst2]; exact hl2) hp
      reopen_saved_sync := fun j r inc ha => (hall j r ha.1).reopen_saved_sync inc ha.2 }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun j r inc ha => (hall j r ha.1).rto_floor inc ha.2
      persist_floor := fun j r inc ha => (hall j r ha.1).persist_floor inc ha.2
      persist_at_una := fun j r inc ha => (hall j r ha.1).persist_at_una inc ha.2
      time_wait_exact := fun j r inc ha => (hall j r ha.1).time_wait_exact inc ha.2
      time_wait_only := fun j r hs => (hall j r hs).time_wait_only
      user_timeout_valid := fun j r hs => (hall j r hs).user_timeout_valid
      idle_positive_and_eligible := fun j r hs => (hall j r hs).idle_positive_and_eligible
      idle_deadlines_exact := fun j r hs => (hall j r hs).idle_deadlines_exact
      rtt_min_floor := fun j r hs => (hall j r hs).rtt_min_floor
      timers_wake_eq := fun j r hs => (hall j r hs).timers_wake_eq }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha =>
        (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      unacked_retransmit_armed := fun j r inc ha => (hall j r ha.1).unacked_retransmit_armed inc ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha =>
        (hall j r ha.1).pending_report_pullable inc ha.2 }
  exact ⟨⟨hRel.kept, hClk', hQ', ⟨cs, hR, hRows', hnb', hdue'⟩, hRel.no_wire_close, hRel.no_rtt_cleared,
    hRel.open_first⟩, hRows', hnb', hdue'⟩

/-- `seat_syn_iss` at `row.now` on an unsent `SYN-SENT` row preserves `SlotInv`
without requiring `row.owes = true`, using `DueInv.active_open_syn_due` with `una = max`. -/
private theorem slotInv_seat_syn_iss_unsent_synSent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row seated : conn.Conn Bf Rn}
    {start chosenAt : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (h : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao i row)
    (hState : row.state = .SynSent)
    (hMaxIss : row.send.max = row.send.iss)
    (hStartLo : seq.CYCLE.val ≤ start.val) (hStartHi : start.val < seq.LIMIT.val - 1)
    (hDue : row.incarnation.isn = conn.Isn.Due) (hStartCy : start.val < seq.CYCLE.val + seq.CYCLE.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      lastReductionOffset inc.agreed (entries inc.log) = none)
    (hEq : seated = { row with
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := chosenAt,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold })
    (hFresh : row.reopen.from_tw = false →
      FreshIssSelected key seated ∧ chosenAt.val ≤ clk.val) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao i seated := by
  have four : HasFourTuple row.state := by rw [hState]; trivial
  have hOrState : row.state = .SynSent ∨ row.state = .SynReceived := Or.inl hState
  have hUnaIss : row.send.una = row.send.iss := (h.syn_una_iss_sync four).1 hOrState
  have hUnaMax : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
  have hUrg : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val :=
    send_buf_len_le_u64_sub_limit h.slot_wf.send_ring
  have hEqNow : seated = { row with
      now := row.now,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := chosenAt,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold } := hEq
  have hback : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt laws cs l i seated inc →
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha (by rw [hEq]) (by rw [hEq])
  have hframe : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt laws cs l i row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i seated) seated inc := by
    intro inc ha
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? ha.2.1
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ ha.2.2.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [show slotRecordId i seated = slotRecordId i row by simp [slotRecordId, hEq]]
    exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss ha.2.2 trace.1
      trace.events_ok hOrState hUnaIss hMaxIss hStartLo hStartHi
      (Nat.le_refl _) hRed (hNoRed inc ha.2.1) hUrg (fun hs => absurd (hState.symm.trans hs) (fun h => conn.State.noConfusion h)) hEqNow
  have hNextIss : row.send.next = row.send.iss := by
    have unaNext := (h.slot_wf.connected four).una_le_next
    have nextMax := (h.slot_wf.connected four).next_le_max
    rw [hUnaIss] at unaNext; rw [hMaxIss] at nextMax
    exact UScalar.eq_of_val_eq (by omega)
  have rdOf : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt laws cs l i seated inc →
      RowReadyOrDeferred seated := by
    intro inc ha
    rcases h.active_open_syn_due inc (hback inc ha) hState hNextIss with hrd | ⟨hlt, _⟩
    · unfold RowReadyOrDeferred at hrd ⊢
      rw [hEq]
      exact hrd
    · omega
  have hSack : TcpLayerSackInv.SackBoardInv (runsLaw laws) seated := by
    have hS := h.slot_wf.sack_board
    obtain ⟨hLenLe, hApart, hWithin⟩ := hS
    have hBoardNil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len = [] := by
      cases hbd : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hlt : x.1 < x.2 := by
          rw [hbd] at hApart
          cases xs with
          | nil => exact hApart
          | cons _ _ => exact hApart.1
        have hmem : x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len := by
          rw [hbd]; exact List.mem_cons_self ..
        have ⟨hlo, hhi⟩ := hWithin x hmem
        change row.send.una.val + 1 ≤ x.1 at hlo
        change x.2 ≤ row.send.max.val at hhi
        omega
    refine ⟨by rw [hEq]; exact hLenLe, by rw [hEq]; exact hApart, ?_⟩
    intro x hx
    rw [hEq] at hx
    change x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len at hx
    rw [hBoardNil] at hx; cases hx
  have hCold : ColdMaskSound seated := by
    have hc := h.cold_mask_sound
    unfold ColdMaskSound at hc ⊢
    rcases hc with ⟨c1, c2⟩
    refine ⟨?_, ?_⟩
    · intro htx
      rw [hEq]; apply c1
      unfold coldTx at htx ⊢
      rw [hEq] at htx
      dsimp only [conn.Conn.send_cold] at htx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at htx; exact htx
      · simp
    · intro hrx
      rw [hEq]; apply c2
      unfold coldRx at hrx ⊢
      rw [hEq] at hrx
      dsimp only [conn.Conn.send_cold] at hrx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at hrx; exact hrx
      · simp
  subst hEq
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := fun f _ _ => hFresh f
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hCold
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := fun _ => ⟨fun _ => rfl, fun _ => Or.inl hState⟩
      ts_offset_sync := fun hft => by
        dsimp only [conn.Conn.send_cold]
        cases row.incarnation.send_cold.urgent_active <;> exact h.ts_offset_sync hft
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := ?_
      send_max_le_buf := fun _ => by unfold textStart; dsimp only; omega
      slot_wf := ?_
      reopen_saved_sync := fun inc active reopened => by
        have e := hState.symm.trans (h.reopen_saved_sync inc (hback inc active) reopened).1
        cases e
      rto_floor := fun inc active finite => h.rto_floor inc (hback inc active) finite
      persist_floor := fun inc active finite => h.persist_floor inc (hback inc active) finite
      persist_at_una := fun _ _ _ => Or.inl rfl
      time_wait_exact := fun _ _ htw => by rw [hState] at htw; cases htw
      time_wait_only := h.time_wait_only
      user_timeout_valid := fun hne => by
        obtain ⟨u1, u2, u3⟩ := h.user_timeout_valid hne
        refine ⟨u1, u2, ?_⟩
        rcases u3 with hlt | hka
        · omega
        · exact Or.inr hka
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun inc ha _ => rdOf inc ha
      active_open_syn_due := fun inc ha _ _ => Or.inl (rdOf inc ha)
      ack_deadline_armed := fun inc idx rx active received needed unanswered => by
        have hne := (h.ack_deadline_armed inc idx rx (hback inc active) received needed unanswered).2.2.1
        exact absurd hState hne
      unacked_rto_armed := fun inc t0 active hout => by
        have hlt := (h.unacked_rto_armed inc t0 (hback inc active) hout).1
        omega
      unacked_retransmit_armed := fun _ _ hlt => absurd hlt (Nat.lt_irrefl _)
      zwp_armed := fun inc _ ha _ _ => ⟨fun _ => Or.inl (rdOf inc ha), fun _ => Or.inl (rdOf inc ha)⟩
      fin_queued_progress := fun inc ha _ => Or.inl (rdOf inc ha)
      fin_queued_ready := fun inc ha _ _ _ _ => rdOf inc ha
      unsent_progress := fun inc ha _ _ _ _ => Or.inl (rdOf inc ha)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  · refine ⟨h.pre_sync_clean.1, h.pre_sync_clean.2.1, fun hss => ?_⟩
    obtain ⟨p1, p2, _, p4, p5⟩ := h.pre_sync_clean.2.2 hss
    exact ⟨p1, p2, Nat.le_succ _, p4, p5⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, _, _, bounds⟩ := h.slot_wf
    refine { h.slot_wf with
        sack_board := hSack
        closed := fun hc => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four hc).elim
        listener := fun hl => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four hl).elim
        connected := ?_ }
    intro ft
    obtain ⟨b1, _, _, _, _, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, _, a28, a29,
      inc, last, matched, generation⟩ := bounds ft
    have hact : TcpLayerTopTimersTickSlot.ActiveAt laws cs l i row inc :=
      ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? last
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hfinNotSent := fin_not_sent_of_unsent_synSent matched
      trace.events_ok hState hMaxIss
    refine ⟨hStartLo, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      by dsimp only [conn.Conn.send]; omega,
      ⟨room_span_le _ (by dsimp only [conn.Conn.send]; omega),
        sendCeil_seat a6.2 hDue b1 hUnaIss hStartCy rfl rfl rfl rfl rfl hfinNotSent⟩,
      a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21, a22, a23, a24, a25,
      (by
        unfold TcpLayerTopInv.CongestionWf at a26 ⊢
        exact ⟨a26.1, hStartLo, Nat.lt_of_lt_of_le hStartHi (Nat.sub_le _ _)⟩),
      fun at' hfs => (hfinNotSent at' hfs).elim, a28, a29,
      inc, last, hframe inc hact, generation⟩
  · intro finite
    obtain ⟨helig, at_, before, bound⟩ := h.idle_positive_and_eligible finite
    refine ⟨?_, at_, before, bound⟩
    obtain ⟨hon, hka | hut⟩ := helig
    · exact ⟨hon, Or.inl ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, rfl⟩⟩
    · refine ⟨hon, Or.inr ⟨hut.1, hut.2.1, hut.2.2.1, ?_, ?_⟩⟩
      · rintro ⟨_, _, hne⟩; exact hne rfl
      · rcases hut.2.2.2.2 with hlt | hka
        · omega
        · exact Or.inr hka
  · obtain ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
    refine ⟨i1, i2, i3, fun hon => ?_,
      KaOwedDue.frame_send i5 rfl (fun _ => by rw [hMaxIss, hUnaIss]) rfl rfl rfl rfl (le_refl _)⟩
    obtain ⟨ika, iut⟩ := i4 hon
    refine ⟨?_, ?_⟩
    · rw [ika]; unfold keepAliveDeadline; simp [hState]
    · rw [iut]; unfold userTimeoutDeadline; simp [hState, hUnaIss, hMaxIss]

/-- Bundle of preserved fields and host invariants produced by virtually seating an
unsent `SYN-SENT` row `row` on `base` at `nativeClock` for a bare `<SYN>` arrival. -/
private structure SeatedUnsentBase {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (base baseSeated : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (h : List LayerEv)
    (at_ : Usize) (row rowSeat : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (ce : Bool) (nativeClock : U64) : Prop where
  rel : TcpTopRel mem laws config key baseSeated l h
  rows : RowsInv mem laws config key baseSeated cs l
  notBefore : NotBeforeInv mem laws baseSeated cs l
  due : DueInv mem laws baseSeated cs l
  slot : SlotSome mem baseSeated at_ rowSeat
  clock_eq : baseSeated.clock = base.clock
  owed_eq : baseSeated.owed = base.owed
  owed_start_eq : baseSeated.owed_start = base.owed_start
  owed_len_eq : baseSeated.owed_len = base.owed_len
  key_eq : baseSeated.key = base.key
  turn_eq : baseSeated.turn = base.turn
  reports_owed_eq : baseSeated.reports_owed = base.reports_owed
  advice_owed_eq : baseSeated.advice_owed = base.advice_owed
  deferred_mask_eq : baseSeated.deferred_mask = base.deferred_mask
  deferred_at_eq : baseSeated.deferred_at = base.deferred_at
  count_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count baseSeated.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows
  other_eq : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row baseSeated.rows j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j
  state_eq : rowSeat.state = .SynSent
  max_iss : rowSeat.send.max = rowSeat.send.iss
  now_eq : rowSeat.now = row.now
  gen_eq : rowSeat.generation = row.generation
  ends_eq : rowSeat.ends = row.ends
  timers_eq : rowSeat.timers = row.timers
  recv_eq : rowSeat.recv = row.recv
  recv_cold_eq : rowSeat.recv_cold = row.recv_cold
  agreed_eq : rowSeat.agreed = row.agreed
  ecn_eq : rowSeat.ecn = row.ecn
  retrans_eq : rowSeat.retrans = row.retrans
  opened_eq : rowSeat.opened = row.opened
  settings_eq : rowSeat.settings = row.settings
  tos_eq : rowSeat.tos = row.tos
  hop_eq : rowSeat.hop_limit = row.hop_limit
  reports_eq : rowSeat.reports = row.reports
  ts_bytes_eq : rowSeat.send_cold.ts_bytes = row.send_cold.ts_bytes
  ts_bytes_at_eq : rowSeat.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at
  path_mss_eq : rowSeat.send_cold.path_mss = row.send_cold.path_mss
  active_ts_offer_eq : rowSeat.send_cold.active_ts_offer = row.send_cold.active_ts_offer
  rxRcvNxt_eq : TcpLayerTopDataGeneralRx.rxRcvNxt rowSeat = TcpLayerTopDataGeneralRx.rxRcvNxt row
  rxRcvWnd_eq : TcpLayerTopDataGeneralRx.rxRcvWnd rowSeat = TcpLayerTopDataGeneralRx.rxRcvWnd row
  rxRcvNxt_clk_eq : TcpLayerTopDataGeneralRx.rxRcvNxt { rowSeat with now := nativeClock } =
    TcpLayerTopDataGeneralRx.rxRcvNxt { row with now := nativeClock }
  rxRcvWnd_clk_eq : TcpLayerTopDataGeneralRx.rxRcvWnd { rowSeat with now := nativeClock } =
    TcpLayerTopDataGeneralRx.rxRcvWnd { row with now := nativeClock }
  send_mss_eq : ∀ b v,
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss b = ok v →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowSeat decoded.options.mss b = ok v
  arrive_row_eq :
    arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock } base.key
      decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
      ce nativeClock =
    arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes rowSeat.agreed.receive_shift
  records : (row.isn = .Due → row.retrans.first_handoff = .None) →
    RecordsInv laws base cs → RecordsInv laws baseSeated cs
  isn_seated : rowSeat.isn = .Seated
  fresh_iss : row.reopen.from_tw = false →
    (row.isn = .Seated → TcpLayerTopTimersEmitRow.FreshIssSelected base.key row ∧
      row.incarnation.isn_chosen_at.val ≤ nativeClock.val) →
    TcpLayerTopTimersEmitRow.FreshIssSelected base.key rowSeat ∧
      rowSeat.incarnation.isn_chosen_at.val ≤ nativeClock.val

private theorem seat_unsent_synSent_on_base {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
    {net : fictionet_proto_tcp.segment.Network} {ce : Bool} {nativeClock : U64}
    (baseRel : TcpTopRel mem laws config key base l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key base cs l)
    (notBefore : NotBeforeInv mem laws base cs l)
    (due : DueInv mem laws base cs l)
    (slot : SlotSome mem base at_ row)
    (state : row.state = .SynSent)
    (maxIss : row.send.max = row.send.iss)
    (quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (hRed : row.isn = .Due → row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : row.isn = .Due → ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      lastReductionOffset inc.agreed (entries inc.log) = none)
    (clockAt : nativeClock.val ≤ base.clock.val) :
    ∃ baseSeated rowSeat,
      SeatedUnsentBase mem laws config key base baseSeated cs l h at_ row rowSeat
        decoded sg bytes net ce nativeClock := by
  let stepped : conn.Conn Bf Rn := { row with now := nativeClock }
  have hwakeFalse : seq.reached stepped.incarnation.timers.wake nativeClock = ok false :=
    reached_false quietAtClock
  have hng : ¬ (nativeClock > nativeClock) := fun hlt => Nat.lt_irrefl _ hlt
  have hnowStep : stepped.now = nativeClock := rfl
  have hrow1Step : { stepped with now := nativeClock } = stepped := rfl
  cases hisn : row.incarnation.isn with
  | Seated =>
    have harrEq : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped base.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce nativeClock =
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift := by
      have hunsent : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst stepped = ok false := by
        rw [TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec _ _ _ _ stepped state]
        simp [stepped, hisn]
      have hstInc : stepped.incarnation.state = .SynSent := state
      unfold arrive_row_with
      rw [hnowStep]
      simp only [hng, ↓reduceIte, bind_ok]
      rw [hwakeFalse, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hrow1Step]
      rw [hstInc]
      dsimp only
      rw [hunsent, bind_ok]
      simp only [TcpLayerTopHandshakeSynSentTake.has_spec, bind_ok, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    exact ⟨base, row, ⟨baseRel, rows, notBefore, due, slot, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, state, maxIss, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ hv => hv, harrEq, fun _ old => old, hisn, fun _ prior => prior hisn⟩⟩
  | Due =>
    obtain ⟨iss1, start, row2, hSeatRun, hStartEq, hStartLo, hStartHi, _, _, hRow2Eq⟩ :=
      TcpLayerTopTimersEmitRow.seat_syn_iss_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        stepped base.key nativeClock
    let rowSeat : conn.Conn Bf Rn :=
      { row with
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.isn_chosen_at := nativeClock,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold }
    have hRow2AsSeat : row2 = { rowSeat with now := nativeClock } := by
      rw [hRow2Eq]
    have freshIss : row.reopen.from_tw = false →
        TcpLayerTopTimersEmitRow.FreshIssSelected base.key rowSeat ∧
          rowSeat.incarnation.isn_chosen_at.val ≤ nativeClock.val := by
      intro fresh
      obtain ⟨selected, chosenAt⟩ := TcpLayerTopTimersEmitRow.freshIssSelected_of_seat
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (row := stepped) fresh hSeatRun
      rw [hRow2AsSeat] at selected chosenAt
      exact ⟨selected.frame rfl rfl rfl,
        Nat.le_of_eq (congrArg UScalar.val chosenAt)⟩
    have ⟨cnt, hcnt, hlt, hread⟩ := slot
    obtain ⟨_, back, erow, emut⟩ := laws.rows.1 base.rows at_
    rw [hread] at erow
    obtain rfl := ok_inj erow
    obtain ⟨ecount, eread⟩ := laws.rows.2.1 base.rows at_ row back emut rowSeat
    let baseSeated : Tcp M Bf Rn Rw Ow := { base with rows := back (some rowSeat) }
    have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem base baseSeated at_ rowSeat :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
        key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
        count := ecount,
        other := fun j hj => by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some rowSeat)) j = _
          rw [eread, ite_eq_right hj]
        at_row := by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some rowSeat)) at_ = _
          rw [eread, ite_eq_left rfl] }
    have four : HasFourTuple row.state := by rw [state]; trivial
    have hUnaIss : row.send.una = row.send.iss :=
      (rows.syn_una_iss_sync at_ row slot four).1 (Or.inl state)
    have hFinUnsent : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
      obtain ⟨inc0, hlast0, hm0, _⟩ := ((rows.slot_wf at_ row slot).connected four).matched
      obtain ⟨_, _, _, trace0⟩ :=
        (reads.1 _ hm0.in_names).2.2.2.2.2.2.2.2 inc0 (List.mem_of_getLast? hlast0)
      exact TcpLayerTopRowsInvPlusPrepare.fin_unsent_of_seat hm0 (Or.inl state) maxIss
        trace0.events_ok
    have hUrg : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val :=
      send_buf_len_le_u64_sub_limit (rows.slot_wf at_ row slot).send_ring
    have hRedVal : row.ecn.reduced_until.val < seq.CYCLE.val := hRed hisn
    obtain ⟨relS, rowsS, nbS, dueS⟩ :=
      rel_invs_of_slot_update_in_cs baseRel reads rows notBefore due slot hup rfl rfl
        rfl rfl rfl rfl rfl rfl (by simp [rowPendingReports, rowSeat]) rfl
        (fun inc hmem matched => by
          obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
          exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss matched trace.1
            trace.events_ok (Or.inl state) hUnaIss maxIss hStartLo hStartHi
            (Nat.le_refl _) hRedVal
            (hNoRed hisn inc (TcpLayerTopTimersOfferRow.last_of_matched reads matched hmem)) hUrg
            (fun hs => absurd (state.symm.trans hs) (fun h => conn.State.noConfusion h)) rfl)
        (fun inv => slotInv_seat_syn_iss_unsent_synSent (row := row) (seated := rowSeat)
          reads inv state maxIss hStartLo hStartHi hisn
          (by
            have hi : iss1.val < 4294967296 := by have := iss1.hBounds; simpa using this
            have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
            omega)
          hRedVal (hNoRed hisn) rfl
          (fun fresh => by
            obtain ⟨selected, before⟩ := freshIss fresh
            rw [baseRel.clock_inv.key_eq] at selected
            exact ⟨selected, Nat.le_trans before clockAt⟩))
    have slotS : SlotSome mem baseSeated at_ rowSeat :=
      ⟨cnt, ecount.trans hcnt, hlt, hup.at_row⟩
    have records : (row.isn = .Due → row.retrans.first_handoff = .None) →
        RecordsInv laws base cs → RecordsInv laws baseSeated cs := fun noHandoff old =>
      TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate old hup slot (fun _ _ => rfl)
        (fun last => by
          rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (at_ := at_) (row := row)
            (row' := rowSeat) rfl]
          exact last.of_kept (ReopenKept.of_same rfl rfl) (fun _ lastInc hr0 =>
            TcpLayerTopRowsInvPlusPrepare.seat_syn_iss_rowRecords (eff := row.now) (start := start)
              hr0 (Or.inl state) maxIss hUnaIss (noHandoff hisn) hisn (Nat.le_refl _) rfl hFinUnsent
              (TcpLayerTopRowsInvPlusPrepare.earliestOutstanding_none_of_unsent
                (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rows slot four
                  lastInc).2.2.2 four maxIss)))
    have scEq : rowSeat.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        rowSeat.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
        rowSeat.send_cold.path_mss = row.send_cold.path_mss ∧
        rowSeat.send_cold.active_ts_offer = row.send_cold.active_ts_offer := by
      dsimp only [rowSeat, conn.Conn.send_cold]
      cases row.incarnation.send_cold.urgent_active <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have smssEq : ∀ b v,
        arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss b = ok v →
        arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst rowSeat decoded.options.mss b = ok v := by
      intro b v hv
      obtain ⟨vS, hvS⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        rowSeat decoded.options.mss b
      have valR := TcpLayerTier1.send_mss_for_val _ _ _ _ row decoded.options.mss b v hv
      have valS := TcpLayerTier1.send_mss_for_val _ _ _ _ rowSeat decoded.options.mss b vS hvS
      have offerEq : TcpLayerUser.connSynTimestampOffer rowSeat =
          TcpLayerUser.connSynTimestampOffer row := by
        unfold TcpLayerUser.connSynTimestampOffer
        have hactEq : rowSeat.incarnation.send_cold.active_ts_offer =
            row.incarnation.send_cold.active_ts_offer := scEq.2.2.2
        rw [hactEq]
      have eqVal : vS = v := UScalar.eq_of_val_eq (by
        rw [valS, valR]
        have hpEq : rowSeat.incarnation.send_cold.path_mss =
            row.incarnation.send_cold.path_mss := scEq.2.2.1
        rw [hpEq, offerEq])
      rwa [eqVal] at hvS
    have harrEq : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped base.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce nativeClock =
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock }
        decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift := by
      have hunsent : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst stepped = ok true := by
        rw [TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec _ _ _ _ stepped state]
        have hm : stepped.send.max = stepped.send.iss := maxIss
        simp [stepped, hisn, hm]
      have hstInc : stepped.incarnation.state = .SynSent := state
      unfold arrive_row_with
      rw [hnowStep]
      simp only [hng, ↓reduceIte, bind_ok]
      rw [hwakeFalse, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hrow1Step]
      rw [hstInc]
      dsimp only
      rw [hunsent, bind_ok]
      simp only [TcpLayerTopHandshakeSynSentTake.has_spec, bind_ok, noAck, noRst, synSet]
      rw [ite_eq_left (by decide), hSeatRun, bind_ok, hRow2AsSeat]
    exact ⟨baseSeated, rowSeat, ⟨relS, rowsS, nbS, dueS, slotS, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, ecount, hup.other, state, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, scEq.1, scEq.2.1, scEq.2.2.1, scEq.2.2.2,
      by simp [TcpLayerTopDataGeneralRx.rxRcvNxt, rowSeat, state],
      by simp [TcpLayerTopDataGeneralRx.rxRcvWnd, rowSeat, state],
      by simp [TcpLayerTopDataGeneralRx.rxRcvNxt, rowSeat, state],
      by simp [TcpLayerTopDataGeneralRx.rxRcvWnd, rowSeat, state],
      smssEq, harrEq, records, rfl, fun fresh _ => freshIss fresh⟩⟩

/-! ## Section 3: Quiet unsent `SYN-SENT` arms -/

/-- Full-reset-ring (`s.owed_len = cap`) refusal for a bare `<SYN>` leaving effective
send MSS `0` on a quiet `SYN-SENT` row, parameterized by `controlOnly`, over the carried
relation (the row's clock moves, `RowBumpAt`). -/
theorem arrive_synSent_zeroMss_bare_full_reset_of_controlOnly {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (noAck : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  refine TcpLayerTopRowsInvPlusArrive.arriveOblPlus_of_rowBump H fun cs hreads hrows hnb hdue => ?_
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram
      syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using take
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have ⟨count, countRun, indexBound, rowRun⟩ := selected
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain rfl := slot_row_eq atRow selected
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem s now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have ⟨owed, _, owedLen, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ :=
    equiv
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem s start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := ok_inj read
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let next : Tcp M Bf Rn Rw Ow := { start with rows := backward (some stepped) }
  obtain ⟨nextCount, nextRows⟩ := laws.rows.2.1 start.rows slot row backward rowMut stepped
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem start next slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nextCount, ?_, ?_⟩
    · intro j other
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨dueT, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := dueT
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (hnb.time_wait_only slot row selected (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · rename_i notGt
      change ¬ row.now.val < eff.val at notGt
      exact UScalar.eq_of_val_eq (by omega)
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases hh : start.reports_owed
    · have no := rel.host_queue.reports_owed_sound (reports.symm.trans hh) slot row selected
      simp [no]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases hh : start.advice_owed
    · have no := rel.host_queue.advice_owed_sound (advice.symm.trans hh) slot row selected
      simp [no]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, next) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row backward
      rowMut wake (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) :=
    TcpLayerStepClock.step_clock_at_clock mem startClock
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, stampsEq⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have slotBounds := (hrows.slot_wf slot row selected).connected tuple
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have legacyFalse : Tcp.row_would_owe_reset mem next slot sg = ok false := by
    obtain ⟨_, _, resetEq⟩ :=
      TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem next slot stepped sg
        update.at_row state unaLimit
    rw [resetEq, flags, noRst, noAck]
    simp
  have zeroStepped : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss sg.stamps.isSome =
      ok 0#u64 := by
    have hst : sg.stamps.isSome = core.option.Option.is_some decoded.options.timestamps := by
      rw [stampsEq]; cases decoded.options.timestamps <;> rfl
    rw [hst]; exact zero
  have synFlagSpec : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true := by
    have h1 := TcpLayerArrive.has_syn sg.flags
    have hs : ((sg.flags &&& arrive.SYN) != 0#u8) = true := by rw [flags]; exact synSet
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, hs] at h1
    exact (ok_inj h1).symm
  have rstFlagSpec : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
    have h1 := TcpLayerArrive.has_rst sg.flags
    have hr : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [flags]; exact noRst
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, hr] at h1
    exact (ok_inj h1).symm
  have coldTrue : Tcp.listen_syn_would_owe_reset mem next slot sg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem next slot stepped sg
      decoded.options.mss update.at_row state 0#u64 zeroStepped]
    simp [synFlagSpec, rstFlagSpec]
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have taken := TcpLayerTier1.take_general_reset_queue_full mem start start next net bytes sy ce
    eff eff slot decoded sg _ clockStart decode segRead segAdmitted startFind tick
    ((owedLaw laws).as_ref next.owed) fullNext false legacyFalse (fun _ => coldTrue)
  have arrive := finish .Untaken next (takeEq.trans taken)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  obtain ⟨clockRel, timing, onTime, reads1, rows1, nb1, due1⟩ :=
    step_noop_event_with
      (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
      rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
      (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
      (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
      (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
      hreads hrows hnb hdue
  obtain ⟨startRel, startRowsInv, startNb, startDue⟩ :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv_with equiv clockRel rows1 nb1 due1
  obtain ⟨nextRel, nextRowsInv, nextNb, nextDue⟩ :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with startRel reads1 startRowsInv startNb
      startDue startSelected update rfl rfl rowLe (by rw [startClock])
  have owe := prepare (by rw [full]; exact rel.clock_inv.owed_cap_pos)
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event],
    ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
      selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩

/-- `take_general` on `base` for an unsent `SYN-SENT` bare `<SYN>` leaving effective
send MSS `0` with room in the reset ring, writing `{ rowSeat with now := clock, owes := true }`. -/
private theorem take_general_synSent_unsent_zeroMss_bare {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row rowSeat : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hstSeat : rowSeat.state = .SynSent)
    (hhopSeat : rowSeat.hop_limit = row.hop_limit)
    (hrepSeat : rowSeat.reports = row.reports)
    (hretSeat : rowSeat.retrans = row.retrans)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (textBound : sg.text.val < 4294967296)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (harrEq : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce clock =
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift)
    (zeroSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64)
    (capPos : 0 < ((owedLaw laws).view s.owed).length)
    (capBound : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (startBound : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (stampsOffSeat : rowSeat.agreed.stamps = .Off) :
    ∃ after rowsFinal ends present ecr tos item reply,
      Tcp.take_general mem s net bytes sy ce now = ok (.Row i, after) ∧
      after = { s with
        clock := clock
        rows := rowsFinal
        owed := after.owed
        owed_len := after.owed_len
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed } ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rowsFinal =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal i =
        ok (some { rowSeat with now := clock, owes := true }) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      TcpLayerTopHandshakeSynSentProcessStep.QueuedReset laws s after item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock, owes := true }
        0#u64 0#u64 arrive.RST = ok tos ∧
      arrive.reset_for sg = ok (.ResetAck reply) ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = rowSeat.hop_limit ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧
      item.seq = 0#u32 ∧ item.ack = reply ∧ item.flags = (arrive.RST ||| arrive.ACK) := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  let replyRow : conn.Conn Bf Rn := { rowSeat with now := clock, owes := true }
  obtain ⟨reply, replyRun⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.reset_for_noAck_exists sg noAck noRst textBound
  have rowWith := harrEq
  rw [TcpLayerTopHandshakeSynSentProcessStep.arrive_syn_sent_zeroMss_bare_spec _ _ _ _
    { rowSeat with now := clock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift noAck noRst synSet
    zeroSeat, replyRun, bind_ok] at rowWith
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_front_of_lookup
      (wouldReset := false) mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
      hnow oldClock hwake htw
      (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read
          hst huna noRst
          (fun ackSet => absurd ackSet (by rw [noAck]; exact Bool.false_ne_true)))
      (fun _ _ full => False.elim
        (Nat.ne_of_lt room (by simpa only [Slice.len_val] using congrArg UScalar.val full)))
  have live : replyRow.state ≠ .Closed ∧ replyRow.state ≠ .Listen := by
    change rowSeat.state ≠ .Closed ∧ rowSeat.state ≠ .Listen
    rw [hstSeat]; simp
  obtain ⟨tos, tosRead⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    replyRow 0#u64 0#u64 arrive.RST
  let s3 : Tcp M Bf Rn Rw Ow := { s with
    clock := clock
    rows := back (some replyRow)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have nonempty : arrive.Reply.ResetAck reply ≠ .None := by intro eq; cases eq
  obtain ⟨after, owe, _, _, _, _, _, _, _, _, _, _, cap, _, added⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3 capPos capBound startBound room
      ends (.ResetAck reply) tos rowSeat.hop_limit present 0#u32 ecr
  obtain ⟨len, older, item, itemRead, itemFields⟩ := added nonempty
  obtain ⟨framed, framedOwe, frame, _⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec
    mem laws s3 ends (.ResetAck reply) tos rowSeat.hop_limit present 0#u32 ecr
    capPos capBound (Nat.le_of_lt room) startBound
  have sameHost := TcpLayerArrive.ok_inj (framedOwe.symm.trans owe)
  subst framed
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      replyRow tos rowSeat.hop_limit :=
    ⟨fun inactive => by
      rcases inactive with closed | listen
      · exact False.elim (live.1 closed)
      · exact False.elim (live.2 listen),
      fun _ => ⟨tosRead, rfl⟩⟩
  have notFull : ¬ (s.owed_len = Slice.len ((owedLaw laws).view s.owed) ∧ false = true) := by
    rintro ⟨_, impossible⟩; cases impossible
  have resetZero : TcpLayerTopCloseSpec.resetTimestampValue replyRow = 0#u32 := by
    have stS : replyRow.incarnation.state = .SynSent := hstSeat
    have smS : replyRow.incarnation.agreed.stamps = .Off := stampsOffSeat
    unfold TcpLayerTopCloseSpec.resetTimestampValue TcpLayerTopCloseSpec.negotiatedResetTimestampValue
    rw [stS, smS]
  have repP : replyRow.reports.pending = row.reports.pending := by
    change rowSeat.reports.pending = _; rw [hrepSeat]
  have advP : replyRow.retrans.negative_advice_owed = row.retrans.negative_advice_owed := by
    change rowSeat.retrans.negative_advice_owed = _; rw [hretSeat]
  have took := (take.2 notFull
    (.ResetAck reply) replyRow tos rowSeat.hop_limit rowWith marks).2 after nonempty (by
      rw [resetZero]
      simpa only [s3, repP, advP, ← Bool.or_assoc, Bool.or_self] using owe)
  obtain ⟨finalCount, finalRows⟩ := laws.rows.2.1 rowsTick i stepped back rowMut replyRow
  have _ := hhopSeat
  refine ⟨after, back (some replyRow), ends, present, ecr, tos, item, reply, took, frame,
    finalCount.trans count, by rw [finalRows, ite_eq_left rfl], ?_, ⟨cap, len, older, itemRead⟩,
    endRead, stamp, tosRead, replyRun, itemFields⟩
  intro j ne
  rw [finalRows, ite_eq_right ne]
  exact other j ne

/-- `TakenArriveOblPlus` for a quiet unsent `SYN-SENT` row receiving a bare `<SYN>`
with effective send MSS `0` and room in the reset ring. -/
theorem arrive_synSent_unsent_zeroMss_bare_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      TcpLayerTopHandshakeSynSentZeroMss.SynSentZeroBareGuard laws s row decoded) :
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key s l h now b := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot0, _⟩ := target
  have hRed : row.isn = .Due → row.ecn.reduced_until.val < seq.CYCLE.val := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    have bounds := (rowsPlus0.1.slot_wf _ row hslot0).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, inc0, last0, _⟩ := bounds four0
    exact fun due => ((rowsPlus0.reads hslot0 last0).seat_reads (Or.inl state) maxIss0 due).1
  have noHandoff : row.isn = .Due → row.retrans.first_handoff = .None := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨_, last0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus0.1 hslot0 four0
    exact fun due => ((rowsPlus0.reads hslot0 last0).seat_reads (Or.inl state) maxIss0 due).2.1
  have hpath : 12 < row.send_cold.path_mss.val :=
    TcpLayerTopHandshakeSynSentProcess.pathRoomOk_of_plus H hslot0 state
  have stampsOff : row.agreed.stamps = .Off ∧ row.send_cold.active_ts_offer = .Current := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    obtain ⟨_, last0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus0.1 hslot0 four0
    have fresh0 := (rowsPlus0.reads hslot0 last0).syn_sent state
    exact ⟨fresh0.stamps_off, fresh0.unsent_ts_offer maxIss0⟩
  refine TcpLayerTopRowsInvPlusArriveSynSent.arrive_selected_of_general_step_unicast_taken_plus H target
    (TcpLayerTopRowsInvPlusArriveSynSent.general_step_of_ticked ?_)
  intro proto dg src dst net bytes sy ce base effective cs _ t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel reads rows notBefore due baseRecords clock selected
  obtain ⟨_, packet, _, _, _, _, decoded, _,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by have equal := input.symm.trans hb; cases equal; rfl
  subst packet
  rw [addresses] at addr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data; obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns; obtain rfl := TcpLayerArrive.ok_inj syns
  obtain ⟨maxIss, _, _, _⟩ := unsent_synSent_send_eqs rows slot state unsent
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, zero, originalRoom⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, _, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, seqSpec,
    _, _, sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
  have ackOff : spec.header.flags.ack = false := wireAck.trans noAck
  have rstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have synOn : spec.header.flags.syn = true := wireSyn.trans synSet
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨dueT, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := dueT
    rw [nativeAt] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by rw [state]; exact conn.State.noConfusion)).2
    rw [twFar] at flag; cases flag
  obtain ⟨baseSeated, rowSeat, sb⟩ :=
    seat_unsent_synSent_on_base (decoded := decoded) (bytes := bytes) (net := net) (ce := ce)
      baseRel reads rows notBefore due slot state maxIss
      quietAtClock noAck noRst synSet hRed
      (fun due inc hl => (((baseRecords at_ row slot).last inc hl).2.1.seat_reads (Or.inl state)
        maxIss due).2.2.2.1)
      (by
        rw [nativeAt, baseRel.clock_inv.clock_eq]
        exact (TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now)
          rfl).ge)
  have fourSeat : HasFourTuple rowSeat.state := by rw [sb.state_eq]; trivial
  obtain ⟨inc, last, matchedSeat, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc sb.rows sb.slot fourSeat
  obtain ⟨_, listSeat⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, noPeer, phaseStart, listensFalse, actOpen, _⟩ :=
    unsent_synSent_log_facts matchedSeat sb.state_eq sb.max_iss
  have activeCurSeat : rowSeat.send_cold.active_ts_offer = .Current :=
    sb.active_ts_offer_eq.trans stampsOff.2
  have tsOfferSeat := (unsent_ts_offer_eq_setting matchedSeat activeCurSeat).1
  have zeroSeat0 := sb.send_mss_eq _ 0#u64 zero
  have pathSeat : 12 < rowSeat.send_cold.path_mss.val := by rw [sb.path_mss_eq]; exact hpath
  obtain ⟨_, noRoom⟩ :=
    zeroMss_mss_head_and_noSendRoom rowSeat decoded spec pathSeat optionsRep zeroSeat0
  have fourRow : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourRow
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pairSeat : endsToPair row.ends = inc.pair := by
    rw [← sb.ends_eq]; exact matchedSeat.pair_eq fourSeat
  rw [pairSeat] at remoteAddr localAddr pairNetwork
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := TcpLayerTopDataGeneralRx.rxRcvNxt rowSeat
          rcvWnd := TcpLayerTopDataGeneralRx.rxRcvWnd rowSeat
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := .replyRst
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none
          timestampOffer := TcpLayerUser.connSynTimestampOffer rowSeat } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pairSeat, destPort, ← destEq]; cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pairSeat, sourcePort, ← sourceEq]; cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads sb.rows inc.pair).mpr
    ⟨at_, rowSeat, sb.slot, fourSeat, matchedSeat.pair_eq fourSeat⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    unfold ActionOk
    rw [phaseStart]
    dsimp only [x, Rx.seg, dgArrival]
    simp only [Bool.false_eq_true, ↓reduceIte, ackOff, rstOff, synOn]
    exact Or.inr ⟨noRoom, trivial⟩
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    simp [rstOff]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _; intro impossible; cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same; rw [pairNetwork] at same; cases same; exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found; cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn :
        (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicastSyn, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  have slotBounds := (rows.slot_wf at_ row slot).connected fourRow
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq
    omega
  obtain ⟨reply, resetRun, replyValue⟩ :=
    TcpLayerTopHandshakeSynSentZeroMss.reset_for_noAck_spec sg noAck noRst textBound
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
    have eq := baseObservation.1.1
    have owedEq : base.owed = s.owed :=
      (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
    have lenEq : base.owed_len = s.owed_len :=
      (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
    rw [owedEq, lenEq]; exact originalRoom
  have zeroSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact zeroSeat0
  have stampsOffSeat : rowSeat.agreed.stamps = .Off := by
    rw [sb.agreed_eq]; exact stampsOff.1
  have geometry := baseRel.clock_inv
  obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, reply', take, frame, count, atRow, other,
    ⟨cap, len, older, queuedItem⟩, endRead, marks, tosRead, replyRun, itemEnds, itemTos, itemHop,
    itemPresent, itemStamp, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
    take_general_synSent_unsent_zeroMss_bare mem laws base net bytes sy ce effective
      decode segment notIgnored nativeFind slot state sb.state_eq sb.hop_eq sb.reports_eq
      sb.retrans_eq clockAtMax oldClock quietAtClock far unaLimit textBound noAck noRst synSet
      sb.arrive_row_eq zeroSeat geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt
      room stampsOffSeat
  have sameReply : reply' = reply := by
    have equal := TcpLayerArrive.ok_inj (replyRun.symm.trans resetRun)
    cases equal; rfl
  have revSeat : NetMatches net rowSeat.ends.network := by rw [sb.ends_eq]; exact reverseNetwork
  have endMatch : ends = rowSeat.ends :=
    TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends revSeat
      (by rw [sb.ends_eq]; exact sourceEq.symm) (by rw [sb.ends_eq]; exact destEq.symm)))
  have tosMatch : tos = rowSeat.tos &&& 252#u8 :=
    TcpLayerArrive.ok_inj (tosRead.symm.trans (tx_tos_rst_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := nativeClock, owes := true }))
  let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  have ackField : x.seg.header.seq + UInt32.ofNat x.seg.segLen = UInt32.ofNat item.ack.val := by
    rw [itemAck, sameReply]
    show spec.header.seq + UInt32.ofNat spec.segLen = UInt32.ofNat reply.val
    rw [replyValue]
    unfold Segment.segLen
    rw [seqSpec, ← textEq, flagSpec]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
    omega
  have itemMatches := TcpLayerTopHandshakeSynSentZeroMss.owedItem_rstTx_noAck item x m t present ecr
    hold matchedSeat fourSeat pairNetwork ackOff (itemEnds.trans endMatch) (itemTos.trans tosMatch)
    itemHop itemPresent itemStamp itemEcho itemSeq ackField itemFlags ports.1 ports.2.1
  have stampEcho : x.seg.header.flags.ack = false → ∀ e, rstStamp present ecr = some e →
      e ∈ x.seg.tsValues.map (·.1) :=
    fun _ e same => TcpLayerTopHandshakeSynSentZeroMss.stamp_mem_tsValues optionsRep stampsEq marks same
  have notCrossing :=
    TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
  have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
    noPeer (by change RxAction.replyRst ≠ .process; decide)
    (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
    (readAction _ pairNetwork) rfl outside
  have openTcb : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true :=
    Or.inr ⟨listensFalse, actOpen⟩
  have reports : (row.reports.pending || base.reports_owed) = baseSeated.reports_owed := by
    rw [sb.reports_owed_eq]
    cases pending : base.reports_owed
    · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have advice : (row.retrans.negative_advice_owed || base.advice_owed) = baseSeated.advice_owed := by
    rw [sb.advice_owed_eq]
    cases pending : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x m])
  have bounds : TcpLayerTopFrame.RowBounds rowSeat :=
    TcpLayerTopFrame.rowBounds_of_rowsInv sb.rows sb.slot fourSeat
  have timeEq : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t := clock
  have stateFacts := matchedSeat.state_sync fourSeat
  have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, sb.state_eq]
  have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, sb.state_eq]
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro presentIss
    have absent := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
      (matchedSeat.unsent_syn_no_syns fourSeat (congrArg UScalar.val sb.max_iss)).1
    rw [absent] at presentIss; cases presentIss
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    rw [← nativeAt, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx_of_tcb
    (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
    reads matchedSeat.in_names listSeat pairNetwork hostTimes rfl matchedSeat.not_ended
    matchedSeat.not_awaiting_rst matchedSeat.not_pending_abort notLastAck notTw matchedSeat.no_abort_call
    matchedSeat.no_pending_obl openTcb flightBound matchedSeat.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf,
      fixedHeaderLen, netSwap, TcpSegmentRfc.netOf]) rfl
    challenge receive rfl
    (fun _ _ => tsOfferSeat)
    stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _ noPeer⟩)
    (fun _ hh => (hh rfl).elim)
    notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip
  have oldClockSeat : rowSeat.now.val ≤ nativeClock.val := by rw [sb.now_eq]; exact oldClock
  have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst_rstTx
    (bufLaw laws) (runsLaw laws) (t := t) (row := { rowSeat with now := nativeClock }) sb.state_eq
    (TcpLayerTopTimersTickRfc.rmi_now_bump matchedSeat oldClockSeat) rfl rfl bounds noPending
  have roomSeated : baseSeated.owed_len.val < ((owedLaw laws).view baseSeated.owed).length := by
    rw [sb.owed_len_eq, sb.owed_eq]; exact room
  obtain ⟨related, atTime, onTime, recStep⟩ := TcpLayerTopRowsInvPlusArriveSynSent.connRst_step_records_rstTx
    (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
    (more := rstMore inc x m) (item := item) (ow := true)
    sb.rel reads sb.rows sb.notBefore sb.due sb.slot sb.state_eq listSeat matchedSeat
    openTcb pairNetwork rfl (fun _ _ => tsOfferSeat) stampEcho
    notCrossing clock.symm reading ports returnRoute dispatch challenge receive
    (rstHeld_ok _ _) rfl ip
    (by rw [frame, sb.clock_eq]; exact clockAtMax)
    (by rw [frame, sb.owed_start_eq])
    (by rw [sb.owed_eq]; exact cap)
    (by rw [sb.owed_len_eq]; exact len)
    roomSeated
    (fun k hk => by
      rw [sb.owed_len_eq] at hk
      rw [sb.owed_eq, sb.owed_start_eq]
      exact older k hk)
    (by rw [sb.owed_eq, sb.owed_start_eq, sb.owed_len_eq]; exact queuedItem)
    (by rw [timeEq]; exact itemMatches)
    (by rw [frame, sb.key_eq]) (by rw [frame, sb.turn_eq])
    (by rw [frame]; exact reports) (by rw [frame]; exact advice)
    (by rw [frame, sb.deferred_mask_eq]) (by rw [frame, sb.deferred_at_eq])
    (by rw [frame, sb.count_eq]; exact count)
    (fun j ne => by rw [frame]; exact (other j ne).trans (sb.other_eq j ne).symm)
    nativeClock oldClockSeat (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
    (by rw [timeEq]; exact matchedAfter)
  rw [clock] at related atTime onTime recStep
  obtain ⟨csAfter, readsAfter, rowsAfter, notBeforeAfter, dueAfter, recordsAfter⟩ := recStep
  exact ⟨at_, after, _, take, related, atTime, onTime, ⟨csAfter, readsAfter, rowsAfter,
    notBeforeAfter, dueAfter, fun old => recordsAfter (sb.records noHandoff old)⟩⟩

/-! ## Section 4: Unsent positive-MSS bare `<SYN>` (`SYN-SENT → SYN-RECEIVED`) -/

private theorem crossing_agreedOk_unsent {B E : Type} {p : List Event} {x : Rx}
    (v : IpVersion) (r : Nat) (after : conn.Conn B E) (mss : Option U16)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc p)
    (hnoSyns : ourSyns p = [])
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hmss : OptionChoice x.seg.mssValues (mss.map (·.val))) :
    AgreedOk v r (p ++ [.received x])
      (TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed mss v after) := by
  refine ⟨?_, ?_⟩
  · intro ps hps
    rw [TcpLayerTopHandshakeSynSentCrossingFields.peerSyn_snoc_crossing hnp hsyn hact] at hps
    obtain rfl := Option.some.inj hps
    have h0 := TcpLayerTopHandshakeListenSynTrace.sendMss_of_decode v x.seg mss hsyn hmss
    unfold TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed
    revert h0 hmss
    cases mss <;> intro _ h0 <;> exact h0
  · intro hhs
    unfold handshakeSeen at hhs
    rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns] at hhs
    simp at hhs

private theorem crossingInc_agreed (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).agreed = a' := rfl

private theorem crossingInc_start (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).start = inc.start := rfl

private theorem receiveState_crossing_unsent (a' : Agreed) {p : List Event} {x : Rx}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc p)
    (hnoSyns : ourSyns p = [])
    (_hfin : ourFinSeq p = none)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hsyn : x.seg.header.flags.syn = true) (hlen : x.seg.data.length < 65536) :
    receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  have h0 : receiveState a' p = none :=
    TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' p hnp
  have hest : established a' (p ++ [.received x]) = false := by
    have hsa := sndState_synAcked_false_of_ourSyns_nil a' (p ++ [.received x])
      (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns])
    simp [established, hsa]
  have hlt_f : ∀ (len : Nat), len < 65536 →
      lt32 (x.seg.header.seq + UInt32.ofNat (len + 1)) (x.seg.header.seq + 1) = false := by
    intro len hlt
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    have hdiff : (x.seg.header.seq + 1) - (x.seg.header.seq + UInt32.ofNat (len + 1)) =
        0 - UInt32.ofNat len := by
      apply UInt32.toNat.inj
      simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat]
      have _ := x.seg.header.seq.toNat_lt
      have _ : UInt32.size = 4294967296 := rfl
      have hl1 : (UInt32.ofNat (len + 1)).toNat = len + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
      have hl0 : (UInt32.ofNat len).toNat = len := UInt32.toNat_ofNat_of_lt' (by omega)
      rw [hl1, hl0]
      omega
    rw [hdiff]
    cases len with
    | zero => decide
    | succ k =>
      have hsub : ((0 : UInt32) - UInt32.ofNat (k + 1)).toNat = 4294967296 - (k + 1) := by
        rw [UInt32.toNat_sub]
        have _ : UInt32.size = 4294967296 := rfl
        have h0u : (0 : UInt32).toNat = 0 := rfl
        have hk : (UInt32.ofNat (k + 1)).toNat = k + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
        rw [h0u, hk]; omega
      rw [hsub]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
  have hps0 := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp
  have hfin_done :
      (if x.seg.header.flags.fin &&
          (receivePositions a' p x).contains (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))
       then some (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))
       else none).any (fun f => lt32 f (x.seg.header.seq + 1)) = false := by
    cases hf : x.seg.header.flags.fin with
    | false => simp
    | true =>
      have hseglen : x.seg.segLen - 1 = x.seg.data.length + 1 := by
        unfold Segment.segLen; simp [hsyn, hf]
      split
      · simp only [Option.any_some, hseglen]
        exact hlt_f x.seg.data.length hlen
      · rfl
  unfold receiveState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change receiveStep a' (receiveState a' p) (p, .received x) = _
  rw [h0]
  simp only [receiveStep, receiveArrival, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, hest, hps0, Option.isSome_none, Bool.false_and, Bool.or_false,
    Option.map_some, hq]
  rw [hfin_done]
  simp

private theorem crossing_ecn_sync_unsent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hst : row.state = .SynSent)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hnoSyns : ourSyns inc.proto = [])
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hsyn : x.seg.isSyn = true)
    (hce : x.d.ceHonored = false)
    (hece : row.ecn.ece_owed = false) (_hhold : row.ecn.timer_hold = false)
    (hece' : row'.ecn.ece_owed = row.ecn.ece_owed) (hcwr' : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hru : row'.ecn.reduced_until = row.ecn.reduced_until)
    (_hth : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hecnA : row.agreed.ecn = .On → row'.agreed.ecn = .On)
    (hecnS : row.ecn.enabled = .On → x.seg.isEcnSetupSyn = true → row'.agreed.ecn = .On)
    (huna : row'.send.una = row.send.una) (hmx : row'.send.max = row.send.max)
    (hfin : row'.send.fin = row.send.fin) (hiss : row'.send.iss = row.send.iss) :
    TcpLayerTopFrame.Fld.ecn_sync.holds lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnp' : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj (entries inc.log)) := hnp
  have hp : proj (entries inc.log) = inc.proto := rfl
  have hold := TcpLayerTopFrame.rowMatchesInc_field hm .ecn_sync
  have hsyns := TcpLayerTopFrame.rowMatchesInc_field hm .syn_sent_syns
  simp only [TcpLayerTopFrame.Fld.holds] at hold hsyns
  obtain ⟨o1, -, -, o4, o5, o6, o7, -, o9, o10⟩ := hold hft
  have hoff : ackedStreamOffset a' (inc.proto ++ [.received x]) =
      ackedStreamOffset inc.agreed inc.proto := by
    rw [TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil a' _
        (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns]),
      TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed _ hnoSyns]
  have hon : ∀ t ∈ txs inc.proto, t.seg.isEcnSetup = true → x.seg.isEcnSetup = true →
      row'.agreed.ecn = .On := by
    intro t ht hte hxe
    have hsynT : t.seg.isSyn = true :=
      TcpLayerTopHandshakeSynSentEstFields.isSyn_of_isEcnSetup hte
    have hmemS : t.seg ∈ ourSyns inc.proto := by
      unfold ourSyns
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hsynT⟩
    have hen := (hsyns hst t.seg hmemS).2.2.1
    rw [hte] at hen
    have hen' : row.ecn.enabled = .On := by
      revert hen; cases row.ecn.enabled <;> simp
    refine hecnS hen' ?_
    have hsa : x.seg.isEcnSetupSynAck = false := by
      simp [Segment.isEcnSetupSynAck, Segment.isSynAck, hackf]
    unfold Segment.isEcnSetup at hxe
    rw [hsa, Bool.or_false] at hxe
    exact hxe
  have hect : ectEver (inc.proto ++ [.received x]) = ectEver inc.proto := by
    unfold ectEver; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hcwr : cwrPending a' (inc.proto ++ [.received x]) = cwrPending inc.agreed inc.proto := by
    have h1 : cwrPending a' (inc.proto ++ [.received x]) = cwrPending a' inc.proto := by
      unfold cwrPending
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]; rfl
    rw [h1, TcpLayerTopHandshakeSynSentAgreedEventCommon.cwrPending_agreed inc.agreed a' hnp]
  have he0 : eceOn inc.proto = false := by
    cases hh : eceOn inc.proto
    · rfl
    · have := o4.mp hh; rw [hece] at this; cases this
  have he1 : eceOn (inc.proto ++ [.received x]) = false := by
    unfold eceOn at he0 ⊢
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.foldl_append, he0]
    simp [hce]
  have hred : reducedThisWindow a' (entries inc.log ++ [.received x m]) =
      reducedThisWindow inc.agreed (entries inc.log) := by
    unfold reducedThisWindow
    rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
        (fun _ hh => by cases hh) (fun _ hh => by cases hh) (fun _ _ hh => by cases hh)
        (fun _ _ hh => by cases hh),
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp',
      TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hp, hoff,
      TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
  simp only [TcpLayerTopFrame.Fld.holds,
    crossingInc_agreed,
    TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
    TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
  intro _
  refine ⟨fun he => ?_, fun he => ?_, fun he _ => ?_, ?_, fun hp' => ?_, fun hco he => ?_,
    fun hr => ?_, fun _ => ?_, ?_⟩
  · rw [hect] at he; exact hecnA (o1 he)
  · simp only [ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1.1.1
    exact hon t ht hte he.1.1.2
  · simp only [ecnRequired, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1
    have hxe : x.seg.isEcnSetup = true := by
      have h2 := he.2
      unfold Segment.isNonEcnSetup at h2
      rw [hsyn] at h2; simpa using h2
    exact hon t ht hte hxe
  · simp only [he1, hece', hece]
  · rw [hcwr] at hp'; rw [hcwr']; exact o5 hp'
  · rw [hect] at he; rw [hcwr]; rw [hcwr'] at hco; exact o6 hco he
  · rw [huna, TcpLayerTier1.eceDataEnd_congr hfin hmx, hru] at hr; rw [hred]; exact o7 hr
  · intro i _ _ hi hp0 _ hmay _ _ _ _ _
    exfalso
    by_cases hlt : i < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hi
      exact TcpLayerTopHandshakeSynSentAgreedCongFns.notProc_of_getElem hnp' hi hp0
    · have hle : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hle] at hi
      have hi0 : i - (entries inc.log).length = 0 := by
        cases hd : i - (entries inc.log).length with
        | zero => rfl
        | succ _ => rw [hd] at hi; simp at hi
      have hieq : i = (entries inc.log).length := by omega
      subst hieq
      rw [List.take_left' rfl,
        TcpLayerTopHandshakeSynSentCrossingSync.ecnMayMark_noProc hnp'] at hmay
      cases hmay
  · refine TcpLayerTopInv.reductionWindow_keep ⟨o9, o10⟩ ?_ ?_ hoff
      (by rw [huna]) (TcpLayerTier1.ecnReductionCeiling_congr hiss hmx) (by rw [hru]) (TcpLayerTier1.eceDataEnd_val_congr hfin hmx)
      (fun _ => Or.inr hst) (by rw [hiss])
    · rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
          (fun _ hh => by cases hh) (fun _ hh => by cases hh) (fun _ _ hh => by cases hh)
          (fun _ _ hh => by cases hh),
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp']
    · rw [TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']

private theorem crossing_hrest_unsent {Bf Rn Secret : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynSent)
    (huna0 : row.send.una = row.send.iss) (hmax0 : row.send.max = row.send.iss)
    (hst' : row'.state = .SynReceived)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hnoSyns : ourSyns inc.proto = [])
    (hfin : ourFinSeq inc.proto = none)
    (hph0 : phase inc.agreed inc.proto = .start)
    (hopenCall : (entries inc.log).any Entry.openCall = true)
    (hact : x.d.action = .process)
    (hackf : x.seg.header.flags.ack = false)
    (_hrstf : x.seg.header.flags.rst = false)
    (hsyn : x.seg.isSyn = true)
    (hinit : x.seg.isInitialSyn = true) (hq : x.d.queued = [])
    (hrcv : receiveState a' (inc.proto ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false })
    (howed0 : owedReplies inc.agreed inc.proto = [])
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hpass : passiveOpen (inc.proto ++ [.received x]) = false)
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a' (inc.proto ++ [.received x]))
    (hno : NoPendingEndpointObligations tcpEndpointConfig a' (entries inc.log ++ [.received x m])
      inc.start.isReopened)
    (hiss : row'.send.iss = row.send.iss) (huna : row'.send.una = row.send.una)
    (hmx : row'.send.max = row.send.max) (hfinr : row'.send.fin = row.send.fin)
    (hbuf : row'.send_buffer = row.send_buffer) (hnext : row'.send.next = row'.send.iss)
    (hirs : x.seg.header.seq = UInt32.ofNat row'.recv.irs.val)
    (hrnext : row'.recv.next.val = row'.recv.irs.val + 1)
    (hurg : row'.recv.urgent = row'.recv.next)
    (hrfin : row'.recv.fin = false) (hkf : keptPeerFin row' = none)
    (hefar : row'.recv_cold.early_fin = seq.FAR)
    (hlen0 : row'.recv_buffer.len = 0#usize) (hearly : row'.early.len = 0#usize)
    (hsig : row'.recv_cold.urgent_signaled = false)
    (hunack : row'.recv.unacknowledged = 0#u8) (hackt : row'.timers.ack = seq.FAR)
    (hhas : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hrt : row'.timers.retransmit = row.timers.retransmit) (hrtt : row'.rtt = row.rtt)
    (hmss : row'.agreed.receive_mss = conn.MSS_V4 ∨ row'.agreed.receive_mss = conn.MSS_V6)
    (hopen : row'.opened = conn.Opened.Active) (htw : row'.reopen.from_tw = false)
    (hsettled : row'.send_cold.crossing = .Settled)
    (hecn : row'.agreed.ecn = .On → x.seg.isEcnSetupSyn = true)
    (hscale : row'.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false)
    (hshift : row'.agreed.scaling = conn.Scaling.On →
      ∃ sc ∈ x.seg.wsValues, row'.agreed.send_shift.val = effectiveShift sc)
    (hts : row'.agreed.stamps = conn.Stamps.On → x.seg.tsValues ≠ [])
    (hsack : row'.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true)
    (hrepair : row'.congestion.repair = .Sack → row'.agreed.sack = .On)
    (hsm : row'.agreed.send_mss.val ≤
      min a'.sendMss (match row'.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match row'.agreed.stamps with | .On => 12 | .Off => 0))
    (hr : a'.rcvShift = row'.agreed.receive_shift.val)
    (hsd : a'.sndShift = row'.agreed.send_shift.val)
    (htsok : a'.tsOk = (match row'.agreed.stamps with | .On => true | .Off => false))
    (hpaws : a'.pawsEnabled = true)
    (hTs : TcpLayerTopFrame.Fld.ts_sync.holds lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hEcn : TcpLayerTopFrame.Fld.ecn_sync.holds lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hAlive : TcpLayerTopFrame.Fld.alive_sync.holds lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hKarn : TcpLayerTopFrame.Fld.karn_sync.holds lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hoffer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (hmw : peerWindow x.seg 0 = row'.send.max_window.val)
    (hwl1 : row'.send.wl1 = row'.recv.irs)
    (hwl2 : UInt32.ofNat row'.send.wl2.val = x.seg.header.ack)
    (hstampsX : (match row'.agreed.stamps with | .On => true | .Off => false) =
      (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened &&
        !x.seg.tsValues.isEmpty))
    (hprobeAt : row'.retrans.probe_at = row.retrans.probe_at) :
    ∀ f ∈ TcpLayerTopHandshakeSynSentCrossingRowOk.crossingNeeds,
      f.holds lwB lwE l' nm row'
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  have hnoSyns' : ourSyns (inc.proto ++ [.received x]) = [] := by
    rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns]
  have hnest : established a' (inc.proto ++ [.received x]) = false := by
    have hsa := sndState_synAcked_false_of_ourSyns_nil a' _ hnoSyns'
    simp [established, hsa]
  have hps' := TcpLayerTopHandshakeSynSentCrossingFields.peerSyn_snoc_crossing hnp hsyn hact
  have hfin' : ourFinSeq (inc.proto ++ [.received x]) = none := by
    unfold ourFinSeq
    rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
    exact hfin
  have hph' : phase a' (inc.proto ++ [.received x]) = .synReceived := by
    unfold phase
    rw [hnest, hps']
    simp [hfin']
  have hpass' : passiveOpen
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).proto = false := by
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]; exact hpass
  have hupv : row'.recv.urgent.val = row'.recv.irs.val + 1 := by rw [hurg]; exact hrnext
  have hmaxEqIss' : row'.send.max = row'.send.iss := by rw [hmx, hmax0, hiss]
  have hunaEqMax' : row'.send.una = row'.send.max := by rw [huna, huna0, hmx, hmax0]
  intro f hf
  rw [TcpLayerTopHandshakeSynSentCrossingRowOk.crossingNeeds_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_no_owed_rst hm hnp hact
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_no_pending_obl hno
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    rw [hph']; unfold rowPhase; rw [hst']
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).1
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.1
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.2.1
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.2.2
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_agreed_scaling_sync hnp hact hsyn hscale hshift hts
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_agreed_sack_sync hm hst hnp hact hsyn
      hsack
  · exact fun _ => hrepair
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _
    refine ⟨?_, fun hs => by rw [hst'] at hs; cases hs⟩
    have hproj : proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log) =
        inc.proto ++ [.received x] :=
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto inc a' x m
    have hend0 : ended inc.proto = false := hm.not_ended
    unfold connectionLive
    have hrx : ([Entry.received x m] : List (Entry Msg)).any Entry.openCall = false := by
      simp [Entry.openCall]
    rw [hproj, TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
      crossingInc_agreed,
      crossingInc_start,
      List.any_append, hopenCall, hrx, Bool.true_or,
      TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hact]
    simp [hend0]
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _ hlt; rw [hmaxEqIss'] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  · simp only [TcpLayerTopFrame.Fld.holds,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ _
    have hpsx := TcpLayerTopHandshakeSynSentCrossingFields.peerSyn_snoc_crossing hnp hsyn hact
    refine ⟨hnoSyns', ?_, ?_⟩
    · rw [hpsx]
      exact hmw.symm
    · -- the peer's SYN taken in SYN-SENT (an active open, `hpass`): WL1 = IRS and WL2 =
      -- the SYN's SEG.ACK (native arrive.rs SYN-SENT -> SYN-RECEIVED), its SEQ is IRS
      have hact_open : x.d.activeOpen = true := by
        have h := hpass
        rw [passiveOpen, hpsx] at h
        simpa using h
      intro p hp _
      rw [hpsx] at hp
      obtain rfl := Option.some.inj hp
      refine ⟨hwl1, ?_, hirs⟩
      rw [hwl2]
      unfold initialWl2
      rw [hact_open]
      rfl
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rcv_sync hnp hrcv hq hsa0 hirs
      hrnext hrfin hkf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_ack_window_sync hm hst hackf hhas hlast
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_urgent_sync hup0 hsig (by omega)
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ _
    exact ⟨hsm, hr, hsd, htsok, hpaws, fun he => by rw [hnest] at he; cases he⟩
  · exact hTs
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ he; rw [hnest] at he; cases he
  · exact hEcn
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _ r hr0
    rw [crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
      TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck hnp hact, howed0] at hr0
    have hphA : phase a' inc.proto = .start := by
      rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' hnp, hph0]
    cases hd : demandedReply a' inc.proto x with
    | none => rw [hd] at hr0; cases hr0
    | some q =>
      rw [hd] at hr0
      simp only [List.nil_append, List.mem_singleton] at hr0
      subst hr0
      unfold demandedReply at hd
      rw [hact, hphA] at hd
      cases hd
      exact Or.inr (Or.inr ⟨rfl, hnext⟩)
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_receive_mss_ok hmss
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_ack_peer_sync hnp hsyn hact
      (by rw [hrnext, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ, hirs])
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ecn_setup_syn_ack hnp hinit hact hecn
  · exact hAlive
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_allowance_sync hunack
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_owed_read
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_timer_unacked hackt
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _ hlt; rw [hunaEqMax'] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  · have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inl hst)
    exact TcpLayerTopFrame.probeAt_far (hprobeAt.trans hfar)
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rto_sync hm hst hnp hnest hrtt
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_retrans_timer_ge_lastSend hm hst hnp
      hrt huna hmx hnest
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ he; rw [hnest] at he; cases he
  · exact hKarn
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ y hy hlt
    have hts : textStart row' = row'.send.iss.val + 1 := by
      unfold textStart
      rw [hunaEqMax', hmaxEqIss']
      exact Nat.max_eq_right (Nat.le_succ _)
    have hissNone : (sndState a' (inc.proto ++ [.received x])).iss = none :=
      TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a' _ hnoSyns'
    have hfalse : sentBefore a' (inc.proto ++ [.received x]) (UInt32.ofNat y) = false :=
      TcpLayerTopDataUserHelpers.sentBefore_false_of_ge_max hv
        (una := row'.send.una.val) (max := row'.send.max.val)
        (Or.inl hissNone)
        (by rw [hmaxEqIss']; omega)
        (by
          have h1 := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
          rw [hunaEqMax'] at h1
          omega)
    rw [hfalse]
    have hge : row'.send.max.val ≤ y := by rw [hmaxEqIss']; omega
    simp only [Bool.false_eq, decide_eq_false_iff_not, Nat.not_lt]
    exact hge
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_written_eq hm hst hnp hiss huna hmx hbuf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_send_buf_bytes hm hst hiss huna hfinr hbuf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_recv_buf_bytes
      (TcpLayerTopHandshakeSynSentCrossingFields.rcvdData_crossing hnp hrcv) hrs hlen0 hrfin
      hrnext hsig
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_recv_early_bytes hearly
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_early_above_next hearly
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_kept_fin_backed hkf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_urgent_floor hup0 (by omega)
  · simp only [TcpLayerTopFrame.Fld.holds,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ _ hcr
    unfold crossingSyns at hcr
    rw [hnoSyns'] at hcr
    simp at hcr
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_recv_crossing_offer hm hst
      (Or.inr hsettled) hoffer
  · exact fun _ _ => Or.inl hefar
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_unacked_syn_acks hnp hact hinit hv
  · exact TcpLayerTopInv.syn_ack_ts_stamps_of_synSent hm hst (by rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  · intro _ _ _ _ syn hpi
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto] at hpi
    have hnone : peerInitialSyn inc.proto = none := by
      unfold peerInitialSyn
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro r hr
      simp [hnp r hr]
    rw [peerInitialSyn_append, hnone] at hpi
    simp [peerInitialSyn, rxs, Event.rx?, hinit, hact] at hpi
    subst hpi
    refine ⟨entries inc.log, .received x m, ?_, ?_⟩
    · rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
      refine synTaken_find_snoc_of_noProc ?_ (by simp [synTakenPe, hinit, hact])
      intro y hy
      exact hnp y (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
    · exact hstampsX
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_unacked_rx_le hnp hrcv hst'
  · show StreamClosed _ _ _
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
    exact StreamClosed.noCong_snoc hnoCong
      (fun h => by unfold twLive at h; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and] at h; cases h)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hearly]; rfl)

private theorem crossing_procRowOk_unsent {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {v : U64}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hst : row.state = .SynSent) (hmax0 : row.send.max = row.send.iss)
    (hnoSyns : ourSyns inc.proto = [])
    (hclock : row.now.val ≤ clock.val)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64)
    (harr : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      row.agreed.receive_shift = ok (.None, after))
    (hprobesOn : row.idle = conn.Idle.On → after.probes_unanswered = 0#u8)
    (hhold : after.ecn.timer_hold = false)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ row) after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hfreshSeat : row.reopen.from_tw = false →
      FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val ≤ s'.clock.val) :
    TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key s'
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      at_ after (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hact : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, (by rw [hst]; intro hc; cases hc), (by rw [hcs]; simp), hm⟩
  have o_rwf := (hRows.slot_wf at_ row hslot).recv_ring
  have o_swf := (hRows.slot_wf at_ row hslot).send_ring
  have o_rcap := (hRows.slot_wf at_ row hslot).recv_storage
  have o_scap := (hRows.slot_wf at_ row hslot).send_storage
  have o_ecap := (hRows.slot_wf at_ row hslot).early_rows
  have o_kcap := (hRows.slot_wf at_ row hslot).sacked_rows
  have o_sack := (hRows.slot_wf at_ row hslot).sack_board
  have o_ad := (hRows.slot_wf at_ row hslot).ack_delay_le
  have o_ch := (hRows.slot_wf at_ row hslot).challenge_le
  have o_kam := (hRows.slot_wf at_ row hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ row hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ row hslot).idle_off_iff
  have o_four := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨o_cyc, _, _, _, o_lim, o_fl6, -, -, -, o_rs14, -, -, -, -, -, -, o_valid, o_bnd,
    o_rlo, o_rhi, _, _, _, _, o_tx, -, o_fin, -, o_ps, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  obtain ⟨-, -, _, o_rsv, o_elen⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hst
  have huna0 : row.send.una = row.send.iss :=
    (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl hst)
  obtain ⟨after', harr', f_st, f_gen, f_ends, -, f_now, f_owes, f_ackowed, f_reset, f_reports,
    f_iss, f_una, f_max, f_fin, f_next, f_win, f_mwin, -, -, f_irs, f_rnext, f_edge, -, -,
    f_tr, f_tp, f_ttw, f_ta, f_ss, f_rs, f_rbuf, f_early⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts _ _ _ _
      { row with now := clock } mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
      synSet room positive o_rs14
  rw [harr] at harr'
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj harr')).2
  obtain ⟨n_sound, n_sacked, n_sbuf, n_settings, n_ch, n_rtt, n_cfg, n_retrans, n_os, n_tso,
    n_txb, n_txm, n_reopen, n_twf, n_idle, n_isn, n_rsh, n_scal, n_mss, n_rec, n_off, n_on, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native _ _ _ _ row clock mss ws sack seg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive o_rs14 hst huna0 after harr
  have hA_st : after.state = .SynReceived := f_st
  have hA_gen : after.generation = row.generation := f_gen
  have hA_ends : after.ends = row.ends := f_ends
  have hA_now : after.now = clock := f_now
  have hA_owes : after.owes = true := f_owes
  have hA_ack : after.ack_owed = true := f_ackowed
  have hA_reset : after.reset = row.reset := f_reset
  have hA_rep : after.reports = row.reports := f_reports
  have hA_iss : after.send.iss = row.send.iss := f_iss
  have hA_una : after.send.una = row.send.una := f_una
  have hA_max : after.send.max = row.send.max := f_max
  have hA_fin : after.send.fin = row.send.fin := f_fin
  have hA_next : after.send.next = row.send.iss := f_next
  have hA_win : after.send.window.val = seg.window.val := f_win
  have hA_mwin : after.send.max_window.val = seg.window.val := f_mwin
  have hA_irs : after.recv.irs.val = seq.CYCLE.val + seg.seq.val := f_irs
  have hA_rnext : after.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 := f_rnext
  have hA_edge : after.recv.edge = after.recv.next := f_edge
  have hA_tr : after.timers.retransmit = row.timers.retransmit := f_tr
  have hA_tp : after.timers.persist = row.timers.persist := f_tp
  have hA_ttw : after.timers.time_wait = row.timers.time_wait := f_ttw
  have hA_ta : after.timers.ack = row.timers.ack := f_ta
  have hA_ss : after.agreed.send_shift.val ≤ 14 := f_ss
  have hA_rs : after.agreed.receive_shift.val ≤ 14 := f_rs
  have hA_rbuf : after.recv_buffer = row.recv_buffer := f_rbuf
  have hA_early : after.early = row.early := f_early
  have hA_kam : after.keep_alive_ms = row.keep_alive_ms := by
    show after.settings.keep_alive_ms = _; rw [n_settings]
  have hA_utm : after.user_timeout_ms = row.user_timeout_ms := by
    show after.settings.user_timeout_ms = _; rw [n_settings]
  have hid : slotRecordId at_ after = slotRecordId at_ row := by
    unfold slotRecordId; rw [hA_gen]
  have hmatchA : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ after) after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
    rw [hid]; exact hmatch'
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have hwin16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
  have hv_iss : after.send.iss.val = row.send.iss.val := by rw [hA_iss]
  have hv_una : after.send.una.val = row.send.una.val := by rw [hA_una]
  have hv_max : after.send.max.val = row.send.max.val := by rw [hA_max]
  have hv_next : after.send.next.val = row.send.iss.val := by rw [hA_next]
  have hv_edge : after.recv.edge.val = after.recv.next.val := by rw [hA_edge]
  have hv_ui : row.send.una.val = row.send.iss.val := by rw [huna0]
  have hv_mi : row.send.max.val = row.send.iss.val := by rw [hmax0]
  have hv_now : after.now.val = clock.val := by rw [hA_now]
  have huna_A : after.send.una = after.send.iss := by rw [hA_una, hA_iss, huna0]
  have hmax_A : after.send.max = after.send.iss := by rw [hA_max, hA_iss, hmax0]
  have htx : TxChecksumAndMtuOk after := by
    unfold TxChecksumAndMtuOk; rw [hA_ends, n_txb, n_txm]; exact o_tx
  have hcwf : CongestionWf after.congestion after.cc.cubic := by
    unfold CongestionWf; rw [n_rec]; exact ⟨by omega, o_cyc, by omega⟩
  have hfinA : ∀ at' : U64, after.send.fin = conn.Fin.Sent at' →
      (after.send.una.val ≤ at'.val → at'.val = textStart after + after.send_buffer.len.val) ∧
      (at'.val < after.send.una.val → after.send_buffer.len.val = 0) := by
    intro at' hh
    rw [hA_fin] at hh
    have ht : textStart after = textStart row := by unfold textStart; rw [hA_una, hA_iss]
    rw [ht, hA_una, n_sbuf]
    exact o_fin at' hh
  have hps : after.retrans.probe_since = seq.FAR ∨
      after.retrans.probe_since.val ≤ after.now.val := by
    rw [n_retrans]
    rcases o_ps with hh | hh
    · exact Or.inl hh
    · exact Or.inr (by omega)
  have hsackA : TcpLayerSackInv.SackBoardInv (runsLaw laws) after := by
    unfold TcpLayerSackInv.SackBoardInv
    rw [n_sacked, show after.incarnation.send.una = row.incarnation.send.una from hA_una,
      show after.incarnation.send.max = row.incarnation.send.max from hA_max]
    exact o_sack
  have hrunsA : TcpLayerSackInv.RunsInv (runsLaw laws) after.early after.recv.next.val
      (min after.recv.edge.val
        (after.recv.next.val +
          (((bufLaw laws).view after.recv_buffer.storage).length - after.recv_buffer.len.val))) := by
    have h0 : after.early.len = 0#usize := by rw [hA_early]; exact o_elen
    refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, ?_⟩
    · rw [h0]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
    · intro y hy; rw [h0] at hy; simp [TcpLayerSackInv.boardOf] at hy
  obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
  have oldClocks := (hRows.connected hslot hft)
  have keepAliveFrom := oldClocks.keep_alive_from
  have retransSince := oldClocks.una_since
  have outstandingSince := oldClocks.outstanding_since
  have lastHeard := oldClocks.last_heard
  have hidle : (after.keep_alive_from.val ≤ after.now.val ∧ after.last_heard.val ≤ after.now.val) ∧
      (after.user_timeout_at ≠ seq.FAR →
        after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
        (after.send.una.val < after.send.max.val ∨
          (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
      (after.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive after ∧
        ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
      (after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
        (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.Off →
          after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
          after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.On →
          after.keep_alive_at.val = keepAliveDeadline after ∧
          after.user_timeout_at.val = userTimeoutDeadline after) ∧
        KaOwedDue after) ∧
      after.timers.wake.val = min after.timers.retransmit.val
        (min after.timers.ack.val
          (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) := by
    cases hidr : row.idle with
    | Off =>
      obtain ⟨e_ka, e_ut, e_idle, e_wake, e_kao, e_kaf, e_lh⟩ := n_off hidr
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hidr
      have ka' : after.keep_alive_at = seq.FAR := e_ka.trans f_ka
      have ut' : after.user_timeout_at = seq.FAR := e_ut.trans f_ut
      have kao' : after.keep_alive_owed = conn.KeepAlive.No := e_kao.trans f_kao
      have idle' : after.timers.idle = seq.FAR := UScalar.eq_of_val_eq
        ((congrArg UScalar.val e_idle).trans (d_min.trans (by rw [f_ka, f_ut, Nat.min_self])))
      have _ := congrArg UScalar.val e_kaf
      have _ := congrArg UScalar.val e_lh
      refine ⟨⟨by omega, by omega⟩, fun hh => absurd ut' hh, fun hh => absurd idle' hh,
        ⟨by rw [idle', ka', ut', Nat.min_self], fun _ => kao', fun _ => ⟨ka', ut', kao'⟩,
          fun hh => ?_, KaOwedDue.of_no kao'⟩, ?_⟩
      · rw [n_idle, hidr] at hh; cases hh
      · rw [e_wake, hA_tr, hA_ta, hA_ttw, hA_tp, e_idle]
        exact hNB.timers_wake_eq at_ row hslot
    | On =>
      obtain ⟨e_ka, e_ut, e_idle, e_wake, e_kao, e_kaf, e_lh⟩ := n_on hidr
      have _ := congrArg UScalar.val e_kaf
      have _ := congrArg UScalar.val e_lh
      have utd_far : userTimeoutDeadline after = seq.FAR.val := by
        unfold userTimeoutDeadline
        rw [hprobesOn hidr]
        simp [hA_st, huna_A, hmax_A]
      have kad_far : keepAliveDeadline after = seq.FAR.val := by
        unfold keepAliveDeadline; simp [hA_st]
      have ut' : after.user_timeout_at = seq.FAR := UScalar.eq_of_val_eq (e_ut.trans utd_far)
      have idle' : after.timers.idle = seq.FAR := UScalar.eq_of_val_eq (e_idle.trans (e_ut.trans utd_far))
      refine ⟨⟨by omega, by omega⟩, fun hh => absurd ut' hh, fun hh => absurd idle' hh,
        ⟨by rw [idle', e_ka, ut', Nat.min_self], fun _ => e_kao,
          fun hh => (by rw [n_idle, hidr] at hh; cases hh),
          fun _ => ⟨by rw [e_ka, kad_far], e_ut⟩, KaOwedDue.of_no e_kao⟩, e_wake⟩
  exact {
    gen_mono := TcpLayerTopCloseArriveClosingGoFields.gen_mono_proc (rest := []) (es := [])
      (fun g hg => hRows.gen_mono at_ row g hslot hg) hA_gen (by simp [toHostLog])
    cold_mask_sound := n_sound
    live_no_reset := fun _ => hA_reset.trans
      (hRows.live_no_reset at_ row hslot (by rw [hst]; intro hc; cases hc))
    live_no_close_report := fun _ => by
      rw [hA_rep]
      exact hRows.live_no_close_report at_ row hslot (by rw [hst]; intro hc; cases hc)
    est_fin_none := fun hh => by rw [hA_st] at hh; cases hh
    est_recv_fin := fun hh => by rw [hA_st] at hh; cases hh
    rx_shift_eq := by rw [hA_rbuf]; exact hRows.rx_shift_eq at_ row hslot
    retrans_limits_wf := by rw [n_retrans]; exact hRows.retrans_limits_wf at_ row hslot
    syn_una_iss_sync := fun _ => ⟨fun _ => huna_A, fun _ => Or.inr (Or.inl hA_st)⟩
    ts_offset_sync := fun _ => by
      rw [n_tso, hA_ends]; exact hRows.ts_offset_sync at_ row hslot hft
    receive_shift_sync := fun _ => by
      rw [hA_st, n_scal, n_rsh]
      cases ws with
      | none => rfl
      | some _ => exact o_rsv
    pre_sync_clean := by
      rw [hA_st]
      exact ⟨fun hh => (by cases hh), fun hh => (by cases hh), fun hh => (by cases hh)⟩
    send_max_le_buf := fun _ => by
      unfold textStart; rw [hA_max, hA_una, hA_iss]; omega
    slot_wf := by
      refine ⟨by rw [hA_rbuf]; exact o_rwf, by rw [n_sbuf]; exact o_swf,
        by rw [hA_rbuf]; exact o_rcap, by rw [n_sbuf]; exact o_scap,
        by rw [hA_early]; exact o_ecap, by rw [n_sacked]; exact o_kcap, hsackA, hrunsA,
        by show after.settings.ack_delay_ms.val ≤ 200; rw [n_settings]; exact o_ad,
        by rw [n_ch, n_settings]; exact o_ch,
        by rw [hA_kam]; exact o_kam, by rw [hA_utm]; exact o_utm,
        by rw [n_idle, hA_kam, hA_utm]; exact o_iff,
        fun hh => (by rw [hA_st] at hh; cases hh), fun hh => (by rw [hA_st] at hh; cases hh),
        fun _ => ?_⟩
      have hus : after.retrans.una_since.val = row.retrans.una_since.val := by rw [n_retrans]
      have hosv : after.outstanding_since.val = row.outstanding_since.val := by rw [n_os]
      have hfrA : finRoom after.send.fin = finRoom row.send.fin := by rw [hA_fin]
      have hfr1 := finRoom_le_one row.send.fin
      have hceil : sendEnd after + 3 + isnRoom after ≤ seq.LIMIT.val := by
        have h6 := o_fl6.2
        rw [isnRoom_congr n_isn]
        unfold sendEnd textStart at h6 ⊢
        rw [hA_una, hA_iss, hA_fin, n_sbuf]
        exact h6
      exact ⟨by omega, by omega, by omega, by omega, by omega, ⟨by have := o_fl6.1; omega, hceil⟩,
        by omega, by omega, hA_ss, hA_rs, by omega, by omega, by omega, by omega,
        by rw [hv_edge, Nat.sub_self]; exact Nat.zero_le _,
        by omega, by rw [n_cfg]; exact o_valid, by rw [n_rtt]; exact o_bnd,
        by rw [n_rtt]; exact o_rlo, by rw [n_rtt]; exact o_rhi, hidle.1.1,
        by omega, by omega, hidle.1.2, htx, hcwf, hfinA,
        by rw [hv_edge, Nat.sub_self]; exact Nat.zero_le _,
        hps, hmatchA, by rw [hA_gen]; exact o_gen⟩
    rto_floor := fun hne => by
      rw [hA_tr] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.rto_floor at_ row inc hact hne
      exact ⟨t, by omega, by rw [n_rtt]; exact h2⟩
    persist_floor := fun hne => by
      rw [hA_tp] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.persist_floor at_ row inc hact hne
      exact ⟨t, by omega, h2⟩
    persist_at_una := fun _ => Or.inl (by rw [hA_next, hA_una, huna0])
    time_wait_exact := fun hh => by rw [hA_st] at hh; cases hh
    time_wait_only := fun _ => by
      obtain ⟨t1, t2⟩ := hNB.time_wait_only at_ row hslot (by rw [hst]; intro hc; cases hc)
      exact ⟨hA_ttw.trans t1, n_twf.trans t2⟩
    user_timeout_valid := hidle.2.1
    idle_positive_and_eligible := hidle.2.2.1
    idle_deadlines_exact := hidle.2.2.2.1
    rtt_min_floor := by rw [n_cfg]; exact hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := hidle.2.2.2.2
    owed_conn_replies := fun _ => Or.inl hA_owes
    active_open_syn_due := fun hh => by rw [hA_st] at hh; cases hh
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨(by rw [hA_st]; intro hc; cases hc), (by rw [hA_st]; intro hc; cases hc),
        (by rw [hA_st]; intro hc; cases hc), Or.inl ⟨hA_ack, hA_owes⟩⟩
    unacked_rto_armed := fun t0 hout => by
      exfalso
      have hproj : proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log) =
          inc.proto ++ [.received x] :=
        TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto inc a' x m
      have hissNone : (sndState a' (inc.proto ++ [.received x])).iss = none :=
        TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a' _
          (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns])
      change earliestOutstanding a'
        (proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log)) =
        some t0 at hout
      rw [hproj] at hout
      unfold earliestOutstanding at hout
      dsimp only at hout
      rw [hissNone] at hout
      simp at hout
    unacked_retransmit_armed := fun hlt => by
      have h1 := congrArg UScalar.val huna_A
      have h2 := congrArg UScalar.val hmax_A
      omega
    zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl (Or.inl hA_owes), fun _ => Or.inl (Or.inl hA_owes)⟩
    fin_queued_progress := fun _ => Or.inl (Or.inl hA_owes)
    fin_queued_ready := fun _ _ _ _ => Or.inl hA_owes
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl hA_owes)
    pending_reset_tracked := fun _ => hA_owes
    pending_report_pullable := fun hh => absurd hmatchA.no_pending_obl hh
    from_tw_clear := by
      rw [n_reopen]
      cases hh : row.reopen.from_tw
      · rfl
      · exfalso
        have h1 := (hRows.reopen_saved_sync at_ row inc hact hh).1
        rw [hst] at h1; cases h1
    ecn_hold_clock := fun _ _ h _ => by rw [hhold] at h; cases h
    fresh_isn := by
      intro f _ _
      have f0 : row.reopen.from_tw = false := by have := f; rw [n_reopen] at this; exact this
      obtain ⟨sel, le⟩ := hfreshSeat f0
      exact TcpLayerTopHandshakeSynSentCrossingRow.crossing_preserves_fresh_iss _ _ _ _
        { row with now := clock } after mss ws sack seg bytes row.agreed.receive_shift v noAck noRst
        synSet room positive o_rs14 harr (key := key) (cutoff := s'.clock.val) sel le }

private theorem take_general_synSent_unsent_crossing {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row rowSeat : conn.Conn Bf Rn} {clock v : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (harrEq : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce clock =
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift)
    (roomRow : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock }
      decoded.options.mss sg.stamps.isSome = ok v)
    (roomSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : rowSeat.agreed.receive_shift.val ≤ 14) :
    ∃ (after : conn.Conn Bf Rn) (rows_final : _),
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift = ok (.None, after) ∧
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, arrival0⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive hshift
  obtain ⟨after, arrival⟩ : ∃ after,
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift = ok (.None, after) := ⟨_, arrival0⟩
  have rowWith := harrEq.trans arrival
  obtain ⟨rowsTick, back, _, _, _, hout, rowMut, count, other, _, _⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_front_of_lookup
      (wouldReset := false) mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
      hnow oldClock hwake htw
      (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read
          hst huna noRst
          (fun ackSet => absurd (noAck.symm.trans ackSet) Bool.false_ne_true))
      (fun ticked read _ => by
        rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem ticked i stepped sg _ read hst v roomRow]
        simp [positive])
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 rowsTick i stepped back rowMut after
  obtain ⟨tos, hop, transmit⟩ : ∃ tos hop, TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      after tos hop := by
    by_cases closed : after.state = .Closed ∨ after.state = .Listen
    · refine ⟨0#u8, none, fun _ => ⟨rfl, rfl⟩, fun live => ?_⟩
      rcases closed with closed | listen
      · exact False.elim (live.1 closed)
      · exact False.elim (live.2 listen)
    · obtain ⟨tos, selectedTos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        after 0#u64 0#u64 arrive.RST
      exact ⟨tos, after.hop_limit, fun inactive => False.elim (closed inactive),
        fun _ => ⟨selectedTos, rfl⟩⟩
  have took := (hout.2 (by rintro ⟨_, hh⟩; cases hh) .None after tos hop rowWith transmit).1 rfl
  refine ⟨after, back (some after), arrival, took, ecount.trans count,
    by rw [eread, ite_eq_left rfl], ?_⟩
  intro j ne
  rw [eread, ite_eq_right ne]
  exact other j ne

/-- `heard` keeps the ISS choice: it writes only the keep-alive and idle fields
(`idle_on`, `arm_idle`). -/
private theorem heard_isn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard bR bM eR eM c now = ok c') : c'.isn = c.isn := by
  have hex : ∃ d, alive.Conn.heard bR bM eR eM c now = ok d ∧ d.isn = c.isn := by
    unfold alive.Conn.heard alive.Conn.idle_on
    cases hidle : c.incarnation.idle with
    | Off => exact ⟨c, by simp, rfl⟩
    | On =>
      simp only [bind_ok, ↓reduceIte]
      obtain ⟨_, _, _, _, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
        { c with
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            incarnation.probes_unanswered := 0#u8,
            incarnation.last_heard := now,
            incarnation.keep_alive_from := now }
      exact ⟨_, harm, rfl⟩
  obtain ⟨d, hd, hisn⟩ := hex
  rw [h] at hd
  obtain rfl := ok_inj hd
  exact hisn

/-- The crossing `<SYN>` keeps the ISS choice: `heard` and `agree` keep it, and the
crossing marker and cold mask are the only other writes. -/
private theorem crossing_isn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (bytes : Slice U8)
    (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    after.isn = row.isn := by
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _, _, hheard, hagree, _, result⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive
      shiftBound
  rw [run] at result
  have afterShape := (Prod.mk.inj (ok_inj result)).2
  obtain ⟨c2', ha, _, _, _, _, _, _, _, _, _, _, _, h2isn, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM _ mss ws seg.stamps sack shift shiftBound
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  have h1isn := heard_isn bR bM eR eM _ _ _ hheard
  rw [afterShape]
  exact h2isn.trans h1isn

/-- The retransmission records of a seated `SYN-SENT` row whose SYN has not gone
(SND.MAX = ISS) across the peer's crossing `<SYN>` (RFC 9293 section 3.10.7.3, fourth
check): nothing is outstanding before or after it (no SYN of ours on the log), so the
recovery, origin and RTO clauses are vacuous, and a first segment held below TCP keeps
its deferred origin, since the bare SYN carries no ACK (RFC 6298 section 5). -/
private theorem crossing_recovery_unsent {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row after : conn.Conn B E} {inc : Inc Msg} {a : Agreed} {x : Rx} {more : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {clock shiftValue : U64} {shift : U8}
    (state : row.state = .SynSent) (maxIss : row.send.max = row.send.iss)
    (unaIss : row.send.una = row.send.iss)
    (old : TcpLayerTopRowRecovery.RowRecovery row inc)
    (oldOff : row.agreed.stamps = .Off)
    (noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (noSyns : ourSyns inc.proto = [])
    (ackOff : x.seg.header.flags.ack = false)
    (notEst : established a (inc.proto ++ [.received x]) = false)
    (oldClock : row.now.val ≤ clock.val)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok shiftValue)
    (positive : shiftValue ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after))
    (nextUna : row.send.next = row.send.una) :
    TcpLayerTopRowRecovery.RowRecovery after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨after', selectedRun, stateAfter, _, _, _, _, _, _, _, _, issA, unaA, maxA, _, nextA, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
      positive shiftBound
  rw [run] at selectedRun
  obtain rfl := (Prod.mk.inj (ok_inj selectedRun)).2
  obtain ⟨_, _, _, _, _, rtt, _, retrans, _, _, _, _, _, _, _, _, _, _, _, recoverA, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss
      after run
  have unaEq : after.send.una = row.send.una := unaA
  have maxEq : after.send.max = row.send.max := maxA
  have issEq : after.send.iss = row.send.iss := issA
  have notSent : ¬ after.send.iss.val < after.send.max.val := by
    rw [issEq, maxEq, maxIss]; exact Nat.lt_irrefl _
  have notOut : ¬ after.send.una.val < after.send.max.val := by
    rw [unaEq, maxEq, unaIss, maxIss]; exact Nat.lt_irrefl _
  have protoAfter : proj (entries inc.log ++ [.received x more]) = inc.proto ++ [.received x] := by
    rw [TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
    rfl
  have noneBefore (a0 : Agreed) : earliestOutstanding a0 (proj (entries inc.log)) = none := by
    change earliestOutstanding a0 inc.proto = none
    unfold earliestOutstanding
    simp [TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a0 _ noSyns]
  have noneAfter : earliestOutstanding a (proj (entries inc.log ++ [.received x more])) = none := by
    rw [protoAfter]
    unfold earliestOutstanding
    have hno' : ourSyns (inc.proto ++ [.received x]) = [] := by
      rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received inc.proto x, noSyns]
    simp [TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a _ hno']
  have deferred : deferredRtoOrigin a (entries inc.log ++ [.received x more]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    have step : deferredRtoOrigin a (entries inc.log ++ [.received x more]) =
        deferredRtoOrigin a (entries inc.log) := by
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [noneBefore a, ackOff]
    rw [step]
    exact TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc a inc.agreed noProc
  have position : earliestRtoPosition a (entries inc.log ++ [.received x more]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    unfold earliestRtoPosition
    rw [noneAfter, noneBefore inc.agreed, deferred]
  have timeouts : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      retransmissionTimeouts a (entries inc.log ++ [.received x more]) y =
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
    intro y hy
    rw [retransmissionTimeouts_snoc_received, position, hy, ackOff]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a inc.agreed
      noProc y
  obtain ⟨_, _, _, marker, _, active, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state after run
  have keepMarker (off : after.agreed.stamps = .Off) : after.karn = row.karn := by
    change after.incarnation.karn = row.incarnation.karn
    rw [marker, active off]
  have oldHandoff := old.handoff_sync four (unaIss.trans maxIss.symm)
  have seqEq : UInt32.ofNat after.send.una.val = UInt32.ofNat row.send.una.val := by rw [unaEq]
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after
    run
  have retransmitKept : after.timers.retransmit = row.timers.retransmit :=
    kept .timersRetransmit (by decide)
  have ecnKept : after.ecn.ece_owed = row.ecn.ece_owed ∧
      after.ecn.cwr_owed = row.ecn.cwr_owed ∧
      after.ecn.reduced_until = row.ecn.reduced_until ∧
      after.ecn.timer_hold = row.ecn.timer_hold := kept .ecnState (by decide)
  have defOrig : TcpLayerTopRowRecovery.DeferredOriginRowInv after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
    have oldDef := old.deferred_origin four
    refine
      { unheld_deferred := fun _ _ _ _ armed unheld => by
          rw [retrans]
          rw [retransmitKept] at armed
          rw [ecnKept.2.2.2] at unheld
          exact oldDef.unheld_deferred (by rw [state]; exact conn.State.noConfusion)
            (by rw [state]; exact conn.State.noConfusion)
            (by rw [state]; exact conn.State.noConfusion)
            (unaIss.trans maxIss.symm) armed unheld
        flight_no_handoff := fun out => absurd out notOut
        non_live_no_handoff := fun nl => by
          exfalso
          rcases nl with h | h | h <;>
            (change after.incarnation.state = _ at h; rw [stateAfter] at h; cases h)
        fin_acked_no_handoff := fun h => by
          exfalso
          change after.incarnation.state = _ at h; rw [stateAfter] at h; cases h
        syn_prefix_sync := ?_
        idle_probe_sync := fun _ _ held o ho => by
          change deferredRtoOrigin a
            (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) =
              some o at ho
          rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, deferred] at ho
          rw [retrans] at held ⊢
          rw [retransmitKept]
          have h := oldDef.idle_probe_sync four (unaIss.trans maxIss.symm) held o ho
          simp only [unaEq, issEq, unaIss, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at h ⊢
          exact h
        idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_far (by
          rw [retrans]
          exact oldDef.idle_probe_far four (unaIss.trans maxIss.symm) (Or.inr unaIss)) }
    show ∀ pre, pre <+:
        entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log →
      ∀ o, deferredRtoOrigin a pre = some o → o.syn = !(sndState a (proj pre)).synAcked
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
    refine TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received a _ x more ?_
    intro pre hpre o ho
    have hnp' : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj pre) :=
      TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefix noProc
        (by obtain ⟨r, hr⟩ := hpre; exact ⟨r, hr⟩)
    rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a hnp']
      at ho
    rw [← TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ hnp']
    exact oldDef.syn_prefix_sync pre hpre o ho
  have r1New : TcpLayerTopRowRecovery.R1Row after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
    obtain ⟨-, recoveryEq, -⟩ :=
      TcpLayerTopHandshakeSynSentCrossingCompose.crossing_congestion_opened bR bM eR eM
        { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
        positive shiftBound after run
    have afterNotFast : after.congestion.recovery ≠ .Fast := by
      intro h
      change after.incarnation.congestion.recovery = .Fast at h
      rw [recoveryEq] at h
      split at h <;> cases h
    have hy : TcpLayerTopRowRecovery.r1Pos after = TcpLayerTopRowRecovery.r1Pos row := by
      show UInt32.ofNat after.send.una.val = UInt32.ofNat row.send.una.val; rw [unaEq]
    have ent : entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log =
        entries inc.log ++ [Entry.received x more] :=
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries inc a x more
    have countLe : ∀ y, retransmissionTimeouts a (entries inc.log ++ [Entry.received x more]) y ≤
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
      intro y
      have le := TcpLayerTopRowRecovery.retransmissionTimeouts_snoc_le a (entries inc.log)
        (Entry.received x more) y (fun t h => by cases h)
      rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a inc.agreed
        noProc y] at le
      exact le
    have unanswered : probesAnswered inc.agreed inc.proto = false := by
      have hw := TcpLayerTopHandshakeSynSentCrossingFields.wnd_noProc inc.agreed _ noProc
      unfold probesAnswered adoptedZero effectiveWindow
      simp [hw]
    have notFirst : ¬ TcpLayerTopRowRecovery.SynAckFirst row inc := fun s => by
      have h2 := s.2.1
      rw [maxIss] at h2
      exact Nat.lt_irrefl _ h2
    -- the stall at SND.UNA runs on across the bare SYN (no ACK, nothing outstanding)
    have ext : ∀ k, sameR1Stall inc.agreed (entries inc.log) (TcpLayerTopRowRecovery.r1Pos row) k
          (entries inc.log).length →
        sameR1Stall a (entries inc.log ++ [Entry.received x more])
          (TcpLayerTopRowRecovery.r1Pos row) k (entries inc.log ++ [Entry.received x more]).length := by
      intro k st
      have st' := (TcpLayerTopHandshakeSynSentAgreedRttRules.sameR1Stall_noProc a inc.agreed
        noProc _ k _).mpr st
      have noOut : outstanding (sndState a (proj (entries inc.log)))
          (TcpLayerTopRowRecovery.r1Pos row) = false := by
        have i0 := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a _ noSyns
        unfold outstanding
        change ((sndState a inc.proto).iss.isSome && _) = false
        rw [i0]
        rfl
      refine TcpLayerTopRowRecovery.sameR1Stall_snoc_keep
        (fun out => absurd out (by rw [noOut]; exact Bool.false_ne_true)) ?_ ?_ ?_ st'
      · intro out
        exfalso
        have i0 := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a _ noSyns
        unfold outstanding at out
        change ((sndState a inc.proto).iss.isSome && _) = true at out
        rw [i0] at out
        cases out
      · intro r mm h
        cases h
        exact fun hc => by rw [ackOff] at hc; cases hc.1
      · intro hpos
        have hpos0 : earliestRtoPosition inc.agreed (entries inc.log) =
            some (TcpLayerTopRowRecovery.r1Pos row) := by
          rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.earliestRtoPosition_noProc a inc.agreed
            noProc]
          exact hpos
        refine ⟨position.trans hpos0, ?_⟩
        have hdefA : deferredRtoOrigin a (entries inc.log ++ [Entry.received x more]) =
            deferredRtoOrigin a (entries inc.log) := by
          rw [deferred, ← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc a
            inc.agreed noProc]
        have eo0 := noneBefore a
        simp only [earliestRtoPosition, eo0, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        exact TcpLayerTopRowRecovery.ordinary_of_origin a (entries inc.log) _ _ o ho hseq hdefA
    refine ⟨fun _ _ _ => ?_, fun f nx cnt pa _ => ?_, fun f => ?_, fun f runA adv on => ?_,
      fun _ _ acked _ _ => ?_⟩
    · change after.incarnation.send.una.val ≤ after.incarnation.congestion.recover.val ∧ _
      rw [unaEq, recoverA, unaIss]
      exact ⟨Nat.le_refl _, afterNotFast⟩
    · change 3 ≤ retransmissionTimeouts a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after) at cnt
      rw [ent, hy] at cnt
      have old0 := old.r1.advice four nextUna (le_trans cnt (countLe _)) unanswered notFirst
      change TcpLayerTopRowRecovery.AdviceSince a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after)
      rw [ent, hy]
      have prior := (old.r1.agreed_noProc a noProc).advice four nextUna
        (by change 3 ≤ retransmissionTimeouts a (entries inc.log) _
            rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a
              inc.agreed noProc]
            exact le_trans cnt (countLe _))
        (by change probesAnswered a inc.proto = false
            rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.probesAnswered_noProc a inc.agreed noProc]
            exact unanswered)
        notFirst
      exact prior.append_nosend (fun e he s n h => by rw [List.mem_singleton] at he; subst he; cases h)
    · change TcpLayerTopRowRecovery.ReportInStall a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after)
      rw [ent, hy]
      have old0 := (old.r1.agreed_noProc a noProc).report four
      change TcpLayerTopRowRecovery.ReportInStall a (entries inc.log)
        (TcpLayerTopRowRecovery.r1Pos row) at old0
      refine old0.append (fun e he t h => by rw [List.mem_singleton] at he; subst he; cases h) ?_
      intro k st
      exact ext k ((TcpLayerTopHandshakeSynSentAgreedRttRules.sameR1Stall_noProc a inc.agreed
        noProc _ k _).mp st)
    · have run0 : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred := by
        rcases runA with lt | held
        · exact absurd lt notOut
        · right
          have e : after.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff :=
            congrArg (·.first_handoff) retrans
          change after.incarnation.retrans.first_handoff = _ at held
          rw [← e]; exact held
      have adv0 : row.retrans.r1_advised = true := by
        have e : after.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised :=
          congrArg (·.r1_advised) retrans
        change after.incarnation.retrans.r1_advised = true at adv
        rw [← e]; exact adv
      obtain ⟨settingsEq⟩ : after.settings = row.settings ∧ True := ⟨by
          obtain ⟨_, _, _, se, _⟩ :=
            TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
              mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state
              unaIss after run
          exact se, trivial⟩
      rw [settingsEq] at on
      obtain ⟨k, t, st, hr, rep⟩ := old.r1.advised four run0 adv0 on
      have hk := TcpLayerTopRowRecovery.sameR1Stall_lt st
      change ∃ k t, sameR1Stall a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after) k _ ∧ _ ∧ _
      rw [ent, hy]
      refine ⟨k, t, ext k st, ?_, by rw [List.getElem?_append_left hk]; exact rep⟩
      rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
      have e1 := TcpLayerTopHandshakeSynSentAgreedRttRules.take_thresholds a inc.agreed noProc
        tcpEndpointConfig k (TcpLayerTopRowRecovery.r1Pos row)
      have e2 := TcpLayerTopHandshakeSynSentAgreedRttRules.take_reached a inc.agreed noProc
        k (TcpLayerTopRowRecovery.r1Pos row) t
      change reached a ((entries inc.log).take k) (TcpLayerTopRowRecovery.r1Pos row) t
        (thresholds tcpEndpointConfig a ((entries inc.log).take k)
          (TcpLayerTopRowRecovery.r1Pos row)).1 = true
      rw [e1, e2]
      exact hr
    · exact absurd (by
        change after.incarnation.send.una = after.incarnation.send.iss
        rw [unaEq, issEq, unaIss]) acked
  refine
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [maxEq, unaEq, maxIss, unaIss]))
    { r1 := fun _ => r1New
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        change established a (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = false
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]; exact notEst)
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        change established a (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = false
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]; exact notEst)
      newreno_sync := fun _ sent => absurd sent notSent
      limited_sync := fun _ est => by
        change established a
          (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = true at est
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, notEst] at est
        cases est
      rto_sync := fun _ sent => absurd sent notSent
      handoff_sync := fun _ _ => ⟨fun held => ?_, fun none0 => ?_⟩
      syn_resent_timeout := by
        intro impossible
        change after.incarnation.state = .SynSent at impossible
        rw [stateAfter] at impossible
        cases impossible
      karn_unsampled := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_karn_unsampled
        old.karn_unsampled state noProc oldOff keepMarker unaEq maxEq
      rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync (fun _ => four) rtt (by
        change (rtoAfter tcpEndpointConfig.rto a (entries
          (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log)).estimate = _
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est tcpEndpointConfig.rto a
            (entries inc.log) x more notEst,
          ← TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc inc.agreed a tcpEndpointConfig.rto
            (q := entries inc.log) noProc])
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync (fun _ => four)
        (TcpLayerTopHandshakeSynSentCrossingCompose.crossing_last_send_native bR bM eR eM row clock
          mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state
          after run) (by
        unfold TcpLayerTopRowRecovery.lastTextSendAt
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
        change ((txs (inc.proto ++ [.received x])).filter _).getLast?.map _ =
          ((txs inc.proto).filter _).getLast?.map _
        have sameTx : txs (inc.proto ++ [.received x]) = txs inc.proto := by
          simp [txs, List.filterMap_append, Event.tx?]
        rw [sameTx])
      deferred_origin := fun _ => defOrig
      una_since_far := old.una_since_far.of_same (fun _ => four) (by rw [unaEq])
        (by rw [maxEq]) (by rw [retrans]) (by rw [retrans]) retransmitKept
      fast_gate := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_fastGate bR bM eR eM row clock
        mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss
        (Nat.le_of_eq (congrArg UScalar.val maxIss).symm)
        (by have := congrArg UScalar.val maxIss; omega) old.fast_gate after run
      spec_round := by
        intro _ establishedAfter _ _
        change established a (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = true at establishedAfter
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, notEst] at establishedAfter
        cases establishedAfter
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
        change dupAcks a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = 0
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpProtoSpec.dupAcks_snoc_received]
        have hdup : isDuplicateAck a (proj (entries inc.log)) x = false := by
          unfold isDuplicateAck; simp [ackOff]
        have h0 : dupAcks a (entries inc.log) = 0 :=
          (TcpLayerTopHandshakeSynSentAgreedRttFns.dupAcks_noProc (a := a) (a' := inc.agreed)
            (q := entries inc.log) noProc).trans (old.dup_idle four (unaIss.trans maxIss.symm))
        simp [hdup, h0])
      resent_sync := by
        have idle0 : row.send.max.val ≤ row.send.una.val := Nat.le_of_eq (by rw [maxIss, unaIss])
        have resentEnd := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resent_end bR bM eR eM
          row clock mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound
          after run
        have zero : row.send_cold.timer_resent_end.val = 0 := (old.resent_sync four).2.2.1 maxIss
        refine TcpLayerTopRowRecovery.ResentSync.of_idle
          (Nat.le_of_eq (by rw [maxEq, unaEq, maxIss, unaIss]))
          (by rw [resentEnd, zero]; exact Nat.zero_le _) (fun _ => by rw [resentEnd]; exact zero) ?_
          (fun t => old.resent_sync.not_timeout four idle0
            ((TcpLayerTopHandshakeSynSentCrossingCompose.crossing_recovery_timeout_iff bR bM eR eM
              { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
              positive shiftBound after run).mp t))
        show (timerResentPosition a
          (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) 0).1 = false
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
        simp only [TcpLayerTopHandshakeSynSentCrossingCompose.timerResentPosition_noProc a inc.agreed
            _ noProc, old.resent_sync.bit_off four idle0, Bool.false_and] }
  · have d0 : row.retrans.first_handoff = .Deferred := by rw [← retrans]; exact held
    obtain ⟨o, ho, hseq, htime, hpos, hcount⟩ := oldHandoff.1 d0
    refine ⟨o, ?_, ?_, ?_, ?_, ?_⟩
    · change deferredRtoOrigin a
        (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = some o
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, deferred]
      exact ho
    · rw [seqEq]; exact hseq
    · rw [retrans]; exact htime
    · change earliestRtoPosition a
        (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = _
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, position, seqEq]
      exact hpos
    · change after.retrans.retransmissions.val = min (retransmissionTimeouts a
        (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log)
        (UInt32.ofNat after.send.una.val)) U8.max
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, seqEq, timeouts _ hpos,
        retrans]
      exact hcount
  · have n0 : row.retrans.first_handoff = .None := by rw [← retrans]; exact none0
    change deferredRtoOrigin a
      (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = none
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, deferred]
    exact oldHandoff.2 n0

/-- The row reads of a seated `SYN-SENT` row whose SYN has not gone (SND.MAX = ISS) across
the peer's crossing `<SYN>` into SYN-RECEIVED (RFC 9293 section 3.10.7.3, fourth check):
no initial SYN of ours is on the log, so no crossing `<SYN,ACK>` is awaited (the marker is
`Settled`); the window is not yet offered (RCV.WND = 0 until `offer_syn_window`); the SYN
we owe is the `<SYN,ACK>` demanded at the start phase, with the ACK owed; and the ISS
choice, the ECN reduction and the first-segment handoff are kept. -/
private theorem crossing_row_reads_unsent {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row after : conn.Conn B E} {inc : Inc Msg} {a : Agreed} {x : Rx} {more : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {clock v : U64} {shift : U8}
    (state : row.state = .SynSent) (maxIss : row.send.max = row.send.iss)
    (unaIss : row.send.una = row.send.iss)
    (old : TcpLayerTopRowReads.RowReads row inc)
    (seated : row.isn = .Seated)
    (noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (noSyns : ourSyns inc.proto = [])
    (phaseStart : phase inc.agreed (proj (entries inc.log)) = .start)
    (noFin : ourFinSeq inc.proto = none)
    (oldClock : row.now.val ≤ clock.val)
    (processed : x.d.action = .process)
    (settled : after.send_cold.crossing = .Settled)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    TcpLayerTopRowReads.RowReads after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
  have fresh := old.syn_sent state
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨after', nativeRun, st, -, -, -, nowRead, -, ackOwed, -, -, iss, una, maxRead,
    -, nextRead, -, -, -, -, -, -, edge, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive
      shiftBound
  rw [run] at nativeRun
  obtain rfl := (Prod.mk.inj (ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run
  obtain ⟨_, _, _, _, challenge, _, _, retrans, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state unaIss after run
  have isnEq := crossing_isn bR bM eR eM row clock mss ws sack seg bytes shift v noAck noRst syn
    room positive shiftBound after run
  have settledInc : after.incarnation.send_cold.crossing = .Settled := settled
  have notAwaited : after.incarnation.send_cold.crossing ≠ .Awaited := by
    rw [settledInc]; intro h0; cases h0
  have stSR : after.state = .SynReceived := st
  have maxEqIss : after.send.max = after.send.iss := by
    have h1 : after.send.max = row.send.max := maxRead
    have h2 : after.send.iss = row.send.iss := iss
    rw [h1, h2, maxIss]
  obtain ⟨probesOff, probesOn, -⟩ := TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
    bR bM eR eM row clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound
    state after run
  have probeAnswered : after.probe_answered = row.probe_answered := kept .probeAnswered (by decide)
  have ece := kept .ecnState (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at ece
  have loss := kept .sendColdLoss (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at loss
  have opened := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_congestion_opened bR bM eR eM
    { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive
    shiftBound after run
  -- the crossing SYN keeps SYN-SENT's `early_fin = FAR`: no FIN is kept
  have earlyFar : after.recv_cold.early_fin = seq.FAR := by
    obtain ⟨-, -, -, -, -, -, efinN, -⟩ :=
      TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native bR bM eR eM row clock
        mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state after run
    exact efinN.trans fresh.early_far
  have seen : after.retrans.probe_seen = row.retrans.probe_seen := by rw [retrans]
  have handoffEq : after.retrans.first_handoff = row.retrans.first_handoff := by rw [retrans]
  have phaseNew : phase a inc.proto = .start :=
    (TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a noProc).symm.trans
      phaseStart
  refine TcpLayerTopRowReads.RowReads.of_states [.SynReceived] (TcpLayerTopRowReads.state_mem_single stSR) ?_
  states_rest
  case first_syn_ack =>
    -- our SYN has not gone, so the crossing keeps `first_syn_ack`, which is `Gone` in SYN-SENT
    have fsa := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_first_syn_ack bR bM eR eM row
      clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run
    have notSent : ¬ row.incarnation.send.iss < row.incarnation.send.max := by
      show ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val
      rw [show row.incarnation.send.max = row.incarnation.send.iss from maxIss]
      exact Nat.lt_irrefl _
    have gone : row.send_cold.first_syn_ack = .Gone := by
      cases h : row.send_cold.first_syn_ack with
      | Gone => rfl
      | Owed => exact absurd state ((old.first_syn_ack four).2 h).1
    exact TcpLayerTopRowReads.firstSynAck_of_gone_unsent ((fsa.trans (ite_eq_right notSent)).trans gone)
      (Or.inr maxEqIss)
  case fin_past_iss =>
    exact TcpLayerTopRowReads.finPastIss_of_same old.fin_past_iss (fun _ => four) (kept .sendFin (by decide)) iss maxRead
  case mss_pos =>
    exact fun _ => TcpLayerTopHandshakeSynSentCrossingCompose.crossing_mssPos bR bM eR eM row clock
      mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state after run
  case iss_guard =>
    exact TcpLayerTopHandshakeSynSentCrossingCompose.crossing_issGuard bR bM eR eM row clock
      oldClock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound state after
      run old
  case timer_resend_cursor =>
    intro _ t
    have resendKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resend bR bM eR eM row
      clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run
    have oldT : row.congestion.recovery = .Timeout := by
      rw [opened.2.1] at t
      cases hr : row.incarnation.congestion.recovery <;> simp [hr] at t ⊢
    refine ⟨by rw [resendKept]; exact (old.timer_resend_cursor four oldT).1, fun lt => ?_⟩
    exfalso
    change after.incarnation.send.next.val < after.incarnation.send.max.val at lt
    rw [nextRead, maxRead] at lt
    have e : row.incarnation.send.max.val = row.incarnation.send.iss.val := by rw [maxIss]
    change row.incarnation.send.iss.val < row.incarnation.send.max.val at lt
    omega
  case fast_recover_lt_ru =>
    exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case fast_una_le =>
    exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case cwnd_le_largest =>
    exact TcpLayerTopRowReads.cwndLeLargest_of_iw opened.2.2.1
      (Nat.le_trans opened.2.2.2.2.2.2.1 (by decide))
      (by rw [opened.2.2.2.2.2.1]; decide)
  case cwnd_floor =>
    -- the crossing opens ssthresh at the largest window and cwnd at least SMSS; SND.UNA and the
    -- probe position are kept
    intro _
    obtain ⟨-, -, ord0⟩ := old.cwnd_floor four
    refine ⟨?_, fun _ => opened.2.2.2.2.2.2.2.2, ?_⟩
    · rw [opened.2.2.2.2.2.1]; have := opened.2.2.2.2.2.2.1; omega
    · rw [TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_probe_at bR bM eR eM row clock
        oldClock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run, una, iss]
      exact ord0
  case ka_off_probes =>
    intro _ off
    cases hid : row.idle
    · have ka : after.keep_alive_ms = row.keep_alive_ms := kept .keepAliveMs (by decide)
      change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]
      exact old.ka_off_probes four (ka.symm.trans off)
    · exact (probesOn hid).1
  case ecn_off_quiet =>
    exact TcpLayerTopRowReads.ecnOffQuiet_of_clear (ece.1.trans fresh.ece_clear)
  case ecn_may_mark =>
    exact fun _ _ ready _ =>
      absurd (ready stSR) (by rw [maxEqIss]; exact Nat.lt_irrefl _)
  case challenge_sync =>
    intro _
    obtain ⟨oldWindow, count⟩ := old.challenge_sync four
    rw [challenge]
    refine ⟨by rw [nowRead]; exact oldWindow.trans oldClock, ?_⟩
    intro rb key
    have zeroBound := count rb key
    rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.challengeCountSince_noProc
      _ _ _ _ noProc] at zeroBound
    exact zeroBound.trans (Nat.zero_le _)
  case probe_sync =>
    intro _
    obtain ⟨oldSeen, oldAnswered⟩ := old.probe_sync four
    have same : TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) =
        TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto :=
      (TcpLayerTopHandshakeSynSentCrossingCompose.effProbeAny_crossing a (x := x) noProc).2.trans
        (TcpLayerTopHandshakeSynSentCrossingCompose.effProbeAny_crossing inc.agreed (x := x)
          noProc).1.symm
    rw [seen, probeAnswered, TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    refine ⟨?_, oldAnswered⟩
    change (row.retrans.probe_seen = true ↔
      TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) = true)
    rw [same]
    exact oldSeen
  case crossing_taken =>
    exact TcpLayerTopRowReads.crossingTaken_of_no_initialSyn (by
      simp [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
        TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns])
  case crossing_awaited =>
    exact TcpLayerTopRowReads.crossingAwaited_of_not_awaited notAwaited
  case unsent_wnd =>
    exact fun _ _ => by
      show after.incarnation.recv.edge.val - after.incarnation.recv.next.val ≤ 65535
      rw [edge]; omega
  case unsent_crossing =>
    exact fun _ _ => notAwaited
  case awaited_syns =>
    exact TcpLayerTopRowReads.awaitedSyns_of_not_awaited notAwaited
  case reopened_settled =>
    exact TcpLayerTopRowReads.reopenedSettled_of_not_awaited notAwaited
  case fin_ack_owed =>
    exact TcpLayerTopRowReads.finAckOwed_of_owed ackOwed
  case awaited_fresh =>
    exact TcpLayerTopRowReads.awaitedFresh_of_not_awaited notAwaited
  case synrecv_max =>
    exact TcpLayerTopRowReads.synRecvMaxLe_of_le (by rw [maxEqIss]; omega)
  case awaited_open =>
    exact TcpLayerTopRowReads.awaitedOpen_of_not_awaited notAwaited
  case awaited_quiet =>
    exact TcpLayerTopRowReads.awaitedQuiet_of_not_awaited notAwaited
  case syn_unseen =>
    exact fun _ =>
      TcpLayerTopRowSynUnacked.unseen_of_step
        (old.syn_unseen (by rw [state]; exact conn.State.noConfusion)) (fun _ => four)
        (fun same => by rw [← una, ← iss]; exact same)
        (fun probe => by rw [← seen]; exact probe)
  case synack_head =>
    intro _ _
    change TcpLayerTopRowSynUnacked.SynAckHeadLog a
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    have owed : owedReplies a (inc.proto ++ [.received x]) = [.synAck] := by
      rw [TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck noProc processed, fresh.no_owed]
      simp [demandedReply, processed, phaseNew]
    intro _
    rw [owed]
    exact ⟨(TcpLayerTopHandshakeSynSentDropSpec.ourFinSeq_snoc_rx x inc.proto).trans noFin,
      rfl, by simp⟩
  case shift_off =>
    exact fun _ _ =>
      TcpLayerTopHandshakeSynSentCrossingCompose.send_shift_off_after_active_crossing
        bR bM eR eM row clock mss ws sack seg bytes shift v noAck noRst syn room positive
        shiftBound state after run
  case synack_ack =>
    exact TcpLayerTopRowReads.synAckAck_of_ack ackOwed
  case seat_reads =>
    -- the crossing row's ISS is seated (`seat_syn_iss` runs before the crossing SYN is taken)
    intro _ _ due
    have hd : row.isn = .Due := by rwa [isnEq] at due
    exact absurd (hd.symm.trans seated) (by intro h; cases h)
  case isn_due_passive =>
    exact TcpLayerTopRowReads.isnDuePassive_of_seated (by rw [isnEq]; exact seated)
  case syn_recv_unheld =>
    -- the crossing keeps SYN-SENT's clear ECN hold
    exact fun _ => by rw [ece.2.2.2]; exact fresh.hold_clear
  case syn_timers_quiet =>
    -- the crossing keeps SYN-SENT's delayed-ACK and persist deadlines; `heard` keeps or
    -- zeroes the probes
    intro _
    obtain ⟨ack0, per0, prb0⟩ := old.syn_timers_quiet (Or.inl state)
    have ackKept : after.timers.ack = row.timers.ack := kept .timersAck (by decide)
    have perKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_persist bR bM eR eM row
      clock mss ws sack seg bytes shift v noAck noRst syn room positive shiftBound after run
    refine ⟨ackKept.trans ack0, perKept.trans per0, ?_⟩
    cases hid : row.idle
    · change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]; exact prb0
    · exact (probesOn hid).1
  case syn_recv_fresh =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecIss, -⟩ :=
      TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock mss ws sack
        seg bytes shift v noAck noRst syn room positive shiftBound state unaIss after run
    exact TcpLayerTopRowReads.synRecvFresh_of_cong
      { mss_eq := opened.1
        not_fast := by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide
        prev_loss_zero := loss.2.2.2.2.2.2.trans fresh.prev_loss_zero
        iw_cap := opened.2.2.1
        early_far := earlyFar
        recover_unsent := fun _ _ => by rw [hrecIss, iss] }
  case rto_armed =>
    exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max
      (by rw [una, maxRead, unaIss, maxIss])
  case syn_recv_lost =>
    exact TcpLayerTopRowReads.synRecvLost_of_fresh
      (by simp [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
        TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns])
      (by
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
        cases hl : synLost (inc.proto ++ [.received x])
        · rfl
        · have many := TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc
            (fun s hs => by rw [noSyns] at hs; cases hs) hl
          rw [noSyns] at many
          simp at many)

private theorem arrive_synSent_unsent_crossing_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      TcpLayerTopHandshakeSynSentCrossingArrive.SynSentCrossingGuard mem row decoded) :
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key s l h now b := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot0, _⟩ := target
  have hRed : row.isn = .Due → row.ecn.reduced_until.val < seq.CYCLE.val := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    have bounds := (rowsPlus0.1.slot_wf _ row hslot0).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, inc0, last0, _⟩ := bounds four0
    exact fun due => ((rowsPlus0.reads hslot0 last0).seat_reads (Or.inl state) maxIss0 due).1
  have noHandoff : row.isn = .Due → row.retrans.first_handoff = .None := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨_, last0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus0.1 hslot0 four0
    exact fun due => ((rowsPlus0.reads hslot0 last0).seat_reads (Or.inl state) maxIss0 due).2.1
  refine TcpLayerTopRowsInvPlusArriveSynSent.arrive_selected_of_general_step_unicast_taken_plus
    H target (TcpLayerTopRowsInvPlusArriveSynSent.general_step_of_ticked ?_)
  intro proto dg src dst net bytes sy ce base effective cs _ t prelude hb addresses netRead datagram
    unicast synsRead _ _ baseRel reads rows notBefore due baseRecords clock selected
  obtain ⟨_, packet, _, _, _, _, decoded, _,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by have equal := input.symm.trans hb; cases equal; rfl
  subst packet
  rw [addresses] at addr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data; obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns; obtain rfl := TcpLayerArrive.ok_inj syns
  have fourRow : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨maxIss, _, _, _⟩ := unsent_synSent_send_eqs rows slot state unsent
  obtain ⟨inc0, last0, matched0, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourRow
  have fresh0 := ((baseRecords at_ row slot).last inc0 last0).2.1.syn_sent state
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, v, room0, positive⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, header, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, specSeq,
    specAck, specWindow, sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
  have wireEce : spec.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_bit sg.flags arrive.ECE 6
      (by simp [arrive.ECE])).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ECE))
  have wireCwr : spec.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_bit sg.flags arrive.CWR 7
      (by simp [arrive.CWR])).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.CWR))
  have specAckOff : spec.header.flags.ack = false := wireAck.trans noAck
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨dueT, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := dueT
    rw [nativeAt] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by rw [state]; exact conn.State.noConfusion)).2
    rw [twFar] at flag; cases flag
  obtain ⟨baseSeated, rowSeat, sb⟩ :=
    seat_unsent_synSent_on_base (decoded := decoded) (bytes := bytes) (net := net) (ce := ce)
      baseRel reads rows notBefore due slot state maxIss
      quietAtClock noAck noRst synSet hRed
      (fun due inc hl => (((baseRecords at_ row slot).last inc hl).2.1.seat_reads (Or.inl state)
        maxIss due).2.2.2.1)
      (by
        rw [nativeAt, baseRel.clock_inv.clock_eq]
        exact (TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now)
          rfl).ge)
  have fourSeat : HasFourTuple rowSeat.state := by rw [sb.state_eq]; trivial
  have idSeat : slotRecordId at_ rowSeat = slotRecordId at_ row := by
    unfold slotRecordId; rw [sb.gen_eq]
  have lastSeat : (cs (slotRecordId at_ rowSeat)).getLast? = some inc0 := by
    rw [idSeat]; exact last0
  obtain ⟨init, listSeat⟩ := List.getLast?_eq_some_iff.mp lastSeat
  obtain ⟨inc, lastSeat', matchedSeat, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc sb.rows sb.slot fourSeat
  have hincEq : inc0 = inc := Option.some.inj (lastSeat.symm.trans lastSeat')
  subst inc0
  obtain ⟨noSyns, noPeer, phaseStart, listensFalse, actOpen, actOpening⟩ :=
    unsent_synSent_log_facts matchedSeat sb.state_eq sb.max_iss
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourRow
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  have revSeat : NetMatches net rowSeat.ends.network := by rw [sb.ends_eq]; exact reverseNetwork
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pairSeat : endsToPair row.ends = inc.pair := by
    rw [← sb.ends_eq]; exact matchedSeat.pair_eq fourSeat
  rw [pairSeat] at remoteAddr localAddr pairNetwork
  let x : Rx := TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx
    { rowSeat with now := nativeClock } t (tcpOcts bytes.val) (dgArrival dg net spec)
    (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pairSeat, destPort, ← destEq]; cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pairSeat, sourcePort, ← sourceEq]; cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads sb.rows inc.pair).mpr
    ⟨at_, rowSeat, sb.slot, fourSeat, matchedSeat.pair_eq fourSeat⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have slotBounds := (rows.slot_wf at_ row slot).connected fourRow
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have shiftBound := ((sb.rows.slot_wf at_ rowSeat sb.slot).connected fourSeat).receive_shift_le
  obtain ⟨rfin0, rbuf0, _, _, early0⟩ := (sb.rows.pre_sync_clean at_ rowSeat sb.slot).2.2 sb.state_eq
  have unaSeat := (sb.rows.syn_una_iss_sync at_ rowSeat sb.slot fourSeat).1 (Or.inl sb.state_eq)
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have roomRow : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock }
      decoded.options.mss sg.stamps.isSome = ok v := by
    have hst : sg.stamps.isSome = core.option.Option.is_some decoded.options.timestamps := by
      rw [stampsEq]; cases decoded.options.timestamps <;> rfl
    rw [hst]; exact room0
  have roomSeat0 := sb.send_mss_eq _ v room0
  have roomSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact roomSeat0
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    take_general_synSent_unsent_crossing mem laws base net bytes sy ce effective
      decode segment notIgnored nativeFind slot state clockAtMax oldClock quietAtClock far
      unaLimit noAck noRst synSet sb.arrive_row_eq roomRow roomSeat positive shiftBound
  obtain ⟨after', arrival', stateAfter, genAfter, endsAfter, -, nowAfter, -, -, -, reportsAfter,
      issAfter, unaAfter, maxAfter, finAfter, nextAfter, windowAfter, maxWindowAfter, wl1After,
      wl2After, irsAfter, rnextAfter, edgeAfter, urgentAfter, rfinAfter, rtAfter, -, -,
      ackTimerAfter, -, -, rbufAfter, earlyAfter⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound
  rw [arrival] at arrival'
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj arrival')).2
  obtain ⟨deferredAfter, adviceAfter⟩ := TcpLayerTopHandshakeSynSentCrossingArrive.crossing_row_frames
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
    roomSeat positive shiftBound after arrival
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _, _, hheard, hagree, _, arrival''⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound
  rw [arrival] at arrival''
  have afterShape := (Prod.mk.inj (TcpLayerArrive.ok_inj arrival'')).2
  have settledAfter : after.send_cold.crossing = .Settled := by
    have hfr := TcpLayerArrive.heard_frame
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      _ _ _ hheard
    obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, hsnd2, -⟩ :=
      TcpLayerTopHandshakeConnOps.agree_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        _ decoded.options.mss decoded.options.window_scale sg.stamps decoded.options.sack_permitted
        rowSeat.agreed.receive_shift shiftBound
    rw [hagree] at ha
    obtain rfl := TcpLayerArrive.ok_inj ha
    have hsndEq : c2.incarnation.send = rowSeat.incarnation.send := hsnd2.trans hfr.2.2.1
    have hnotLt : ¬ (c2.incarnation.send.iss < c2.incarnation.send.max) := by
      change ¬ (c2.incarnation.send.iss.val < c2.incarnation.send.max.val)
      rw [hsndEq]
      have hm : rowSeat.incarnation.send.max = rowSeat.incarnation.send.iss := sb.max_iss
      rw [hm]; exact Nat.lt_irrefl _
    rw [afterShape]
    show (if c2.incarnation.send.iss < c2.incarnation.send.max then conn.Crossing.Awaited
      else conn.Crossing.Settled) = conn.Crossing.Settled
    simp [hnotLt]
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice spec.mssValues (decoded.options.mss.map (·.val)) := by
    rw [optionsRep.mss]; exact choice spec.mssValues
  have tsChoice : OptionChoice spec.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice spec.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [optionsRep.ts]; exact choice spec.tsValues
  have incMember : inc ∈ cs (slotRecordId at_ rowSeat) := by rw [listSeat]; simp
  obtain ⟨net0, hnet0, _, traceOld⟩ := (reads.1 _ matchedSeat.in_names).2.2.2.2.2.2.2.2 inc incMember
  rw [pairNetwork] at hnet0
  obtain rfl := Option.some.inj hnet0
  have eventsOld := traceOld.events_ok
  have noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  let net' := TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)
  let a' : Agreed := TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed
    decoded.options.mss net'.version after
  have specSyn : spec.isSyn = true := specSynOn
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.received x]) a' :=
    crossing_agreedOk_unsent net'.version _ after decoded.options.mss noProc noSyns rfl specSyn mssChoice
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      a' (entries inc.log) x := by
    simp [ChallengeArrivalOk, x, TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx]
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]; rfl
  have receive : RecvOk net' (tcpLocalConfigOf config.receive_bytes key) a' inc.proto x :=
    TcpLayerTopHandshakeSynSentCrossingRecv.recvOk_crossingSyn_of_peerSyn_none net' _ a' inc.proto x
      noProc noPeer rfl rfl rfl rfl rfl rfl rfl rfl specSynOn specRstOff specAckOff received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro presentIss
    have absent := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto noSyns
    rw [absent] at presentIss; cases presentIss
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t
    rw [← nativeAt, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  have hinit : x.seg.isInitialSyn = true := by
    show spec.isInitialSyn = true
    simp [Segment.isInitialSyn, specSynOn, specAckOff]
  have readsAfter := TcpLayerTopHandshakeSynSentCrossingArrive.crossing_hostReads (m := m)
    (hzero := fresh0.bytes_zero) a'
    reads matchedSeat.in_names listSeat pairNetwork hostTimes noPeer
    (Or.inr ⟨actOpening, listensFalse, actOpen⟩)
    matchedSeat.not_ended matchedSeat.not_awaiting_rst matchedSeat.not_pending_abort
    matchedSeat.no_abort_call matchedSeat.no_pending_obl flightBound rfl rfl hinit rfl ports
    dispatch challenge agreedOk receive
  have oldClockSeat : rowSeat.now.val ≤ nativeClock.val := by rw [sb.now_eq]; exact oldClock
  have hrow := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowSeat nativeClock oldClockSeat decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
    roomSeat positive shiftBound after arrival
  obtain ⟨hoffN, honN, hlasN, hkarnN, hkactN, hkoffN, htsN, hecnAN, hecnSN, hkonN⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowSeat nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound sb.state_eq after arrival
  obtain ⟨rmssN, scaleN, smssN, stampsN, unackN, urgN, efinN, ecnN, sackN⟩ :=
    TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowSeat nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound sb.state_eq after arrival
  have hecnState := hrow .ecnState (by decide)
  have hrxAck := hrow .rxAckWindow (by decide)
  have hsendCold := hrow .sendColdTs (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at hecnState hrxAck hsendCold
  have hidle := hrow .idle (by decide)
  have hpa := hrow .probeAnswered (by decide)
  have hbuf := hrow .sendBuffer (by decide)
  have hopen := hrow .opened (by decide)
  have htw := hrow .reopenFromTw (by decide)
  have fromTwSeat : rowSeat.reopen.from_tw = false := by
    cases hf : rowSeat.reopen.from_tw
    · rfl
    · have hs := (sb.rows.reopen_saved_sync at_ rowSeat inc
        ⟨sb.slot, (by rw [sb.state_eq]; intro hc; cases hc), (by rw [listSeat]; simp),
          matchedSeat⟩ hf).1
      rw [sb.state_eq] at hs; cases hs
  have hnotSentSeat : ∀ at', rowSeat.send.fin ≠ conn.Fin.Sent at' :=
    fin_not_sent_of_unsent_synSent matchedSeat eventsOld sb.state_eq sb.max_iss
  have hfin0 : ourFinSeq inc.proto = none :=
    TcpLayerTopHandshakeSynSentCrossingFields.crossing_ourFinSeq_none matchedSeat sb.state_eq
      hnotSentSeat
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matchedSeat.in_names
    rw [listSeat] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProc
  have hnoCong := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_take_none_of_noProc traceOld noProc
  have hsa0 := TcpLayerTopHandshakeSynSentEstNoProc.sentAcks_nil_of_noProc _ _ _ _ eventsOld noProc
    inc.agreed
  have hsyn : x.seg.isSyn = true := specSynOn
  have hact : x.d.action = .process := rfl
  have hactOpen : x.d.activeOpen = true := rfl
  have hpass : passiveOpen (inc.proto ++ [.received x]) = false := by
    unfold passiveOpen peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      noPeer
    simp [Event.rx?, hnpNone, hsyn, hact, hactOpen]
  have hdataLen : x.seg.data.length < 65536 := by
    have hle := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq
    change spec.data.length < 65536
    omega
  have hrcv := receiveState_crossing_unsent a' noProc noSyns hfin0 rfl rfl specSynOn hdataLen
  have hestFalse : established a' (inc.proto ++ [.received x]) = false := by
    have hsa := sndState_synAcked_false_of_ourSyns_nil a' (inc.proto ++ [.received x])
      (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns])
    simp [established, hsa]
  have hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none :=
    TcpLayerTopHandshakeSynSentCrossingCompose.rcvUpOffset_crossing noProc hestFalse hfin0
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matchedSeat.in_names inc
      incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx reads matchedSeat.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have hloc : ∀ n, HostForm.network inc.pair = some n → m.localAddress = n.localAddress := by
    intro n hn
    rw [ports.2.2]
    unfold HostForm.network at hn
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hn
    · subst hn; rfl
    · subst hn; rfl
  obtain ⟨htr', hnoNew⟩ := TcpLayerTopHandshakeSynSentSynTrace.endpointTraceUntimed_crossingSyn (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf config.receive_bytes) key a' _ rfl fresh0.bytes_zero)
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m traceOld matchedSeat.no_pending_obl noPeer
    (Or.inr actOpening) matchedSeat.not_ended matchedSeat.not_awaiting_rst
    matchedSeat.not_pending_abort matchedSeat.no_abort_call flightBound entryTimes rfl rfl
    challenge hinit (hloc _ pairNetwork) rfl hports (fun cap hcap => by simp [tcpLocalConfigOf] at hcap)
    agreedOk receive
  have hproj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
    have e := TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto inc a' x m
    have e2 : (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).proto =
        proj (entries inc.log ++ [Entry.received x m]) := by
      show proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log) = _
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
    rw [e2] at e; exact e
  have hv := htr'.2.2.2.2.1
  rw [hproj] at hv
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have _ : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have _ : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have xHeader : x.seg.header = spec.header := rfl
  have hirs : x.seg.header.seq = UInt32.ofNat after.recv.irs.val := by
    show x.seg.header.seq = UInt32.ofNat after.incarnation.recv.irs.val
    rw [xHeader, specSeq, irsAfter, hcyc]
    apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat']; omega
  have hrnext : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [rnextAfter, irsAfter]
  have hnextU : UInt32.ofNat after.recv.next.val = x.seg.header.seq + 1 := by
    show UInt32.ofNat after.incarnation.recv.next.val = _
    rw [rnextAfter, xHeader, specSeq, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]; omega
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [efinN]
      have erEq : rowSeat.incarnation.recv_cold = row.incarnation.recv_cold := sb.recv_cold_eq
      rw [erEq, fresh0.early_far]; unfold seq.FAR; rfl
    have hed : after.recv.edge.val < 17179869184 := by
      show after.incarnation.recv.edge.val < _
      rw [edgeAfter, rnextAfter, hcyc]; omega
    unfold keptPeerFin
    split
    · rename_i hc; exfalso; obtain ⟨-, -, h3⟩ := hc; omega
    · rfl
  have hends : after.ends = rowSeat.ends := hrow .ends (by decide)
  have hsm : after.agreed.send_mss.val ≤
      min a'.sendMss (match after.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match after.agreed.stamps with | .On => 12 | .Off => 0) := by
    have ha : a'.sendMss = TcpLayerTier1.peerSendMss rowSeat.incarnation.ends.network
        decoded.options.mss := by
      show (match decoded.options.mss with
        | none => defaultSendMss net'.version | some mm => mm.val) = _
      cases decoded.options.mss with
      | none =>
        have hdef : ∀ (n r : fictionet_proto_tcp.segment.Network), NetMatches n r →
            defaultSendMss (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf n)).version =
              TcpLayerTier1.peerSendMss r none := by
          intro n r hm
          cases n <;> cases r <;> unfold NetMatches at hm <;>
            first
              | exact False.elim hm
              | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]; rfl)
        exact hdef net rowSeat.ends.network revSeat
      | some _ => rfl
    rw [ha, hends]
    show after.incarnation.agreed.send_mss.val ≤
      min (TcpLayerTier1.peerSendMss rowSeat.incarnation.ends.network decoded.options.mss)
        (match rowSeat.incarnation.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match after.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [smssN, stampsN]
    have h4 : conn.MSS_V4.val = 1460 := by simp [conn.MSS_V4]
    have h6 : conn.MSS_V6.val = 1220 := by simp [conn.MSS_V6]
    unfold TcpLayerTier1.ownMss
    cases rowSeat.incarnation.ends.network <;>
      cases (TcpLayerUser.connSynTimestampOffer rowSeat && sg.stamps.isSome) <;>
      simp only [h4, h6, ↓reduceIte, Bool.false_eq_true] <;>
      exact TcpLayerTopHandshakeSynSentEstFields.sub_min_le _ _ _ _
  have hsack : after.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true := by
    have hsp : TcpSegmentRfc.isYes decoded.options.sack_permitted = x.seg.hasSackPermitted :=
      optionsRep.sp
    show after.incarnation.agreed.sack = _ ↔ _
    rw [sackN, ← hsp]
    cases decoded.options.sack_permitted <;>
      simp [TcpLayerTopHandshakeSynSentEstFacts.sackOf, TcpSegmentRfc.isYes]
  have hscale : after.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false := by
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    show after.incarnation.agreed.scaling = _ ↔ _
    rw [scaleN]
    cases hws : decoded.options.window_scale with
    | none =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => simp
      | cons _ _ => rw [hvs] at hw; cases hw
    | some _ =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => rw [hvs] at hw; cases hw
      | cons _ _ => simp
  have hshiftX : after.agreed.scaling = .On →
      ∃ sc ∈ x.seg.wsValues, after.agreed.send_shift.val = effectiveShift sc := by
    intro hon
    obtain ⟨sh, hsh, hval⟩ := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_shift_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowSeat nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound sb.state_eq after arrival hon
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    rw [hsh] at hw
    cases hvs : x.seg.wsValues with
    | nil => rw [hvs] at hw; cases hw
    | cons h t =>
      rw [hvs] at hw
      simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hw
      refine ⟨h, List.mem_cons_self, ?_⟩
      show after.incarnation.agreed.send_shift.val = _
      rw [hval, ← hw]
      rfl
  have htsX : after.agreed.stamps = .On → x.seg.tsValues ≠ [] := by
    intro hon
    have h' : after.incarnation.agreed.stamps = .On := hon
    rw [stampsN] at h'
    cases hb : (TcpLayerUser.connSynTimestampOffer rowSeat && sg.stamps.isSome)
    · simp [hb] at h'
    · rw [Bool.and_eq_true] at hb
      have hsome := hb.2
      have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = x.seg.tsValues.head? :=
        optionsRep.ts
      rw [stampsEq] at hsome
      cases hd : decoded.options.timestamps with
      | none => simp [hd] at hsome
      | some t =>
        rw [hd] at hts
        intro hv; rw [hv] at hts; cases hts
  have ecnOffSeat : rowSeat.agreed.ecn = .Off := by rw [sb.agreed_eq]; exact fresh0.ecn_off
  have stampsOffSeat : rowSeat.agreed.stamps = .Off := by rw [sb.agreed_eq]; exact fresh0.stamps_off
  have openedSeat : rowSeat.opened = .Active := by rw [sb.opened_eq]; exact fresh0.active
  have eceClearSeat : rowSeat.ecn.ece_owed = false := by rw [sb.ecn_eq]; exact fresh0.ece_clear
  have holdClearSeat : rowSeat.ecn.timer_hold = false := by rw [sb.ecn_eq]; exact fresh0.hold_clear
  have urgentClearSeat : rowSeat.recv_cold.urgent_signaled = false := by
    rw [sb.recv_cold_eq]; exact fresh0.urgent_clear
  have unackZeroSeat : rowSeat.recv.unacknowledged = 0#u8 := by
    rw [sb.recv_eq]; exact fresh0.unacked_zero
  have ackFarSeat : rowSeat.timers.ack = seq.FAR := by
    rw [sb.timers_eq]; exact fresh0.ack_far
  have tsSmallSeat : rowSeat.send_cold.ts_bytes.val < 2147483648 := by
    rw [sb.ts_bytes_eq]; exact fresh0.ts_bytes_small
  have tsAtSeat : rowSeat.send_cold.ts_bytes_at.val ≤ rowSeat.now.val := by
    rw [sb.ts_bytes_at_eq, sb.now_eq]; exact fresh0.ts_bytes_at_le
  have hecn : after.agreed.ecn = .On → x.seg.isEcnSetupSyn = true := by
    intro hon
    rcases ecnN hon with hh | ⟨he, hc⟩
    · have h' : rowSeat.agreed.ecn = .On := hh
      rw [ecnOffSeat] at h'; cases h'
    · show x.seg.isInitialSyn && x.seg.header.flags.ece && x.seg.header.flags.cwr = true
      rw [xHeader, wireEce, wireCwr]
      simp [hinit, he, hc]
  let es : List (CallsEv Msg) :=
    [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ rowSeat) inc.pair x m]
  have hnowv : after.now.val = nativeClock.val := by rw [nowAfter]
  have hTs := TcpLayerTopHandshakeSynSentCrossingSync.crossing_ts_sync (lwB := bufLaw laws)
    (lwE := runsLaw laws) (l' := (l ++ prelude) ++ es) (nm := slotRecordId at_ rowSeat)
    (a' := a') (x := x) (m := m) noProc rfl specSyn fresh0.bytes_zero
    (by show after.incarnation.send_cold.ts_bytes.val < _; rw [hsendCold.1]; exact tsSmallSeat)
    (by
      show after.incarnation.send_cold.ts_bytes_at.val ≤ after.now.val
      rw [hsendCold.2, hnowv]
      exact Nat.le_trans tsAtSeat oldClockSeat)
    (by
      intro hon
      obtain ⟨p, hp, hrec, hat⟩ := htsN hon
      refine ⟨p.1, ?_, hrec,
        by show after.incarnation.recv_cold.ts_recent_at.val = t; rw [hat, nativeAt]⟩
      show decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val) = _
      rw [stampsEq] at hp
      cases hts : decoded.options.timestamps with
      | none => rw [hts] at hp; cases hp
      | some ts0 => rw [hts] at hp; obtain rfl := Option.some.inj hp; rfl)
    hlasN hnextU edgeAfter
  have hEcn := crossing_ecn_sync_unsent (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    matchedSeat sb.state_eq noProc noSyns rfl specAckOff specSyn rfl eceClearSeat holdClearSeat
    hecnState.1 hecnState.2.1 hecnState.2.2.1 hecnState.2.2.2 hecnAN
    (fun he hset => by
      have hset' : spec.isEcnSetupSyn = true := hset
      unfold Segment.isEcnSetupSyn at hset'
      rw [wireEce, wireCwr] at hset'
      simp only [Bool.and_eq_true] at hset'
      exact hecnSN he hset'.1.2 hset'.2)
    unaAfter maxAfter finAfter issAfter
  have hAlive := TcpLayerTopHandshakeSynSentCrossingSync.crossing_alive_sync
    (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    matchedSeat sb.state_eq noProc rfl unaSeat hidle hoffN
    (fun hi => by
      obtain ⟨h1, h2, h3⟩ := honN hi
      exact ⟨h1, by show after.incarnation.last_heard.val = t; rw [h2, nativeAt],
        by show after.incarnation.keep_alive_from.val = t; rw [h3, nativeAt]⟩)
    hpa
  have hKarn := TcpLayerTopHandshakeSynSentCrossingSync.crossing_karn_sync
    (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    matchedSeat sb.state_eq noProc unaAfter maxAfter hkarnN hkactN hkoffN stampsOffSeat hkonN
  have openCall : (entries inc.log).any Entry.openCall = true := by
    have hcl := (matchedSeat.live_sync fourSeat).1
    unfold connectionLive at hcl
    have hpE : phase inc.agreed (proj (entries inc.log)) = .start := phaseStart
    rw [hpE] at hcl
    simp only [bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hcl
    exact hcl.1
  have repair := (TcpLayerTopHandshakeSynSentCrossingCompose.crossing_congestion_opened
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
    roomSeat positive shiftBound after arrival).2.2.2.2.1
  have hstampsX : (match after.agreed.stamps with | .On => true | .Off => false) =
      (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened &&
        !x.seg.tsValues.isEmpty) := by
    have hsome : sg.stamps.isSome = !x.seg.tsValues.isEmpty := by
      have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = x.seg.tsValues.head? :=
        optionsRep.ts
      rw [stampsEq]
      cases hd : decoded.options.timestamps with
      | none =>
        rw [hd] at hts
        cases hv : x.seg.tsValues with
        | nil => rfl
        | cons a b => rw [hv] at hts; cases hts
      | some t =>
        rw [hd] at hts
        cases hv : x.seg.tsValues with
        | nil => rw [hv] at hts; cases hts
        | cons a b => rfl
    have tsOfferSeat : TcpLayerUser.connSynTimestampOffer rowSeat =
        tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened := by
      have hcur : rowSeat.send_cold.active_ts_offer = .Current := by
        rw [sb.active_ts_offer_eq]; exact fresh0.unsent_ts_offer maxIss
      unfold TcpLayerUser.connSynTimestampOffer
      rw [hcur]
      exact matchedSeat.settings_reads.1
    have h' : after.incarnation.agreed.stamps = _ := stampsN
    show (match after.incarnation.agreed.stamps with | .On => true | .Off => false) = _
    rw [h', ← tsOfferSeat, ← hsome]
    cases (TcpLayerUser.connSynTimestampOffer rowSeat && sg.stamps.isSome) <;> rfl
  have hrest := crossing_hrest_unsent (hnoCong := hnoCong) (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    (hstampsX := hstampsX) (hprobeAt := hrow .probeAt (by decide))
    matchedSeat sb.state_eq unaSeat sb.max_iss stateAfter noProc noSyns hfin0 phaseStart openCall
    rfl specAckOff specRstOff specSyn hinit rfl hrcv fresh0.no_owed hsa0 hrs hpass hstart hup0
    hv hnoNew issAfter unaAfter maxAfter finAfter hbuf (nextAfter.trans issAfter.symm) hirs
    hrnext urgentAfter (rfinAfter.trans rfin0) hkf
    (by
      show after.incarnation.recv_cold.early_fin = _
      have erEq : rowSeat.incarnation.recv_cold = row.incarnation.recv_cold := sb.recv_cold_eq
      rw [efinN, erEq, fresh0.early_far])
    (by show after.recv_buffer.len = _; rw [rbufAfter]; exact rbuf0)
    (by show after.early.len = _; rw [earlyAfter]; exact early0)
    (urgN.trans urgentClearSeat) (unackN.trans unackZeroSeat) (ackTimerAfter.trans ackFarSeat)
    hrxAck.1 hrxAck.2 rtAfter (hrow .rtt (by decide)) rmssN (hopen.trans openedSeat)
    (htw.trans fromTwSeat) settledAfter hecn hscale hshiftX htsX hsack repair hsm rfl rfl rfl rfl hTs hEcn hAlive hKarn
    (hrow .offerTs (by decide))
    (by
      have hwinN : x.seg.header.window.toNat = sg.window.val := by
        rw [xHeader, specWindow, UInt16.toNat_ofNat']
        have := sg.window.hBounds
        simp only [UScalarTy.U16_numBits_eq] at this
        omega
      unfold peerWindow
      simp only [hsyn, ↓reduceIte]
      rw [hwinN]
      exact maxWindowAfter.symm)
    (by
      apply UScalar.eq_of_val_eq
      show after.incarnation.send.wl1.val = after.incarnation.recv.irs.val
      rw [wl1After, irsAfter])
    (by
      show UInt32.ofNat after.incarnation.send.wl2.val = x.seg.header.ack
      rw [xHeader, specAck, wl2After, hcyc]
      apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat']; omega)
  have hoff : ackedStreamOffset a' (inc.proto ++ [.received x]) =
      ackedStreamOffset inc.agreed inc.proto := by
    rw [TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil a' _
        (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns]),
      TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed _ noSyns]
  have hkept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_fieldKept
    (nm := slotRecordId at_ rowSeat) (l := l ++ prelude) (es := es) (a' := a') (x := x) (m := m)
    noProc rfl listensFalse hfin0
    (Or.inl (TcpLayerTopHandshakeSynSentCrossingSync.crossing_hclose hrcv)) hoff
  have hmatch := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_rowMatchesInc
    (inc' := TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m)
    matchedSeat sb.state_eq stateAfter hrow ⟨rfl, rfl⟩ hkept hrest
  have freshSeat : rowSeat.reopen.from_tw = false →
      FreshIssSelected key rowSeat ∧ rowSeat.incarnation.isn_chosen_at.val ≤ nativeClock.val := by
    intro _
    have rowFresh : row.reopen.from_tw = false := by
      cases hf : row.reopen.from_tw
      · rfl
      · have hs := (rows.reopen_saved_sync at_ row inc
          ⟨slot, (by rw [state]; intro hc; cases hc), last0, matched0⟩ hf).1
        rw [state] at hs; cases hs
    have keyEq : base.key = key := baseRel.clock_inv.key_eq
    obtain ⟨sel, le⟩ := sb.fresh_iss rowFresh (fun seated => by
      obtain ⟨sel0, le0⟩ := baseRel.clock_inv.row_fresh_isn at_ row slot rowFresh seated
        ⟨Or.inl state, maxIss⟩
      rw [← keyEq] at sel0
      exact ⟨sel0, le0.trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)⟩)
    rw [keyEq] at sel
    exact ⟨sel, le⟩
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have rowClauses : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key afterHost
      ((l ++ prelude) ++ es) at_ after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) :=
    crossing_procRowOk_unsent sb.rows sb.notBefore sb.slot listSeat matchedSeat sb.state_eq
      sb.max_iss noSyns oldClockSeat noAck noRst synSet roomSeat positive arrival
      (fun hi => (honN hi).1) (hecnState.2.2.2.trans holdClearSeat) hmatch freshSeat
  have hrecStep : RowRecords (runsLaw laws) rowSeat inc →
      RowRecords (runsLaw laws) after
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
    intro oldRec
    have readsRow : TcpLayerTopRowReads.RowReads after
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) :=
      crossing_row_reads_unsent sb.state_eq sb.max_iss unaSeat oldRec.2.1
      sb.isn_seated noProc noSyns phaseStart hfin0 oldClockSeat rfl settledAfter noAck noRst synSet
      roomSeat positive shiftBound arrival
    refine ⟨?_, readsRow, TcpLayerTopRowsInvPlusArriveSynSent.crossing_path_sack sb.state_eq stampsEq
      noAck noRst synSet roomSeat positive shiftBound arrival oldRec.2.2.1 oldRec.2.2.2 noProc unaSeat
      readsRow⟩
    have nextSeat : rowSeat.send.next = rowSeat.send.una := by
      have unaNext := ((sb.rows.slot_wf at_ rowSeat sb.slot).connected fourSeat).una_le_next
      have nextMax := ((sb.rows.slot_wf at_ rowSeat sb.slot).connected fourSeat).next_le_max
      have m := congrArg UScalar.val sb.max_iss
      have u := congrArg UScalar.val unaSeat
      apply UScalar.eq_of_val_eq
      dsimp only [conn.Conn.send] at *
      omega
    exact crossing_recovery_unsent sb.state_eq sb.max_iss unaSeat oldRec.1 stampsOffSeat noProc
      noSyns specAckOff hestFalse oldClockSeat noAck noRst synSet roomSeat positive shiftBound
      arrival nextSeat
  have hkept : ReopenKept rowSeat after := fun _ hftw => by
    have h0 : after.reopen.from_tw = false := htw.trans fromTwSeat
    rw [h0] at hftw; cases hftw
  obtain ⟨related, atTime, onTime, recStep⟩ :=
    TcpLayerTopRowsInvPlusArriveSynSent.synSent_crossing_step_records
      (s' := afterHost) (x := x) (m := m)
      sb.rel reads sb.rows sb.notBefore sb.due sb.slot sb.state_eq listSeat matchedSeat
      rfl specSynOn clock.symm reading readsAfter
      (by show nativeClock.val = _; rw [sb.clock_eq]; exact clockAtMax)
      (by show base.owed = baseSeated.owed; exact sb.owed_eq.symm)
      (by show base.owed_start = baseSeated.owed_start; exact sb.owed_start_eq.symm)
      (by show base.owed_len = baseSeated.owed_len; exact sb.owed_len_eq.symm)
      (by show base.key = baseSeated.key; exact sb.key_eq.symm)
      (by show base.turn = baseSeated.turn; exact sb.turn_eq.symm)
      (by
        show (after.reports.pending || (row.reports.pending || base.reports_owed)) =
          (after.reports.pending || (rowSeat.reports.pending || baseSeated.reports_owed))
        rw [sb.reports_eq, sb.reports_owed_eq])
      (by
        show (row.retrans.negative_advice_owed || base.advice_owed) =
          (rowSeat.retrans.negative_advice_owed || baseSeated.advice_owed)
        rw [sb.retrans_eq, sb.advice_owed_eq])
      (by show base.deferred_mask = baseSeated.deferred_mask; exact sb.deferred_mask_eq.symm)
      (by show base.deferred_at = baseSeated.deferred_at; exact sb.deferred_at_eq.symm)
      (count.trans sb.count_eq.symm)
      (fun j ne => (other j ne).trans (sb.other_eq j ne).symm)
      atRow genAfter endsAfter stateAfter (by rw [nowAfter]) deferredAfter
      reportsAfter adviceAfter rowClauses hrecStep hkept
  rw [clock] at atTime onTime
  obtain ⟨csAfter, readsStep, rowsAfter, notBeforeAfter, dueAfter, recordsAfter⟩ := recStep
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, ⟨csAfter, readsStep, rowsAfter,
    notBeforeAfter, dueAfter, fun old => recordsAfter (sb.records noHandoff old)⟩⟩

/-! ## Section 5: Unified quiet unsent `SYN-SENT` dispatchers -/

private theorem arrive_synSent_unsent_quiet_taken_of_room {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (notSent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR)) :
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key s l h now
      (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have sameDecoded : ∀ {P : fictionet_proto_tcp.segment.Decoded → Prop}, P decoded →
      ∀ {proto' dg' src' dst' net' bytes' decoded'},
      (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
      network_of src' dst' = ok (some net') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
      fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
      P decoded' := by
    intro P hp _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
    have sameDatagram : dg' = dg := by cases transport; rfl
    subst dg'
    rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
    rw [network] at network'; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
    rw [datagram] at datagram'; obtain rfl := TcpLayerArrive.ok_inj datagram'
    rw [decode] at decode'
    have sameDecode : decoded = decoded' := by cases TcpLayerArrive.ok_inj decode'; rfl
    subst decoded'
    exact hp
  have invalidAck (ack : U64) : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    apply Bool.or_eq_true_iff.mpr
    by_cases below : ack.val ≤ row.send.iss.val
    · exact Or.inl (decide_eq_true below)
    · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
  by_cases rst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true
  · exact TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
      (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
        SynSentQuietOutcome laws s row dec.fields.flags dec.fields.acknowledgment .dropSilent)
        ⟨.inr rst, fun _ ack _ => (invalidAck ack).trans rst.symm⟩)
  have noRst := Bool.eq_false_iff.mpr rst
  by_cases ack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
  · exact TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
      (Or.inr (Or.inl rfl)) quiet (sameDecoded (P := fun dec =>
        SynSentQuietOutcome laws s row dec.fields.flags dec.fields.acknowledgment .replyRst)
        ⟨⟨ack, noRst, fun n _ => invalidAck n⟩, room⟩)
  have noAck := Bool.eq_false_iff.mpr ack
  by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
  · obtain ⟨v, mssRead⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
    by_cases zero : v = 0#u64
    · subst zero
      exact arrive_synSent_unsent_zeroMss_bare_taken H target state notSent quiet
        (sameDecoded ⟨noAck, noRst, syn, mssRead, room⟩)
    · exact arrive_synSent_unsent_crossing_taken H target state notSent quiet
        (sameDecoded ⟨noAck, noRst, syn, v, mssRead, zero⟩)
  · exact TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
      (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
        SynSentQuietOutcome laws s row dec.fields.flags dec.fields.acknowledgment .dropSilent)
        ⟨.inl (Bool.eq_false_iff.mpr syn), fun ackSet => absurd ackSet ack⟩)

private theorem arrive_synSent_unsent_quiet_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (notSent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR)) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  by_cases full : s.owed_len.val = ((owedLaw laws).view s.owed).length
  · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, admitted, find, selected, rfl⟩
    have sameDecoded : ∀ {P : fictionet_proto_tcp.segment.Decoded → Prop}, P decoded →
        ∀ {proto' dg' src' dst' net' bytes' decoded'},
        (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
        network_of src' dst' = ok (some net') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
        fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
        P decoded' := by
      intro P hp _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
      have sameDatagram : dg' = dg := by cases transport; rfl
      subst dg'
      rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
      rw [network] at network'; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
      rw [datagram] at datagram'; obtain rfl := TcpLayerArrive.ok_inj datagram'
      rw [decode] at decode'
      have sameDecode : decoded = decoded' := by cases TcpLayerArrive.ok_inj decode'; rfl
      subst decoded'
      exact hp
    have invalidAck (ack : U64) : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
      apply Bool.or_eq_true_iff.mpr
      by_cases below : ack.val ≤ row.send.iss.val
      · exact Or.inl (decide_eq_true below)
      · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
    by_cases rst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true
    · exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
        (TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
          (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws s row dec.fields.flags dec.fields.acknowledgment .dropSilent)
            ⟨.inr rst, fun _ ack _ => (invalidAck ack).trans rst.symm⟩))
    have noRst := Bool.eq_false_iff.mpr rst
    by_cases ack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · have owe := prepare (by rw [full]; exact H.toRel.clock_inv.owed_cap_pos)
      exact TcpLayerTopRowsInvPlusFolds.synSent_unsent_quiet_ack_arriveObl_plus H owe full
        addresses network datagram decode unicast syns admitted find selected state notSent quiet
        noRst ack
    have noAck := Bool.eq_false_iff.mpr ack
    by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨v, mssRead⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
      by_cases zero : v = 0#u64
      · subst zero
        obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
        obtain ⟨sg, segRead, _, _, flags, _⟩ :=
          TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
        have ctrl := synSent_unsent_zeroMss_controlOnly (proto := proto) H selected state notSent
          addresses network datagram decode segRead find
          (by rw [flags]; exact noAck) (by rw [flags]; exact noRst) (by rw [flags]; exact syn) mssRead
        exact (arrive_synSent_zeroMss_bare_full_reset_of_controlOnly H prepare addresses network
          datagram decode unicast syns admitted find selected state quiet noAck noRst syn mssRead
          full ctrl)
      · exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
          (arrive_synSent_unsent_crossing_taken H target state notSent quiet
            (sameDecoded ⟨noAck, noRst, syn, v, mssRead, zero⟩))
    · exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
        (TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
          (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws s row dec.fields.flags dec.fields.acknowledgment .dropSilent)
            ⟨.inl (Bool.eq_false_iff.mpr syn), fun ackSet => absurd ackSet ack⟩))
  · have room := lt_of_le_of_ne H.toRel.clock_inv.owed_len_le full
    exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
      (arrive_synSent_unsent_quiet_taken_of_room H room addresses network datagram decode
        syns admitted find selected state notSent quiet)

/-! ## Section 6: Due-timer unsent `SYN-SENT` and top-level `connected_synSent_plus` -/

private theorem synSent_unsent_idle_far {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (nb : NotBeforeInv mem laws s cs l)
    (atRow : SlotSome mem s slot row)
    (state : row.state = .SynSent) (empty : row.send.una = row.send.max) :
    row.user_timeout_at = seq.FAR ∧ row.timers.idle = seq.FAR := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows atRow four
  have incMem : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? last
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMem
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have noProc := TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
    trace.events_ok noPeer
  have probes : row.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed (proj (entries inc.log)) :=
    (matched.alive_sync four).1
  rw [TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_noProc_zero inc.agreed noProc] at probes
  have hut : row.user_timeout_at = seq.FAR := by
    by_contra timeout
    rcases (nb.user_timeout_valid slot row atRow timeout).2.2 with sends | unanswered
    · rw [empty] at sends; exact (Nat.lt_irrefl _) sends
    · omega
  obtain ⟨idle, _, off, on, -⟩ := nb.idle_deadlines_exact slot row atRow
  have hka : row.keep_alive_at.val = seq.FAR.val := by
    cases status : row.idle
    · rw [(off status).1]
    · rw [(on status).1]; simp [keepAliveDeadline, state]
  refine ⟨hut, UScalar.eq_of_val_eq ?_⟩
  rw [idle, hka, hut, Nat.min_self]

private theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

private theorem synSent_unsent_after_quiet_native_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    {extra : conn.Conn Bf Rn → Prop}
    (rel : TcpTopRel mem laws config key s0 l h)
    (reads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs')
    (rows : RowsInv mem laws config key s0 cs l)
    (nb : NotBeforeInv mem laws s0 cs l) (due : DueInv mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row)
    (state : row.state = .SynSent) (unsent : row.send.max = row.send.iss)
    (wakeDue : row.timers.wake.val ≤ s0.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (fields : ∀ {current : conn.Conn Bf Rn},
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock = ok current →
      current.state = .SynSent ∧ current.now = s0.clock ∧
      current.send = row.send ∧ current.ends = row.ends ∧
      extra current ∧
      ¬ (current.timers.retransmit.val ≤ s0.clock.val ∧
        current.timers.retransmit.val < seq.FAR.val) ∧
      ¬ (current.timers.ack.val ≤ s0.clock.val ∧ current.timers.ack.val < seq.FAR.val) ∧
      ¬ (current.timers.persist.val ≤ s0.clock.val ∧ current.timers.persist.val < seq.FAR.val))
    (tick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after))
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s0 l h slot row s0.clock
      closed after)
    (rows' : RowsInv mem laws config key after cs' (l ++ events))
    (nb' : NotBeforeInv mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s0.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynSent ∧ current.now = s0.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        extra current ∧
        ¬ (current.timers.wake.val ≤ s0.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows nb due selected
  obtain ⟨row1, back, _, _, run, read, tick', direct⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock inv selected
      (Or.inl wakeDue)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (tick.symm.trans tick'))
  obtain ⟨state', now', send', ends', extra', noRto, noAck, noPersist⟩ := fields run
  have keepsRow : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
    rw [state, state']; rfl
  obtain ⟨answer, installed⟩ := direct keepsRow
  have keptOpen : closed = false := by rw [answer, state']; rfl
  obtain ⟨_, _, _, _, frame, _, current, occupied, _, _⟩ := out
  have eq : current = row1 := by
    obtain ⟨_, observed⟩ := laws.rows.2.1 s0.rows slot row back read row1
    obtain ⟨_, _, _, readCurrent⟩ := occupied
    rw [installed] at readCurrent
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) slot =
      ok (some current) at readCurrent
    rw [observed slot, ite_eq_left rfl] at readCurrent
    exact (Option.some.inj (ok_inj readCurrent)).symm
  subst current
  have four : HasFourTuple row.state := by rw [state]; trivial
  have noFlight : row1.send.una = row1.send.max := by
    rw [send', unsent]
    exact (inv.syn_una_iss_sync four).1 (Or.inl state)
  have idle := (synSent_unsent_idle_far reads' rows' nb' occupied state' noFlight).2
  obtain ⟨tw, far⟩ :=
    nb'.time_wait_only slot row1 occupied (by rw [state']; exact conn.State.noConfusion)
  have quiet := TcpLayerTopHandshakeSynSentDue.synSent_stay_not_due_of_timers
    (nb'.timers_wake_eq slot row1 occupied)
    (far_or_gt_of_not_due noRto)
    (far_or_gt_of_not_due noAck)
    tw
    (far_or_gt_of_not_due noPersist)
    (Or.inl idle)
  exact ⟨keptOpen, frame.clock, row1, occupied, state', now', send', ends', extra',
    quiet, far⟩

private theorem synSent_deferred_retry_waiting_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l now ro ao i row)
    (state : row.state = .SynSent)
    (empty : row.send.max = row.send.una)
    (defDue : TcpLayerTopTimersTickRtoOk.TickDeferredDue row now)
    (notR2 : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    row1.state = .SynSent ∧ row1.now = now ∧ row1.send = row.send ∧ row1.ends = row.ends ∧
    True ∧
    ¬ (row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val) ∧
    ¬ (row1.timers.ack.val ≤ now.val ∧ row1.timers.ack.val < seq.FAR.val) ∧
    ¬ (row1.timers.persist.val ≤ now.val ∧ row1.timers.persist.val < seq.FAR.val) := by
  obtain ⟨noTw, wake, idle, retransmit, _, unheld⟩ := defDue
  obtain ⟨four, idleRow, rtoRow, _, ackAt, persistAt, _, kept, ordinary,
    ackStep, persistStep, _, settled⟩ :=
    TcpLayerTopTimersTickRtoShape.tick_unheld_retransmit_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      inv noTw wake idle retransmit unheld run
  obtain ⟨f1, _, f3, _, _, _, _, _, _, f10, _, _, _, f14, _, _, _, _, f19, f20, f21⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields kept
  have cfg := (inv.slot_wf.connected four).config_valid
  have bounded := (inv.slot_wf.connected four).estimate_bounded
  have floor := (inv.slot_wf.connected four).rto_min
  have cap := (inv.slot_wf.connected four).rto_max
  have cwnd := (inv.slot_wf.connected four).congestion_wf
  have notR2Idle : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit idleRow now :=
    fun hit => notR2 ((TcpLayerTopTimersTickRtoShape.rtoR2Hit_idleKept kept).mp hit)
  obtain ⟨rSt, rSend, _, _, _, _, _, _, _, _, _, _, _, rRto, _, rArm⟩ :=
    TcpLayerTopTimersTickRtoShape.retransmit_waiting_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      idleRow rtoRow now (by rw [f10]; exact empty) notR2Idle
      (by rw [f19]; exact cwnd.1) (by rw [f21]; exact inv.rtt_min_floor.2)
      (by rw [f21]; exact cfg) (by rw [f20]; exact bounded)
      (by rw [f20]; exact floor) (by rw [f20]; exact cap) ordinary
  have rMore : rtoRow.now = idleRow.now ∧ rtoRow.ends = idleRow.ends := by
    obtain ⟨out, expected, _, branch⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      idleRow now (by rw [f10, empty]) (by rw [f10, empty, Nat.sub_self]; decide)
      (by rw [f19]; exact cwnd.1) (by rw [f21]; exact inv.rtt_min_floor.2)
      (by rw [f21]; exact cfg) (by rw [f20]; exact bounded)
      (by rw [f20]; exact floor) (by rw [f20]; exact cap)
    obtain rfl := ok_inj (expected.symm.trans ordinary)
    have wait := (branch notR2Idle).resolve_right (fun wire => wire.1 (by rw [f10]; exact empty))
    dsimp only at wait
    split at wait <;>
      (obtain ⟨_, _, _, _, _, _, _, _, _, shape⟩ := wait
       rcases shape with ⟨_, hshape⟩ | ⟨_, _, _, _, _, _, _, _, hshape⟩ <;>
         (rw [hshape]; refine ⟨by dsimp only; split <;> rfl,
           by dsimp only [conn.Conn.ends]; split <;> rfl⟩))
  have state' : rtoRow.state = .SynSent := rSt.trans (f1.trans state)
  have nowIdle : idleRow.now = now := f14
  have rttEq : idleRow.rtt = row.rtt := f20
  have rtoPos : 1000 ≤ rtoRow.rtt.rto.val := by rw [rRto, rttEq]; omega
  rw [settled]
  refine ⟨state', rMore.1.trans nowIdle, rSend.trans f10, rMore.2.trans f3,
    trivial, ?_, ?_, ?_⟩
  · show ¬ (rtoRow.timers.retransmit.val ≤ now.val ∧ rtoRow.timers.retransmit.val < seq.FAR.val)
    rw [rArm]; omega
  · show ¬ (ackAt.val ≤ now.val ∧ ackAt.val < seq.FAR.val)
    split at ackStep
    · rw [ackStep.2]; exact fun reached => (Nat.lt_irrefl _) reached.2
    · rename_i notDue; rw [ackStep.2]; exact notDue
  · show ¬ (persistAt.val ≤ now.val ∧ persistAt.val < seq.FAR.val)
    split at persistStep
    · rw [persistStep]; exact fun impossible => (Nat.lt_irrefl _) impossible.2
    · rename_i notCond
      rw [persistStep]
      exact fun reached => notCond ⟨reached, Or.inr (Or.inr (Or.inl state'))⟩

private theorem arrive_synSent_unsent_due_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem s slot row) (hss : row.state = .SynSent)
    (notSent : row.send.max.val ≤ row.send.iss.val)
    (hwake : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨hwake_le, hwake_lt⟩ := hwake
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, _, addrRead, netRead,
    dataRead, synsRead, ceRead, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hss]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := TcpLayerStepClock.step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  have four_s : HasFourTuple row.state := by rw [hss]; trivial
  obtain ⟨maxIss, unaIss, _, unaMax⟩ := unsent_synSent_send_eqs rows hslot hss notSent
  obtain ⟨_, last_s, _, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot four_s
  have fresh_s := (rowsPlus.reads hslot last_s).syn_sent hss
  obtain ⟨_, sameRowsS, _, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv laws (TcpLayerStepClock.stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : TcpLayerStepClock.stepped s now = { s with clock := effNow s now } := by
    unfold TcpLayerStepClock.stepped effNow; split <;> rfl
  have heq0_stepped : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s0
      (TcpLayerStepClock.stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
    TcpLayerTopHandshakeSynSentDuePlus.rowsInvPlus_of_rowsEquiv heq0_stepped
      ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (TcpLayerStepClock.stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have s0Inv := TcpLayerTopTimersTickSlot.slotInv_of_invs s0Rel.clock_inv s0Rel.host_queue
    s0Rows s0NB s0Due hslot_s0
  have wakeS0 : row.timers.wake.val ≤ s0.clock.val ∧ row.timers.wake.val < seq.FAR.val :=
    ⟨by rw [hs0_clk_eq, heff_clk]; exact hwake_le, hwake_lt⟩
  obtain ⟨_, _, closed, after, _, _, htick_ex, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock s0Inv hslot_s0
      (Or.inl wakeS0)
  have hutFar : row.user_timeout_at = seq.FAR :=
    (synSent_unsent_idle_far steppedReads s0Rows s0NB hslot_s0 hss unaMax).1
  have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
    ⟨fun hh => by rw [hutFar] at hh; exact (Nat.lt_irrefl _) hh.2,
      fun ⟨_, _, _, _, _, hlt, _⟩ => by rw [unaMax] at hlt; exact (Nat.lt_irrefl _) hlt⟩
  have noTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock :=
    fun tw => conn.State.noConfusion (hss.symm.trans tw.1)
  by_cases retry : row.timers.retransmit.val ≤ s0.clock.val ∧
      row.timers.retransmit.val < seq.FAR.val
  · -- Deferred RTO expiry (`TickDeferredDue`).
    have defDue : TcpLayerTopTimersTickRtoOk.TickDeferredDue row s0.clock :=
      ⟨noTw, wakeS0, noIdle, retry, by rw [unaMax]; exact Nat.lt_irrefl _, fresh_s.hold_clear⟩
    obtain ⟨out, recPlus, r2Inst, marker⟩ :=
      unheld s0 after cs (l ++ clockEvents) h slot row closed s0Rel steppedReads s0RowsPlus s0NB
        s0Due hslot_s0 defDue htick_ex
    obtain ⟨tickEvents, relAfter, atTick, _, cs', readsAfter, rowsPlusAfter, nbAfter, dueAfter,
      _, onTimeTick⟩ := recPlus
    let events : List (CallsEv Msg) := clockEvents ++ tickEvents
    have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
      rw [← clockTimeS] at atClock
      rw [hs0_clk_eq] at atTick
      intro e he t ht
      rcases List.mem_append.mp he with h1 | h2
      · exact atClock e h1 t ht
      · exact atTick e h2 t ht
    have hOT : OnTime (tcpHostForm config.receive_bytes key) l events
        (effNow s now).val (effNow s now).val := by
      rw [← clockTimeS] at onTimeClock
      rw [hs0_clk_eq] at onTimeTick
      intro hrec
      simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
    have hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h := by
      simpa only [events, List.append_assoc] using
        (⟨relAfter.kept, relAfter.clock_inv, relAfter.host_queue,
          ⟨cs', readsAfter, rowsPlusAfter, nbAfter, dueAfter⟩,
          relAfter.no_wire_close, relAfter.no_rtt_cleared, relAfter.open_first⟩ :
          TcpTopInvPlus mem laws config key after ((l ++ clockEvents) ++ tickEvents) h)
    have hRel_after : TcpTopRel mem laws config key after (l ++ events) h := hPlus_after.toRel
    by_cases hit : TcpLayerTopTimersTickRtoShape.RtoR2Hit row s0.clock
    · cases r2Inst hit with
      | closed currentSlot stateCl =>
        obtain ⟨_, _, _, _, hframe, _⟩ := out
        have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
        have htick_true : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (true, after) := by
          rw [← hs0_clk_eq]; exact htick_ex
        exact TcpLayerTopRowsInvPlusArriveSynSent.finish_synSent_due_closed_plus rel prepare
          haddr hnet hbytes hdec hsg hsy ceRead hign hign_sg hunicast
          (fun noRst => synSent_unsent_deferred_controlOnly (proto := proto) H hslot hss notSent
            marker haddr hnet hbytes hdec hsg hfind noRst) (by rw [hss]; trivial)
          (by rw [heff_val]; exact Nat.le_max_left _ _) hs0_clk_eq hs0_owed hs0_owed_len s0Rows
          hfind_s0 hslot_s0 htick_true hframe currentSlot stateCl hafter_clk heff_clk hPlus_after
          hAt hOT hpublic
      | listen _ _ _ _ _ _ passive _ =>
        rw [fresh_s.active] at passive; cases passive
      | timeWait currentSlot stateTw _ _ _ _ _ _ _ =>
        exfalso
        obtain ⟨_, _, _, _, _, _, r0, slot0, _, stateCases⟩ := out
        obtain rfl := slot_row_eq slot0 currentSlot
        rcases stateCases with heq | hcl | ⟨hsr, _⟩
        · rw [stateTw, hss] at heq; cases heq
        · rw [stateTw] at hcl; cases hcl
        · rw [hss] at hsr; cases hsr
    · obtain ⟨hclF, hafter_clk0, current, hslot_after, hss1, hnowEq0, hsendEq, hendsEq, _,
          hnotWake0, htwFar1⟩ :=
        synSent_unsent_after_quiet_native_tick (extra := fun _ => True)
          s0Rel readsAfter s0Rows s0NB s0Due hslot_s0 hss maxIss wakeS0
          (fun run => synSent_deferred_retry_waiting_fields s0Inv hss unaMax.symm defDue hit run)
          htick_ex out rowsPlusAfter.1 nbAfter
      subst hclF
      obtain ⟨_, _, _, _, hframe, _⟩ := out
      have hafter_clk : after.clock = effNow s now := hafter_clk0.trans hs0_clk_eq
      have hnowEq : current.now = effNow s now := hnowEq0.trans hs0_clk_eq
      have htick_false : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (false, after) := by
        rw [← hs0_clk_eq]; exact htick_ex
      have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := by
        simpa only [events, List.append_assoc] using rowsPlusAfter.1
      have hfour1 : HasFourTuple current.state := by rw [hss1]; trivial
      have hfind_after := TcpLayerTopHandshakeSynSentDue.find_for_after_same_ends hRows_after
        hslot_s0 four_s hslot_after hfour1 hendsEq hfind_s0
      have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
      have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
      have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
          current.timers.wake.val < seq.FAR.val) :=
        fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
      have hnotFar : ¬ (effNow s now = seq.FAR ∧ current.incarnation.tw_at_far = true) :=
        fun hf => by rw [htwFar1] at hf; cases hf.2
      have hclkAfter :
          (tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now) =
          (effNow s now).val := by
        unfold Rfc.clock
        rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
      have hnotWakeAfter :
          ¬ (current.timers.wake.val ≤
              (tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now) ∧
            current.timers.wake < seq.FAR) := by
        rw [hclkAfter]
        exact fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
      have hnotSent1 : current.send.max.val ≤ current.send.iss.val := by
        rw [hsendEq]; exact notSent
      have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
      by_cases rst : ((sg.flags &&& arrive.RST) != 0#u8) = true
      · have rstDec : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true := by
          rw [← hsg_fl]; exact rst
        let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
        have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
          ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
            hsy, hign, hfind_after, hslot_after, rfl⟩
        have invalidAck1 (ack : U64) :
            ((ack <= current.send.iss) || (ack > current.send.max)) = true := by
          apply Bool.or_eq_true_iff.mpr
          by_cases below : ack.val ≤ current.send.iss.val
          · exact Or.inl (decide_eq_true below)
          · exact Or.inr (decide_eq_true (show current.send.max.val < ack.val by omega))
        have htaken : TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key
            after (l ++ events) h (effNow s now) (.Upward (.Transport proto dg)) := by
          refine TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus hPlus_after
            htarg_after hss1 (Or.inr (Or.inr rfl)) hnotWakeAfter ?_
          intro _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
          have sameDatagram : dg' = dg := by cases transport; rfl
          subst dg'
          rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
          rw [hnet] at network'; obtain rfl := Option.some.inj (ok_inj network')
          rw [hbytes] at datagram'; obtain rfl := ok_inj datagram'
          rw [hdec] at decode'
          have sameDecode : decoded = decoded' := by cases ok_inj decode'; rfl
          subst decoded'
          exact ⟨.inr rstDec, fun _ ack _ => (invalidAck1 ack).trans rstDec.symm⟩
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic htaken
      · have noRst := Bool.eq_false_iff.mpr rst
        by_cases hpos_s : 0 < s.owed_len.val
        · have hobl := arrive_synSent_unsent_quiet_plus (proto := proto) hPlus_after
            (prepareAfter hPlus_after)
            haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1
            hnotSent1 hnotWakeAfter
          have hctrl := synSent_unsent_deferred_controlOnly (proto := proto) H hslot hss notSent
            marker haddr hnet hbytes hdec hsg hfind noRst
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hpos_s prepare hctrl hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic hobl
        · have hroom_after : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
            rw [hlenEq]; have := hRel_after.clock_inv.owed_cap_pos; omega
          have htaken := arrive_synSent_unsent_quiet_taken_of_room (proto := proto) hPlus_after
            hroom_after haddr hnet hbytes hdec hsy hign hfind_after hslot_after hss1 hnotSent1
            hnotWakeAfter
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic htaken
  · -- Calm tick (`¬ retry`): stays `.SynSent` with `[]` tick events.
    have hcalm : TcpLayerTopTimersTickCalm.TickCalm
        { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock :=
      ⟨noTw, fun _ => ⟨noIdle.1, noIdle.2, retry⟩⟩
    obtain ⟨out, kept, rowsPlusAfter, nbAfter, dueAfter⟩ :=
      TcpLayerTopRowsInvPlusPrepare.tick_row_out_calm_plus s0Rel steppedReads s0RowsPlus s0NB
        s0Due rfl hslot_s0 (Or.inl wakeS0) hcalm htick_ex
    have calmFields : ∀ {cur : conn.Conn Bf Rn},
        output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock = ok cur →
        cur.state = .SynSent ∧ cur.now = s0.clock ∧
        cur.send = row.send ∧ cur.ends = row.ends ∧
        (cur.settings = row.settings ∧ cur.send_cold = row.send_cold) ∧
        ¬ (cur.timers.retransmit.val ≤ s0.clock.val ∧
          cur.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (cur.timers.ack.val ≤ s0.clock.val ∧ cur.timers.ack.val < seq.FAR.val) ∧
        ¬ (cur.timers.persist.val ≤ s0.clock.val ∧ cur.timers.persist.val < seq.FAR.val) := by
      intro cur runCur
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
        TcpLayerTopTimersTickCloseRow.tick_premises s0Inv four_s
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        have := s0Inv.row_now_le
        split <;> [rfl; exact UScalar.eq_of_val_eq (by omega)]
      have hspecT := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
      dsimp only at hspecT; rw [hnowB] at hspecT
      obtain ⟨row', htickT, _, _, hwakeS⟩ := hspecT
      obtain rfl := ok_inj (runCur.symm.trans htickT)
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS ⟨wakeS0, noTw⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) noIdle
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI'))
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) hI'
      have idleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      have f1 := idleFields.state
      have f3 := idleFields.ends
      have f10 := idleFields.send
      have f14 := idleFields.now
      have f15 := idleFields.timers_retransmit
      have idleKeep : rowI.settings = row.settings ∧ rowI.send_cold = row.send_cold := by
        rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
        · exact ⟨rfl, rfl⟩
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl⟩
      obtain ⟨row2, hstep, _, at', pt', _, hack_s, hpers_s, _, htail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact retry
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right hnoRtoI] at hstep
        exact hstep
      subst row2
      have stI : rowI.state = .SynSent := f1.trans hss
      have nowI : rowI.now = s0.clock := f14
      rw [htail]
      refine ⟨stI, nowI, f10, f3, idleKeep, hnoRtoI, ?_, ?_⟩
      · show ¬ (at'.val ≤ s0.clock.val ∧ at'.val < seq.FAR.val)
        split at hack_s
        · rw [hack_s.2]; exact fun reached => (Nat.lt_irrefl _) reached.2
        · rename_i notDue; rw [hack_s.2]; exact notDue
      · show ¬ (pt'.val ≤ s0.clock.val ∧ pt'.val < seq.FAR.val)
        split at hpers_s
        · rw [hpers_s]; exact fun impossible => (Nat.lt_irrefl _) impossible.2
        · rename_i notCond
          rw [hpers_s]
          exact fun reached => notCond ⟨reached, Or.inr (Or.inr (Or.inl stI))⟩
    obtain ⟨hclF, hafter_clk0, current, hslot_after, hss1, hnowEq0, hsendEq, hendsEq,
        ⟨hsetEq, hscEq⟩, hnotWake0, htwFar1⟩ :=
      synSent_unsent_after_quiet_native_tick
        (extra := fun cur => cur.settings = row.settings ∧ cur.send_cold = row.send_cold)
        (events := []) s0Rel
        (by simpa only [List.append_nil] using steppedReads)
        s0Rows s0NB s0Due hslot_s0 hss maxIss wakeS0 calmFields htick_ex out
        (by simpa only [List.append_nil] using rowsPlusAfter.1)
        (by simpa only [List.append_nil] using nbAfter)
    subst hclF
    obtain ⟨_, _, _, _, hframe, _⟩ := out
    have hafter_clk : after.clock = effNow s now := hafter_clk0.trans hs0_clk_eq
    have hnowEq : current.now = effNow s now := hnowEq0.trans hs0_clk_eq
    have htick_false : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (false, after) := by
      rw [← hs0_clk_eq]; exact htick_ex
    have hPlus_after : TcpTopInvPlus mem laws config key after (l ++ clockEvents) h :=
      ⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs, steppedReads, rowsPlusAfter, nbAfter, dueAfter⟩,
        kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
    have hRel_after : TcpTopRel mem laws config key after (l ++ clockEvents) h := hPlus_after.toRel
    have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val clockEvents := by
      rw [← clockTimeS] at atClock; exact atClock
    have hOT : OnTime (tcpHostForm config.receive_bytes key) l clockEvents
        (effNow s now).val (effNow s now).val := by
      rw [← clockTimeS] at onTimeClock; exact onTimeClock
    have hfour1 : HasFourTuple current.state := by rw [hss1]; trivial
    have hfind_after := TcpLayerTopHandshakeSynSentDue.find_for_after_same_ends rowsPlusAfter.1
      hslot_s0 four_s hslot_after hfour1 hendsEq hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) :=
      fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
    have hnotFar : ¬ (effNow s now = seq.FAR ∧ current.incarnation.tw_at_far = true) :=
      fun hf => by rw [htwFar1] at hf; cases hf.2
    have hclkAfter :
        (tcpHostForm config.receive_bytes key).clock (l ++ clockEvents) (effNow s now) =
        (effNow s now).val := by
      unfold Rfc.clock
      rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
    have hnotWakeAfter :
        ¬ (current.timers.wake.val ≤
            (tcpHostForm config.receive_bytes key).clock (l ++ clockEvents) (effNow s now) ∧
          current.timers.wake < seq.FAR) := by
      rw [hclkAfter]
      exact fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
    have hnotSent1 : current.send.max.val ≤ current.send.iss.val := by
      rw [hsendEq]; exact notSent
    have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
    by_cases hpos_s : 0 < s.owed_len.val
    · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
      have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
          hsy, hign, hfind_after, hslot_after, rfl⟩
      have sameDecoded : ∀ {P : fictionet_proto_tcp.segment.Decoded → Prop}, P decoded →
          ∀ {proto' dg' src' dst' net' bytes' decoded'},
          (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
          network_of src' dst' = ok (some net') →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
          fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
          P decoded' := by
        intro P hp _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
        have sameDatagram : dg' = dg := by cases transport; rfl
        subst dg'
        rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
        rw [hnet] at network'; obtain rfl := Option.some.inj (ok_inj network')
        rw [hbytes] at datagram'; obtain rfl := ok_inj datagram'
        rw [hdec] at decode'
        have sameDecode : decoded = decoded' := by cases ok_inj decode'; rfl
        subst decoded'
        exact hp
      have invalidAck1 (ack : U64) :
          ((ack <= current.send.iss) || (ack > current.send.max)) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases below : ack.val ≤ current.send.iss.val
        · exact Or.inl (decide_eq_true below)
        · exact Or.inr (decide_eq_true (show current.send.max.val < ack.val by omega))
      by_cases rst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true
      · have htaken := TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus
          hPlus_after htarg_after hss1 (Or.inr (Or.inr rfl)) hnotWakeAfter
          (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws after current dec.fields.flags dec.fields.acknowledgment
              .dropSilent)
            ⟨.inr rst, fun _ ack _ => (invalidAck1 ack).trans rst.symm⟩)
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic htaken
      have noRst := Bool.eq_false_iff.mpr rst
      by_cases ack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
      · have hobl := arrive_synSent_unsent_quiet_plus (proto := proto) hPlus_after
          (prepareAfter hPlus_after)
          haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1
          hnotSent1 hnotWakeAfter
        have hctrl := TcpLayerTopHandshakeSynSentCompose.synSent_unsent_ack_controlOnly
          (proto := proto) rel hslot hss notSent haddr hnet hbytes hdec hsg hfind
          (by rw [hsg_fl]; exact noRst) (by rw [hsg_fl]; exact ack)
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hpos_s prepare hctrl hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic hobl
      have noAck := Bool.eq_false_iff.mpr ack
      by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
      · obtain ⟨v, mssRow⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
        obtain ⟨vCur, mssCur⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          current decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
        have vEq : vCur = v := by
          have valR := TcpLayerTier1.send_mss_for_val _ _ _ _ row decoded.options.mss _ v mssRow
          have valC := TcpLayerTier1.send_mss_for_val _ _ _ _ current decoded.options.mss _ vCur mssCur
          have endsC : current.incarnation.ends = row.incarnation.ends := hendsEq
          have scC : current.incarnation.send_cold = row.incarnation.send_cold := hscEq
          have offerC : TcpLayerUser.connSynTimestampOffer current =
              TcpLayerUser.connSynTimestampOffer row := by
            unfold TcpLayerUser.connSynTimestampOffer conn.Conn.offer_timestamps
            rw [hscEq, hsetEq]
          exact UScalar.eq_of_val_eq (by rw [valC, valR, endsC, scC, offerC])
        rw [vEq] at mssCur
        by_cases zero : v = 0#u64
        · subst zero
          have hobl := arrive_synSent_unsent_quiet_plus (proto := proto) hPlus_after
            (prepareAfter hPlus_after)
            haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1
            hnotSent1 hnotWakeAfter
          have hctrl := synSent_unsent_zeroMss_controlOnly (proto := proto) H hslot hss notSent
            haddr hnet hbytes hdec hsg hfind
            (by rw [hsg_fl]; exact noAck) (by rw [hsg_fl]; exact noRst) (by rw [hsg_fl]; exact syn)
            mssRow
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hpos_s prepare hctrl hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic hobl
        · have htaken := arrive_synSent_unsent_crossing_taken hPlus_after htarg_after
            hss1 hnotSent1 hnotWakeAfter (sameDecoded ⟨noAck, noRst, syn, v, mssCur, zero⟩)
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic htaken
      · have htaken := TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus
          hPlus_after htarg_after hss1 (Or.inr (Or.inr rfl)) hnotWakeAfter
          (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws after current dec.fields.flags dec.fields.acknowledgment
              .dropSilent)
            ⟨.inl (Bool.eq_false_iff.mpr syn), fun ackSet => absurd ackSet ack⟩)
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic htaken
    · have hroom_after : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
        rw [hlenEq]; have := hRel_after.clock_inv.owed_cap_pos; omega
      have htaken := arrive_synSent_unsent_quiet_taken_of_room (proto := proto) hPlus_after
        hroom_after haddr hnet hbytes hdec hsy hign hfind_after hslot_after hss1 hnotSent1
        hnotWakeAfter
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
        heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
        hPlus_after hAt hOT hpublic htaken

/-- **Full unsent `SYN-SENT` arrival dispatcher (`send.max ≤ send.iss`) over
`TcpTopInvPlus`,** covering both due-timer and quiet unsent `SYN-SENT` rows. -/
theorem arrive_synSent_unsent_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      TcpLayerTopTimersTickRtoOk.TickDeferredDue) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns admitted find selected state notSent
  by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR
  · exact arrive_synSent_unsent_due_plus H prepare prepareAfter unheld addresses network
      datagram decode unicast syns admitted find selected state notSent due
  · exact arrive_synSent_unsent_quiet_plus H prepare addresses network datagram decode
      unicast syns admitted find selected state notSent due

/-- **`SynSentRemainder` over the carried relation,** with the unsent slice discharged by
`arrive_synSent_unsent_plus`. -/
theorem synSentRemainder_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (text : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk) :
    SynSentRemainder mem laws config key s l h now :=
  TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus H prepare
    (fun proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
        syns admitted find selected state notSent =>
      (arrive_synSent_unsent_plus H prepare prepareAfter unheld proto dg src dst net bytes decoded
        sy slot row addresses network datagram decode unicast syns admitted find selected state
        notSent).toArriveObl)
    { tickInputs := tickInputs
      prepareAfter := prepareAfter
      processOwedPos := fun proto dg src dst net bytes decoded sy slot current _ Ha clock
          addresses network datagram decode unicast syns admitted find selected state _ sent quiet
          process =>
        TcpLayerTopHandshakeSynSentProcess.process_after_tick prepareAfter pathRoom
          crossingRowOk_of_records TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
          react text proto dg src dst net bytes decoded sy slot current Ha clock addresses
          network datagram decode unicast syns admitted find selected state sent quiet process
      processTakenEmptyQueue := fun proto dg src dst net bytes decoded sy slot current empty Ha
          clock addresses network datagram decode unicast syns admitted find selected state
          currentNow sent quiet process =>
        TcpLayerTopHandshakeSynSentCompose.takenEmpty_of_process pathRoom crossingRowOk_of_records
          TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react text proto dg src dst
          net bytes decoded sy slot current empty Ha clock addresses network datagram decode
          unicast syns admitted find selected state currentNow sent quiet process }
    (fun _ _ _ _ _ _ _ _ _ _ addresses network datagram decode unicast syns admitted find selected
        state sent quiet process =>
      TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process H prepare pathRoom
        crossingRowOk_of_records TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
        react text addresses network datagram decode unicast syns admitted find selected state sent
        quiet process)

/-- **The connected SYN-SENT arrival over the carried relation**
(`ConnectedHandshakeArrival ... .SynSent` unfolded), with both sent and unsent `SYN-SENT`
slices discharged unconditionally. -/
theorem connected_synSent_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (text : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H)
  have prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now) :=
    fun {after _} hPlus hpos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        (effNow s now) hPlus.toRel hpos (prepareTotal (effNow s now) hPlus)
  have stampsOff (slot : Usize) (row : conn.Conn Bf Rn)
      (selected : SlotSome mem s slot row) (state : row.state = .SynSent) :
      row.agreed.stamps = .Off := by
    obtain ⟨_, _, rows, _, _⟩ := H.witness
    have four : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨_, last, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows.rows selected four
    exact ((rows.reads selected last).syn_sent state).stamps_off
  exact connected_synSent_of_remainder_stamps H.toRel prepare
    (synSentRemainder_plus H prepare prepareAfter unheld tickInputs pathRoom react text)
    (fun slot row selected state _ => stampsOff slot row selected state)

end TcpLayerTopHandshakeSynSentPlusJoin

#print axioms TcpLayerTopHandshakeSynSentPlusJoin.crossingRowOk_of_records
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.arrive_synSent_unsent_plus
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.synSentRemainder_plus
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus


