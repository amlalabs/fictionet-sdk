import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has

/-! # Phase 3 (close): non-reopen `TIME-WAIT` arrival (`arrive_phase3_timeWait`)

Proves `ArriveObl mem laws config key s l h now b` for any Phase 3 arrival on a
live `TimeWait` row (`isTimeWaitDue = false`, `user_timeout_at` not due) with
`reopenTwScope row seg = false`:
0. `TwPre2GHyp`: facts projected from the active row and its trace.
1. `TwLiveStep` + `take_general_tw_spec`: executes `Tcp.take_with_ce` →
   `Tcp.take_general` → `tick_row_for_take` → `arrive_row_with` (`tick`,
   `arrive_open_with`) → `tx_tos` / `reports_owed`.
2. `TwStayRel`, `TwResetRel`, and `tw_branch_classify`: reduces `arrive_open_with`
   to `arrive_open_general_with` (`arrive_open_with_reduce_spec`) and runs it
   (`arrive_open_general_with_sync_spec`): RST first, then the silent drop of a
   segment missing its TSopt, then PAWS and acceptability (with the zero-window
   allowance), then SYN, no-ACK and ACK with CE applied inside the arrival.
   Constructs the exact `Rx` decision, proves `RecvOk` + `AgreedOk`, and classifies
   every non-reopen `TimeWait` branch into either unified Stay or unified Reset.
3. `finish_tw_stay`: single unified `ArriveObl` finisher for all 9 non-reset
   branches (PAWS RST/non-RST, out-of-window RST/non-RST + `time_wait_again`,
   in-window non-exact RST challenge, in-window SYN challenge, in-window no-ACK,
   in-window ACK `.Drop`, in-window ACK `.Go` + CWR + dup-FIN `enter_time_wait`
   + post-CE `ece_owed`).
4. `finish_tw_reset`: single unified `ArriveObl` finisher for exact-seq `<RST>`
   (2-event burst `[.host (.conn nmId xTag), .queueReport nmId now1.val .aborted]`).
5. `arrive_phase3_timeWait`: top-level assembly.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveTwClassifyFacts`: classifier facts and RFC helpers for a TIME-WAIT arrival
- `TcpLayerTopCloseArriveTwClassifyLiveStep`: TwLiveStep and Tcp.take_general on a non-reopen TIME-WAIT row
- `TcpLayerTopCloseArriveTwClassifyRel`: the stay and reset post-state structures and the branch environment
- `TcpLayerTopCloseArriveTwClassifyRej`: the rejected-segment branch
- `TcpLayerTopCloseArriveTwClassifyRst`: the RST branch
- `TcpLayerTopCloseArriveTwClassifyAckTs`: the ACK branch on Timestamps and the Timestamps of a non-processed segment
- `TcpLayerTopCloseArriveTwClassifyMiss`: the out-of-window branch
- `TcpLayerTopCloseArriveTwClassifyPaws`: the PAWS verdict and the CE reduction
- `TcpLayerTopCloseArriveTwClassifyClassify`: the stay and ACK branches and tw_branch_classify (one module: they share the private eceOn_snoc_received)
-/

/-! # TcpLayerTopCloseArriveTwClassify: classifier facts and RFC helpers for a TIME-WAIT arrival -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv TcpLayerTopAssembly


open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec

open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken

open TcpLayerTopCloseArriveCommon


open TcpLayerTopCloseArriveTwRfc

open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

/-! ## Section 0: Classifier facts and RFC helpers -/

/-- The row and trace facts needed by the TIME-WAIT classifier. -/
structure TwPre2GHyp {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (seg : arrive.Seg) (segSpec : TcpProtoSpec.Segment) : Prop where
  sentAcks_bounded : SentAcksBounded inc.agreed inc.proto
    (UInt32.ofNat row.recv.next.val) (row.recv.edge.val - row.recv.next.val)
  crossing_settled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true
  edge_shift_bound : row.recv.edge.val - row.recv.next.val < 65536 * 2 ^ row.agreed.receive_shift.val
  paws_enabled : inc.agreed.pawsEnabled = true
  ts_isSome : row.agreed.stamps = .On → (tsState inc.agreed inc.proto).isSome = true
  ecn_req : ecnRequired inc.proto = true → row.agreed.ecn = .On

theorem twAnchor_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (htw : timeWait a p = true) (htw' : timeWait a (p ++ [.received x]) = true) :
    twAnchor a (p ++ [.received x]) =
      if restartsTimeWait a p x then x.t else twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [htw, htw']

theorem peerSyns_snoc_tw_settled {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true) :
    peerSyns (p ++ [.received x]) = peerSyns p ∧
    isHandshakeSyn p x = false := by
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have h1_find : (rxs (p ++ [.received x])).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
    rw [hrxs, List.find?_append]
    cases (rxs p).find? _ with
    | some _ => rfl
    | none =>
      rcases hnsyn with hns | hnp
      · have hinit : x.seg.isInitialSyn = false := by
          unfold Segment.isInitialSyn; unfold Segment.isSyn at hns; simp [hns]
        simp [hinit]
      · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
        simp [hbf]
  have hncsa_of_no_cr : crossingSyns p = false → crossingSynAck p x = false := by
    intro hcr
    apply crossingSynAck_false_of_tests
    unfold crossingSynAckTests
    cases hf1 : (txs p).find? (·.seg.isInitialSyn) with
    | none => rfl
    | some _ =>
      cases hf2 : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
      | none => rfl
      | some _ =>
        exfalso
        have h1 := List.mem_of_find?_eq_some hf1
        have h2 := (List.find?_eq_some_iff_append.mp hf1).1
        have h3 := List.mem_of_find?_eq_some hf2
        have h4 := (List.find?_eq_some_iff_append.mp hf2).1
        have htr : crossingSyns p = true := by
          unfold crossingSyns ourSyns
          simp only [Bool.and_eq_true, List.any_eq_true]
          exact ⟨⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, h1, rfl⟩,
            by unfold Segment.isInitialSyn at h2; exact (Bool.and_eq_true _ _ |>.mp h2).1⟩, h2⟩,
            ⟨_, h3, Bool.and_eq_true _ _ |>.mp h4⟩⟩
        rw [hcr] at htr; cases htr
  by_cases hcr : crossingSyns p = true
  · have hco := hsettled hcr
    unfold crossingOptionsSettled at hco
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hco
    rcases hco with hcas | ⟨_, hsa_any⟩
    · have hncsa : crossingSynAck p x = false := by
        apply crossingSynAck_false_of_tests
        unfold crossingSynAckTests
        cases (txs p).find? (·.seg.isInitialSyn) <;>
          cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
          simp [hcas]
      refine ⟨peerSyns_snoc_tw hnsyn hncsa, ?_⟩
      unfold isHandshakeSyn
      rcases hnsyn with hns | hnp
      · have hi : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; unfold Segment.isSyn at hns; simp [hns]
        have hs : x.seg.isSynAck = false := by unfold Segment.isSynAck; unfold Segment.isSyn at hns; simp [hns]
        simp [hi, hs]
      · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
        simp [hbf, hncsa]
    · have hinit_any : (peerSyns p).any (·.isInitialSyn) = true := by
        unfold crossingSyns at hcr
        have hrx_any := (Bool.and_eq_true _ _ |>.mp hcr).2
        unfold peerSyns
        cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
        | none =>
          obtain ⟨r0, hr0, hpr0⟩ := List.any_eq_true.mp hrx_any
          exact absurd (List.find?_eq_none.mp hf r0 hr0) (by simp [hpr0])
        | some r0 =>
          have hpr0 := (List.find?_eq_some_iff_append.mp hf).1
          simp [(Bool.and_eq_true _ _ |>.mp hpr0).1]
      have hfindSome_some : ((withPrefix p).findSome? fun pe =>
          match pe.2 with
          | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
          | _ => none).isSome = true := by
        unfold peerSyns at hsa_any
        cases hfs : (withPrefix p).findSome? (fun pe =>
            match pe.2 with
            | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
            | _ => none) with
        | some _ => rfl
        | none =>
          exfalso
          dsimp only at hsa_any
          have hfs' : (withPrefix p).findSome? (fun pe =>
              match pe.2 with
              | Event.received r => if (r.seg.isSynAck && (r.d.action == RxAction.process || crossingSynAck pe.1 r)) = true then some r.seg else none
              | _ => none) = none := hfs
          change ((List.filterMap id
              [Option.map (fun x => x.seg)
                  (List.find? (fun r => r.seg.isInitialSyn && r.d.action == RxAction.process) (rxs p)),
               List.findSome? (fun pe =>
                  match pe.2 with
                  | Event.received r => if (r.seg.isSynAck && (r.d.action == RxAction.process || crossingSynAck pe.1 r)) = true then some r.seg else none
                  | _ => none) (withPrefix p)]).any (fun x => x.isSynAck)) = true at hsa_any
          rw [hfs'] at hsa_any
          cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
          | none => rw [hf] at hsa_any; simp at hsa_any
          | some r0 =>
            rw [hf] at hsa_any
            have hpr0 := (List.find?_eq_some_iff_append.mp hf).1
            have hi0 : r0.seg.isInitialSyn = true := (Bool.and_eq_true _ _ |>.mp hpr0).1
            have ha0 : r0.seg.header.flags.ack = false := by
              unfold Segment.isInitialSyn at hi0
              have := (Bool.and_eq_true _ _ |>.mp hi0).2; simpa using this
            simp [Segment.isSynAck, ha0] at hsa_any
      refine ⟨?_, ?_⟩
      · unfold peerSyns
        rw [h1_find, withPrefix_snoc_local, List.findSome?_append]
        cases hfs : (withPrefix p).findSome? (fun pe =>
            match pe.2 with
            | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
            | _ => none) with
        | none => rw [hfs] at hfindSome_some; cases hfindSome_some
        | some s0 => rfl
      · unfold isHandshakeSyn; simp [hinit_any, hsa_any]
  · have hcrf : crossingSyns p = false := Bool.eq_false_iff.mpr hcr
    have hncsa := hncsa_of_no_cr hcrf
    refine ⟨peerSyns_snoc_tw hnsyn hncsa, ?_⟩
    unfold isHandshakeSyn
    rcases hnsyn with hns | hnp
    · have hi : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; unfold Segment.isSyn at hns; simp [hns]
      have hs : x.seg.isSynAck = false := by unfold Segment.isSynAck; unfold Segment.isSyn at hns; simp [hns]
      simp [hi, hs]
    · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
      simp [hbf, hncsa]

theorem agreedOk_snoc_tw_settled {v : IpVersion} {rShift : Nat} {p : List Event}
    {x : Rx} {a : Agreed}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true)
    (hAg : AgreedOk v rShift p a) :
    AgreedOk v rShift (p ++ [.received x]) a := by
  have hps := peerSyn_snoc_tw (p := p) hnsyn
  have hpss := (peerSyns_snoc_tw_settled hnsyn hsettled).1
  have hos := ourSyns_snoc_received_tw p x
  have hcs := crossingSyns_snoc_tw (p := p) hnsyn
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  unfold AgreedOk at hAg ⊢
  rw [hps, hhs, hpss, hos, hcs, hws]
  refine ⟨hAg.1, fun hseen => ?_⟩
  obtain ⟨hws_ag, hts_ag⟩ := hAg.2 hseen
  by_cases hcr : crossingSyns p = true
  · have hco0 := hsettled hcr
    have hco' : crossingOptionsSettled (p ++ [.received x]) = true := by
      unfold crossingOptionsSettled at hco0 ⊢
      rw [hos, hpss]
      simp only [Bool.or_eq_true] at hco0 ⊢
      rcases hco0 with hcas0 | hboth
      · left
        exact TcpProtoSpec.Progress.crossingAckSeen_mono_snoc p _ hcas0
      · exact Or.inr hboth
    simp only [hcr, hco0, hco', ↓reduceIte] at hws_ag hts_ag ⊢
    exact ⟨hws_ag, hts_ag⟩
  · have hcrf : crossingSyns p = false := Bool.eq_false_iff.mpr hcr
    simp only [hcrf, Bool.false_eq_true, ↓reduceIte] at hws_ag hts_ag ⊢
    exact ⟨hws_ag, hts_ag⟩

theorem ecnMayMark_snoc_tw_settled {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true) :
    ecnMayMark (p ++ [.received x]) = ecnMayMark p := by
  unfold ecnMayMark
  rw [show txs (p ++ [.received x]) = txs p by unfold txs; rw [List.filterMap_append]; simp [Event.tx?],
    (peerSyns_snoc_tw_settled hnsyn hsettled).1]

theorem optionChoice_head_map {α : Type} (l : List α) :
    OptionChoice l l.head? := by
  cases l with
  | nil => trivial
  | cons _ _ => exact List.mem_cons_self ..

theorem flags_bit_of_val (f : U8) (flag : U8) (k : Nat) (hk : flag.val = 2 ^ k) :
    ((f &&& flag) != 0#u8) = f.val.testBit k := by
  have h1 := TcpLayerHas.has_eq f flag
  have h2 := TcpLayerHas.has_bit f flag k hk
  rw [h1] at h2
  exact Result.ok_injective h2

theorem seg_flags_eq {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    (hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val) :
    segSpec.header.flags.fin = ((seg.flags &&& arrive.FIN) != 0#u8) ∧
    segSpec.header.flags.syn = ((seg.flags &&& arrive.SYN) != 0#u8) ∧
    segSpec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8) ∧
    segSpec.header.flags.ack = ((seg.flags &&& arrive.ACK) != 0#u8) ∧
    segSpec.header.flags.cwr = ((seg.flags &&& arrive.CWR) != 0#u8) := by
  rw [hfl]
  exact ⟨(flags_bit_of_val seg.flags arrive.FIN 0 (by rewrite [arrive.FIN_eq]; decide)).symm,
    (flags_bit_of_val seg.flags arrive.SYN 1 (by rewrite [arrive.SYN_eq]; decide)).symm,
    (flags_bit_of_val seg.flags arrive.RST 2 (by rewrite [arrive.RST_eq]; decide)).symm,
    (flags_bit_of_val seg.flags arrive.ACK 4 (by rewrite [arrive.ACK_eq]; decide)).symm,
    (flags_bit_of_val seg.flags arrive.CWR 7 (by rewrite [arrive.CWR_eq]; decide)).symm⟩

theorem tsValues_head_eq {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hstmp : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) :
    (segSpec.tsValues.map (·.1)).head? =
      seg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
  have hts : segSpec.tsValues = segSpec.options.filterMap TcpSegmentRfc.tsOf := rfl
  rw [hts, List.head?_map, ← hrep.ts, hstmp]
  cases decoded.options.timestamps with
  | none => rfl
  | some ts0 => rfl

theorem seg_text_le_65535 {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    (hrec : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hdata : segSpec.data = tcpOcts (bytes.val.drop (4 * decoded.fields.data_offset.val)))
    (htxt : seg.text.val = segSpec.data.length) :
    seg.text.val ≤ 65535 := by
  have hlen_le : (tcpOcts bytes.val).length ≤ maxSegmentLen (netSwap (TcpSegmentRfc.netOf net)) :=
    hrec.2.1
  have hmax : maxSegmentLen (netSwap (TcpSegmentRfc.netOf net)) ≤ 65535 := by
    cases net <;> simp [TcpSegmentRfc.netOf, netSwap, maxSegmentLen]
  have hd_le : segSpec.data.length ≤ (tcpOcts bytes.val).length := by
    rw [hdata]; simp [tcpOcts, List.length_drop]
  omega

theorem lift_seq_eq_base_iff {base pos : U64} {s : U32}
    (hB : 4294967296 ≤ base.val) (hlim : base.val < 2 ^ 62)
    (hlift : seq.lift_seq base s = ok pos) :
    pos = base ↔ UInt32.ofNat s.val = UInt32.ofNat base.val := by
  obtain ⟨p0, hp0, hp0v⟩ := ok_of_spec (lift_seq_spec base s hlim)
  rw [hlift] at hp0; obtain rfl := Result.ok_injective hp0
  have hs_lt : s.val < 4294967296 := s.hBounds
  constructor
  · intro heq
    have hv : TcpLayerAcceptable.lifted base.val s.val = base.val := by rw [← hp0v, heq]
    have hmod := (TcpLayerAcceptable.at_next base.val s.val hB hs_lt).mp hv
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (by simpa using hs_lt), UInt32.toNat_ofNat']
    exact hmod
  · intro heq
    have hmod : s.val = base.val % 4294967296 := by
      have h1 := congrArg UInt32.toNat heq
      rw [UInt32.toNat_ofNat_of_lt' (by simpa using hs_lt), UInt32.toNat_ofNat'] at h1
      exact h1
    exact UScalar.eq_of_val_eq (hp0v.trans ((TcpLayerAcceptable.at_next base.val s.val hB hs_lt).mpr hmod))

theorem lift_seq_eq_next1 {base pos : U64} {s : U32}
    (hB : 4294967296 ≤ base.val) (hlim : base.val < 2 ^ 62)
    (hlift : seq.lift_seq base s = ok pos) (h1 : pos.val = base.val + 1) :
    UInt32.ofNat s.val = UInt32.ofNat base.val + 1 := by
  obtain ⟨p0, hp0, hp0v⟩ := ok_of_spec (lift_seq_spec base s hlim)
  rw [hlift] at hp0; obtain rfl := Result.ok_injective hp0
  have hs_lt : s.val < 4294967296 := s.hBounds
  rw [hp0v] at h1
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at h1
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat_of_lt' (by simpa using hs_lt), UInt32.toNat_add, UInt32.toNat_ofNat']
  simp only [UInt32.toNat_one, Nat.reducePow]
  split at h1 <;> omega

/-- A FIN segment starting at RCV.NXT or RCV.NXT + 1 never ends at RCV.NXT - 1. -/
theorem fin_ne_prev_of_seq {sg : Segment} {r : UInt32}
    (hseq : sg.header.seq = r ∨ sg.header.seq = r + 1)
    (hfin : sg.header.flags.fin = true) (hsyn : sg.header.flags.syn = false)
    (hlen : sg.data.length ≤ 65535) (heq : finSeqOf sg = r - 1) : False := by
  have hl : sg.segLen = sg.data.length + 1 := by
    unfold Segment.segLen; simp [hsyn, hfin]
  have hf : finSeqOf sg = sg.header.seq + UInt32.ofNat sg.data.length := by
    unfold finSeqOf; rw [hl]; simp
  rw [hf] at heq
  have hd : (UInt32.ofNat sg.data.length).toNat = sg.data.length :=
    UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)
  have hr : r.toNat < 4294967296 := r.toNat_lt
  rcases hseq with h | h <;> rw [h] at heq <;> have h2 := congrArg UInt32.toNat heq <;>
    simp only [UInt32.toNat_add, UInt32.toNat_sub, hd, UInt32.toNat_one, Nat.reducePow] at h2 <;>
    omega

theorem upsertReport_aborted (prs : List (Nat × Report)) (nm : Nat) :
    upsertReport prs nm .aborted = prs ++ [(nm, .aborted)] := by
  unfold upsertReport
  have hgo : ∀ xs : List (Nat × Report), upsertReport.go nm .aborted xs = (false, xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rcases x with ⟨n, r'⟩
      have hsame : sameReportSlot r' .aborted = false := by cases r' <;> rfl
      simp [upsertReport.go, hsame, ih]
  rw [hgo]; rfl

private theorem coldMaskSound_of_mono {B E : Type} {c1 c2 : conn.Conn B E}
    (hs1 : ColdMaskSound c1)
    (hcm : c2.cold_mask = c1.cold_mask)
    (htx : coldTx c2 = true → coldTx c1 = true)
    (hrx : coldRx c2 = true → coldRx c1 = true) :
    ColdMaskSound c2 :=
  ⟨fun h => by rw [hcm]; exact hs1.1 (htx h),
   fun h => by rw [hcm]; exact hs1.2 (hrx h)⟩

theorem coldMaskSound_of_fields_eq {B E : Type} {c1 c2 : conn.Conn B E}
    (hs1 : ColdMaskSound c1)
    (hcm : c2.cold_mask = c1.cold_mask)
    (htos : c2.tos = c1.tos) (hhop : c2.hop_limit = c1.hop_limit)
    (he_en : c2.ecn.enabled = c1.ecn.enabled) (hag_e : c2.agreed.ecn = c1.agreed.ecn)
    (he_th : c2.ecn.timer_hold = true → c1.ecn.timer_hold = true)
    (he_ec : c2.ecn.ece_owed = true → c1.ecn.ece_owed = true)
    (he_cw : c2.ecn.cwr_owed = c1.ecn.cwr_owed)
    (hsu : c2.send_cold.urgent_active = c1.send_cold.urgent_active)
    (her : c2.early.len = c1.early.len)
    (hcc : c2.settings.algorithm = c1.settings.algorithm)
    (hsck : c2.sacked.len = c1.sacked.len)
    (hftw : c2.reopen.from_tw = c1.reopen.from_tw)
    (hr1 : c2.retrans.r1_advised = c1.retrans.r1_advised)
    (hru : c2.recv_cold.urgent_signaled = c1.recv_cold.urgent_signaled)
    (hag_s : c2.agreed.stamps = c1.agreed.stamps)
    (hple : c2.send_cold.prev_loss_end = c1.send_cold.prev_loss_end)
    (hrec : c2.congestion.recovery = c1.congestion.recovery)
    (hst : c2.state = c1.state) (hwin : c2.send.window = c1.send.window) :
    ColdMaskSound c2 := by
  apply coldMaskSound_of_mono hs1 hcm
  · intro h
    unfold coldTx at h ⊢
    rw [htos, hhop, he_en, hag_e, hag_s, he_cw, hsu, hple, hrec, hst, hwin, her, hcc] at h
    revert h he_th he_ec
    cases c2.ecn.timer_hold <;> cases c2.ecn.ece_owed <;> cases c1.ecn.timer_hold <;>
      cases c1.ecn.ece_owed <;> simp
  · intro h
    unfold coldRx at h ⊢
    rw [hsu, hple, hrec, hsck, hftw, hr1, hag_e, hcc, hru] at h
    revert h he_th
    cases c2.ecn.timer_hold <;> cases c1.ecn.timer_hold <;> simp

end TcpLayerTopCloseArriveTwClassify
