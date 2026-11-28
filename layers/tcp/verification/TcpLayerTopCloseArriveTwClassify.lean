import TcpLayerTopCloseArriveTwSpec
import TcpLayerTopCloseArriveTwRfc
import TcpLayerTopDataGeneralEnvTraceSyn
import TcpProtoSpec.Progress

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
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

private theorem twAnchor_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (htw : timeWait a p = true) (htw' : timeWait a (p ++ [.received x]) = true) :
    twAnchor a (p ++ [.received x]) =
      if restartsTimeWait a p x then x.t else twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [htw, htw']

private theorem eceOn_snoc_received (p : List Event) (x : Rx) :
    eceOn (p ++ [.received x]) =
      if x.d.ceHonored then true
      else if x.seg.header.flags.cwr && x.d.action == .process then false
      else eceOn p := by
  unfold eceOn
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  rw [hrxs, List.foldl_append, List.foldl_cons, List.foldl_nil]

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

private theorem agreedOk_snoc_tw_settled {v : IpVersion} {rShift : Nat} {p : List Event}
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

private theorem optionChoice_head_map {α : Type} (l : List α) :
    OptionChoice l l.head? := by
  cases l with
  | nil => trivial
  | cons _ _ => exact List.mem_cons_self ..

private theorem flags_bit_of_val (f : U8) (flag : U8) (k : Nat) (hk : flag.val = 2 ^ k) :
    ((f &&& flag) != 0#u8) = f.val.testBit k := by
  have h1 := arrive_has_spec f flag
  have h2 := TcpLayerArrive.has_bit f flag k hk
  rw [h1] at h2
  exact Result.ok_injective h2

private theorem seg_flags_eq {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    (hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val) :
    segSpec.header.flags.fin = ((seg.flags &&& arrive.FIN) != 0#u8) ∧
    segSpec.header.flags.syn = ((seg.flags &&& arrive.SYN) != 0#u8) ∧
    segSpec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8) ∧
    segSpec.header.flags.ack = ((seg.flags &&& arrive.ACK) != 0#u8) ∧
    segSpec.header.flags.cwr = ((seg.flags &&& arrive.CWR) != 0#u8) := by
  rw [hfl]
  exact ⟨(flags_bit_of_val seg.flags arrive.FIN 0 (by unfold arrive.FIN; decide)).symm,
    (flags_bit_of_val seg.flags arrive.SYN 1 (by unfold arrive.SYN; decide)).symm,
    (flags_bit_of_val seg.flags arrive.RST 2 (by unfold arrive.RST; decide)).symm,
    (flags_bit_of_val seg.flags arrive.ACK 4 (by unfold arrive.ACK; decide)).symm,
    (flags_bit_of_val seg.flags arrive.CWR 7 (by unfold arrive.CWR; decide)).symm⟩

private theorem tsValues_head_eq {decoded : fictionet_proto_tcp.segment.Decoded}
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

private theorem lift_seq_eq_base_iff {base pos : U64} {s : U32}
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

private theorem lift_seq_eq_next1 {base pos : U64} {s : U32}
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
private theorem fin_ne_prev_of_seq {sg : Segment} {r : UInt32}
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

private theorem coldMaskSound_of_fields_eq {B E : Type} {c1 c2 : conn.Conn B E}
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

/-! ## Section 1: `TwLiveStep` and `Tcp.take_general` execution for non-reopen `TIME-WAIT` -/

/-- Strengthened preservation across `tick` + `heard` on a live `TimeWait` row. -/
structure TwLiveStep {B E : Type} (r0 r1 : conn.Conn B E) (now1 : U64) : Prop where
  pres : TwPreserved r0 r1 now1
  owes_mono : r0.owes = true → r1.owes = true
  ack_owed_mono : r0.ack_owed = true → r1.ack_owed = true
  retx_eq_or_far : r1.timers.retransmit = r0.timers.retransmit ∨ r1.timers.retransmit = seq.FAR
  ack_eq_or_owed : r1.timers.ack = r0.timers.ack ∨
    (r1.timers.ack = seq.FAR ∧ r1.ack_owed = true ∧ r1.owes = true)
  persist_eq_or_far : r1.timers.persist = r0.timers.persist ∨ r1.timers.persist = seq.FAR
  idle_eq_or_far :
    (r1.timers.idle = r0.timers.idle ∧ r1.keep_alive_at = r0.keep_alive_at ∧
     r1.user_timeout_at = r0.user_timeout_at ∧ r1.keep_alive_owed = r0.keep_alive_owed) ∨
    (r1.timers.idle = seq.FAR ∧ r1.keep_alive_at = seq.FAR ∧
     r1.user_timeout_at = seq.FAR ∧ r1.keep_alive_owed = conn.KeepAlive.No)
  wake_eq : r1.timers.wake.val =
    min r1.timers.retransmit.val
      (min r1.timers.ack.val
        (min r1.timers.time_wait.val
          (min r1.timers.persist.val r1.timers.idle.val)))
  timer_hold_imp : (r0.ecn.timer_hold = true → r0.timers.retransmit ≠ seq.FAR) →
    (r1.ecn.timer_hold = true → r1.timers.retransmit ≠ seq.FAR)
  timer_hold_mono : r1.ecn.timer_hold = true → r0.ecn.timer_hold = true
  cold_def_eq : (r1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (r0.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_sound : ColdMaskSound r0 → ColdMaskSound r1
  times_le : r0.keep_alive_from.val ≤ r0.now.val →
    r0.outstanding_since.val ≤ r0.now.val →
    r0.last_heard.val ≤ r0.now.val →
    r0.now.val ≤ now1.val →
    r1.keep_alive_from.val ≤ now1.val ∧
    r1.outstanding_since.val ≤ now1.val ∧
    r1.last_heard.val ≤ now1.val
  probes_le : r1.probes_unanswered.val ≤ r0.probes_unanswered.val
  /-- The tick before the arrival writes none of the keep-alive bookkeeping, the
  zero-window probe answer or the last ACK window. -/
  same : r1.probes_unanswered = r0.probes_unanswered ∧ r1.last_heard = r0.last_heard ∧
    r1.keep_alive_from = r0.keep_alive_from ∧ r1.keep_alive_owed = r0.keep_alive_owed ∧
    r1.probe_answered = r0.probe_answered ∧ r1.has_rx_ack_window = r0.has_rx_ack_window ∧
    r1.last_rx_ack_window = r0.last_rx_ack_window

private theorem TwLiveStep.trans {B E : Type} {r0 r1 r2 : conn.Conn B E} {now1 : U64}
    (h1 : TwLiveStep r0 r1 now1) (h2 : TwLiveStep r1 r2 now1) :
    TwLiveStep r0 r2 now1 :=
  { pres := h1.pres.trans h2.pres
    owes_mono := fun h => h2.owes_mono (h1.owes_mono h)
    ack_owed_mono := fun h => h2.ack_owed_mono (h1.ack_owed_mono h)
    retx_eq_or_far := h2.retx_eq_or_far.elim (fun h => h1.retx_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr
    ack_eq_or_owed := h2.ack_eq_or_owed.elim
      (fun h => h1.ack_eq_or_owed.imp (h.trans ·)
        (fun ⟨ha, ho, hw⟩ => ⟨h.trans ha, h2.ack_owed_mono ho, h2.owes_mono hw⟩)) Or.inr
    persist_eq_or_far := h2.persist_eq_or_far.elim (fun h => h1.persist_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr
    idle_eq_or_far := h2.idle_eq_or_far.elim
      (fun ⟨a, b, c, d⟩ => h1.idle_eq_or_far.imp
        (fun ⟨a0, b0, c0, d0⟩ => ⟨a.trans a0, b.trans b0, c.trans c0, d.trans d0⟩)
        (fun ⟨a0, b0, c0, d0⟩ => ⟨a.trans a0, b.trans b0, c.trans c0, d.trans d0⟩))
      Or.inr
    wake_eq := h2.wake_eq
    timer_hold_imp := fun h => h2.timer_hold_imp (h1.timer_hold_imp h)
    timer_hold_mono := fun h => h1.timer_hold_mono (h2.timer_hold_mono h)
    cold_def_eq := h2.cold_def_eq.trans h1.cold_def_eq
    cold_sound := fun h => h2.cold_sound (h1.cold_sound h)
    times_le := fun h1a h1b h1c hle => by
      obtain ⟨a, b, c⟩ := h1.times_le h1a h1b h1c hle
      exact h2.times_le (by rw [h1.pres.now]; exact a) (by rw [h1.pres.now]; exact b)
        (by rw [h1.pres.now]; exact c) (by rw [h1.pres.now])
    probes_le := Nat.le_trans h2.probes_le h1.probes_le
    same := ⟨h2.same.1.trans h1.same.1, h2.same.2.1.trans h1.same.2.1,
      h2.same.2.2.1.trans h1.same.2.2.1, h2.same.2.2.2.1.trans h1.same.2.2.2.1,
      h2.same.2.2.2.2.1.trans h1.same.2.2.2.2.1, h2.same.2.2.2.2.2.1.trans h1.same.2.2.2.2.2.1,
      h2.same.2.2.2.2.2.2.trans h1.same.2.2.2.2.2.2⟩ }

private theorem seq_reached_eq_tw (a now : U64) :
    seq.reached a now = ok (decide (a.val < seq.FAR.val ∧ a.val ≤ now.val)) := by
  unfold seq.reached
  by_cases h1 : a < seq.FAR <;> by_cases h2 : now ≥ a
  · have h1v : a.val < seq.FAR.val := h1; have h2v : a.val ≤ now.val := h2; simp [h1, h2, h1v, h2v]
  · have h2v : ¬ (a.val ≤ now.val) := h2; simp [h1, h2, h2v]
  · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]
  · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]

private theorem tick_timeWait_live_step {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now1 : U64)
    (htw : c.incarnation.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue c now1 = false)
    (hnot_idle : ¬ (c.incarnation.timers.idle.val < seq.FAR.val ∧ c.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : c.incarnation.timers.idle = c.incarnation.user_timeout_at)
    (farRto : c.incarnation.timers.retransmit = seq.FAR)
    (hka_far : c.incarnation.keep_alive_at = seq.FAR)
    (hwake0 : c.incarnation.timers.wake.val =
      min c.incarnation.timers.retransmit.val (min c.incarnation.timers.ack.val
        (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) :
    ∃ c1, output.Conn.tick iR iM eR eM { c with now := now1 } now1 = ok c1 ∧
      TwLiveStep c c1 now1 ∧
      c1.keep_alive_at = seq.FAR ∧
      c1.user_timeout_at = c.user_timeout_at ∧
      c1.timers.idle = c.incarnation.timers.idle ∧
      isTimeWaitDue c1 now1 = false ∧
      ¬ (c1.timers.idle.val < seq.FAR.val ∧ c1.timers.idle.val ≤ now1.val) := by
  unfold output.Conn.tick
  have hngt : ¬ (now1 > now1) := by intro h; have : now1.val < now1.val := h; omega
  simp only [hngt, ↓reduceIte, bind_ok]
  rw [time_wait_due_spec, bind_ok]
  have htw_f : isTimeWaitDue { c with now := now1 } now1 = false := hnot_tw
  simp only [htw_f, seq_reached_eq_tw, bind_ok]
  by_cases hwake : c.incarnation.timers.wake.val < seq.FAR.val ∧ c.incarnation.timers.wake.val ≤ now1.val
  · simp only [hwake, decide_true, ↓reduceIte, Bool.false_eq_true]
    have hnot_ut : ¬ (c.incarnation.user_timeout_at.val < seq.FAR.val ∧ c.incarnation.user_timeout_at.val ≤ now1.val) := by
      rwa [← hidle_ut]
    have hidle_due : alive.Conn.idle_due iR iM eR eM { c with owes := true, now := now1 } now1 =
        ok (false, { c with owes := true, now := now1 }) := by
      unfold alive.Conn.idle_due
      cases hpa : c.incarnation.probe_answered <;>
        simp [htw, seq.sub0, seq_reached_eq_tw, hnot_idle, hnot_ut, hka_far]
      all_goals rw [← htw, ← hka_far]
    rw [hidle_due, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, seq_reached_eq_tw, bind_ok]
    have hNotRto : ¬ (c.incarnation.timers.retransmit.val < seq.FAR.val ∧
        c.incarnation.timers.retransmit.val ≤ now1.val) := by
      rw [farRto]
      simp
    simp only [hNotRto, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    let s2 : conn.Conn B E := { c with owes := true, now := now1 }
    have htp2 : TwPreserved c s2 now1 :=
      ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl⟩
    set b4 := if decide (c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val) = true then true else c.incarnation.ack_owed
    set i1 := if decide (c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val) = true then seq.FAR else c.incarnation.timers.ack
    have hb4i1 : (if decide (c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val) = true then ok (true, seq.FAR)
        else ok (c.incarnation.ack_owed, c.incarnation.timers.ack)) = ok (b4, i1) := by
      by_cases h : c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val <;> simp [b4, i1, h]
    simp only [and_self, decide_true, ↓reduceIte, hb4i1, bind_ok, uncurry_apply_pair]
    have hunsent : ∃ u : U64, conn.Conn.unsent iR iM eR eM
        { s2 with incarnation.ack_owed := b4, incarnation.timers := { s2.incarnation.timers with ack := i1 } } = ok u := by
      unfold conn.Conn.unsent seq.sub0; simp [lift]
    obtain ⟨u, hu⟩ := hunsent
    rw [hu, bind_ok]
    rw [htw]
    simp only [bind_ok, uncurry_apply_pair]
    set i3 := if (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
      (((u = 0#u64) || (s2.incarnation.send.next != s2.incarnation.send.una)) || false)) = true then seq.FAR else s2.incarnation.timers.persist
    have hi3 : (if (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
        (((u = 0#u64) || (s2.incarnation.send.next != s2.incarnation.send.una)) || false)) = true then ok seq.FAR else ok s2.incarnation.timers.persist) = ok i3 := by
      by_cases h : (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
        (((u = 0#u64) || (s2.incarnation.send.next != s2.incarnation.send.una)) || false)) = true
      · simp only [i3, h, ↓reduceIte]
      · simp only [i3, h, Bool.false_eq_true, ↓reduceIte]
    rw [hi3, bind_ok]
    obtain ⟨w, hw, hwv⟩ := timers_settle_spec { s2.incarnation.timers with persist := i3, ack := i1 }
    rw [hw, bind_ok]
    refine ⟨_, rfl,
      { pres := ⟨rfl, htp2.now, htp2.reports, htp2.generation, htp2.bound, htp2.ends, htp2.send, htp2.recv,
          htp2.ts_recent, htp2.recv_cold, htp2.agreed, htp2.tos, htp2.hop_limit, htp2.nagle,
          htp2.retrans, htp2.user_timeout_ms, htp2.keep_alive_ms, htp2.cc, htp2.opened, htp2.reopen,
          htp2.time_wait, htp2.sacked, htp2.idle, htp2.ack_delay_ms, htp2.challenge, htp2.rtt,
          htp2.rtt_config, htp2.congestion, htp2.karn, htp2.send_cold, htp2.last_ack_sent,
          htp2.tx_base_sum, htp2.tx_max_len, htp2.reset, htp2.ecn_enabled, htp2.ecn_ece,
          htp2.ecn_cwr, htp2.ecn_red, htp2.has_rx_ack_window, htp2.last_rx_ack_window,
          htp2.probe_answered, (tickAck_inactive s2.incarnation.ack_owed s2.incarnation.timers.ack now1).trans htp2.ack_inactive,
          htp2.settings, htp2.send_buffer, htp2.recv_buffer, htp2.early, htp2.tw_at_far, htp2.probes_le, htp2.outstanding_since, htp2.probe_clear, htp2.last_send⟩
        owes_mono := fun _ => rfl
        ack_owed_mono := fun h => by
          show b4 = true; dsimp only [b4]; split <;> [rfl; exact h]
        retx_eq_or_far := Or.inl rfl
        ack_eq_or_owed := by
          dsimp only [i1, b4]
          split
          · exact Or.inr ⟨rfl, rfl, rfl⟩
          · exact Or.inl rfl
        persist_eq_or_far := by
          dsimp only [i3]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
        idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩
        wake_eq := hwv
        timer_hold_imp := id
        timer_hold_mono := id
        cold_def_eq := rfl
        cold_sound := fun h => coldMaskSound_of_fields_eq h rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htp2.state.symm rfl
        times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩
        probes_le := le_refl _
        same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
      hka_far, rfl, rfl, ?_, hnot_idle⟩
    change (decide (c.incarnation.timers.time_wait.val < seq.FAR.val) &&
          decide (c.incarnation.timers.time_wait.val ≤ now1.val) ||
        decide (now1 = seq.FAR) && c.incarnation.tw_at_far) = false
    simpa only [isTimeWaitDue, show c.state = .TimeWait from htw, Bool.true_and] using hnot_tw
  · simp only [hwake, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ c with now := now1 }, rfl,
      { pres := ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl⟩
        owes_mono := id
        ack_owed_mono := id
        retx_eq_or_far := Or.inl rfl
        ack_eq_or_owed := Or.inl rfl
        persist_eq_or_far := Or.inl rfl
        idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩
        wake_eq := hwake0
        timer_hold_imp := id
        timer_hold_mono := id
        cold_def_eq := rfl
        cold_sound := id
        times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩
        probes_le := le_refl _
        same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
      hka_far, rfl, rfl, hnot_tw, hnot_idle⟩

/-- `heard` on the ACK `Go` path of a live `TimeWait` row whose idle deadlines are FAR:
an `Idle.On` row is heard now (probes cleared, `last_heard` and `keep_alive_from` at `now1`)
and keeps its timers; an `Idle.Off` row is unchanged. -/
private theorem heard_tw_go {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now1 : U64)
    (htw : c.state = conn.State.TimeWait) (_huna_max : c.send.una = c.send.max)
    (hidle : c.timers.idle = seq.FAR)
    (hwake0 : c.timers.wake.val =
      min c.timers.retransmit.val (min c.timers.ack.val
        (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val)))) :
    ∃ c3, alive.Conn.heard iR iM eR eM c now1 = ok c3 ∧
      ((c.idle = conn.Idle.Off ∧ c3 = c) ∨ (c.idle = conn.Idle.On ∧
        c3 = { c with
          incarnation.keep_alive_owed := conn.KeepAlive.No
          incarnation.probes_unanswered := 0#u8
          incarnation.last_heard := now1
          incarnation.keep_alive_from := now1
          incarnation.keep_alive_at := seq.FAR
          incarnation.user_timeout_at := seq.FAR })) := by
  obtain ⟨c', h, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM c now1
  by_cases hid : c.idle = conn.Idle.On
  · obtain ⟨tm, hc', h1, h2, h3, h4, h5, h6⟩ := hon hid
    have hka_v : keepAliveVal ({ c with
        incarnation.keep_alive_owed := conn.KeepAlive.No, incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1, incarnation.keep_alive_from := now1 } : conn.Conn B E) = seq.FAR := by
      unfold keepAliveVal
      have hs : c.incarnation.state = .TimeWait := htw
      simp [hs, conn.Conn.state, conn.Conn.keep_alive_owed, conn.Conn.keep_alive_ms]
    have hut_v : userTimeoutVal ({ c with
        incarnation.keep_alive_owed := conn.KeepAlive.No, incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1, incarnation.keep_alive_from := now1 } : conn.Conn B E) = seq.FAR := by
      unfold userTimeoutVal
      have hs : c.incarnation.state = .TimeWait := htw
      simp [hs, conn.Conn.state, conn.Conn.user_timeout_ms]
    have hidl : tm.idle = c.timers.idle :=
      UScalar.eq_of_val_eq (by rw [h5, hka_v, hut_v, hidle, Nat.min_self])
    have hwk : tm.wake = c.timers.wake :=
      UScalar.eq_of_val_eq (by rw [h6, hwake0, hidl])
    have htm : tm = c.timers := by
      obtain ⟨r, p, t, a, i, w⟩ := tm
      simp only at h1 h2 h3 h4 hidl hwk
      subst h1 h2 h3 h4 hidl hwk
      rfl
    refine ⟨c', h, Or.inr ⟨hid, ?_⟩⟩
    rw [hc', hka_v, hut_v, htm]
  · have hid' : c.idle = conn.Idle.Off := by
      cases h' : c.idle
      · rfl
      · exact absurd h' hid
    exact ⟨c', h, Or.inl ⟨hid', hoff hid'⟩⟩

private theorem tick_row_for_take_timeWait_live_step {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (htw : row.incarnation.state = conn.State.TimeWait)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_idle : ¬ (row.incarnation.timers.idle.val < seq.FAR.val ∧ row.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : row.incarnation.timers.idle = row.user_timeout_at)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hwake0 : row.incarnation.timers.wake.val =
      min row.incarnation.timers.retransmit.val (min row.incarnation.timers.ack.val
        (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.incarnation.retrans.negative_advice_owed = true → s.advice_owed = true) :
    ∃ row1 rows1,
      Tcp.tick_row_for_take mem s at_ now1 = ok (false, { s with rows := rows1 }) ∧
      TwLiveStep row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows1 =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows1 at_ = ok (some row1) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows1 j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  obtain ⟨o, back, ho, hrm⟩ := laws.rows.1 s.rows at_
  rw [hrow] at ho; obtain rfl := Result.ok_injective ho
  have hupd := laws.rows.2.1 s.rows at_ row back hrm
  have htw_far_f := timeWaitFarGuard_false htw hnot_tw
  have hrow1 : ∃ row1,
      (do
        let b ← seq.reached row.incarnation.timers.wake now1
        if b then
          output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } now1
        else if (now1 = seq.FAR) && row.incarnation.tw_at_far then
          output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } now1
        else ok { row with now := now1 }) = ok row1 ∧
      TwLiveStep row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) := by
    rw [seq_reached_eq_tw, bind_ok]
    by_cases hw : row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now1.val
    · simp only [hw, decide_true, ↓reduceIte]
      exact tick_timeWait_live_step
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 htw hnot_tw hnot_idle hidle_ut farRto hka_far hwake0
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, htw_far_f]
      exact ⟨{ row with now := now1 }, rfl,
        { pres := ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl⟩
          owes_mono := id, ack_owed_mono := id, retx_eq_or_far := Or.inl rfl,
          ack_eq_or_owed := Or.inl rfl, persist_eq_or_far := Or.inl rfl,
          idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩, wake_eq := hwake0,
          timer_hold_imp := id, timer_hold_mono := id, cold_def_eq := rfl, cold_sound := id,
          times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩,
          probes_le := le_refl _, same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
        hka_far, rfl, rfl, hnot_tw, hnot_idle⟩
  obtain ⟨row1, hrun1, hst1, hka1, hut1, hid1, hntw1, hnidl1⟩ := hrow1
  obtain ⟨hcnt1, hrow_upd1⟩ := hupd row1
  refine ⟨row1, back (some row1), ?_, hst1, hka1, hut1, hid1, hntw1, hnidl1,
    hcnt1, by simpa using hrow_upd1 at_, fun j hj => by simpa [hj] using hrow_upd1 j⟩
  unfold Tcp.tick_row_for_take
  rw [hrm, bind_ok]
  simp only [htw, bind_ok, uncurry_apply_pair]
  have hrow_tw : ({ row with now := now1 } : conn.Conn Bf Rn) =
      { row with incarnation.state := conn.State.TimeWait, now := now1 } := by
    rw [← htw]
  have hi_res : (if now1 > row.now then ok now1 else ok row.now) = ok now1 := by
    by_cases hgt : now1 > row.now
    · simp [hgt]
    · have hle : now1.val ≤ row.now.val := by have : ¬ row.now.val < now1.val := hgt; omega
      simp only [hgt, ↓reduceIte]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  simp only [uncurry_apply_pair, hi_res, bind_ok]
  have hrep_eq : row1.reports.pending = row.reports.pending := by rw [hst1.pres.reports]
  have hadv_eq : row1.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed :=
    congrArg conn.RetransLimits.negative_advice_owed hst1.pres.retrans
  rw [hrow_tw] at hrun1
  have hState : row1.incarnation.state = .TimeWait := hst1.pres.state
  have heta : ({ row1 with incarnation.state := conn.State.TimeWait } : conn.Conn Bf Rn) = row1 := by
    rw [← hState]
  rw [seq_reached_eq_tw, bind_ok] at hrun1 ⊢
  by_cases hw : row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now1.val
  · simp only [hw, decide_true, ↓reduceIte] at hrun1 ⊢
    rw [hrun1, bind_ok, hState]; simp only [bind_ok, htw]
    cases hpend : row1.reports.pending <;> cases hadv : row1.incarnation.retrans.negative_advice_owed
    · simp [heta, hpend, hadv]
    · have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_adv]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      simp [heta, hpend, hadv, hs_owed]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_owed, hs_adv]
  · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, htw_far_f] at hrun1 ⊢
    rw [hrun1, bind_ok, hState]; simp only [bind_ok, htw]
    cases hpend : row1.reports.pending <;> cases hadv : row1.incarnation.retrans.negative_advice_owed
    · simp [heta, hpend, hadv]
    · have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_adv]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      simp [heta, hpend, hadv, hs_owed]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_owed, hs_adv]

private theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST = ok (c.tos &&& 252#u8) := by
  unfold conn.Conn.tx_tos
  cases c.agreed.ecn with
  | Off => simp [bind_ok]
  | On =>
    have hbit : (arrive.RST &&& (arrive.SYN ||| arrive.RST) != 0#u8) = true := by
      unfold arrive.SYN arrive.RST; decide
    simp [bind_ok, lift, hbit]

theorem take_general_tw_no_reopen_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (rows' : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hsame : SameRows mem rows' s.rows)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hign : syn_ignored seg.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (htw : row.state = conn.State.TimeWait)
    (hrfin : row.recv.fin = true)
    (hB : 4294967296 ≤ row.recv.next.val) (hrx_lim : row.recv.next.val < seq.LIMIT.val)
    (hW : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (huna_lim : row.send.una.val < seq.LIMIT.val) (hsh : row.agreed.send_shift.val ≤ 14)
    (htext : seg.text.val ≤ 65535)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hidle_eq : row.timers.idle = row.user_timeout_at)
    (hwake0 : row.timers.wake.val =
      min row.timers.retransmit.val (min row.timers.ack.val
        (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (route : reopenTwScope row seg = false ∨
      (reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false)) :
    ∃ row2 c' rows_final,
      TwLiveStep row row2 now1 ∧
      (reopenTwScope row seg = true → c' = row2) ∧
      arrive.Conn.arrive_open_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded seg bytes row.ends ce now1 = ok (arrive.Reply.None, c') ∧
      Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
        ok (.Row i,
          { s with
            clock := now1,
            rows := rows_final,
            reports_owed := if c'.reports.pending then true else s.reports_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c') ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  have hsc1 : Tcp.step_clock mem s1 now1 = ok (now1, s1) := by
    unfold Tcp.step_clock
    have hnot : ¬ (now1 > now1) := fun h => Nat.lt_irrefl _ h
    simp [s1, hnot]
  have hfind1 : Tcp.find_for mem s1 net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem (s2 := s) hsame net _ _ hfind
  have hrow1_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows i = ok (some row) := by
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' i = ok (some row)
    rw [hsame.2 i]; exact hrow
  have hnot_idl : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ now1.val) := by
    rw [hidle_eq]; exact hnot_ut
  obtain ⟨row1, rows1, htick, hst1, hka1, hut1, hid1, hntw1, hnidl1, hcnt1, hget1_i, hget1_ne⟩ :=
    tick_row_for_take_timeWait_live_step mem laws s1 i row now1 hrow1_get htw hnow hnot_tw
      hnot_idl hidle_eq farRto hka_far hwake0 hrep_sound hadv_sound
  obtain ⟨o1, back1, ho1, hrm1⟩ := laws.rows.1 rows1 i
  rw [hget1_i] at ho1; obtain rfl := Result.ok_injective ho1
  have farRto1 : row1.incarnation.timers.retransmit = seq.FAR :=
    hst1.retx_eq_or_far.elim (·.trans farRto) id
  have hrow1_step : ∃ row1b,
      (if decide (row1.timers.wake.val < seq.FAR.val ∧ row1.timers.wake.val ≤ now1.val) = true
       then output.Conn.tick
         mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
         mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
         { row1 with now := now1 } now1
       else ok { row1 with now := now1 }) = ok row1b ∧
      TwLiveStep row1 row1b now1 ∧
      isTimeWaitDue row1b now1 = false := by
    by_cases hw : row1.timers.wake.val < seq.FAR.val ∧ row1.timers.wake.val ≤ now1.val
    · simp only [hw, decide_true, ↓reduceIte]
      obtain ⟨r1b, hr1b, hst1b, -, -, -, hntw1b, -⟩ :=
        tick_timeWait_live_step
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 now1 hst1.pres.state hntw1 hnidl1 (by change row1.timers.idle = row1.user_timeout_at; rw [hid1, hut1]; exact hidle_eq) farRto1 hka1
          hst1.wake_eq
      exact ⟨r1b, hr1b, hst1b, hntw1b⟩
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ row1 with now := now1 }, rfl,
        { pres := ⟨hst1.pres.state, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl⟩
          owes_mono := id, ack_owed_mono := id, retx_eq_or_far := Or.inl rfl,
          ack_eq_or_owed := Or.inl rfl, persist_eq_or_far := Or.inl rfl,
          idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩, wake_eq := hst1.wake_eq,
          timer_hold_imp := id, timer_hold_mono := id, cold_def_eq := rfl, cold_sound := id,
          times_le := fun ha hb hc _ => by rw [hst1.pres.now] at ha hb hc; exact ⟨ha, hb, hc⟩,
          probes_le := le_refl _, same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
        hntw1⟩
  obtain ⟨row1b, hrun1b, hst1b, hntw1b⟩ := hrow1_step
  have hst02 : TwLiveStep row row1b now1 := hst1.trans hst1b
  have htw_far_f : ((now1 = seq.FAR) && row1b.incarnation.tw_at_far) = false := by
    unfold isTimeWaitDue at hntw1b
    rw [hst1b.pres.state] at hntw1b
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hntw1b
    cases h1 : decide (now1 = seq.FAR) <;> cases h2 : row1b.incarnation.tw_at_far
    · rfl
    · rfl
    · rfl
    · simp only [decide_eq_true_eq] at h1
      rcases hntw1b.2 with hf | hf
      · simp [h1] at hf
      · change row1b.incarnation.tw_at_far = false at hf
        rw [h2] at hf; cases hf
  obtain ⟨c', haow, quiet⟩ : ∃ c', arrive.Conn.arrive_open_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1b decoded seg bytes row.ends ce now1 = ok (arrive.Reply.None, c') ∧
      (reopenTwScope row seg = true → c' = row1b) := by
    rcases route with ineligible | ⟨eligible, stale⟩
    · have hno_reop2 : reopenTwScope row1b seg = false :=
        (hst02.pres.reopen_scope_eq htw seg).trans ineligible
      have hp3 : row1b.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true :=
        Or.inl (by rw [hst02.pres.state]; intro h; cases h)
      have hns : row1b.state ≠ conn.State.SynReceived := by rw [hst02.pres.state]; intro h; cases h
      have hred := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1b decoded seg bytes row.ends ce now1 hno_reop2 hp3 hns
      dsimp only at hred
      have hB2 : 4294967296 ≤ row1b.recv.next.val := by rw [hst02.pres.recv]; exact hB
      have hrx2 : row1b.recv.next.val < seq.LIMIT.val := by rw [hst02.pres.recv]; exact hrx_lim
      have hW2 : row1b.recv.edge.val - row1b.recv.next.val ≤ 1073741824 := by rw [hst02.pres.recv]; exact hW
      have hack_all : ∀ (sk : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (skl : U8),
          ∃ step c2, arrive.Conn.arrive_ack_with
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              row1b seg sk skl = ok (step, c2) ∧
            step ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
            (∀ r, step ≠ arrive.Step.Reset r) ∧
            (step = arrive.Step.Go →
              c2.recv.next.val < seq.LIMIT.val ∧
              ∀ c5 : conn.Conn Bf Rn,
                c5.state = c2.state → c5.recv = c2.recv → c5.send = c2.send →
                c5.agreed = c2.agreed → c5.now = c2.now → c5.idle = c2.idle →
                c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
                (ColdMaskSound c2 → ColdMaskSound c5) →
                ∃ c6, arrive.Conn.arrive_text
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  c5 seg bytes = ok c6) := by
        intro sk skl
        obtain ⟨ack, -, step, c2, hacw, hbad, hgood⟩ :=
          TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row1b seg sk skl hst02.pres.state
            (by change row1b.send.una.val < seq.LIMIT.val; rw [hst02.pres.send]; exact huna_lim) hrx2
            (by change row1b.agreed.send_shift.val ≤ 14; rw [hst02.pres.agreed]; exact hsh)
        have hstep : step = arrive.Step.Drop ∨
            (step = arrive.Step.Go ∧ c2.state = row1b.state ∧ c2.recv = row1b.recv) := by
          by_cases hb : ack.val < row1b.send.una.val - row1b.send.max_window.val ∨ ack.val > row1b.send.max.val
          · exact Or.inl (hbad hb).1
          · obtain ⟨hs, maxw', -, hnt, ht⟩ := hgood hb
            refine Or.inr ⟨hs, ?_⟩
            by_cases hcond : row1b.send.una = row1b.send.iss ∧ row1b.send.una.val < ack.val
            · obtain ⟨_, _, _, -, -, hc⟩ := ht hcond
              rw [hc]; exact ⟨rfl, rfl⟩
            · rw [hnt hcond]; exact ⟨rfl, rfl⟩
        refine ⟨step, c2, hacw, ?_, ?_, ?_⟩
        · rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
        · intro r; rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
        · intro hgo
          rcases hstep with h | ⟨-, hst, hrecv⟩
          · rw [h] at hgo; cases hgo
          · refine ⟨by rw [hrecv]; exact hrx2, fun c5 h5st h5recv _ _ _ _ _ _ _ => ?_⟩
            obtain ⟨c6, hc6, -, -⟩ := arrive_text_tw_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c5 seg bytes (by change c5.state = .TimeWait; rw [h5st, hst]; exact hst02.pres.state)
              (by change c5.recv.fin = true; rw [h5recv, hrecv, hst02.pres.recv]; exact hrfin)
              (by change c5.recv.next.val < seq.LIMIT.val; rw [h5recv, hrecv]; exact hrx2)
            exact ⟨c6, hc6⟩
      rw [hred]
      obtain ⟨-, -, c', hgen, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1b seg bytes _ _ _ hns hB2 hrx2 hW2 htext (fun _ _ _ _ => hack_all _ _)
      exact ⟨c', hgen, fun bad => by rw [ineligible] at bad; cases bad⟩
    · have scope := (hst02.pres.reopen_scope_eq htw seg).trans eligible
      have old : canReopenTw row seg = false := by simp [canReopenTw, stale]
      have stillOld := hst02.pres.cannot_reopen htw seg old
      have noReceive := arrive_open_with_stale_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1b decoded seg bytes row1b.ends ce now1 scope stillOld
      rw [hst02.pres.ends] at noReceive
      exact ⟨row1b, noReceive, fun _ => rfl⟩
  have hrow1_tw : ({ row1 with incarnation.state := conn.State.TimeWait } : conn.Conn Bf Rn) = row1 := by
    rw [← hst1.pres.state]
  have harr_rw : arrive_row_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s.key decoded seg bytes net decoded.fields.source_port decoded.fields.destination_port ce now1 =
      ok (arrive.Reply.None, c') := by
    unfold arrive_row_with
    have hi_eq : (if now1 > row1.now then ok now1 else ok row1.now) = ok now1 := by
      rw [hst1.pres.now]; simp
    have state : row1b.incarnation.state = .TimeWait := hst1b.pres.state
    rw [hi_eq, bind_ok, seq_reached_eq_tw, bind_ok, hrun1b, bind_ok, state]
    simp only [htw_far_f, Bool.false_eq_true, ↓reduceIte, hends, bind_ok, haow]
  obtain ⟨hcnt2, hupd2⟩ := laws.rows.2.1 rows1 i row1 back1 hrm1 c'
  have hwo_false : Tcp.row_would_owe_reset mem { s1 with rows := rows1 } i seg = ok false :=
    row_would_owe_reset_phase3_spec mem { s1 with rows := rows1 } i row1 seg hget1_i
      (Or.inl (by rw [hst1.pres.state]; trivial))
  have state1 : row1.incarnation.state = .TimeWait := hst1.pres.state
  have notSynSent : row1.incarnation.state ≠ .SynSent := by
    rw [state1]
    exact conn.State.noConfusion
  have old : canReopenTw row seg = false := by
    rcases route with ineligible | ⟨_, stale⟩
    · simp [canReopenTw, ineligible]
    · simp [canReopenTw, stale]
  have cannotOpen : (TcpLayerTier1.timeWaitSynScope row1 seg &&
      TcpLayerTier1.timeWaitSynFresh row1 seg) = false :=
    hst1.pres.cannot_reopen htw seg old
  have hlisten_false : Tcp.listen_syn_would_owe_reset mem { s1 with rows := rows1 }
      i seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec _ _ _ _ _ _ hget1_i notSynSent,
      state1, cannotOpen]
    simp
  have hrep_if : (if c'.reports.pending = true then ok true else ok s.reports_owed) =
      ok (if c'.reports.pending = true then true else s.reports_owed) := by
    cases c'.reports.pending <;> rfl
  refine ⟨row1b, c', back1 (some c'), hst02, quiet, haow, ?_,
    hcnt2.trans (hcnt1.trans hsame.1),
    by simpa using hupd2 i,
    fun j hj => by rw [hupd2 j]; simp only [hj, ↓reduceIte]; rw [hget1_ne j hj]; exact hsame.2 j⟩
  unfold Tcp.take_general
  rw [hsc1, bind_ok]
  cases hsp : seg.stamps with
  | none =>
    have hso : ({ seg with stamps := none } : arrive.Seg) = seg := by rw [← hsp]
    simp only [uncurry_apply_pair, hdec, hseg, hign, hsp, hso, hfind1, (owedLaw laws).as_ref, bind_ok,
      Bool.false_eq_true, ↓reduceIte, htick]
    split
    · simp only [hwo_false, hlisten_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]
  | some p =>
    rcases p with ⟨v, e⟩
    have hso : ({ seg with stamps := some (v, e) } : arrive.Seg) = seg := by rw [← hsp]
    simp only [uncurry_apply_pair, hdec, hseg, hign, hsp, hso, hfind1, (owedLaw laws).as_ref, bind_ok,
      Bool.false_eq_true, ↓reduceIte, htick]
    split
    · simp only [hwo_false, hlisten_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]

/-- The ordinary receive uses the shared live TIME-WAIT row walk. -/
theorem take_general_tw_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (rows' : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hsame : SameRows mem rows' s.rows)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hign : syn_ignored seg.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (htw : row.state = conn.State.TimeWait)
    (hrfin : row.recv.fin = true)
    (hB : 4294967296 ≤ row.recv.next.val) (hrx_lim : row.recv.next.val < seq.LIMIT.val)
    (hW : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (huna_lim : row.send.una.val < seq.LIMIT.val) (hsh : row.agreed.send_shift.val ≤ 14)
    (htext : seg.text.val ≤ 65535)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hidle_eq : row.timers.idle = row.user_timeout_at)
    (hwake0 : row.timers.wake.val =
      min row.timers.retransmit.val (min row.timers.ack.val
        (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (hno_reop : reopenTwScope row seg = false) :
    ∃ row2 c' rows_final,
      TwLiveStep row row2 now1 ∧
      arrive.Conn.arrive_open_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded seg bytes row.ends ce now1 = ok (arrive.Reply.None, c') ∧
      Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
        ok (.Row i,
          { s with
            clock := now1,
            rows := rows_final,
            reports_owed := if c'.reports.pending then true else s.reports_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c') ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  obtain ⟨ticked, row', rows, step, _, received, taken, count, chosen, other⟩ :=
    take_general_tw_no_reopen_spec mem laws s rows' net bytes syns ce now1
      hsame hdec hseg hign hfind hrow htw hrfin hB hrx_lim hW huna_lim hsh htext hnow hnot_tw
      hnot_ut farRto hka_far hidle_eq hwake0 hrep_sound hadv_sound hends (Or.inl hno_reop)
  exact ⟨ticked, row', rows, step, received, taken, count, chosen, other⟩

/-! ## Section 2: Unified Stay / Reset post-state structures & branch classification -/

/-- The challenge-ACK record after a `TIME-WAIT` arrival that stays: the row's, or the
native `owe_challenge_ack` write (`owe_challenge_ack_window_spec`) on a row with the row's
challenge record and settings at the arrival clock, whose admitted challenge ACK the receive
records (RFC 5961 section 7). -/
def TwChallengeWrite {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (x : Rx) : Prop :=
  c'.challenge = row.challenge ∨
  ∃ c0 : conn.Conn Bf Rn, c0.challenge = row.challenge ∧ c0.settings = row.settings ∧
    c0.now = now1 ∧
    c'.challenge.window_ms = TcpLayerTopCloseArriveSyncSpec.challengeWindowStart c0 ∧
    c'.challenge.count.val = TcpLayerTopCloseArriveSyncSpec.challengeWindowUsed c0 +
      (if TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c0 = true then 1 else 0) ∧
    (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c0 = true →
      ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        challengeAnswered (tcpLocalConfigOf rb k) inc.agreed inc.proto x = true)

/-- Unified post-state summary for all non-reset `TIME-WAIT` arrivals
(`x.d.action ∈ { .dropSilent, .replyAck, .process }`). -/
structure TwStayRel {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (now1 : U64)
    (inc : Inc Msg) (x : Rx) : Prop where
  state : c'.state = conn.State.TimeWait
  now : c'.now = now1
  generation : c'.generation = row.generation
  bound : c'.bound = row.bound
  ends : c'.ends = row.ends
  reports : c'.reports = row.reports
  reset : c'.reset = conn.Reset.None
  agreed : c'.agreed = row.agreed
  recv : c'.recv = row.recv
  /-- The receive buffer is the row's, or (the zero-room reopen restore) the row's empty
  buffer with its start reset: an empty buffer's start carries no observable state. -/
  recv_buffer : c'.recv_buffer = row.recv_buffer ∨
    (row.recv_buffer.len = 0#usize ∧ row.early.len = 0#usize ∧
      c'.recv_buffer = { row.recv_buffer with start := 0#usize, len := 0#usize })
  early : c'.early = row.early
  settings : c'.settings = row.settings
  last_ack_sent : c'.last_ack_sent = row.last_ack_sent
  send_iss : c'.send.iss = row.send.iss
  send_una : c'.send.una = row.send.una
  send_next : c'.send.next = row.send.next
  send_max : c'.send.max = row.send.max
  send_fin : c'.send.fin = row.send.fin
  /-- The send buffer is the row's, or the row's empty buffer with its start reset. -/
  send_buf : c'.send_buffer = row.send_buffer ∨
    (row.send_buffer.len = 0#usize ∧
      c'.send_buffer = { row.send_buffer with start := 0#usize, len := 0#usize })
  send_wl1 : c'.send.wl1 = row.send.wl1
  send_wl2 : c'.send.wl2 = row.send.wl2
  send_window : c'.send.window = row.send.window
  send_max_window_eq : c'.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd
  send_max_window_le : c'.send.max_window.val ≤ 1073725440
  sacked : c'.sacked = row.sacked
  nagle : c'.nagle = row.nagle
  cc : c'.cc = row.cc
  retrans : c'.retrans = row.retrans
  user_timeout_ms : c'.user_timeout_ms = row.user_timeout_ms
  keep_alive_ms : c'.keep_alive_ms = row.keep_alive_ms
  tos : c'.tos = row.tos
  hop_limit : c'.hop_limit = row.hop_limit
  opened : c'.opened = row.opened
  idle : c'.idle = row.idle
  ack_delay_ms : c'.ack_delay_ms = row.ack_delay_ms
  challenge_le : c'.challenge.count.val ≤ c'.settings.challenge_limit.val
  rtt : c'.rtt = row.rtt
  rtt_config : c'.rtt_config = row.rtt_config
  congestion : c'.congestion = row.congestion
  karn : c'.karn = row.karn
  send_cold : c'.send_cold = row.send_cold
  tx_base_sum : c'.tx_base_sum = row.tx_base_sum
  tx_max_len : c'.tx_max_len = row.tx_max_len
  reopen_from_tw : c'.reopen.from_tw = row.reopen.from_tw
  recv_cold_urg : c'.recv_cold.urgent_signaled = row.recv_cold.urgent_signaled
  recv_cold_cons : c'.recv_cold.consumed = row.recv_cold.consumed
  ecn_red : c'.ecn.reduced_until = row.ecn.reduced_until
  ecn_cwr : c'.ecn.cwr_owed = row.ecn.cwr_owed
  ecn_ece_imp : eceOn (inc.proto ++ [.received x]) = true → c'.ecn.ece_owed = true
  ts_sync' : c'.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
      tc.st.tsRecent = UInt32.ofNat c'.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat c'.last_ack_sent.val ∧
      tc.lastRecordMs = c'.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c'.now.val - c'.recv_cold.ts_recent_at.val)
  cold_def_eq : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_sound : ColdMaskSound c'
  owes_mono : row.owes = true → c'.owes = true
  owed_ready : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c'
  ack_owed_mono : row.ack_owed = true → c'.ack_owed = true
  retx_eq_or_far : c'.timers.retransmit = row.timers.retransmit ∨ c'.timers.retransmit = seq.FAR
  ack_eq_or_owed : c'.timers.ack = row.timers.ack ∨
    (c'.timers.ack = seq.FAR ∧ c'.ack_owed = true ∧ c'.owes = true)
  persist_eq_or_far : c'.timers.persist = row.timers.persist ∨ c'.timers.persist = seq.FAR
  tw_exact :
    c'.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
    c'.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val)
  idle_far : c'.timers.idle = seq.FAR ∧ c'.keep_alive_at = seq.FAR ∧
    c'.user_timeout_at = seq.FAR ∧
    (c'.keep_alive_owed = conn.KeepAlive.No ∨ c'.keep_alive_owed = row.keep_alive_owed)
  wake_eq : c'.timers.wake.val =
    min c'.timers.retransmit.val (min c'.timers.ack.val
      (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val)))
  times_le : c'.keep_alive_from.val ≤ now1.val ∧
    c'.outstanding_since.val ≤ now1.val ∧
    c'.last_heard.val ≤ now1.val
  /-- The zero-window probe answer is not written. -/
  probe_answered : c'.probe_answered = row.probe_answered
  /-- The last ACK window: a processed segment (with ACK, the only processed arrival in
  TIME-WAIT) records its window (`accept_ack`); any other arrival leaves it. -/
  rx_ack : (x.d.action = .process ∧ x.seg.header.flags.ack = true ∧
      c'.has_rx_ack_window = true ∧ UInt16.ofNat c'.last_rx_ack_window.val = x.seg.header.window) ∨
    (x.d.action ≠ .process ∧ c'.has_rx_ack_window = row.has_rx_ack_window ∧
      c'.last_rx_ack_window = row.last_rx_ack_window)
  /-- `heard`: a processed segment on a row whose idle state is On clears the probes and
  the owed keep-alive and is heard now; otherwise the keep-alive fields are the row's. -/
  alive : (x.d.action = .process ∧ row.idle = conn.Idle.On ∧ c'.probes_unanswered = 0#u8 ∧
      c'.last_heard = now1 ∧ c'.keep_alive_from = now1 ∧ c'.keep_alive_owed = conn.KeepAlive.No) ∨
    ((x.d.action = .process → row.idle = conn.Idle.Off) ∧
      c'.probes_unanswered = row.probes_unanswered ∧ c'.last_heard = row.last_heard ∧
      c'.keep_alive_from = row.keep_alive_from ∧ c'.keep_alive_owed = row.keep_alive_owed)
  /-- Every `.replyAck` arrival leaves an ACK owed on the row. -/
  ack_owed_reply : x.d.action = .replyAck → c'.ack_owed = true
  /-- A processed segment outside the window (the zero-window allowance), with length or
  without, leaves an ACK owed (RFC 9293 section 3.10.7.4). -/
  ack_owed_outside : x.d.action = .process → x.d.verdict = .outsideWindow → c'.ack_owed = true
  /-- ECN-Echo after the arrival: set by an honored CE mark; cleared by a processed CWR on an
  ECN row; otherwise the row's (a CE mark the receiver does not accept sets nothing,
  RFC 3168 section 6.1.3). -/
  ecn_ece : (x.d.ceHonored = true ∧ c'.ecn.ece_owed = true) ∨
    (x.d.ceHonored = false ∧ x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧
      row.agreed.ecn = conn.Ecn.On ∧ c'.ecn.ece_owed = false) ∨
    (x.d.ceHonored = false ∧
      ¬ (x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
      c'.ecn.ece_owed = row.ecn.ece_owed)
  /-- A CE mark is honored only on a row that agreed ECN (the native CE write is gated on
  `agreed.ecn = On`). -/
  ce_on : x.d.ceHonored = true → row.agreed.ecn = conn.Ecn.On
  /-- No arrival sends, so the last send time is the row's (`output.rs` `sent` writes it). -/
  last_send : c'.incarnation.last_send = row.incarnation.last_send
  /-- The challenge-ACK record (`TwChallengeWrite`). -/
  challenge_write : TwChallengeWrite row c' now1 inc x

namespace TwStayRel

variable {Bf Rn : Type} {row c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg} {x : Rx}

theorem send_buf_len (h : TwStayRel row c' now1 inc x) : c'.send_buffer.len = row.send_buffer.len := by
  rcases h.send_buf with same | ⟨empty, reset⟩
  · rw [same]
  · rw [reset, empty]

theorem send_buf_storage (h : TwStayRel row c' now1 inc x) :
    c'.send_buffer.storage = row.send_buffer.storage := by
  rcases h.send_buf with same | ⟨_, reset⟩
  · rw [same]
  · rw [reset]

theorem send_buf_byte {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel row c' now1 inc x) (k : Nat)
    (inside : k < row.send_buffer.len.val) :
    ringByteAt lw c'.send_buffer k = ringByteAt lw row.send_buffer k := by
  rcases h.send_buf with same | ⟨empty, _⟩
  · rw [same]
  · rw [empty] at inside; exact absurd inside (Nat.not_lt_zero _)

theorem send_buf_wf {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel row c' now1 inc x)
    (wf : RingWf lw row.send_buffer) : RingWf lw c'.send_buffer := by
  rcases h.send_buf with same | ⟨_, reset⟩
  · rw [same]; exact wf
  · rw [reset]
    obtain ⟨half, _, _, _⟩ := wf
    exact ⟨half, by simp, fun pos => by simpa using pos, fun _ => by simp⟩

theorem recv_buf_len (h : TwStayRel row c' now1 inc x) : c'.recv_buffer.len = row.recv_buffer.len := by
  rcases h.recv_buffer with same | ⟨empty, _, reset⟩
  · rw [same]
  · rw [reset, empty]

theorem recv_buf_storage (h : TwStayRel row c' now1 inc x) :
    c'.recv_buffer.storage = row.recv_buffer.storage := by
  rcases h.recv_buffer with same | ⟨_, _, reset⟩
  · rw [same]
  · rw [reset]

theorem recv_buf_byte {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel row c' now1 inc x) (k : Nat)
    (inside : k < row.recv_buffer.len.val ∨ 0 < row.early.len.val) :
    ringByteAt lw c'.recv_buffer k = ringByteAt lw row.recv_buffer k := by
  rcases h.recv_buffer with same | ⟨empty, early, _⟩
  · rw [same]
  · rw [empty, early] at inside
    rcases inside with inside | inside <;> exact absurd inside (Nat.not_lt_zero _)

theorem recv_buf_wf {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel row c' now1 inc x)
    (wf : RingWf lw row.recv_buffer) : RingWf lw c'.recv_buffer := by
  rcases h.recv_buffer with same | ⟨_, _, reset⟩
  · rw [same]; exact wf
  · rw [reset]
    obtain ⟨half, _, _, _⟩ := wf
    exact ⟨half, by simp, fun pos => by simpa using pos, fun _ => by simp⟩

/-- A row without ECN keeps its ECN-Echo flag: the CWR clear and the CE set are both gated
on `agreed.ecn = On`. -/
theorem ece_off (h : TwStayRel row c' now1 inc x) (off : row.agreed.ecn = conn.Ecn.Off) :
    c'.ecn.ece_owed = row.ecn.ece_owed := by
  rcases h.ecn_ece with ⟨honored, _⟩ | ⟨_, _, _, on, _⟩ | ⟨_, _, same⟩
  · rw [h.ce_on honored] at off; cases off
  · rw [on] at off; cases off
  · exact same

end TwStayRel

/-- Unified post-state summary for exact-seq `<RST>` in `TIME-WAIT`
(`x.d.action = .reset`). -/
structure TwResetRel {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (now1 : U64) : Prop where
  state : c'.state = conn.State.Closed
  now : c'.now = now1
  generation : c'.generation = row.generation
  owes : c'.owes = false
  reset : c'.reset = conn.Reset.None
  timers : c'.timers = conn.Timers.NONE
  cold_def0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  cold_sound : ColdMaskSound c'
  send_buf : c'.send_buffer = { row.send_buffer with start := 0#usize, len := 0#usize }
  recv_buf : c'.recv_buffer = { row.recv_buffer with start := 0#usize, len := 0#usize }
  recv_early : c'.early = { row.early with len := 0#usize, dropped := 0#u64 }
  sacked : c'.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 }
  recv_next : c'.recv.next = row.recv.next
  recv_edge : c'.recv.edge = row.recv.edge
  ack_delay_ms : c'.ack_delay_ms = row.ack_delay_ms
  challenge : c'.challenge = row.challenge
  settings : c'.settings = row.settings
  keep_alive_ms : c'.keep_alive_ms = row.keep_alive_ms
  user_timeout_ms : c'.user_timeout_ms = row.user_timeout_ms
  idle : c'.idle = row.idle
  keep_alive_at : c'.keep_alive_at = seq.FAR
  user_timeout_at : c'.user_timeout_at = seq.FAR
  keep_alive_owed : c'.keep_alive_owed = conn.KeepAlive.No
  reopen_tw_far : c'.incarnation.tw_at_far = false
  rtt_config : c'.rtt_config = row.rtt_config
  reports : c'.reports = { row.reports with close := conn.CloseReport.Aborted, pending := true }
  retrans : c'.retrans = { row.retrans with first_handoff := .None }

/-- `TwStayRel` before the honored-CE case (identical to `TwStayRel` except `ecn_ece_imp`
is weakened to `x.d.ceHonored = false → ...`, completed by `TwStayPre.to_rel`). -/
private structure TwStayPre {Bf Rn : Type} (row c2 : conn.Conn Bf Rn) (now1 : U64)
    (inc : Inc Msg) (x : Rx) : Prop where
  state : c2.state = conn.State.TimeWait
  now : c2.now = now1
  generation : c2.generation = row.generation
  bound : c2.bound = row.bound
  ends : c2.ends = row.ends
  reports : c2.reports = row.reports
  reset : c2.reset = conn.Reset.None
  agreed : c2.agreed = row.agreed
  recv : c2.recv = row.recv
  recv_buffer : c2.recv_buffer = row.recv_buffer
  early : c2.early = row.early
  settings : c2.settings = row.settings
  last_ack_sent : c2.last_ack_sent = row.last_ack_sent
  send_iss : c2.send.iss = row.send.iss
  send_una : c2.send.una = row.send.una
  send_next : c2.send.next = row.send.next
  send_max : c2.send.max = row.send.max
  send_fin : c2.send.fin = row.send.fin
  send_buf : c2.send_buffer = row.send_buffer
  send_wl1 : c2.send.wl1 = row.send.wl1
  send_wl2 : c2.send.wl2 = row.send.wl2
  send_window : c2.send.window = row.send.window
  send_max_window_eq : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd
  send_max_window_le : c2.send.max_window.val ≤ 1073725440
  sacked : c2.sacked = row.sacked
  nagle : c2.nagle = row.nagle
  cc : c2.cc = row.cc
  retrans : c2.retrans = row.retrans
  user_timeout_ms : c2.user_timeout_ms = row.user_timeout_ms
  keep_alive_ms : c2.keep_alive_ms = row.keep_alive_ms
  tos : c2.tos = row.tos
  hop_limit : c2.hop_limit = row.hop_limit
  opened : c2.opened = row.opened
  idle : c2.idle = row.idle
  ack_delay_ms : c2.ack_delay_ms = row.ack_delay_ms
  challenge_le : c2.challenge.count.val ≤ c2.settings.challenge_limit.val
  rtt : c2.rtt = row.rtt
  rtt_config : c2.rtt_config = row.rtt_config
  congestion : c2.congestion = row.congestion
  karn : c2.karn = row.karn
  send_cold : c2.send_cold = row.send_cold
  tx_base_sum : c2.tx_base_sum = row.tx_base_sum
  tx_max_len : c2.tx_max_len = row.tx_max_len
  reopen_from_tw : c2.reopen.from_tw = row.reopen.from_tw
  recv_cold_urg : c2.recv_cold.urgent_signaled = row.recv_cold.urgent_signaled
  recv_cold_cons : c2.recv_cold.consumed = row.recv_cold.consumed
  ecn_red : c2.ecn.reduced_until = row.ecn.reduced_until
  ecn_cwr : c2.ecn.cwr_owed = row.ecn.cwr_owed
  ecn_ece_non_ce : x.d.ceHonored = false → eceOn (inc.proto ++ [.received x]) = true → c2.ecn.ece_owed = true
  ts_sync' : c2.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
      tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
      tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val)
  cold_def_eq : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_sound : ColdMaskSound c2
  owes_mono : row.owes = true → c2.owes = true
  owed_ready : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c2
  ack_owed_mono : row.ack_owed = true → c2.ack_owed = true
  retx_eq_or_far : c2.timers.retransmit = row.timers.retransmit ∨ c2.timers.retransmit = seq.FAR
  ack_eq_or_owed : c2.timers.ack = row.timers.ack ∨
    (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true)
  persist_eq_or_far : c2.timers.persist = row.timers.persist ∨ c2.timers.persist = seq.FAR
  tw_exact :
    c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
    c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val)
  idle_far : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧
    c2.user_timeout_at = seq.FAR ∧
    (c2.keep_alive_owed = conn.KeepAlive.No ∨ c2.keep_alive_owed = row.keep_alive_owed)
  wake_eq : c2.timers.wake.val =
    min c2.timers.retransmit.val (min c2.timers.ack.val
      (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val)))
  times_le : c2.keep_alive_from.val ≤ now1.val ∧
    c2.outstanding_since.val ≤ now1.val ∧
    c2.last_heard.val ≤ now1.val
  /-- The zero-window probe answer is not written. -/
  probe_answered : c2.probe_answered = row.probe_answered
  /-- The last ACK window: a processed segment (with ACK, the only processed arrival in
  TIME-WAIT) records its window (`accept_ack`); any other arrival leaves it. -/
  rx_ack : (x.d.action = .process ∧ x.seg.header.flags.ack = true ∧
      c2.has_rx_ack_window = true ∧ UInt16.ofNat c2.last_rx_ack_window.val = x.seg.header.window) ∨
    (x.d.action ≠ .process ∧ c2.has_rx_ack_window = row.has_rx_ack_window ∧
      c2.last_rx_ack_window = row.last_rx_ack_window)
  /-- `heard`: a processed segment on a row whose idle state is On clears the probes and
  the owed keep-alive and is heard now; otherwise the keep-alive fields are the row's. -/
  alive : (x.d.action = .process ∧ row.idle = conn.Idle.On ∧ c2.probes_unanswered = 0#u8 ∧
      c2.last_heard = now1 ∧ c2.keep_alive_from = now1 ∧ c2.keep_alive_owed = conn.KeepAlive.No) ∨
    ((x.d.action = .process → row.idle = conn.Idle.Off) ∧
      c2.probes_unanswered = row.probes_unanswered ∧ c2.last_heard = row.last_heard ∧
      c2.keep_alive_from = row.keep_alive_from ∧ c2.keep_alive_owed = row.keep_alive_owed)
  /-- Every `.replyAck` arrival leaves an ACK owed on the row. -/
  ack_owed_reply : x.d.action = .replyAck → c2.ack_owed = true
  /-- A processed segment outside the window (the zero-window allowance), with length or
  without, leaves an ACK owed (RFC 9293 section 3.10.7.4). -/
  ack_owed_outside : x.d.action = .process → x.d.verdict = .outsideWindow → c2.ack_owed = true
  /-- ECN-Echo after the arrival: set by an honored CE mark; cleared by a processed CWR on an
  ECN row; otherwise the row's (a CE mark the receiver does not accept sets nothing,
  RFC 3168 section 6.1.3). -/
  ecn_ece : (x.d.ceHonored = true ∧ c2.ecn.ece_owed = true) ∨
    (x.d.ceHonored = false ∧ x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧
      row.agreed.ecn = conn.Ecn.On ∧ c2.ecn.ece_owed = false) ∨
    (x.d.ceHonored = false ∧
      ¬ (x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
      c2.ecn.ece_owed = row.ecn.ece_owed)
  last_send : c2.incarnation.last_send = row.incarnation.last_send
  challenge_write : TwChallengeWrite row c2 now1 inc x

/-- The CE mark is applied inside the arrival (`arrive_open_general_with`), so the
stay summary follows from `TwStayPre` once an honored CE mark is known to have set
`ece_owed`. -/
private theorem TwStayPre.to_rel {Bf Rn : Type}
    {row c2 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg} {x : Rx}
    (hp : TwStayPre row c2 now1 inc x)
    (hce : x.d.ceHonored = true → c2.ecn.ece_owed = true)
    (hon : x.d.ceHonored = true → row.agreed.ecn = conn.Ecn.On) :
    TwStayRel row c2 now1 inc x :=
  { state := hp.state, now := hp.now, generation := hp.generation, bound := hp.bound,
    ends := hp.ends, reports := hp.reports, reset := hp.reset, agreed := hp.agreed,
    recv := hp.recv, recv_buffer := .inl hp.recv_buffer, early := hp.early, settings := hp.settings,
    last_ack_sent := hp.last_ack_sent, send_iss := hp.send_iss,
    send_una := hp.send_una, send_next := hp.send_next, send_max := hp.send_max,
    send_fin := hp.send_fin, send_buf := .inl hp.send_buf, send_wl1 := hp.send_wl1,
    send_wl2 := hp.send_wl2, send_window := hp.send_window,
    send_max_window_eq := hp.send_max_window_eq, send_max_window_le := hp.send_max_window_le,
    sacked := hp.sacked, nagle := hp.nagle, cc := hp.cc, retrans := hp.retrans,
    user_timeout_ms := hp.user_timeout_ms, keep_alive_ms := hp.keep_alive_ms,
    tos := hp.tos, hop_limit := hp.hop_limit, opened := hp.opened, idle := hp.idle,
    ack_delay_ms := hp.ack_delay_ms, challenge_le := hp.challenge_le,
    rtt := hp.rtt, rtt_config := hp.rtt_config, congestion := hp.congestion,
    karn := hp.karn, send_cold := hp.send_cold, tx_base_sum := hp.tx_base_sum,
    tx_max_len := hp.tx_max_len, reopen_from_tw := hp.reopen_from_tw,
    recv_cold_urg := hp.recv_cold_urg, recv_cold_cons := hp.recv_cold_cons,
    ecn_red := hp.ecn_red, ecn_cwr := hp.ecn_cwr,
    ecn_ece_imp := fun hece => by
      cases hh : x.d.ceHonored
      · exact hp.ecn_ece_non_ce hh hece
      · exact hce hh,
    ts_sync' := hp.ts_sync', cold_def_eq := hp.cold_def_eq,
    cold_sound := hp.cold_sound, owes_mono := hp.owes_mono,
    owed_ready := hp.owed_ready, ack_owed_mono := hp.ack_owed_mono,
    retx_eq_or_far := hp.retx_eq_or_far, ack_eq_or_owed := hp.ack_eq_or_owed,
    persist_eq_or_far := hp.persist_eq_or_far, tw_exact := hp.tw_exact,
    idle_far := hp.idle_far, wake_eq := hp.wake_eq, times_le := hp.times_le,
    probe_answered := hp.probe_answered, rx_ack := hp.rx_ack, alive := hp.alive,
    ack_owed_reply := hp.ack_owed_reply, ack_owed_outside := hp.ack_owed_outside, ecn_ece := hp.ecn_ece, ce_on := hon,
    last_send := hp.last_send, challenge_write := hp.challenge_write }

/-- Shared invariant fields between two `TimeWait` `Conn` states across any non-reset
branch of `arrive_open_general` (everything except `owes`, `ack_owed`, `changed`,
`has_rx_ack_window`, `last_rx_ack_window`, `send.max_window`, `challenge`,
`ts_recent`, `recv_cold.ts_recent_at`, `ecn.ece_owed`, `timers`, `reopen.tw_at_far`,
`keep_alive_at`, `user_timeout_at`). -/
private structure TwCoreEq {Bf Rn : Type} (c1 c2 : conn.Conn Bf Rn) : Prop where
  cold_mask : c2.cold_mask = c1.cold_mask
  state : c2.state = c1.state
  now : c2.now = c1.now
  generation : c2.generation = c1.generation
  bound : c2.bound = c1.bound
  ends : c2.ends = c1.ends
  reports : c2.reports = c1.reports
  reset : c2.reset = c1.reset
  agreed : c2.agreed = c1.agreed
  recv : c2.recv = c1.recv
  last_ack_sent : c2.last_ack_sent = c1.last_ack_sent
  send_iss : c2.send.iss = c1.send.iss
  send_una : c2.send.una = c1.send.una
  send_next : c2.send.next = c1.send.next
  send_max : c2.send.max = c1.send.max
  send_fin : c2.send.fin = c1.send.fin
  send_buf : c2.send_buffer = c1.send_buffer
  send_wl1 : c2.send.wl1 = c1.send.wl1
  send_wl2 : c2.send.wl2 = c1.send.wl2
  send_window : c2.send.window = c1.send.window
  sacked : c2.sacked = c1.sacked
  nagle : c2.nagle = c1.nagle
  cc : c2.cc = c1.cc
  retrans : c2.retrans = c1.retrans
  user_timeout_ms : c2.user_timeout_ms = c1.user_timeout_ms
  keep_alive_ms : c2.keep_alive_ms = c1.keep_alive_ms
  tos : c2.tos = c1.tos
  hop_limit : c2.hop_limit = c1.hop_limit
  opened : c2.opened = c1.opened
  idle : c2.idle = c1.idle
  ack_delay_ms : c2.ack_delay_ms = c1.ack_delay_ms
  rtt : c2.rtt = c1.rtt
  rtt_config : c2.rtt_config = c1.rtt_config
  congestion : c2.congestion = c1.congestion
  karn : c2.karn = c1.karn
  send_cold : c2.send_cold = c1.send_cold
  tx_base_sum : c2.tx_base_sum = c1.tx_base_sum
  tx_max_len : c2.tx_max_len = c1.tx_max_len
  reopen_from_tw : c2.reopen.from_tw = c1.reopen.from_tw
  recv_cold_urg : c2.recv_cold.urgent_signaled = c1.recv_cold.urgent_signaled
  recv_cold_cons : c2.recv_cold.consumed = c1.recv_cold.consumed
  ecn_en : c2.ecn.enabled = c1.ecn.enabled
  ecn_red : c2.ecn.reduced_until = c1.ecn.reduced_until
  ecn_cwr : c2.ecn.cwr_owed = c1.ecn.cwr_owed
  ecn_th : c2.ecn.timer_hold = c1.ecn.timer_hold
  keep_alive_owed : c2.keep_alive_owed = c1.keep_alive_owed
  probes_unanswered : c2.probes_unanswered = c1.probes_unanswered
  keep_alive_from : c2.keep_alive_from = c1.keep_alive_from
  outstanding_since : c2.outstanding_since = c1.outstanding_since
  last_heard : c2.last_heard = c1.last_heard
  probe_answered : c2.probe_answered = c1.probe_answered
  has_rx_ack_window : c2.has_rx_ack_window = c1.has_rx_ack_window
  last_rx_ack_window : c2.last_rx_ack_window = c1.last_rx_ack_window
  settings : c2.settings = c1.settings
  recv_buffer : c2.recv_buffer = c1.recv_buffer
  early : c2.early = c1.early
  last_send : c2.incarnation.last_send = c1.incarnation.last_send

private theorem TwCoreEq.refl {Bf Rn : Type} (c : conn.Conn Bf Rn) : TwCoreEq c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem TwCoreEq.trans {Bf Rn : Type} {c1 c2 c3 : conn.Conn Bf Rn}
    (h1 : TwCoreEq c1 c2) (h2 : TwCoreEq c2 c3) : TwCoreEq c1 c3 :=
  ⟨h2.cold_mask.trans h1.cold_mask, h2.state.trans h1.state, h2.now.trans h1.now,
   h2.generation.trans h1.generation, h2.bound.trans h1.bound, h2.ends.trans h1.ends,
   h2.reports.trans h1.reports, h2.reset.trans h1.reset, h2.agreed.trans h1.agreed,
   h2.recv.trans h1.recv, h2.last_ack_sent.trans h1.last_ack_sent,
   h2.send_iss.trans h1.send_iss, h2.send_una.trans h1.send_una,
   h2.send_next.trans h1.send_next, h2.send_max.trans h1.send_max,
   h2.send_fin.trans h1.send_fin, h2.send_buf.trans h1.send_buf,
   h2.send_wl1.trans h1.send_wl1, h2.send_wl2.trans h1.send_wl2,
   h2.send_window.trans h1.send_window, h2.sacked.trans h1.sacked,
   h2.nagle.trans h1.nagle, h2.cc.trans h1.cc, h2.retrans.trans h1.retrans,
   h2.user_timeout_ms.trans h1.user_timeout_ms, h2.keep_alive_ms.trans h1.keep_alive_ms,
   h2.tos.trans h1.tos, h2.hop_limit.trans h1.hop_limit, h2.opened.trans h1.opened,
   h2.idle.trans h1.idle, h2.ack_delay_ms.trans h1.ack_delay_ms, h2.rtt.trans h1.rtt,
   h2.rtt_config.trans h1.rtt_config, h2.congestion.trans h1.congestion, h2.karn.trans h1.karn,
   h2.send_cold.trans h1.send_cold, h2.tx_base_sum.trans h1.tx_base_sum,
   h2.tx_max_len.trans h1.tx_max_len, h2.reopen_from_tw.trans h1.reopen_from_tw,
   h2.recv_cold_urg.trans h1.recv_cold_urg, h2.recv_cold_cons.trans h1.recv_cold_cons,
   h2.ecn_en.trans h1.ecn_en, h2.ecn_red.trans h1.ecn_red, h2.ecn_cwr.trans h1.ecn_cwr,
   h2.ecn_th.trans h1.ecn_th, h2.keep_alive_owed.trans h1.keep_alive_owed,
   h2.probes_unanswered.trans h1.probes_unanswered, h2.keep_alive_from.trans h1.keep_alive_from,
   h2.outstanding_since.trans h1.outstanding_since, h2.last_heard.trans h1.last_heard,
   h2.probe_answered.trans h1.probe_answered, h2.has_rx_ack_window.trans h1.has_rx_ack_window,
   h2.last_rx_ack_window.trans h1.last_rx_ack_window, h2.settings.trans h1.settings,
   h2.recv_buffer.trans h1.recv_buffer, h2.early.trans h1.early, h2.last_send.trans h1.last_send⟩

/-- `TwCoreEq` without the fields `heard` and the CE step write (`cold_mask`,
`keep_alive_owed`, `probes_unanswered`, `keep_alive_from`, `last_heard`): what the ACK `Go`
path of `arrive_open_general_with` keeps. -/
private structure TwCoreW {Bf Rn : Type} (c1 c2 : conn.Conn Bf Rn) : Prop where
  state : c2.state = c1.state
  now : c2.now = c1.now
  generation : c2.generation = c1.generation
  bound : c2.bound = c1.bound
  ends : c2.ends = c1.ends
  reports : c2.reports = c1.reports
  reset : c2.reset = c1.reset
  agreed : c2.agreed = c1.agreed
  recv : c2.recv = c1.recv
  last_ack_sent : c2.last_ack_sent = c1.last_ack_sent
  send_iss : c2.send.iss = c1.send.iss
  send_una : c2.send.una = c1.send.una
  send_next : c2.send.next = c1.send.next
  send_max : c2.send.max = c1.send.max
  send_fin : c2.send.fin = c1.send.fin
  send_buf : c2.send_buffer = c1.send_buffer
  send_wl1 : c2.send.wl1 = c1.send.wl1
  send_wl2 : c2.send.wl2 = c1.send.wl2
  send_window : c2.send.window = c1.send.window
  sacked : c2.sacked = c1.sacked
  nagle : c2.nagle = c1.nagle
  cc : c2.cc = c1.cc
  retrans : c2.retrans = c1.retrans
  user_timeout_ms : c2.user_timeout_ms = c1.user_timeout_ms
  keep_alive_ms : c2.keep_alive_ms = c1.keep_alive_ms
  tos : c2.tos = c1.tos
  hop_limit : c2.hop_limit = c1.hop_limit
  opened : c2.opened = c1.opened
  idle : c2.idle = c1.idle
  ack_delay_ms : c2.ack_delay_ms = c1.ack_delay_ms
  rtt : c2.rtt = c1.rtt
  rtt_config : c2.rtt_config = c1.rtt_config
  congestion : c2.congestion = c1.congestion
  karn : c2.karn = c1.karn
  send_cold : c2.send_cold = c1.send_cold
  tx_base_sum : c2.tx_base_sum = c1.tx_base_sum
  tx_max_len : c2.tx_max_len = c1.tx_max_len
  reopen_from_tw : c2.reopen.from_tw = c1.reopen.from_tw
  recv_cold_urg : c2.recv_cold.urgent_signaled = c1.recv_cold.urgent_signaled
  recv_cold_cons : c2.recv_cold.consumed = c1.recv_cold.consumed
  ecn_en : c2.ecn.enabled = c1.ecn.enabled
  ecn_red : c2.ecn.reduced_until = c1.ecn.reduced_until
  ecn_cwr : c2.ecn.cwr_owed = c1.ecn.cwr_owed
  ecn_th : c2.ecn.timer_hold = c1.ecn.timer_hold
  outstanding_since : c2.outstanding_since = c1.outstanding_since
  probe_answered : c2.probe_answered = c1.probe_answered
  settings : c2.settings = c1.settings
  recv_buffer : c2.recv_buffer = c1.recv_buffer
  early : c2.early = c1.early
  last_send : c2.incarnation.last_send = c1.incarnation.last_send

private theorem TwCoreEq.toW {Bf Rn : Type} {c1 c2 : conn.Conn Bf Rn}
    (h : TwCoreEq c1 c2) : TwCoreW c1 c2 :=
  ⟨h.state, h.now, h.generation, h.bound, h.ends, h.reports, h.reset, h.agreed, h.recv, h.last_ack_sent, h.send_iss, h.send_una, h.send_next, h.send_max, h.send_fin, h.send_buf, h.send_wl1, h.send_wl2, h.send_window, h.sacked, h.nagle, h.cc, h.retrans, h.user_timeout_ms, h.keep_alive_ms, h.tos, h.hop_limit, h.opened, h.idle, h.ack_delay_ms, h.rtt, h.rtt_config, h.congestion, h.karn, h.send_cold, h.tx_base_sum, h.tx_max_len, h.reopen_from_tw, h.recv_cold_urg, h.recv_cold_cons, h.ecn_en, h.ecn_red, h.ecn_cwr, h.ecn_th, h.outstanding_since, h.probe_answered, h.settings, h.recv_buffer, h.early, h.last_send⟩

private theorem TwCoreW.trans {Bf Rn : Type} {c1 c2 c3 : conn.Conn Bf Rn}
    (h1 : TwCoreW c1 c2) (h2 : TwCoreW c2 c3) : TwCoreW c1 c3 :=
  ⟨h2.state.trans h1.state, h2.now.trans h1.now, h2.generation.trans h1.generation, h2.bound.trans h1.bound, h2.ends.trans h1.ends, h2.reports.trans h1.reports, h2.reset.trans h1.reset, h2.agreed.trans h1.agreed, h2.recv.trans h1.recv, h2.last_ack_sent.trans h1.last_ack_sent, h2.send_iss.trans h1.send_iss, h2.send_una.trans h1.send_una, h2.send_next.trans h1.send_next, h2.send_max.trans h1.send_max, h2.send_fin.trans h1.send_fin, h2.send_buf.trans h1.send_buf, h2.send_wl1.trans h1.send_wl1, h2.send_wl2.trans h1.send_wl2, h2.send_window.trans h1.send_window, h2.sacked.trans h1.sacked, h2.nagle.trans h1.nagle, h2.cc.trans h1.cc, h2.retrans.trans h1.retrans, h2.user_timeout_ms.trans h1.user_timeout_ms, h2.keep_alive_ms.trans h1.keep_alive_ms, h2.tos.trans h1.tos, h2.hop_limit.trans h1.hop_limit, h2.opened.trans h1.opened, h2.idle.trans h1.idle, h2.ack_delay_ms.trans h1.ack_delay_ms, h2.rtt.trans h1.rtt, h2.rtt_config.trans h1.rtt_config, h2.congestion.trans h1.congestion, h2.karn.trans h1.karn, h2.send_cold.trans h1.send_cold, h2.tx_base_sum.trans h1.tx_base_sum, h2.tx_max_len.trans h1.tx_max_len, h2.reopen_from_tw.trans h1.reopen_from_tw, h2.recv_cold_urg.trans h1.recv_cold_urg, h2.recv_cold_cons.trans h1.recv_cold_cons, h2.ecn_en.trans h1.ecn_en, h2.ecn_red.trans h1.ecn_red, h2.ecn_cwr.trans h1.ecn_cwr, h2.ecn_th.trans h1.ecn_th, h2.outstanding_since.trans h1.outstanding_since, h2.probe_answered.trans h1.probe_answered, h2.settings.trans h1.settings,
   h2.recv_buffer.trans h1.recv_buffer, h2.early.trans h1.early, h2.last_send.trans h1.last_send⟩

private theorem coldMaskSound_of_coreW {Bf Rn : Type} {c1 c2 : conn.Conn Bf Rn}
    (hs : ColdMaskSound c1) (h : TwCoreW c1 c2) (hcm : c2.cold_mask = c1.cold_mask)
    (hec : c2.ecn.ece_owed = true → c1.ecn.ece_owed = true) : ColdMaskSound c2 :=
  coldMaskSound_of_fields_eq hs hcm h.tos h.hop_limit h.ecn_en (congrArg conn.Agreed.ecn h.agreed)
    (fun x => by rw [h.ecn_th] at x; exact x) hec h.ecn_cwr
    (congrArg conn.SendCold.urgent_active h.send_cold) (congrArg assemble.Runs.len h.early)
    (congrArg conn.Settings.algorithm h.settings) (congrArg assemble.Runs.len h.sacked) h.reopen_from_tw
    (congrArg (fun r => r.r1_advised) h.retrans) h.recv_cold_urg
    (congrArg conn.Agreed.stamps h.agreed) (congrArg conn.SendCold.prev_loss_end h.send_cold)
    (congrArg (fun g => g.recovery) h.congestion) h.state h.send_window

private theorem TwCoreEq.with_owes {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (ow : Bool) : TwCoreEq c1 { u with owes := ow } :=
  ⟨h.cold_mask, h.state, h.now, h.generation, h.bound, h.ends, h.reports, h.reset, h.agreed, h.recv,
   h.last_ack_sent, h.send_iss, h.send_una, h.send_next, h.send_max, h.send_fin, h.send_buf,
   h.send_wl1, h.send_wl2, h.send_window, h.sacked, h.nagle, h.cc, h.retrans, h.user_timeout_ms,
   h.keep_alive_ms, h.tos, h.hop_limit, h.opened, h.idle, h.ack_delay_ms, h.rtt, h.rtt_config,
   h.congestion, h.karn, h.send_cold, h.tx_base_sum, h.tx_max_len, h.reopen_from_tw,
   h.recv_cold_urg, h.recv_cold_cons, h.ecn_en, h.ecn_red, h.ecn_cwr, h.ecn_th,
   h.keep_alive_owed, h.probes_unanswered, h.keep_alive_from, h.outstanding_since, h.last_heard,
   h.probe_answered, h.has_rx_ack_window, h.last_rx_ack_window,
   h.settings, h.recv_buffer, h.early, h.last_send⟩

private theorem TwCoreEq.with_owes_ack {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (ow ao : Bool) : TwCoreEq c1 { u with owes := ow, incarnation.ack_owed := ao } :=
  ⟨h.cold_mask, h.state, h.now, h.generation, h.bound, h.ends, h.reports, h.reset, h.agreed, h.recv,
   h.last_ack_sent, h.send_iss, h.send_una, h.send_next, h.send_max, h.send_fin, h.send_buf,
   h.send_wl1, h.send_wl2, h.send_window, h.sacked, h.nagle, h.cc, h.retrans, h.user_timeout_ms,
   h.keep_alive_ms, h.tos, h.hop_limit, h.opened, h.idle, h.ack_delay_ms, h.rtt, h.rtt_config,
   h.congestion, h.karn, h.send_cold, h.tx_base_sum, h.tx_max_len, h.reopen_from_tw,
   h.recv_cold_urg, h.recv_cold_cons, h.ecn_en, h.ecn_red, h.ecn_cwr, h.ecn_th,
   h.keep_alive_owed, h.probes_unanswered, h.keep_alive_from, h.outstanding_since, h.last_heard,
   h.probe_answered, h.has_rx_ack_window, h.last_rx_ack_window,
   h.settings, h.recv_buffer, h.early, h.last_send⟩

private theorem TwCoreEq.with_challenge {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (ao : Bool) (ch : conn.ChallengeLimit) :
    TwCoreEq c1 { u with incarnation.ack_owed := ao, incarnation.challenge := ch } :=
  ⟨h.cold_mask, h.state, h.now, h.generation, h.bound, h.ends, h.reports, h.reset, h.agreed, h.recv,
   h.last_ack_sent, h.send_iss, h.send_una, h.send_next, h.send_max, h.send_fin, h.send_buf,
   h.send_wl1, h.send_wl2, h.send_window, h.sacked, h.nagle, h.cc, h.retrans, h.user_timeout_ms,
   h.keep_alive_ms, h.tos, h.hop_limit, h.opened, h.idle, h.ack_delay_ms, h.rtt, h.rtt_config,
   h.congestion, h.karn, h.send_cold, h.tx_base_sum, h.tx_max_len, h.reopen_from_tw,
   h.recv_cold_urg, h.recv_cold_cons, h.ecn_en, h.ecn_red, h.ecn_cwr, h.ecn_th,
   h.keep_alive_owed, h.probes_unanswered, h.keep_alive_from, h.outstanding_since, h.last_heard,
   h.probe_answered, h.has_rx_ack_window, h.last_rx_ack_window,
   h.settings, h.recv_buffer, h.early, h.last_send⟩

private theorem TwCoreEq.with_tw_again {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (hst : u.state = conn.State.TimeWait) (tm : conn.Timers) (twf : Bool) :
    TwCoreEq c1 { u with
      incarnation.state := conn.State.TimeWait, changed := true, incarnation.timers := tm,
      incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
      incarnation.tw_at_far := twf } :=
  ⟨h.cold_mask, hst.symm.trans h.state, h.now, h.generation, h.bound, h.ends, h.reports, h.reset, h.agreed, h.recv,
   h.last_ack_sent, h.send_iss, h.send_una, h.send_next, h.send_max, h.send_fin, h.send_buf,
   h.send_wl1, h.send_wl2, h.send_window, h.sacked, h.nagle, h.cc, h.retrans, h.user_timeout_ms,
   h.keep_alive_ms, h.tos, h.hop_limit, h.opened, h.idle, h.ack_delay_ms, h.rtt, h.rtt_config,
   h.congestion, h.karn, h.send_cold, h.tx_base_sum, h.tx_max_len, h.reopen_from_tw,
   h.recv_cold_urg, h.recv_cold_cons, h.ecn_en, h.ecn_red, h.ecn_cwr, h.ecn_th,
   h.keep_alive_owed, h.probes_unanswered, h.keep_alive_from, h.outstanding_since, h.last_heard,
   h.probe_answered, h.has_rx_ack_window, h.last_rx_ack_window,
   h.settings, h.recv_buffer, h.early, h.last_send⟩

private theorem TwCoreEq.with_tw_fin {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (hst : u.state = conn.State.TimeWait) (tm : conn.Timers) (twf : Bool) :
    TwCoreEq c1 { u with
      incarnation.state := conn.State.TimeWait, changed := true, incarnation.ack_owed := true,
      incarnation.timers := tm, incarnation.keep_alive_at := seq.FAR,
      incarnation.user_timeout_at := seq.FAR, incarnation.tw_at_far := twf } :=
  ⟨h.cold_mask, hst.symm.trans h.state, h.now, h.generation, h.bound, h.ends, h.reports, h.reset, h.agreed, h.recv,
   h.last_ack_sent, h.send_iss, h.send_una, h.send_next, h.send_max, h.send_fin, h.send_buf,
   h.send_wl1, h.send_wl2, h.send_window, h.sacked, h.nagle, h.cc, h.retrans, h.user_timeout_ms,
   h.keep_alive_ms, h.tos, h.hop_limit, h.opened, h.idle, h.ack_delay_ms, h.rtt, h.rtt_config,
   h.congestion, h.karn, h.send_cold, h.tx_base_sum, h.tx_max_len, h.reopen_from_tw,
   h.recv_cold_urg, h.recv_cold_cons, h.ecn_en, h.ecn_red, h.ecn_cwr, h.ecn_th,
   h.keep_alive_owed, h.probes_unanswered, h.keep_alive_from, h.outstanding_since, h.last_heard,
   h.probe_answered, h.has_rx_ack_window, h.last_rx_ack_window,
   h.settings, h.recv_buffer, h.early, h.last_send⟩

private def twRcvNxt {Bf Rn : Type} (row : conn.Conn Bf Rn) : UInt32 :=
  UInt32.ofNat row.recv.next.val

private def twRcvWnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  row.recv.edge.val - row.recv.next.val

private def twInWin {Bf Rn : Type} (row : conn.Conn Bf Rn) (segSpec : TcpProtoSpec.Segment) : Bool :=
  acceptable (twRcvNxt row) (twRcvWnd row) segSpec

private def twTsVal (inc : Inc Msg) (segSpec : TcpProtoSpec.Segment) : Option UInt32 :=
  if tsOkNow inc.agreed inc.proto then (segSpec.tsValues.map (·.1)).head? else none

private def twRstEcho (segSpec : TcpProtoSpec.Segment) : Option UInt32 :=
  if segSpec.header.flags.rst then (segSpec.tsValues.map (·.2)).head? else none

private def twInv {Bf Rn : Type} (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment) (now1 : U64) : Bool :=
  match row.agreed.stamps, seg.stamps with
  | .On, some _ => !segSpec.header.flags.rst && decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
  | _, _ => false

/-- The CE mark is honored exactly when `arrive_open_general_with` sets `ece_owed` on an
accepted, processed segment: CE on an ECN row, no RST, acceptable, action `.process`. -/
private def twCeHon {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (segSpec : TcpProtoSpec.Segment)
    (act : RxAction) : Bool :=
  dgCeBit dg && !segSpec.header.flags.rst && (match row.agreed.ecn with | .On => true | .Off => false) &&
    (act == .process) && twInWin row segSpec

private def twPawsBool {Bf Rn : Type} (c1 : conn.Conn Bf Rn) (seg : arrive.Seg) : Bool :=
  if ((seg.flags &&& arrive.RST) != 0#u8) then false
  else match c1.agreed.stamps, seg.stamps with
    | .On, some (v, _) =>
      lt32 (UInt32.ofNat v.val) (UInt32.ofNat c1.ts_recent.val) &&
      decide (c1.now.val - c1.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs)
    | _, _ => false

/-- The verdict `rxEffect` gives: PAWS, then the window test. -/
private def twVerdW {Bf Rn : Type} (row c1 : conn.Conn Bf Rn) (seg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment) : PawsVerdict :=
  if twPawsBool c1 seg then .rejectSendAck else if twInWin row segSpec then .accept else .outsideWindow

/-- A non-RST segment without a TSopt on a row that negotiated timestamps
(`arrive_open_general_with` drops it silently, RFC 7323 section 3.2). -/
private def twMiss {Bf Rn : Type} (c1 : conn.Conn Bf Rn) (seg : arrive.Seg) : Bool :=
  !((seg.flags &&& arrive.RST) != 0#u8) && (match c1.agreed.stamps with | .On => true | .Off => false) &&
    seg.stamps.isNone

private def twVerd {Bf Rn : Type} (row c1 : conn.Conn Bf Rn) (seg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment) : PawsVerdict :=
  if twMiss c1 seg then .dropMissingTs else twVerdW row c1 seg segSpec

private def twChallengeSuppressed {Bf Rn : Type} (row c1 : conn.Conn Bf Rn)
    (seg : arrive.Seg) (segment : TcpProtoSpec.Segment) (action : RxAction) : Bool :=
  (action == .dropSilent) && !TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c1 &&
    (if segment.header.flags.rst then
      segment.header.seq != twRcvNxt row &&
        decide (rstInCurrentWindow 0 (twRcvWnd row)
          ((segment.header.seq - twRcvNxt row).toNat : Int))
    else segment.header.flags.syn && !twMiss c1 seg && !twPawsBool c1 seg)

private def twMkRx {Bf Rn : Type} (row c1 : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (segSpec : TcpProtoSpec.Segment) (rs : ReceiveState) (act : RxAction) : Rx :=
  { t := now1.val, bytes := tcpOcts bytes.val,
    arrival := dgArrival dg net segSpec,
    d := { rcvNxt := twRcvNxt row, rcvWnd := twRcvWnd row, inWindow := twInWin row segSpec,
           tsVal := twTsVal inc segSpec, invalidate := twInv row seg segSpec now1,
           rstEcho := twRstEcho segSpec, verdict := twVerd row c1 seg segSpec, action := act,
           queued := rs.queued, rttSampleTicks := none, ceHonored := twCeHon row dg segSpec act,
           timestampOffer := row.settings.offer_timestamps,
           throttled := twChallengeSuppressed row c1 seg segSpec act } }

private theorem twMkRx_policy_read {Bf Rn : Type} (row c1 : conn.Conn Bf Rn)
    (now : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (spec : TcpProtoSpec.Segment) (recv : ReceiveState) (action : RxAction) :
    let x := twMkRx row c1 now inc dg net bytes seg spec recv action
    x.d.timestampOffer = row.settings.offer_timestamps ∧ x.d.hostThrottled = false ∧
      (x.d.throttled = true → TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c1 = false) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [twMkRx, twChallengeSuppressed, Bool.and_eq_true, Bool.not_eq_true']
  exact fun selected => selected.1.2

/-- The row `arrive_open_general_with` returns after `arrive_text` gave `c6`: an
unacceptable segment in the zero-window allowance owes an ACK, and the row owes
whenever anything is owed. -/
private def twOweTail {Bf Rn : Type} (inw : Bool) (c6 : conn.Conn Bf Rn) :
    conn.Conn Bf Rn :=
  let c7 := if !inw && (match c6.incarnation.state with | .Closed => false | _ => true)
            then { c6 with incarnation.ack_owed := true } else c6
  let unsentPos : Bool :=
    decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
  let shouldOwe : Bool :=
    c7.incarnation.ack_owed || unsentPos ||
    (match c7.incarnation.send.fin with | .None => false | _ => true) ||
    (match c7.incarnation.resend with | .No => false | _ => true) ||
    (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
    decide (c7.incarnation.send.next = c7.incarnation.send.iss)
  if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
  then { c7 with owes := true } else c7

/-- On a TIME-WAIT row whose FIN is sent, the tail always owes. -/
private theorem twOweTail_tw {Bf Rn : Type} (inw : Bool) {c6 : conn.Conn Bf Rn}
    (hst : c6.incarnation.state = conn.State.TimeWait) {at' : U64} (hfin : c6.incarnation.send.fin = conn.Fin.Sent at') :
    ∃ ao7 : Bool, twOweTail inw c6 = { c6 with owes := true, incarnation.ack_owed := ao7 } ∧
      (c6.incarnation.ack_owed = true → ao7 = true) ∧ (inw = false → ao7 = true) := by
  unfold twOweTail
  cases inw
  · refine ⟨true, ?_, fun _ => rfl, fun _ => rfl⟩
    simp [hst, hfin, conn.Conn.state, conn.Conn.send]
  · refine ⟨c6.incarnation.ack_owed, ?_, id, fun h => by cases h⟩
    simp [hst, hfin, conn.Conn.state, conn.Conn.send]
    rw [← hst]

private def TwBranchResult {Bf Rn : Type} (config : memory.Config) (key : Std.Array U8 32#usize)
    (row c1 c' : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segSpec : TcpProtoSpec.Segment) : Prop :=
  ∃ x : Rx,
    x.t = now1.val ∧
    x.bytes = tcpOcts bytes.val ∧
    x.arrival = dgArrival dg net segSpec ∧
    (x.seg.isSyn = false ∨ x.d.action ≠ .process) ∧
    RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto x ∧
    AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.received x]) inc.agreed ∧
    (∃ rs, receiveState inc.agreed inc.proto = some rs ∧ x.d.queued = rs.queued ∧ rs.finDone = true) ∧
    (x.d.timestampOffer = row.settings.offer_timestamps ∧ x.d.hostThrottled = false ∧
      (x.d.throttled = true → TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c1 = false)) ∧
    (((x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process) ∧
      TwStayRel row c' now1 inc x) ∨
     (x.d.action = .reset ∧ TwResetRel row c' now1))

private structure TwBranchEnv {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config) (key : Std.Array U8 32#usize)
    (row c1 c2 c' : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (segSpec : TcpProtoSpec.Segment) (rs : ReceiveState) : Prop where
  h2g : TwPre2GHyp row inc seg segSpec
  hB : 4294967296 ≤ row.recv.next.val
  hrx_lim : row.recv.next.val < seq.LIMIT.val
  huna_lim : row.send.una.val < seq.LIMIT.val
  hW_le : row.recv.edge.val - row.recv.next.val ≤ 1073741824
  hnxt_edge : row.recv.next.val ≤ row.recv.edge.val
  hmaxw_le : row.send.max_window.val ≤ 1073725440
  hsh_snd : row.agreed.send_shift.val ≤ 14
  hch_le0 : row.challenge.count.val ≤ row.settings.challenge_limit.val
  huna_max : row.send.una = row.send.max
  hiss_lo : seq.CYCLE.val ≤ row.send.iss.val
  hiss_una : row.send.iss.val ≤ row.send.una.val
  hiss_lt_una : row.send.iss.val < row.send.una.val
  htext_le : seg.text.val ≤ 65535
  hph_sync : phase inc.agreed inc.proto = .synchronized
  hpf_eq : peerFinSeq inc.agreed inc.proto = some (UInt32.ofNat row.recv.next.val - 1)
  hsnd_iss : (sndState inc.agreed inc.proto).iss = some (UInt32.ofNat row.send.iss.val)
  hsnd_una : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val
  hsnd_nxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val
  hsnd_mw : (sndState inc.agreed inc.proto).maxWnd = row.send.max_window.val
  huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
  hsnd_sh_eq : sndShiftNow inc.agreed inc.proto = inc.agreed.sndShift
  hag_snd : inc.agreed.sndShift = row.agreed.send_shift.val
  hseq_s : segSpec.header.seq = UInt32.ofNat seg.seq.val
  hack_s : segSpec.header.ack = UInt32.ofNat seg.ack.val
  hwin_s : segSpec.header.window = UInt16.ofNat seg.window.val
  htxt_s : seg.text.val = segSpec.data.length
  hfl_fin : segSpec.header.flags.fin = ((seg.flags &&& arrive.FIN) != 0#u8)
  hfl_syn : segSpec.header.flags.syn = ((seg.flags &&& arrive.SYN) != 0#u8)
  hfl_rst : segSpec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8)
  hfl_ack : segSpec.header.flags.ack = ((seg.flags &&& arrive.ACK) != 0#u8)
  hfl_cwr : segSpec.header.flags.cwr = ((seg.flags &&& arrive.CWR) != 0#u8)
  hsegLen_eq : segSpec.segLen =
    seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
      (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
  hc1_st : c1.state = conn.State.TimeWait
  hc1_rfin : c1.recv.fin = true
  hc1_fin : ∃ at', c1.send.fin = conn.Fin.Sent at'
  hc1_rxl : c1.recv.next.val < seq.LIMIT.val
  hc1_una : c1.send.una.val < seq.LIMIT.val
  hc1_sh : c1.agreed.send_shift.val ≤ 14
  hc1_pres : TwPreserved row c1 now1
  hc1_step : TwLiveStep row c1 now1
  hc1_idle : c1.timers.idle = seq.FAR ∧ c1.keep_alive_at = seq.FAR ∧
    c1.user_timeout_at = seq.FAR ∧
    (c1.keep_alive_owed = conn.KeepAlive.No ∨ c1.keep_alive_owed = row.keep_alive_owed)
  hc1_def : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  hc1_reset : c1.reset = conn.Reset.None
  hc1_sound : ColdMaskSound c1
  hc1_times : c1.keep_alive_from.val ≤ now1.val ∧
    c1.outstanding_since.val ≤ now1.val ∧ c1.last_heard.val ≤ now1.val
  hrs : receiveState inc.agreed inc.proto = some rs
  hrs_fd : rs.finDone = true
  hAg0 : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
    (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted inc.proto inc.agreed
  hecn_ece0 : eceOn inc.proto = true → row.ecn.ece_owed = true
  hce_f : c' = c2
  hseg_isSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isSyn = false
  hseg_isInitSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isInitialSyn = false
  hts_las_sync : row.agreed.stamps = conn.Stamps.On →
    ∀ tc0, tsState inc.agreed inc.proto = some tc0 →
      row.last_ack_sent.val ≤ row.recv.next.val ∧
      row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824
  hpaws_rxEff : ∀ act,
    (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)).1 = twVerdW row c1 seg segSpec ∧
    (row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        match seg.stamps with
        | none =>
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
        | some (v, _) =>
          if ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
          then
            tc.st.tsRecent = UInt32.ofNat v.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = now1.val ∧
            tc.st.tsRecentValid = true
          else
            tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
            (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val))
  hmk_recvOk : ∀ act,
    (segSpec.isSyn = false ∨ act ≠ .process) →
    (act = .process → segSpec.header.flags.rst = false) →
    ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) →
    RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)
  hrst_echo_acc : ∀ act,
    rstEchoAccepted (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) = true
  hmw_non_proc : ∀ act, act ≠ .process →
    (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)])).maxWnd =
      row.send.max_window.val
  hece_non_proc : ∀ act, act ≠ .process →
    (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = false →
    eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = true →
    row.ecn.ece_owed = true
  hfinish_stay : ∀ act,
    (act = .dropSilent ∨ act = .replyAck ∨ act = .process) →
    (segSpec.isSyn = false ∨ act ≠ .process) →
    (act = .process → segSpec.header.flags.rst = false) →
    ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) →
    TwStayPre row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) →
    (act = .process → (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = true →
      c2.ecn.ece_owed = true) →
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec
  hmk_stay : ∀ (act : RxAction) (_ : TwCoreEq c1 c2)
    (_ : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)])).maxWnd)
    (_ : c2.send.max_window.val ≤ 1073725440)
    (_ : c2.challenge.count.val ≤ c2.settings.challenge_limit.val)
    (_ : c2.ecn.ece_owed = c1.ecn.ece_owed)
    (_ : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = false →
      eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = true → c2.ecn.ece_owed = true)
    (_ : c2.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
        tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val))
    (_ : c1.owes = true → c2.owes = true)
    (_ : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c2)
    (_ : c1.ack_owed = true → c2.ack_owed = true)
    (_ : c2.timers.retransmit = c1.timers.retransmit ∨ c2.timers.retransmit = seq.FAR)
    (_ : c2.timers.ack = c1.timers.ack ∨ (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true))
    (_ : c2.timers.persist = c1.timers.persist ∨ c2.timers.persist = seq.FAR)
    (_ : c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
      c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val))
    (_ : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR)
    (_ : c2.timers.wake.val =
      min c2.timers.retransmit.val (min c2.timers.ack.val
        (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))))
    (_ : act ≠ .process) (_ : act = .replyAck → c2.ack_owed = true)
    (_ : TwChallengeWrite row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)),
    TwStayPre row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)
  hts_unchanged : ∀ act, act ≠ .process →
    row.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
  howed_of_owes_true : ∀ (act : RxAction), c2.owes = true →
    owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c2
  howed_of_dropSilent : (row.owes = true → c2.owes = true) →
    (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) →
    owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent)]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c2
  htw_unchanged : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
    restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) = false →
    c1.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
    c1.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val)
  htw_restarted : ∀ act (tm : conn.Timers), (segSpec.isSyn = false ∨ act ≠ .process) →
    restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) = true →
    tm.retransmit = seq.FAR → tm.ack = seq.FAR → tm.persist = seq.FAR → tm.idle = seq.FAR →
    tm.time_wait.val = min (now1.val + 2 * mslMs) seq.FAR.val → tm.wake = tm.time_wait →
    (tm.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
     decide (now1.val + 2 * mslMs = seq.FAR.val) =
       decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val)) ∧
    tm.wake.val = min tm.retransmit.val (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))

/-- What `note_timestamp` leaves on the row `cX` it runs on (after `arrive_ack_with` and
`heard` on the ACK `Go` path): every field but the timestamp pair is unchanged, and the
timestamp pair is the RFC's after the processed arrival. -/
private structure TwTsSummary {Bf Rn : Type} (row c1 cX cTs : conn.Conn Bf Rn) (now1 : U64)
    (inc : Inc Msg) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (segSpec : TcpProtoSpec.Segment) (rs : ReceiveState) : Prop where
  core : TwCoreEq cX cTs
  mw : cTs.send.max_window = cX.send.max_window
  ch : cTs.challenge = cX.challenge
  ece : cTs.ecn.ece_owed = cX.ecn.ece_owed
  ow : cTs.owes = cX.owes
  ao : cTs.ack_owed = cX.ack_owed
  tim : cTs.timers = cX.timers
  twf : cTs.incarnation.tw_at_far = cX.incarnation.tw_at_far
  kaa : cTs.keep_alive_at = cX.keep_alive_at
  uta : cTs.user_timeout_at = cX.user_timeout_at
  ts : cTs.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)]) = some tc →
      tc.st.tsRecent = UInt32.ofNat cTs.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat cTs.last_ack_sent.val ∧
      tc.lastRecordMs = cTs.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < cTs.now.val - cTs.recv_cold.ts_recent_at.val)

private theorem tw_mk_stay_gen {Bf Rn : Type}
    {row c1 c2 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {x : Rx}
    (hc1_pres : TwPreserved row c1 now1)
    (hc1_step : TwLiveStep row c1 now1)
    (hc1_reset : c1.reset = conn.Reset.None)
    (hc1_def : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hc1_times : c1.outstanding_since.val ≤ now1.val)
    (hcore : TwCoreW c1 c2)
    (hdef2 : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hsound2 : ColdMaskSound c2)
    (hkao2 : c2.keep_alive_owed = conn.KeepAlive.No ∨ c2.keep_alive_owed = row.keep_alive_owed)
    (htimes2 : c2.keep_alive_from.val ≤ now1.val ∧ c2.last_heard.val ≤ now1.val)
    (hmw_eq : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd)
    (hmw_le : c2.send.max_window.val ≤ 1073725440)
    (hch_le : c2.challenge.count.val ≤ c2.settings.challenge_limit.val)
    (he_ec_imp : x.d.ceHonored = false →
      eceOn (inc.proto ++ [.received x]) = true → c2.ecn.ece_owed = true)
    (hts_s : c2.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
        tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val))
    (how_m : c1.owes = true → c2.owes = true)
    (how_r : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c2)
    (hack_m : c1.ack_owed = true → c2.ack_owed = true)
    (hretx_e : c2.timers.retransmit = c1.timers.retransmit ∨ c2.timers.retransmit = seq.FAR)
    (hack_e : c2.timers.ack = c1.timers.ack ∨ (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true))
    (hper_e : c2.timers.persist = c1.timers.persist ∨ c2.timers.persist = seq.FAR)
    (htw_e : c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
      c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val))
    (hid_f : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR)
    (hwk : c2.timers.wake.val =
      min c2.timers.retransmit.val (min c2.timers.ack.val
        (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))))
    (hrx2 : (x.d.action = .process ∧ x.seg.header.flags.ack = true ∧ c2.has_rx_ack_window = true ∧
        UInt16.ofNat c2.last_rx_ack_window.val = x.seg.header.window) ∨
      (x.d.action ≠ .process ∧ c2.has_rx_ack_window = c1.has_rx_ack_window ∧
        c2.last_rx_ack_window = c1.last_rx_ack_window))
    (halive2 : (x.d.action = .process ∧ c1.idle = conn.Idle.On ∧ c2.probes_unanswered = 0#u8 ∧
        c2.last_heard = now1 ∧ c2.keep_alive_from = now1 ∧ c2.keep_alive_owed = conn.KeepAlive.No) ∨
      ((x.d.action = .process → c1.idle = conn.Idle.Off) ∧
        c2.probes_unanswered = c1.probes_unanswered ∧ c2.last_heard = c1.last_heard ∧
        c2.keep_alive_from = c1.keep_alive_from ∧ c2.keep_alive_owed = c1.keep_alive_owed))
    (hao_r : x.d.action = .replyAck → c2.ack_owed = true)
    (hao_t : x.d.action = .process → x.d.verdict = .outsideWindow → c2.ack_owed = true)
    (hecn2 : (x.d.ceHonored = true ∧ c2.ecn.ece_owed = true) ∨
      (x.d.ceHonored = false ∧ x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧
        row.agreed.ecn = conn.Ecn.On ∧ c2.ecn.ece_owed = false) ∨
      (x.d.ceHonored = false ∧
        ¬ (x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
        c2.ecn.ece_owed = c1.ecn.ece_owed))
    (hchw : TwChallengeWrite row c2 now1 inc x) :
    TwStayPre row c2 now1 inc x :=
  { state := hcore.state.trans hc1_pres.state,
    now := hcore.now.trans hc1_pres.now,
    generation := hcore.generation.trans hc1_pres.generation,
    bound := hcore.bound.trans hc1_pres.bound,
    ends := hcore.ends.trans hc1_pres.ends,
    reports := hcore.reports.trans hc1_pres.reports,
    reset := hcore.reset.trans hc1_reset,
    agreed := hcore.agreed.trans hc1_pres.agreed,
    recv := hcore.recv.trans hc1_pres.recv,
    recv_buffer := hcore.recv_buffer.trans hc1_pres.recv_buffer,
    early := hcore.early.trans hc1_pres.early,
    settings := hcore.settings.trans hc1_pres.settings,
    last_ack_sent := hcore.last_ack_sent.trans hc1_pres.last_ack_sent,
    send_iss := hcore.send_iss.trans (congrArg (fun s => s.iss) hc1_pres.send),
    send_una := hcore.send_una.trans (congrArg (fun s => s.una) hc1_pres.send),
    send_next := hcore.send_next.trans (congrArg (fun s => s.next) hc1_pres.send),
    send_max := hcore.send_max.trans (congrArg (fun s => s.max) hc1_pres.send),
    send_fin := hcore.send_fin.trans (congrArg (fun s => s.fin) hc1_pres.send),
    send_buf := hcore.send_buf.trans hc1_pres.send_buffer,
    send_wl1 := hcore.send_wl1.trans (congrArg (fun s => s.wl1) hc1_pres.send),
    send_wl2 := hcore.send_wl2.trans (congrArg (fun s => s.wl2) hc1_pres.send),
    send_window := hcore.send_window.trans (congrArg (fun s => s.window) hc1_pres.send),
    send_max_window_eq := hmw_eq,
    send_max_window_le := hmw_le,
    sacked := hcore.sacked.trans hc1_pres.sacked,
    nagle := hcore.nagle.trans hc1_pres.nagle,
    cc := hcore.cc.trans hc1_pres.cc,
    retrans := hcore.retrans.trans hc1_pres.retrans,
    user_timeout_ms := hcore.user_timeout_ms.trans hc1_pres.user_timeout_ms,
    keep_alive_ms := hcore.keep_alive_ms.trans hc1_pres.keep_alive_ms,
    tos := hcore.tos.trans hc1_pres.tos,
    hop_limit := hcore.hop_limit.trans hc1_pres.hop_limit,
    opened := hcore.opened.trans hc1_pres.opened,
    idle := hcore.idle.trans hc1_pres.idle,
    ack_delay_ms := hcore.ack_delay_ms.trans hc1_pres.ack_delay_ms,
    challenge_le := hch_le,
    rtt := hcore.rtt.trans hc1_pres.rtt,
    rtt_config := hcore.rtt_config.trans hc1_pres.rtt_config,
    congestion := hcore.congestion.trans hc1_pres.congestion,
    karn := hcore.karn.trans hc1_pres.karn,
    send_cold := hcore.send_cold.trans hc1_pres.send_cold,
    tx_base_sum := hcore.tx_base_sum.trans hc1_pres.tx_base_sum,
    tx_max_len := hcore.tx_max_len.trans hc1_pres.tx_max_len,
    reopen_from_tw := hcore.reopen_from_tw.trans (congrArg (fun r => r.from_tw) hc1_pres.reopen),
    recv_cold_urg := hcore.recv_cold_urg.trans (congrArg (fun r => r.urgent_signaled) hc1_pres.recv_cold),
    recv_cold_cons := hcore.recv_cold_cons.trans (congrArg (fun r => r.consumed) hc1_pres.recv_cold),
    ecn_red := hcore.ecn_red.trans hc1_pres.ecn_red,
    ecn_cwr := hcore.ecn_cwr.trans hc1_pres.ecn_cwr,
    ecn_ece_non_ce := he_ec_imp,
    ts_sync' := hts_s,
    cold_def_eq := hdef2.trans hc1_def,
    cold_sound := hsound2,
    owes_mono := fun h => how_m (hc1_step.owes_mono h),
    owed_ready := how_r,
    ack_owed_mono := fun h => hack_m (hc1_step.ack_owed_mono h),
    retx_eq_or_far := hretx_e.elim (fun h => hc1_step.retx_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr,
    ack_eq_or_owed := hack_e.elim
      (fun h => hc1_step.ack_eq_or_owed.elim
        (fun h0 => Or.inl (h.trans h0))
        (fun ⟨h0, ha, ho⟩ => Or.inr ⟨h.trans h0, hack_m ha, how_m ho⟩))
      Or.inr,
    persist_eq_or_far := hper_e.elim (fun h => hc1_step.persist_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr,
    tw_exact := htw_e,
    idle_far := ⟨hid_f.1, hid_f.2.1, hid_f.2.2, hkao2⟩,
    wake_eq := hwk,
    times_le := ⟨htimes2.1, by rw [hcore.outstanding_since]; exact hc1_times, htimes2.2⟩,
    probe_answered := hcore.probe_answered.trans hc1_step.same.2.2.2.2.1,
    rx_ack := hrx2.imp id (fun ⟨h0, h1, h2⟩ =>
      ⟨h0, h1.trans hc1_step.same.2.2.2.2.2.1, h2.trans hc1_step.same.2.2.2.2.2.2⟩),
    alive := halive2.imp
      (fun ⟨h0, h1, h2⟩ => ⟨h0, hc1_pres.idle.symm.trans h1, h2⟩)
      (fun ⟨h0, h1, h2, h3, h4⟩ => ⟨fun hp => hc1_pres.idle.symm.trans (h0 hp),
        h1.trans hc1_step.same.1, h2.trans hc1_step.same.2.1, h3.trans hc1_step.same.2.2.1,
        h4.trans hc1_step.same.2.2.2.1⟩),
    ack_owed_reply := hao_r,
    ack_owed_outside := hao_t,
    ecn_ece := hecn2.imp id (Or.imp id (fun ⟨h0, h1, h2⟩ =>
      ⟨h0, h1, h2.trans hc1_pres.ecn_ece⟩)),
    last_send := hcore.last_send.trans hc1_pres.last_send,
    challenge_write := hchw }

/-- The ordinary slot observations suffice for a stale receive that leaves the
ticked TIME-WAIT row untouched. -/
theorem timeWait_silent_stay {Bf Rn : Type}
    {row ticked : conn.Conn Bf Rn} {now : U64} {inc : Inc Msg} {x : Rx}
    (step : TwLiveStep row ticked now) (silent : x.d.action = .dropSilent)
    (quietCe : x.d.ceHonored = false) (xTime : x.t = now.val)
    (reset : row.reset = .None) (cold : ColdMaskSound row)
    (rowIdle : row.timers.idle = seq.FAR) (rowKa : row.keep_alive_at = seq.FAR)
    (rowUt : row.user_timeout_at = seq.FAR)
    (fromTime : row.keep_alive_from.val ≤ row.now.val)
    (outTime : row.outstanding_since.val ≤ row.now.val)
    (heardTime : row.last_heard.val ≤ row.now.val) (clock : row.now.val ≤ now.val)
    (maxWindow : row.send.max_window.val = (sndState inc.agreed inc.proto).maxWnd)
    (windowBound : row.send.max_window.val ≤ 1073725440)
    (challengeBound : row.challenge.count.val ≤ row.settings.challenge_limit.val)
    (oldWindow : (sndState inc.agreed inc.proto).iss.isSome = true)
    (noFlight : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (phase : phase inc.agreed inc.proto = .synchronized)
    (timeWait : timeWait inc.agreed inc.proto = true)
    (wait : row.timers.time_wait.val = min (twAnchor inc.agreed inc.proto + 2 * mslMs) seq.FAR.val)
    (waitAtFar : row.incarnation.tw_at_far = decide (twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val))
    (ece : eceOn inc.proto = true → row.ecn.ece_owed = true)
    (invalidate : InvalidateOk inc.agreed inc.proto x)
    (timestamp : row.agreed.stamps = .On →
      ∃ c, tsState inc.agreed inc.proto = some c ∧ c.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        c.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧ c.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (c.st.tsRecentValid = false → tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val)) :
    TwStayRel row ticked now inc x := by
  have notProcess : x.d.action ≠ .process := by rw [silent]; decide
  obtain ⟨from', out', heard'⟩ := step.times_le fromTime outTime heardTime clock
  have idle' : ticked.timers.idle = seq.FAR ∧ ticked.keep_alive_at = seq.FAR ∧
      ticked.user_timeout_at = seq.FAR ∧
      (ticked.keep_alive_owed = .No ∨ ticked.keep_alive_owed = row.keep_alive_owed) := by
    rcases step.idle_eq_or_far with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a.trans rowIdle, b.trans rowKa, c.trans rowUt, Or.inr d⟩
    · exact ⟨a, b, c, Or.inl d⟩
  have window' := (sndState_snoc_tw (x := x) oldWindow noFlight (Or.inr notProcess)).2.2.2.2
  have windowEq : (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd =
      (sndState inc.agreed inc.proto).maxWnd := by
    have noProcess : (x.d.action == .process) = false := by rw [silent]; rfl
    simpa only [noProcess, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using window'
  have after := (state_snoc_tw (x := x) timeWait phase oldWindow noFlight (Or.inr notProcess)).1
  have anchor := twAnchor_snoc_received_stay inc.agreed inc.proto x timeWait after
  have anchored : twAnchor inc.agreed (inc.proto ++ [.received x]) = twAnchor inc.agreed inc.proto := by
    rw [anchor]
    simp [restartsTimeWait, silent]
  have waiting : ticked.timers.time_wait.val =
        min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
      ticked.incarnation.tw_at_far =
        decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val) := by
    rw [anchored, step.pres.time_wait]
    have flag : ticked.incarnation.tw_at_far = row.incarnation.tw_at_far := step.pres.tw_at_far
    rw [flag]
    exact ⟨wait, waitAtFar⟩
  have ready : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) → RowReadyOrDeferred ticked := by
    rw [owedReplies_snoc_tw (x := x) phase, silent]
    intro owes before
    exact (before owes).imp step.owes_mono (by rw [step.cold_def_eq]; exact id)
  have ts : ticked.agreed.stamps = .On →
      ∀ c, tsState inc.agreed (inc.proto ++ [.received x]) = some c →
        c.st.tsRecent = UInt32.ofNat ticked.ts_recent.val ∧
        c.st.lastAckSent = UInt32.ofNat ticked.last_ack_sent.val ∧
        c.lastRecordMs = ticked.recv_cold.ts_recent_at.val ∧
        (c.st.tsRecentValid = false → tsIdleLimitMs < ticked.now.val - ticked.recv_cold.ts_recent_at.val) := by
    rw [step.pres.agreed, step.pres.ts_recent, step.pres.last_ack_sent, step.pres.recv_cold, step.pres.now]
    intro enabled after seen
    obtain ⟨prior, read, recent, lastAck, recorded, age⟩ := timestamp enabled
    have old : prior.st.tsRecentValid = false → tsIdleLimitMs < x.t - prior.lastRecordMs := by
      intro invalid
      rw [xTime, recorded]
      exact (age invalid).trans_le (Nat.sub_le_sub_right clock _)
    obtain ⟨updated, readUpdated, recent', lastAck', recorded', age'⟩ :=
      timeWait_silent_timestamp silent read invalidate old
    rw [seen] at readUpdated
    obtain rfl := Option.some.inj readUpdated
    refine ⟨recent'.trans recent, lastAck'.trans lastAck, recorded'.trans recorded, fun invalid => ?_⟩
    simpa only [xTime, recorded', recorded] using age' invalid
  have eceKept : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
    rw [eceOn_snoc_received, quietCe]
    simp [silent]
  have se : ticked.settings = row.settings := step.pres.settings
  have pre := tw_mk_stay_gen (x := x) step.pres step (step.pres.reset.trans reset) step.cold_def_eq
    out' (TwCoreEq.refl ticked).toW rfl (step.cold_sound cold) idle'.2.2.2 ⟨from', heard'⟩
    (by rw [step.pres.send, windowEq]; exact maxWindow)
    (by rwa [step.pres.send]) (by rwa [step.pres.challenge, se])
    (fun _ seen => by rw [step.pres.ecn_ece]; exact ece (eceKept ▸ seen))
    ts id ready id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) waiting
    ⟨idle'.1, idle'.2.1, idle'.2.2.1⟩ step.wake_eq
    (Or.inr ⟨notProcess, rfl, rfl⟩)
    (Or.inr ⟨fun process => (notProcess process).elim, rfl, rfl, rfl, rfl⟩)
    (fun reply => by rw [silent] at reply; cases reply)
    (fun process _ => (notProcess process).elim)
    (Or.inr (Or.inr ⟨quietCe, fun p => notProcess p.1, rfl⟩))
    (Or.inl step.pres.challenge)
  exact pre.to_rel (fun mark => by rw [quietCe] at mark; cases mark)
    (fun mark => by rw [quietCe] at mark; cases mark)

private theorem tw_mk_stay {Bf Rn : Type}
    {row c1 c2 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (hc1_pres : TwPreserved row c1 now1)
    (hc1_step : TwLiveStep row c1 now1)
    (hc1_reset : c1.reset = conn.Reset.None)
    (hc1_sound : ColdMaskSound c1)
    (hc1_def : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hc1_idle : c1.timers.idle = seq.FAR ∧ c1.keep_alive_at = seq.FAR ∧
      c1.user_timeout_at = seq.FAR ∧
      (c1.keep_alive_owed = conn.KeepAlive.No ∨ c1.keep_alive_owed = row.keep_alive_owed))
    (hc1_times : c1.keep_alive_from.val ≤ now1.val ∧
      c1.outstanding_since.val ≤ now1.val ∧ c1.last_heard.val ≤ now1.val)
    (act : RxAction) (hcore : TwCoreEq c1 c2)
    (hmw_eq : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)])).maxWnd)
    (hmw_le : c2.send.max_window.val ≤ 1073725440)
    (hch_le : c2.challenge.count.val ≤ c2.settings.challenge_limit.val)
    (he_ec_eq : c2.ecn.ece_owed = c1.ecn.ece_owed)
    (he_ec_imp : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = false →
      eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = true → c2.ecn.ece_owed = true)
    (hts_s : c2.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
        tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val))
    (how_m : c1.owes = true → c2.owes = true)
    (how_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c2)
    (hack_m : c1.ack_owed = true → c2.ack_owed = true)
    (hretx_e : c2.timers.retransmit = c1.timers.retransmit ∨ c2.timers.retransmit = seq.FAR)
    (hack_e : c2.timers.ack = c1.timers.ack ∨ (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true))
    (hper_e : c2.timers.persist = c1.timers.persist ∨ c2.timers.persist = seq.FAR)
    (htw_e : c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
      c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val))
    (hid_f : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR)
    (hwk : c2.timers.wake.val =
      min c2.timers.retransmit.val (min c2.timers.ack.val
        (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))))
    (hnp : act ≠ .process) (hao_r : act = .replyAck → c2.ack_owed = true)
    (hchw : TwChallengeWrite row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)) :
    TwStayPre row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) :=
  tw_mk_stay_gen hc1_pres hc1_step hc1_reset hc1_def hc1_times.2.1 hcore.toW
    (by rw [hcore.cold_mask])
    (coldMaskSound_of_fields_eq hc1_sound hcore.cold_mask hcore.tos hcore.hop_limit
      hcore.ecn_en (congrArg conn.Agreed.ecn hcore.agreed)
      (fun h => by rw [hcore.ecn_th] at h; exact h)
      (fun h => he_ec_eq ▸ h) hcore.ecn_cwr (congrArg conn.SendCold.urgent_active hcore.send_cold)
      (congrArg assemble.Runs.len hcore.early) (congrArg conn.Settings.algorithm hcore.settings)
      (congrArg assemble.Runs.len hcore.sacked) hcore.reopen_from_tw
      (congrArg (fun r => r.r1_advised) hcore.retrans) hcore.recv_cold_urg
      (congrArg conn.Agreed.stamps hcore.agreed) (congrArg conn.SendCold.prev_loss_end hcore.send_cold)
      (congrArg (fun g => g.recovery) hcore.congestion) hcore.state hcore.send_window)
    (hc1_idle.2.2.2.imp (hcore.keep_alive_owed.trans ·) (hcore.keep_alive_owed.trans ·))
    ⟨by rw [hcore.keep_alive_from]; exact hc1_times.1, by rw [hcore.last_heard]; exact hc1_times.2.2⟩
    hmw_eq hmw_le hch_le he_ec_imp hts_s how_m how_r hack_m hretx_e hack_e hper_e htw_e hid_f hwk
    (Or.inr ⟨hnp, hcore.has_rx_ack_window, hcore.last_rx_ack_window⟩)
    (Or.inr ⟨fun h => absurd h hnp, hcore.probes_unanswered, hcore.last_heard, hcore.keep_alive_from,
      hcore.keep_alive_owed⟩)
    hao_r (fun h => absurd h hnp)
    (Or.inr (Or.inr ⟨by cases act <;> simp_all [twMkRx, twCeHon], fun h => hnp h.1, he_ec_eq⟩))
    hchw

private theorem tw_branch_rej {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_f : twMiss c1 seg = false)
    (hrej : twPawsBool c1 seg = true ∨ twInWin row segSpec = false)
    (hno_zw : twPawsBool c1 seg = false → ¬ (twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
      segSpec.header.seq = twRcvNxt row ∧ segSpec.header.flags.urg = true))
    (h1_paws : twPawsBool c1 seg = true → c2 = { c1 with owes := true, incarnation.ack_owed := true })
    (h1_oob : twPawsBool c1 seg = false →
      arrive.Conn.time_wait_again
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { c1 with owes := true, incarnation.ack_owed := true } seg.flags seg.seq seg.text = ok c2) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  obtain ⟨hnr_core, hnr_mw, hnr_ch, hnr_tsr, hnr_tsra, hnr_ece, hnr_ow, hnr_ao,
    hnr_tim, hnr_twf, hnr_kaa, hnr_uta⟩ :
      TwCoreEq c1 c1 ∧ c1.send.max_window = c1.send.max_window ∧ c1.challenge = c1.challenge ∧
      c1.ts_recent = c1.ts_recent ∧ c1.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
      c1.ecn.ece_owed = c1.ecn.ece_owed ∧ c1.owes = c1.owes ∧ c1.ack_owed = c1.ack_owed ∧
      c1.timers = c1.timers ∧ c1.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
      c1.keep_alive_at = c1.keep_alive_at ∧ c1.user_timeout_at = c1.user_timeout_at :=
    ⟨TwCoreEq.refl c1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  cases hpaws : twPawsBool c1 seg
  · -- CASE 1c: `pawsBool = false, inWin = false, rst = false` → `.replyAck` + `time_wait_again`
    have hinw_f : twInWin row segSpec = false := hrej.elim (fun h => by rw [hpaws] at h; cases h) id
    have htw_ag := h1_oob hpaws
    set nr1 : conn.Conn Bf Rn := { c1 with owes := true, incarnation.ack_owed := true }
    have hnr1_core : TwCoreEq c1 nr1 := hnr_core.with_owes_ack true true
    have hnr_rx_lim : nr1.recv.next.val < seq.LIMIT.val := by rw [hnr1_core.recv]; exact env.hc1_rxl
    obtain ⟨c2_t, htw_t, hfires_t, hfires_f⟩ := time_wait_again_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      nr1 seg.flags seg.seq seg.text hnr_rx_lim env.htext_le
    rw [htw_ag] at htw_t; obtain rfl := Result.ok_injective htw_t
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) := by
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, reduceCtorEq, false_and, false_or, ↓reduceIte, twVerd, hmiss_f, twVerdW, hpaws, hinw_f]
      refine Or.inr ?_
      have hno_urg : ¬ (twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
          segSpec.header.seq = twRcvNxt row ∧ segSpec.header.flags.urg = true) := hno_zw hpaws
      simp only [hno_urg, ↓reduceIte]
      exact Or.inl trivial
    have hnr1_st : nr1.state = conn.State.TimeWait := hnr1_core.state.trans env.hc1_st
    have hnr1_rfin : nr1.recv.fin = true := by rw [hnr1_core.recv]; exact env.hc1_rfin
    have hnr1_rnext : nr1.recv.next = row.recv.next := by rw [hnr1_core.recv, env.hc1_pres.recv]
    have hfires_iff : (nr1.state = conn.State.TimeWait ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧
        ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
        nr1.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq nr1.recv.next seg.seq = ok lifted ∧
          lifted.val + seg.text.val + 1 = nr1.recv.next.val) ↔
        restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = true := by
      unfold restartsTimeWait
      dsimp only [twMkRx, twRcvNxt, Rx.seg, dgArrival, twVerd, twVerdW]
      rw [hmiss_f, hpaws, hinw_f, hrst_s, env.hpf_eq, env.hfl_fin, env.hfl_syn, hnr1_st, hnr1_rfin, hnr1_rnext]
      have hv_ne : (PawsVerdict.outsideWindow != PawsVerdict.rejectSendAck) = true := rfl
      have ha_eq : (RxAction.replyAck == RxAction.replyAck) = true := rfl
      have ha_np : (RxAction.replyAck == RxAction.process) = false := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hv_ne, ha_eq, ha_np, Bool.not_false, Bool.and_true,
        Bool.false_or, Bool.true_and, beq_iff_eq, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true']
      have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
        rw [env.hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.seq.hBounds)]
      constructor
      · rintro ⟨_, hf, hs, _, lifted, hlift, hsum⟩
        refine ⟨hf, hs, ?_⟩
        symm
        exact (finSeqOf_eq_prev_iff_lifted env.hB env.hrx_lim (by rw [env.hfl_fin, hf]) (by rw [env.hfl_syn, hs])
          (by have := env.htxt_s; have := env.htext_le; omega) hseq_tn env.htxt_s.symm hlift).mp hsum
      · rintro ⟨hf, hs, heq⟩
        obtain ⟨lifted, hlift, _⟩ := ok_of_spec (lift_seq_spec row.recv.next seg.seq (by
          have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
          have := env.hrx_lim; omega))
        exact ⟨trivial, hf, hs, trivial, lifted, hlift,
          (finSeqOf_eq_prev_iff_lifted env.hB env.hrx_lim (by rw [env.hfl_fin, hf]) (by rw [env.hfl_syn, hs])
            (by have := env.htxt_s; have := env.htext_le; omega) hseq_tn env.htxt_s.symm hlift).mpr heq.symm⟩
    refine env.hfinish_stay .replyAck (Or.inr (Or.inl rfl)) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
    by_cases hfir : nr1.state = conn.State.TimeWait ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧
        ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
        nr1.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq nr1.recv.next seg.seq = ok lifted ∧
          lifted.val + seg.text.val + 1 = nr1.recv.next.val
    · obtain ⟨tm, hc2_eq, htm1, htm2, htm3, htm4, htm5, htm6⟩ := hfires_t hfir
      have hnr1_now : nr1.now = now1 := hnr1_core.now.trans env.hc1_pres.now
      rw [hnr1_now] at htm5
      have hrtw_t : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = true :=
        hfires_iff.mp hfir
      obtain ⟨htw_ex', hwk'⟩ := env.htw_restarted .replyAck tm (Or.inr (by decide)) hrtw_t
        htm1 htm2 htm3 htm4 htm5 htm6
      subst hc2_eq
      have hcore := hnr1_core.with_tw_again hnr1_st tm (decide (nr1.now.val + 2 * mslMs = seq.FAR.val))
      exact env.hmk_stay .replyAck hcore
        (by rw [env.hmw_non_proc .replyAck (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by dsimp only [nr1]; rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by dsimp only [nr1]; rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        (by simp only [nr1, hnr_ece])
        (fun hce hece => by dsimp only [nr1]; rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .replyAck (by decide) hce hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hcore.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged .replyAck (by decide) hst0 tc htc
          dsimp only [nr1]; rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        (fun _ => rfl) (env.howed_of_owes_true .replyAck rfl) (fun _ => rfl)
        (Or.inr htm1) (Or.inr ⟨htm2, rfl, rfl⟩) (Or.inr htm3)
        (by dsimp only; rw [hnr1_now]; exact htw_ex') ⟨htm4, rfl, rfl⟩ hwk'
        (by decide) (fun _ => rfl)
        (Or.inl (by first | exact env.hc1_pres.challenge | exact hnr_ch.trans env.hc1_pres.challenge | (dsimp only; rw [hnr_ch]; exact env.hc1_pres.challenge)))
    · have hc2_eq : c2 = nr1 := hfires_f hfir
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = false :=
        Bool.eq_false_iff.mpr (fun h => hfir (hfires_iff.mpr h))
      subst hc2_eq
      exact env.hmk_stay .replyAck hnr1_core
        (by rw [env.hmw_non_proc .replyAck (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by dsimp only [nr1]; rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by dsimp only [nr1]; rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        (by simp only [nr1, hnr_ece])
        (fun hce hece => by dsimp only [nr1]; rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .replyAck (by decide) hce hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr1_core.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged .replyAck (by decide) hst0 tc htc
          dsimp only [nr1]; rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        (fun _ => rfl) (env.howed_of_owes_true .replyAck rfl) (fun _ => rfl)
        (Or.inl (congrArg conn.Timers.retransmit hnr_tim))
        (Or.inl (congrArg conn.Timers.ack hnr_tim))
        (Or.inl (congrArg conn.Timers.persist hnr_tim))
        (by dsimp only [nr1]; rw [hnr_tim, hnr_twf]; exact env.htw_unchanged .replyAck (Or.inr (by decide)) hrtw_f)
        ⟨by dsimp only [nr1]; rw [hnr_tim]; exact env.hc1_idle.1,
         by dsimp only [nr1]; rw [hnr_kaa]; exact env.hc1_idle.2.1,
         by dsimp only [nr1]; rw [hnr_uta]; exact env.hc1_idle.2.2.1⟩
        (by dsimp only [nr1]; rw [hnr_tim]; exact env.hc1_step.wake_eq)
        (by decide) (fun _ => rfl)
        (Or.inl (by first | exact env.hc1_pres.challenge | exact hnr_ch.trans env.hc1_pres.challenge | (dsimp only; rw [hnr_ch]; exact env.hc1_pres.challenge)))
  · -- CASE 1b: `pawsBool = true, rst = false` → `.replyAck`
    have hc2_eq : c2 = { c1 with owes := true, incarnation.ack_owed := true } := h1_paws hpaws
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) := by
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, twVerd, hmiss_f, twVerdW, hpaws]
      exact Or.inr (by simp)
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, twVerd, twVerdW]; rw [hmiss_f, hpaws]; simp
    refine env.hfinish_stay .replyAck (Or.inr (Or.inl rfl)) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
    subst hc2_eq
    exact env.hmk_stay .replyAck (hnr_core.with_owes_ack true true)
      (by rw [env.hmw_non_proc .replyAck (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
      (by dsimp only; rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by dsimp only; rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
      (by simp only [hnr_ece])
      (fun hce hece => by dsimp only; rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .replyAck (by decide) hce hece)
      (fun hst tc htc => by
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr_core.agreed, env.hc1_pres.agreed] at hst; exact hst
        have h := env.hts_unchanged .replyAck (by decide) hst0 tc htc
        dsimp only; rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
          env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
      (fun _ => rfl) (env.howed_of_owes_true .replyAck rfl) (fun _ => rfl)
      (Or.inl (congrArg conn.Timers.retransmit hnr_tim))
      (Or.inl (congrArg conn.Timers.ack hnr_tim))
      (Or.inl (congrArg conn.Timers.persist hnr_tim))
      (by dsimp only; rw [hnr_tim, hnr_twf]; exact env.htw_unchanged .replyAck (Or.inr (by decide)) hrtw_f)
      ⟨by dsimp only; rw [hnr_tim]; exact env.hc1_idle.1,
       by dsimp only; rw [hnr_kaa]; exact env.hc1_idle.2.1,
       by dsimp only; rw [hnr_uta]; exact env.hc1_idle.2.2.1⟩
      (by dsimp only; rw [hnr_tim]; exact env.hc1_step.wake_eq)
      (by decide) (fun _ => rfl)
      (Or.inl (by first | exact env.hc1_pres.challenge | exact hnr_ch.trans env.hc1_pres.challenge | (dsimp only; rw [hnr_ch]; exact env.hc1_pres.challenge)))

private theorem rst_window_iff {base pos : U64} {s : U32} {W : Nat}
    (hB : 4294967296 ≤ base.val) (hlim : base.val < 2 ^ 62) (hW : W ≤ 1073741824)
    (hlift : seq.lift_seq base s = ok pos) (hne : pos ≠ base) :
    (base.val < pos.val ∧ pos.val < base.val + W) ↔
      rstInCurrentWindow 0 W ((UInt32.ofNat s.val - UInt32.ofNat base.val).toNat : Int) := by
  obtain ⟨p0, hp0, hp0v⟩ := ok_of_spec (lift_seq_spec base s hlim)
  rw [hlift] at hp0; obtain rfl := Result.ok_injective hp0
  have hs_lt : s.val < 4294967296 := s.hBounds
  have hne_v : pos.val ≠ base.val := fun h => hne (UScalar.eq_of_val_eq h)
  have hiw := TcpLayerAcceptable.in_win base.val W s.val hB hs_lt hW
  have hd : (UInt32.ofNat s.val - UInt32.ofNat base.val).toNat = TcpLayerAcceptable.dist base.val s.val := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    unfold TcpLayerAcceptable.dist; omega
  rw [hd]; unfold rstInCurrentWindow
  rw [hp0v] at hne_v ⊢
  constructor
  · rintro ⟨h1, h2⟩
    have := hiw.mp ⟨Nat.le_of_lt h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨_, h2⟩
    have := hiw.mpr (by omega)
    exact ⟨by omega, this.2⟩

private theorem tw_branch_rst {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (h2_rst : arrive.Conn.arrive_reset
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c1 seg.seq = ok c2) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  have hrst_s : segSpec.header.flags.rst = true := by rw [env.hfl_rst, hrst_f]
  have hpaws_f : twPawsBool c1 seg = false := by dsimp only [twPawsBool]; rw [hrst_f]; rfl
  obtain ⟨hnr_core, hnr_mw, hnr_ch, hnr_tsr, hnr_tsra, hnr_ece, hnr_ow, hnr_ao,
    hnr_tim, hnr_twf, hnr_kaa, hnr_uta⟩ :
      TwCoreEq c1 c1 ∧ c1.send.max_window = c1.send.max_window ∧ c1.challenge = c1.challenge ∧
      c1.ts_recent = c1.ts_recent ∧ c1.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
      c1.ecn.ece_owed = c1.ecn.ece_owed ∧ c1.owes = c1.owes ∧ c1.ack_owed = c1.ack_owed ∧
      c1.timers = c1.timers ∧ c1.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
      c1.keep_alive_at = c1.keep_alive_at ∧ c1.user_timeout_at = c1.user_timeout_at :=
    ⟨TwCoreEq.refl c1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnr_st : c1.state = conn.State.TimeWait := env.hc1_st
  have hnr_rxl : c1.recv.next.val < seq.LIMIT.val := env.hc1_rxl
  have hnr_rnext : c1.recv.next = row.recv.next := by rw [env.hc1_pres.recv]
  have hnr_W : c1.recv.edge.val - c1.recv.next.val = row.recv.edge.val - row.recv.next.val := by
    rw [env.hc1_pres.recv]
  obtain ⟨pos, hpos, c2_r', har', hpos_eq, _, hpos_out⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c1 seg.seq (by
        change c1.state ≠ .SynReceived
        rw [hnr_st]
        exact conn.State.noConfusion) hnr_rxl (by rw [hnr_W]; exact env.hW_le)
  rw [h2_rst] at har'; obtain rfl := Result.ok_injective har'
  have hpos_row : seq.lift_seq row.recv.next seg.seq = ok pos := by rw [← hnr_rnext]; exact hpos
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have hpos_iff : pos = c1.recv.next ↔ segSpec.header.seq = twRcvNxt row := by
    dsimp only [twRcvNxt]
    rw [hnr_rnext, env.hseq_s]
    have := env.hrx_lim
    exact lift_seq_eq_base_iff env.hB (by omega) hpos_row
  have hwin_iff : pos ≠ c1.recv.next →
      ((c1.recv.next.val < pos.val ∧ pos.val < c1.recv.next.val + (c1.recv.edge.val - c1.recv.next.val)) ↔
        rstInCurrentWindow 0 (twRcvWnd row) ((segSpec.header.seq - twRcvNxt row).toNat : Int)) := by
    intro hne
    rw [hnr_W, hnr_rnext]
    dsimp only [twRcvWnd, twRcvNxt]
    rw [env.hseq_s]
    have := env.hrx_lim
    exact rst_window_iff env.hB (by omega) env.hW_le hpos_row (by rw [← hnr_rnext]; exact hne)
  have hverd_ne : ∀ v, twVerd row c1 seg segSpec = v → v ≠ .rejectSendAck ∧ v ≠ .dropMissingTs := by
    intro v hv; rw [← hv]; dsimp only [twVerd, twMiss, twVerdW]
    cases twInWin row segSpec <;> simp [hrst_f, hpaws_f]
  by_cases hseq_eq : pos = c1.recv.next
  · -- CASE 2a-i: exact-seq `<RST>` → `.reset` + `TwResetRel`
    obtain ⟨cm_r, hc2r_eq, hdef0, hsound_r⟩ := hpos_eq hseq_eq
    have hc'_eq : c' = c2 := env.hce_f
    have hseq_exact : segSpec.header.seq = twRcvNxt row := hpos_iff.mp hseq_eq
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .reset) := by
      unfold ActionOk
      rw [env.hrst_echo_acc .reset]
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte]
      refine Or.inr ?_
      obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
      simp only [hv1, hv2, ↓reduceIte, tcpLocalConfigOf, true_and]
      unfold SyncedActionOk
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, ne_eq, hseq_exact,
        not_true_eq_false, and_false, Bool.false_and, Bool.false_eq_true, reduceCtorEq,
        false_and, true_and, and_true, ↓reduceIte]
    have hnr_reset : c1.reset = conn.Reset.None := hnr_core.reset.trans env.hc1_reset
    refine ⟨twMkRx row c1 now1 inc dg net bytes seg segSpec rs .reset, rfl, rfl, rfl, Or.inr (fun h => by cases h),
      env.hmk_recvOk .reset (Or.inr (fun h => by cases h)) (fun h => by cases h) hact_ok,
      agreedOk_snoc_tw_settled (Or.inr (fun h => by cases h)) env.h2g.crossing_settled env.hAg0,
      ⟨rs, env.hrs, rfl, env.hrs_fd⟩,
      twMkRx_policy_read row c1 now1 inc dg net bytes seg segSpec rs .reset,
      Or.inr ⟨rfl, ?_⟩⟩
    rw [hc'_eq, hc2r_eq]
    exact
      { state := rfl,
        now := hnr_core.now.trans env.hc1_pres.now,
        generation := hnr_core.generation.trans env.hc1_pres.generation,
        owes := by rw [hnr_reset]; rfl,
        reset := hnr_reset,
        timers := rfl,
        cold_def0 := hdef0,
        cold_sound := by rw [← hc2r_eq]; exact hsound_r,
        send_buf := by dsimp only; rw [hnr_core.send_buf, env.hc1_pres.send_buffer],
        recv_buf := by dsimp only; rw [hnr_core.recv_buffer, env.hc1_pres.recv_buffer],
        recv_early := by dsimp only; rw [hnr_core.early, env.hc1_pres.early],
        sacked := by dsimp only; rw [hnr_core.sacked, env.hc1_pres.sacked],
        recv_next := hnr_rnext,
        recv_edge := by rw [hnr_core.recv, env.hc1_pres.recv],
        ack_delay_ms := hnr_core.ack_delay_ms.trans env.hc1_pres.ack_delay_ms,
        challenge := hnr_ch.trans env.hc1_pres.challenge,
        settings := hnr_core.settings.trans env.hc1_pres.settings,
        keep_alive_ms := hnr_core.keep_alive_ms.trans env.hc1_pres.keep_alive_ms,
        user_timeout_ms := hnr_core.user_timeout_ms.trans env.hc1_pres.user_timeout_ms,
        idle := hnr_core.idle.trans env.hc1_pres.idle,
        keep_alive_at := rfl,
        user_timeout_at := rfl,
        keep_alive_owed := rfl,
        reopen_tw_far := rfl,
        rtt_config := hnr_core.rtt_config.trans env.hc1_pres.rtt_config,
        reports := by dsimp only; rw [hnr_core.reports, env.hc1_pres.reports],
        retrans := congrArg (fun r : conn.RetransLimits => { r with first_handoff := .None })
          (hnr_core.retrans.trans env.hc1_pres.retrans) }
  · by_cases hin : c1.recv.next.val < pos.val ∧ pos.val < c1.recv.next.val + (c1.recv.edge.val - c1.recv.next.val)
    swap
    · -- out-of-window `<RST>` → `.dropSilent`, row unchanged
      have hc2_eq : c2 = c1 := hpos_out hseq_eq hin
      have hne_seq : segSpec.header.seq ≠ twRcvNxt row := fun h => hseq_eq (hpos_iff.mpr h)
      have hrst_win_f : ¬ rstInCurrentWindow 0 (twRcvWnd row)
          ((segSpec.header.seq - twRcvNxt row).toNat : Int) := fun h => hin ((hwin_iff hseq_eq).mpr h)
      have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) := by
        unfold ActionOk
        rw [env.hrst_echo_acc .dropSilent]
        simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte]
        refine Or.inr ?_
        obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
        simp only [hv1, hv2, ↓reduceIte, tcpLocalConfigOf, true_and]
        unfold SyncedActionOk
        rw [effectiveRcvWnd_eq_of_sentAcksBounded env.h2g.sentAcks_bounded]
        simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, Bool.true_and,
          Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
          ne_eq, hne_seq, hrst_win_f, not_false_eq_true, ↓reduceIte, and_self]
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [hrst_s]; simp
      refine env.hfinish_stay .dropSilent (Or.inl rfl) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
      subst hc2_eq
      exact env.hmk_stay .dropSilent hnr_core
        (by rw [env.hmw_non_proc .dropSilent (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        (by rw [hnr_ece])
        (fun hce hece => by rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .dropSilent (by decide) hce hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr_core.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged .dropSilent (by decide) hst0 tc htc
          rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        (fun h => hnr_ow.trans h)
        (env.howed_of_dropSilent (fun h => hnr_ow.trans (env.hc1_step.owes_mono h)) (by rw [hnr_core.cold_mask]; exact env.hc1_def))
        (fun h => hnr_ao.trans h)
        (Or.inl (congrArg conn.Timers.retransmit hnr_tim))
        (Or.inl (congrArg conn.Timers.ack hnr_tim))
        (Or.inl (congrArg conn.Timers.persist hnr_tim))
        (by rw [hnr_tim, hnr_twf]; exact env.htw_unchanged .dropSilent (Or.inr (by decide)) hrtw_f)
        ⟨by rw [hnr_tim]; exact env.hc1_idle.1,
         by rw [hnr_kaa]; exact env.hc1_idle.2.1,
         by rw [hnr_uta]; exact env.hc1_idle.2.2.1⟩
        (by rw [hnr_tim]; exact env.hc1_step.wake_eq)
        (by decide) (fun h => by cases h)
        (Or.inl (by first | exact env.hc1_pres.challenge | exact hnr_ch.trans env.hc1_pres.challenge | (dsimp only; rw [hnr_ch]; exact env.hc1_pres.challenge)))
    -- CASE 2a-ii: in-window non-exact `<RST>` → challenge ACK
    obtain ⟨challenged, run, sent, ch, frame, _, _, hch_le', available, hch_start, hch_used⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c1
    have native := TcpLayerTopCloseArriveSyncSpec.arrive_reset_runs_challenge
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c1 seg.seq pos
      hnr_rxl (by rw [hnr_W]; exact env.hW_le) hpos hin
    rw [h2_rst, run, bind_ok, frame] at native
    have hc2_eq := Result.ok_injective native
    have hch_lim_eq : c2.settings.challenge_limit = c1.settings.challenge_limit := by
      rw [hc2_eq]
      split_ifs <;> rfl
    set c2_r : conn.Conn Bf Rn := { c1 with incarnation.ack_owed := if sent then true else c1.ack_owed, incarnation.challenge := ch }
    have hc2r_eq : c2_r = { c1 with incarnation.ack_owed := if sent then true else c1.ack_owed, incarnation.challenge := ch } := rfl
    have hseq_ne : segSpec.header.seq ≠ twRcvNxt row := fun h => hseq_eq (hpos_iff.mpr h)
    set actCh : RxAction := if sent then .replyAck else .dropSilent
    have hact_in : actCh = .dropSilent ∨ actCh = .replyAck ∨ actCh = .process := by
      dsimp only [actCh]; cases sent <;> simp
    have hact_ne_proc : actCh ≠ .process := by dsimp only [actCh]; cases sent <;> decide
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh) := by
      unfold ActionOk
      rw [env.hrst_echo_acc actCh]
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte]
      refine Or.inr ?_
      obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
      simp only [hv1, hv2, ↓reduceIte, tcpLocalConfigOf, true_and]
      have hrst_win_t : rstInCurrentWindow 0 (twRcvWnd row)
          ((segSpec.header.seq - twRcvNxt row).toNat : Int) := (hwin_iff hseq_eq).mp hin
      unfold SyncedActionOk ChallengeOk
      rw [effectiveRcvWnd_eq_of_sentAcksBounded env.h2g.sentAcks_bounded]
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, ne_eq, hseq_ne,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and,
        and_false, and_true, ↓reduceIte, not_false_eq_true, and_self]
      cases sent <;>
        simp [actCh, twChallengeSuppressed, hrst_s, hseq_ne, hrst_win_t, ← available]
      all_goals exact hrst_win_t
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [hrst_s]; simp
    have hch_bound : ch.count.val ≤ c1.settings.challenge_limit.val :=
      hch_le' (by
        change c1.challenge.count.val ≤ c1.settings.challenge_limit.val
        rw [env.hc1_pres.challenge, env.hc1_pres.settings]
        exact env.hch_le0)
    have hc2r_core : TwCoreEq c1 c2_r := by
      rw [hc2r_eq]
      exact hnr_core.with_challenge (if sent = true then true else c1.ack_owed) ch
    have hc2_core_all : TwCoreEq c1 c2 ∧
        c2.send.max_window = c1.send.max_window ∧ c2.challenge = ch ∧
        c2.ts_recent = c1.ts_recent ∧ c2.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
        c2.ecn.ece_owed = c1.ecn.ece_owed ∧ c2.timers = c1.timers ∧
        c2.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c2.keep_alive_at = c1.keep_alive_at ∧ c2.user_timeout_at = c1.user_timeout_at := by
      by_cases hao : c2_r.ack_owed = true
      · have hc2_is : c2 = { c2_r with owes := true } := by rw [hc2_eq]; simp only [hao, ↓reduceIte]
        rw [hc2_is]
        refine ⟨hc2r_core.with_owes true,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl⟩
      · have hc2_is : c2 = c2_r := by rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]
        rw [hc2_is]
        refine ⟨hc2r_core,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl,
          rfl⟩
    obtain ⟨hc2_core, hc2_mw, hc2_ch, hc2_tsr, hc2_tsra, hc2_ece, hc2_tim, hc2_twf, hc2_kaa, hc2_uta⟩ := hc2_core_all
    have hc2_owes_true_of_sent : sent = true → c2.owes = true := by
      intro hs
      have ha : c2_r.ack_owed = true := by
        show (if sent = true then true else c1.ack_owed) = true; simp only [hs, ↓reduceIte]
      rw [hc2_eq]; simp only [ha, ↓reduceIte]
    have hc2_owes_mono : c1.owes = true → c2.owes = true := by
      intro ho
      by_cases hao : c2_r.ack_owed = true
      · rw [hc2_eq]; simp only [hao, ↓reduceIte]
      · rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]; rw [hc2r_eq]
        exact hnr_ow.trans ho
    have hc2_ack_mono : c1.ack_owed = true → c2.ack_owed = true := by
      intro ha
      have hc2r_ao : c2_r.ack_owed = true := by
        rw [hc2r_eq]; dsimp only
        cases sent
        · exact hnr_ao.trans ha
        · rfl
      rw [hc2_eq]
      simp only [hc2r_ao, ↓reduceIte, conn.Conn.ack_owed]
    have hc2_owed_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh)]) ≠ [] →
        (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
        RowReadyOrDeferred c2 := by
      cases hs : sent
      · have hact_eq : actCh = .dropSilent := by simp [actCh, hs]
        rw [hact_eq]
        exact env.howed_of_dropSilent (fun h => hc2_owes_mono (env.hc1_step.owes_mono h))
          (by rw [hc2_core.cold_mask]; exact env.hc1_def)
      · exact env.howed_of_owes_true actCh (hc2_owes_true_of_sent hs)
    refine env.hfinish_stay actCh hact_in (Or.inr hact_ne_proc) (fun h => absurd h hact_ne_proc) hact_ok ?_ (fun h => absurd h hact_ne_proc)
    exact env.hmk_stay actCh hc2_core
      (by rw [env.hmw_non_proc actCh hact_ne_proc, hc2_mw, env.hc1_pres.send])
      (by rw [hc2_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by rw [hc2_ch, hch_lim_eq]; exact hch_bound)
      hc2_ece
      (fun hce hece => by rw [hc2_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actCh hact_ne_proc hce hece)
      (fun hst tc htc => by
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hc2_core.agreed, env.hc1_pres.agreed] at hst; exact hst
        have h := env.hts_unchanged actCh hact_ne_proc hst0 tc htc
        rw [hc2_tsr, hc2_tsra, hc2_core.last_ack_sent, hc2_core.now,
          env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
      hc2_owes_mono hc2_owed_r hc2_ack_mono
      (Or.inl (congrArg conn.Timers.retransmit hc2_tim))
      (Or.inl (congrArg conn.Timers.ack hc2_tim))
      (Or.inl (congrArg conn.Timers.persist hc2_tim))
      (by rw [hc2_tim, hc2_twf]; exact env.htw_unchanged actCh (Or.inr hact_ne_proc) hrtw_f)
      ⟨by rw [hc2_tim]; exact env.hc1_idle.1, by rw [hc2_kaa]; exact env.hc1_idle.2.1, by rw [hc2_uta]; exact env.hc1_idle.2.2.1⟩
      (by rw [hc2_tim]; exact env.hc1_step.wake_eq)
      hact_ne_proc (fun hrep => by
          cases hs : sent
          · simp [actCh, hs] at hrep
          · have ha : c2_r.ack_owed = true := by rw [hc2r_eq]; simp [hs]
            rw [hc2_eq]
            simp only [ha, ↓reduceIte, conn.Conn.ack_owed])
      (Or.inr ⟨c1, env.hc1_pres.challenge, env.hc1_pres.settings, env.hc1_pres.now,
            (by rw [hc2_ch]; exact hch_start), (by rw [hc2_ch, hch_used, ← available]),
            fun hav rb k => by
              have hs : sent = true := available.trans hav
              obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
              unfold challengeAnswered
              simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, actCh, hs, hv1, hv2, hrst_s,
                tcpLocalConfigOf]⟩)

private theorem tw_branch_ack_ts {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' cX cTs : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hsyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack_f : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hx_ag : cX.agreed = c1.agreed) (hx_recv : cX.recv = c1.recv)
    (hx_tsr : cX.ts_recent = c1.ts_recent) (hx_rc : cX.recv_cold = c1.recv_cold)
    (hx_las : cX.last_ack_sent = c1.last_ack_sent) (hx_now : cX.now = c1.now)
    (hts_spec :
      if twInWin row segSpec && (match cX.agreed.stamps with | .On => true | .Off => false) then
        arrive.Conn.note_timestamp
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          cX seg = ok cTs
      else cTs = cX) :
    TwTsSummary row c1 cX cTs now1 inc dg net bytes seg segSpec rs := by
  have hsyn_s : segSpec.header.flags.syn = false := by rw [env.hfl_syn, hsyn_f]
  have hack_s : segSpec.header.flags.ack = true := by rw [env.hfl_ack, hack_f]
  have hx_tsr_row : cX.ts_recent = row.ts_recent := hx_tsr.trans env.hc1_pres.ts_recent
  have hx_las_row : cX.last_ack_sent = row.last_ack_sent := hx_las.trans env.hc1_pres.last_ack_sent
  have hx_rc_row : cX.recv_cold = row.recv_cold := hx_rc.trans env.hc1_pres.recv_cold
  have hx_now1 : cX.now = now1 := hx_now.trans env.hc1_pres.now
  have hx_st_row : cX.agreed.stamps = row.agreed.stamps := by rw [hx_ag, env.hc1_pres.agreed]
  -- `cTs = cX` and the RFC leaves the timestamp pair as it was
  have hsame : cTs = cX →
      (row.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)]) = some tc →
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) →
      TwTsSummary row c1 cX cTs now1 inc dg net bytes seg segSpec rs := by
    intro hc hts
    subst hc
    refine ⟨TwCoreEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hon tc htc => ?_⟩
    rw [hx_tsr_row, hx_las_row, hx_rc_row, hx_now1]
    exact hts (hx_st_row ▸ hon) tc htc
  cases hst_x : cX.agreed.stamps with
  | Off =>
    rw [hst_x] at hts_spec
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hts_spec
    exact hsame hts_spec (fun h => by rw [← hx_st_row, hst_x] at h; cases h)
  | On =>
    have hst_row : row.agreed.stamps = conn.Stamps.On := by rw [← hx_st_row]; exact hst_x
    cases hinw : twInWin row segSpec
    · rw [hinw] at hts_spec
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hts_spec
      refine hsame hts_spec (fun _ tc htc => ?_)
      have h := (env.hpaws_rxEff .process).2 hst_row tc htc
      cases hsp : seg.stamps with
      | none => rw [hsp] at h; exact h
      | some pr =>
        rcases pr with ⟨v, echo⟩
        rw [hsp] at h
        simp only [hinw, Bool.false_eq_true, false_and, and_false, ↓reduceIte] at h
        exact h
    · rw [hinw, hst_x] at hts_spec
      simp only [Bool.and_self, ↓reduceIte] at hts_spec
      have hx_rxl : cX.recv.next.val < seq.LIMIT.val := by rw [hx_recv]; exact env.hc1_rxl
      obtain ⟨cTs', hnt, hnt_eq⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cX seg hx_rxl
      rw [hts_spec] at hnt; obtain rfl := Result.ok_injective hnt
      obtain ⟨tc0, htc0⟩ : ∃ tc0, tsState inc.agreed inc.proto = some tc0 := by
        have h := env.h2g.ts_isSome hst_row
        cases h0 : tsState inc.agreed inc.proto with
        | none => rw [h0] at h; cases h
        | some tc0 => exact ⟨tc0, rfl⟩
      obtain ⟨hlas_le, hedge_las⟩ := env.hts_las_sync hst_row tc0 htc0
      cases hsp : seg.stamps with
      | none =>
        rw [hsp] at hnt_eq
        refine hsame hnt_eq (fun _ tc htc => ?_)
        have h := (env.hpaws_rxEff .process).2 hst_row tc htc
        rw [hsp] at h; exact h
      | some pr =>
        rcases pr with ⟨v, echo⟩
        rw [hsp] at hnt_eq
        obtain ⟨pos, hlift, hcTs_eq⟩ := hnt_eq
        have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
          rw [env.hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.seq.hBounds)]
        have hL_le : segSpec.segLen ≤ 65537 := by
          rw [env.hsegLen_eq]
          have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
          have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
          have := env.htext_le; omega
        have hlift_row : seq.lift_seq row.recv.next seg.seq = ok pos := by
          rw [← env.hc1_pres.recv, ← hx_recv]; exact hlift
        have hle_eq : decide (pos.val ≤ row.last_ack_sent.val) =
            le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) := by
          rw [← env.hseq_s]
          have := env.hnxt_edge
          exact lift_seq_le_lastAckSent_iff_le32 env.hB env.hrx_lim env.hW_le hL_le hlas_le (by omega) hinw hseq_tn hlift_row
        have hupd_eq : (decide (pos.val ≤ cX.last_ack_sent.val) &&
            (TcpProtoSpec.le32 (UInt32.ofNat cX.ts_recent.val) (UInt32.ofNat v.val) ||
              decide (TcpProtoSpec.tsIdleLimitMs < cX.now.val - cX.recv_cold.ts_recent_at.val))) =
            (le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) &&
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) ||
                decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val))) := by
          rw [hx_las_row, hx_tsr_row, hx_now1, hx_rc_row, hle_eq]
        rw [hupd_eq] at hcTs_eq
        have hcond_iff : (le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) &&
            (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) ||
              decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val))) = true ↔
            (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ RxAction.process = RxAction.process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hrst_f, hsyn_s, hack_s, hinw,
            true_and]
        cases hupd : (le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) &&
            (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) ||
              decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)))
        · rw [hupd] at hcTs_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at hcTs_eq
          refine hsame hcTs_eq (fun _ tc htc => ?_)
          have h := (env.hpaws_rxEff .process).2 hst_row tc htc
          rw [hsp] at h
          have hn : ¬ (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ RxAction.process = RxAction.process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) := by
            rw [← hcond_iff, hupd]; decide
          dsimp only at h
          split at h
          · next hc => exact absurd hc hn
          · exact h
        · rw [hupd] at hcTs_eq
          simp only [↓reduceIte] at hcTs_eq
          subst hcTs_eq
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ tc htc => ?_⟩
          have h := (env.hpaws_rxEff .process).2 hst_row tc htc
          rw [hsp] at h
          have hy := (hcond_iff.mp hupd)
          dsimp only at h
          split at h
          rotate_left
          · next hc => exact absurd hy hc
          dsimp only
          rw [hx_las_row, hx_now1]
          exact ⟨h.1, h.2.1, h.2.2.1, fun hv => by rw [h.2.2.2] at hv; cases hv⟩

/-- ECN-Echo after the ACK `Go` path of a TIME-WAIT arrival: a processed CWR clears it on an
ECN row, then a CE mark the arrival carries sets it. RFC 3168 honors the CE mark only in the
window (`twCeHon`). -/
private theorem tw_go_ecn {Bf Rn : Type} {row c1 c4 c5 : conn.Conn Bf Rn}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {segSpec : TcpProtoSpec.Segment}
    {seg : arrive.Seg} {ce : Bool}
    (hce_of : dgCeBit dg = true → row.agreed.ecn = conn.Ecn.On → ce = true)
    (hce_to : ce = true → dgCeBit dg = true)
    (hrst : segSpec.header.flags.rst = false)
    (hcwr : segSpec.header.flags.cwr = ((seg.flags &&& arrive.CWR) != 0#u8))
    (hag4 : c4.agreed = row.agreed) (hc4e : c4.ecn.ece_owed = c1.ecn.ece_owed)
    (hece : c5.ecn.ece_owed =
      (if (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false)) = true then true
       else (if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                ((seg.flags &&& arrive.CWR) != 0#u8)
             then { c4.ecn with ece_owed := false } else c4.ecn).ece_owed)) :
    (twCeHon row dg segSpec .process = true ∧ c5.ecn.ece_owed = true) ∨
    (twCeHon row dg segSpec .process = false ∧ RxAction.process = .process ∧
      segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On ∧ c5.ecn.ece_owed = false) ∨
    (twCeHon row dg segSpec .process = false ∧
      ¬ (RxAction.process = .process ∧ segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
      c5.ecn.ece_owed = c1.ecn.ece_owed) := by
  rw [hag4] at hece
  unfold twCeHon
  rw [hrst, hcwr]
  cases hE : row.agreed.ecn <;> cases hc : ce <;> cases hw : ((seg.flags &&& arrive.CWR) != 0#u8) <;>
    cases hd : dgCeBit dg <;> cases hi : twInWin row segSpec <;> simp_all

private theorem tw_branch_ack_go {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) act →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act))
    (hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
      finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hsyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack_f : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (hce_of : dgCeBit dg = true → c1.agreed.ecn = conn.Ecn.On → ce = true)
    (hce_to : ce = true → dgCeBit dg = true)
    (h2_ack : ∃ step c2a,
      arrive.Conn.arrive_ack_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c1 seg sack sack_len = ok (step, c2a) ∧
      ((step = arrive.Step.Drop ∧
        c2 = { c2a with owes := if c2a.ack_owed then true else c2a.owes }) ∨
       (step = arrive.Step.Go ∧
        ∃ c3 c4 c5 c6,
          alive.Conn.heard
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c2a c2a.now = ok c3 ∧
          (if twInWin row segSpec && (match c3.agreed.stamps with | .On => true | .Off => false)
           then arrive.Conn.note_timestamp
             mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
             mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
             c3 seg = ok c4
           else c4 = c3) ∧
          (let es := if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                        ((seg.flags &&& arrive.CWR) != 0#u8)
                     then { c4.ecn with ece_owed := false } else c4.ecn
           if ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) then
             ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
               (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               ColdMaskSound c5
           else c5 = { c4 with incarnation.ecn := es }) ∧
          arrive.Conn.arrive_text
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c5 seg bytes = ok c6 ∧
          c2 = twOweTail (twInWin row segSpec) c6))) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  have hsyn_s : segSpec.header.flags.syn = false := by rw [env.hfl_syn, hsyn_f]
  have hnsyn_seg : segSpec.isSyn = false := env.hseg_isSyn_f hsyn_f
  have hack_fl : segSpec.header.flags.ack = true := by rw [env.hfl_ack, hack_f]
  obtain ⟨step, c2a, haa, hstep_cases⟩ := h2_ack
  obtain ⟨ack, hack_lift, step', c2a', haa', hbad_sp, hgood_sp⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c1 seg sack sack_len env.hc1_st env.hc1_una env.hc1_rxl env.hc1_sh
  rw [haa] at haa'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haa')
  have hack_tn : segSpec.header.ack.toNat = seg.ack.val := by
    rw [env.hack_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.ack.hBounds)]
  have hU_lo : 4294967296 ≤ row.send.una.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    have := env.hiss_lo; have := env.hiss_una; omega
  have hM_lt : row.send.max_window.val < 1073741824 := by have := env.hmaxw_le; omega
  have hack_lift_row : seq.lift_seq row.send.una seg.ack = ok ack := by
    rw [← congrArg (fun s => s.una) env.hc1_pres.send]; exact hack_lift
  have hack_act_eq : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (sndState inc.agreed inc.proto).maxWnd segSpec.header.ack =
      if (ack.val < row.send.una.val - row.send.max_window.val ∨ ack.val > row.send.una.val)
      then .replyAck else .process := by
    rw [env.hsnd_una, env.hsnd_nxt, ← env.huna_max, env.hsnd_mw]
    exact ackAction_tw_iff hU_lo env.huna_lim hM_lt hack_tn hack_lift_row
  by_cases hbad_p : ack.val < c1.send.una.val - c1.send.max_window.val ∨ ack.val > c1.send.max.val
  · -- Bad ACK: `arrive_ack_with` drops it and owes an ACK (`.replyAck`); no timestamp update.
    obtain ⟨rfl, hc2a_eq⟩ := hbad_sp hbad_p
    have hc2_eq : c2 = { c2a with owes := if c2a.ack_owed then true else c2a.owes } := by
      rcases hstep_cases with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · cases h
    have hbad_row : ack.val < row.send.una.val - row.send.max_window.val ∨ ack.val > row.send.una.val := by
      rw [env.hc1_pres.send, ← env.huna_max] at hbad_p; exact hbad_p
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) := by
      apply hgate
      unfold SyncedActionOk
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, hsyn_s, hack_fl,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
        ↓reduceIte, Option.getD_none]
      rw [hack_act_eq]; simp only [hbad_row, ↓reduceIte]
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]
      rw [env.hpf_eq]
      cases hff : segSpec.header.flags.fin
      · simp
      · have hbeq : (some (UInt32.ofNat row.recv.next.val - 1) == some (finSeqOf segSpec)) = false :=
          beq_eq_false_iff_ne.mpr (fun h => hfin_prev hsyn_s hff (Option.some.inj h).symm)
        simp [hbeq]
    refine env.hfinish_stay .replyAck (Or.inr (Or.inl rfl)) (Or.inl hnsyn_seg) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
    subst hc2_eq; subst hc2a_eq
    exact env.hmk_stay .replyAck ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [env.hmw_non_proc .replyAck (by decide)]; dsimp only; rw [env.hc1_pres.send])
      (by dsimp only; rw [env.hc1_pres.send]; exact env.hmaxw_le)
      (by dsimp only; rw [env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
      rfl
      (fun hce hece => by dsimp only; rw [env.hc1_pres.ecn_ece]; exact env.hece_non_proc .replyAck (by decide) hce hece)
      (fun hst tc htc => by
        dsimp only at hst ⊢
        rw [env.hc1_pres.agreed] at hst
        have h := (env.hpaws_rxEff .replyAck).2 hst tc htc
        rw [env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]
        cases hsp : seg.stamps with
        | none => rw [hsp] at h; exact h
        | some pr =>
          rcases pr with ⟨v, echo⟩
          rw [hsp] at h
          simp only [reduceCtorEq, false_and, and_false, ↓reduceIte] at h
          exact h)
      (fun _ => rfl) (env.howed_of_owes_true .replyAck rfl) (fun _ => rfl)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (env.htw_unchanged .replyAck (Or.inl hnsyn_seg) hrtw_f)
      ⟨env.hc1_idle.1, env.hc1_idle.2.1, env.hc1_idle.2.2.1⟩
      env.hc1_step.wake_eq
      (by decide) (fun _ => rfl)
      (Or.inl (by first | exact env.hc1_pres.challenge | exact hnr_ch.trans env.hc1_pres.challenge | (dsimp only; rw [hnr_ch]; exact env.hc1_pres.challenge)))
  · -- Acceptable ACK (`.process`): heard, note_timestamp, CWR/CE, arrive_text, owes.
    obtain ⟨rfl, maxw', hmaxw_v, hnt_sp, -⟩ := hgood_sp hbad_p
    have hncond : ¬ (c1.send.una = c1.send.iss ∧ c1.send.una.val < ack.val) := by
      rintro ⟨h, -⟩
      have hlt := env.hiss_lt_una
      rw [env.hc1_pres.send] at h; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    have hc2a_eq := hnt_sp hncond
    obtain ⟨c3, c4, c5, c6, hheard, hts_spec, hce_spec, hatxt, hc2_eq⟩ :
        ∃ c3 c4 c5 c6,
          alive.Conn.heard
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c2a c2a.now = ok c3 ∧
          (if twInWin row segSpec && (match c3.agreed.stamps with | .On => true | .Off => false)
           then arrive.Conn.note_timestamp
             mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
             mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
             c3 seg = ok c4
           else c4 = c3) ∧
          (let es := if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                        ((seg.flags &&& arrive.CWR) != 0#u8)
                     then { c4.ecn with ece_owed := false } else c4.ecn
           if ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) then
             ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
               (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               ColdMaskSound c5
           else c5 = { c4 with incarnation.ecn := es }) ∧
          arrive.Conn.arrive_text
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c5 seg bytes = ok c6 ∧
          c2 = twOweTail (twInWin row segSpec) c6 := by
      rcases hstep_cases with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    have hbad_row : ¬ (ack.val < row.send.una.val - row.send.max_window.val ∨ ack.val > row.send.una.val) := by
      intro h; apply hbad_p
      rw [env.hc1_pres.send, ← env.huna_max]; exact h
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) := by
      apply hgate
      unfold SyncedActionOk
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, hsyn_s, hack_fl,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
        ↓reduceIte, Option.getD_none]
      rw [hack_act_eq]; simp only [hbad_row, ↓reduceIte]
    -- `heard` on the acknowledged row
    obtain ⟨c3', hheard', hc3_form⟩ := heard_tw_go
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c2a now1 (by rw [hc2a_eq]; exact env.hc1_st)
      (by
        rw [hc2a_eq]
        change c1.send.una = c1.send.max
        rw [env.hc1_pres.send]
        exact env.huna_max)
      (by rw [hc2a_eq]; exact env.hc1_idle.1) (by rw [hc2a_eq]; exact env.hc1_step.wake_eq)
    have hc2a_now : c2a.now = now1 := by rw [hc2a_eq]; exact env.hc1_pres.now
    rw [hc2a_now, hheard'] at hheard
    obtain rfl := Result.ok_injective hheard
    subst hc2a_eq
    have hc3W : TwCoreW c1 c3' := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc3_f : c3'.agreed = c1.agreed ∧ c3'.recv = c1.recv ∧ c3'.ts_recent = c1.ts_recent ∧
        c3'.recv_cold = c1.recv_cold ∧ c3'.last_ack_sent = c1.last_ack_sent ∧ c3'.now = c1.now ∧
        c3'.send.max_window = maxw' ∧ c3'.challenge = c1.challenge ∧ c3'.ecn = c1.ecn ∧
        c3'.ack_owed = c1.ack_owed ∧ c3'.timers = c1.timers ∧ c3'.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c3'.cold_mask = c1.cold_mask := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc3_idle : c3'.keep_alive_at = seq.FAR ∧ c3'.user_timeout_at = seq.FAR ∧
        (c3'.keep_alive_owed = conn.KeepAlive.No ∨ c3'.keep_alive_owed = row.keep_alive_owed) ∧
        c3'.keep_alive_from.val ≤ now1.val ∧ c3'.last_heard.val ≤ now1.val := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨env.hc1_idle.2.1, env.hc1_idle.2.2.1, env.hc1_idle.2.2.2,
          env.hc1_times.1, env.hc1_times.2.2⟩
      · exact ⟨rfl, rfl, Or.inl rfl, le_refl _, le_refl _⟩
    have hc3_rx : c3'.has_rx_ack_window = true ∧ c3'.last_rx_ack_window = seg.window := by
      rcases hc3_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
    have hc3_alive : (c1.idle = conn.Idle.On ∧ c3'.probes_unanswered = 0#u8 ∧ c3'.last_heard = now1 ∧
          c3'.keep_alive_from = now1 ∧ c3'.keep_alive_owed = conn.KeepAlive.No) ∨
        (c1.idle = conn.Idle.Off ∧ c3'.probes_unanswered = c1.probes_unanswered ∧
          c3'.last_heard = c1.last_heard ∧ c3'.keep_alive_from = c1.keep_alive_from ∧
          c3'.keep_alive_owed = c1.keep_alive_owed) := by
      rcases hc3_form with ⟨hid, rfl⟩ | ⟨hid, rfl⟩
      · exact Or.inr ⟨hid, rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨hid, rfl, rfl, rfl, rfl⟩
    obtain ⟨hc3_ag, hc3_recv, hc3_tsr, hc3_rc, hc3_las, hc3_now, hc3_mw, hc3_ch, hc3_ecn, hc3_ao,
      hc3_tim, hc3_tw_far, hc3_cm⟩ := hc3_f
    -- `note_timestamp` on the heard row
    have hT := tw_branch_ack_ts env hrst_f hsyn_f hack_f hc3_ag hc3_recv hc3_tsr hc3_rc hc3_las hc3_now hts_spec
    have hc4W : TwCoreW c1 c4 := hc3W.trans hT.core.toW
    -- CWR, then CE
    dsimp only at hce_spec
    set es : conn.EcnState :=
      if (match c4.agreed.ecn with | .On => true | .Off => false) && ((seg.flags &&& arrive.CWR) != 0#u8)
      then { c4.ecn with ece_owed := false } else c4.ecn with hes_def
    have hes : es.enabled = c4.ecn.enabled ∧ es.reduced_until = c4.ecn.reduced_until ∧
        es.cwr_owed = c4.ecn.cwr_owed ∧ es.timer_hold = c4.ecn.timer_hold := by
      rw [hes_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hes_ece : es.ece_owed = true → c4.ecn.ece_owed = true := by
      rw [hes_def]; split_ifs
      · intro h; cases h
      · exact id
    have hc4_ece : c4.ecn.ece_owed = c1.ecn.ece_owed := hT.ece.trans (congrArg conn.EcnState.ece_owed hc3_ecn)
    have hc5_all : TwCoreW c1 c5 ∧ c5.send.max_window = maxw' ∧ c5.challenge = c1.challenge ∧
        c5.ts_recent = c4.ts_recent ∧ c5.recv_cold = c4.recv_cold ∧ c5.last_ack_sent = c4.last_ack_sent ∧
        c5.agreed = c4.agreed ∧ c5.now = c4.now ∧
        c5.ack_owed = c1.ack_owed ∧ c5.timers = c1.timers ∧ c5.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c5.keep_alive_at = seq.FAR ∧ c5.user_timeout_at = seq.FAR ∧
        (c5.keep_alive_owed = conn.KeepAlive.No ∨ c5.keep_alive_owed = row.keep_alive_owed) ∧
        c5.keep_alive_from.val ≤ now1.val ∧ c5.last_heard.val ≤ now1.val ∧
        (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound c5 ∧
        ((twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process).d.ceHonored = false →
          eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)]) = true →
          c5.ecn.ece_owed = true) ∧
        (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) = true → c5.ecn.ece_owed = true) ∧
        c5.has_rx_ack_window = c4.has_rx_ack_window ∧ c5.last_rx_ack_window = c4.last_rx_ack_window ∧
        c5.probes_unanswered = c4.probes_unanswered ∧ c5.last_heard = c4.last_heard ∧
        c5.keep_alive_from = c4.keep_alive_from ∧ c5.keep_alive_owed = c4.keep_alive_owed ∧
        c5.ecn.ece_owed = (if (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false)) = true
          then true else es.ece_owed) := by
      have hW45 : ∀ (cm : U8) (e : conn.EcnState), e.enabled = c4.ecn.enabled →
          e.reduced_until = c4.ecn.reduced_until → e.cwr_owed = c4.ecn.cwr_owed →
          e.timer_hold = c4.ecn.timer_hold →
          TwCoreW c4 ({ c4 with incarnation.cold_mask := cm, incarnation.ecn := e } : conn.Conn Bf Rn) :=
        fun _ _ h1 h2 h3 h4 => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hidle4 := hT.kaa
      have hcm4 : c4.cold_mask = c1.cold_mask := hT.core.cold_mask.trans hc3_cm
      have hrest : ∀ (cm : U8) (e : conn.EcnState), e.enabled = c4.ecn.enabled →
          e.reduced_until = c4.ecn.reduced_until → e.cwr_owed = c4.ecn.cwr_owed →
          e.timer_hold = c4.ecn.timer_hold →
          let c5' : conn.Conn Bf Rn := { c4 with incarnation.cold_mask := cm, incarnation.ecn := e }
          TwCoreW c1 c5' ∧ c5'.send.max_window = maxw' ∧ c5'.challenge = c1.challenge ∧
          c5'.ts_recent = c4.ts_recent ∧ c5'.recv_cold = c4.recv_cold ∧
          c5'.last_ack_sent = c4.last_ack_sent ∧ c5'.agreed = c4.agreed ∧ c5'.now = c4.now ∧
          c5'.ack_owed = c1.ack_owed ∧ c5'.timers = c1.timers ∧
          c5'.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
          c5'.keep_alive_at = seq.FAR ∧ c5'.user_timeout_at = seq.FAR ∧
          (c5'.keep_alive_owed = conn.KeepAlive.No ∨ c5'.keep_alive_owed = row.keep_alive_owed) ∧
          c5'.keep_alive_from.val ≤ now1.val ∧ c5'.last_heard.val ≤ now1.val := by
        intro cm e h1 h2 h3 h4
        refine ⟨hc4W.trans (hW45 cm e h1 h2 h3 h4), hT.mw.trans hc3_mw, hT.ch.trans hc3_ch,
          rfl, rfl, rfl, rfl, rfl, hT.ao.trans hc3_ao, hT.tim.trans hc3_tim,
          hT.twf.trans hc3_tw_far,
          hT.kaa.trans hc3_idle.1, hT.uta.trans hc3_idle.2.1,
          hc3_idle.2.2.1.imp ((hT.core.keep_alive_owed).trans ·) ((hT.core.keep_alive_owed).trans ·),
          by dsimp only; rw [hT.core.keep_alive_from]; exact hc3_idle.2.2.2.1,
          by dsimp only; rw [hT.core.last_heard]; exact hc3_idle.2.2.2.2⟩
      by_cases hce_on : (ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false)) = true
      · simp only [hce_on, ↓reduceIte] at hce_spec
        obtain ⟨cm5, hc5_eq, hdef5, hsound5⟩ := hce_spec
        subst hc5_eq
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ :=
          hrest cm5 { es with ece_owed := true } hes.1 hes.2.1 hes.2.2.1 hes.2.2.2
        exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
          by rw [hdef5, hcm4], hsound5, fun _ _ => rfl, fun _ => rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, by simp only [hce_on, ↓reduceIte]⟩
      · simp only [hce_on, Bool.false_eq_true, ↓reduceIte] at hce_spec
        subst hce_spec
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ :=
          hrest c4.cold_mask es hes.1 hes.2.1 hes.2.2.1 hes.2.2.2
        have hmono : es.ece_owed = true → c1.ecn.ece_owed = true := fun h => hc4_ece.symm.trans (hes_ece h)
        refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
          by exact hcm4 ▸ rfl, coldMaskSound_of_coreW env.hc1_sound r1 hcm4 hmono, ?_,
          fun h => absurd h hce_on, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [hce_on, Bool.false_eq_true, ↓reduceIte]⟩
        intro hce_f hece
        rw [eceOn_snoc_received] at hece
        dsimp only [twMkRx, Rx.seg, dgArrival] at hce_f hece
        simp only [hce_f, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true, env.hfl_cwr] at hece
        cases hcwr : ((seg.flags &&& arrive.CWR) != 0#u8)
        · simp only [hcwr, Bool.false_eq_true, ↓reduceIte] at hece
          rw [hes_def]; simp only [hcwr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hc4_ece, env.hc1_pres.ecn_ece]; exact env.hecn_ece0 hece
        · simp only [hcwr, ↓reduceIte] at hece; cases hece
    obtain ⟨hc5W, hc5_mw, hc5_ch, hc5_tsr, hc5_rc, hc5_las, hc5_ag, hc5_now, hc5_ao, hc5_tim, hc5_twf,
      hc5_kaa, hc5_uta, hc5_kao, hc5_kf, hc5_lh, hc5_def, hc5_sound, hc5_ece_imp, hc5_ce,
      hc5_hr, hc5_lr, hc5_pr, hc5_lh', hc5_kf', hc5_ko', hc5_ece⟩ := hc5_all
    have hag4 : c4.agreed = row.agreed := hT.core.agreed.trans (hc3_ag.trans env.hc1_pres.agreed)
    have hc2_rx : ∀ c2' : conn.Conn Bf Rn, c2'.has_rx_ack_window = c5.has_rx_ack_window →
        c2'.last_rx_ack_window = c5.last_rx_ack_window →
        (RxAction.process = .process ∧ segSpec.header.flags.ack = true ∧ c2'.has_rx_ack_window = true ∧
          UInt16.ofNat c2'.last_rx_ack_window.val = segSpec.header.window) ∨
        (RxAction.process ≠ .process ∧ c2'.has_rx_ack_window = c1.has_rx_ack_window ∧
          c2'.last_rx_ack_window = c1.last_rx_ack_window) := by
      intro c2' h1 h2
      refine Or.inl ⟨rfl, hack_fl, by rw [h1, hc5_hr, hT.core.has_rx_ack_window, hc3_rx.1], ?_⟩
      rw [h2, hc5_lr, hT.core.last_rx_ack_window, hc3_rx.2, env.hwin_s]
    have hc2_alive : ∀ c2' : conn.Conn Bf Rn, c2'.probes_unanswered = c5.probes_unanswered →
        c2'.last_heard = c5.last_heard → c2'.keep_alive_from = c5.keep_alive_from →
        c2'.keep_alive_owed = c5.keep_alive_owed →
        (RxAction.process = .process ∧ c1.idle = conn.Idle.On ∧ c2'.probes_unanswered = 0#u8 ∧
          c2'.last_heard = now1 ∧ c2'.keep_alive_from = now1 ∧ c2'.keep_alive_owed = conn.KeepAlive.No) ∨
        ((RxAction.process = .process → c1.idle = conn.Idle.Off) ∧
          c2'.probes_unanswered = c1.probes_unanswered ∧ c2'.last_heard = c1.last_heard ∧
          c2'.keep_alive_from = c1.keep_alive_from ∧ c2'.keep_alive_owed = c1.keep_alive_owed) := by
      intro c2' h1 h2 h3 h4
      rw [h1, h2, h3, h4, hc5_pr, hc5_lh', hc5_kf', hc5_ko', hT.core.probes_unanswered,
        hT.core.last_heard, hT.core.keep_alive_from, hT.core.keep_alive_owed]
      rcases hc3_alive with ⟨hid, a1, a2, a3, a4⟩ | ⟨hid, a1, a2, a3, a4⟩
      · exact Or.inl ⟨rfl, hid, a1, a2, a3, a4⟩
      · exact Or.inr ⟨fun _ => hid, a1, a2, a3, a4⟩
    have hc2_ecn : ∀ c2' : conn.Conn Bf Rn, c2'.ecn.ece_owed = c5.ecn.ece_owed →
        (twCeHon row dg segSpec .process = true ∧ c2'.ecn.ece_owed = true) ∨
        (twCeHon row dg segSpec .process = false ∧ RxAction.process = .process ∧
          segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On ∧ c2'.ecn.ece_owed = false) ∨
        (twCeHon row dg segSpec .process = false ∧
          ¬ (RxAction.process = .process ∧ segSpec.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
          c2'.ecn.ece_owed = c1.ecn.ece_owed) := by
      intro c2' he
      rw [he]
      exact tw_go_ecn (fun hd he' => hce_of hd (by rw [env.hc1_pres.agreed]; exact he')) hce_to hrst_s env.hfl_cwr
        hag4 hc4_ece hc5_ece
    have hc5_st : c5.state = conn.State.TimeWait := hc5W.state.trans env.hc1_st
    have hc5_rfin : c5.recv.fin = true := by rw [hc5W.recv]; exact env.hc1_rfin
    have hc5_rxl : c5.recv.next.val < seq.LIMIT.val := by rw [hc5W.recv]; exact env.hc1_rxl
    obtain ⟨c6', hatxt', hfin_t, hfin_f⟩ := arrive_text_tw_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 seg bytes hc5_st hc5_rfin hc5_rxl
    rw [hatxt] at hatxt'; obtain rfl := Result.ok_injective hatxt'
    have hmw_proc_eq : maxw'.val = (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)])).maxWnd := by
      have hst := sndState_snoc_tw (x := twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)
        (by rw [env.hsnd_iss]; rfl) env.huna_nxt_p (Or.inl (env.hseg_isInitSyn_f hsyn_f))
      rw [hst.2.2.2.2]
      dsimp only [twMkRx, Rx.seg, dgArrival]
      simp only [beq_self_eq_true, hack_fl, Bool.true_and, ↓reduceIte]
      rw [env.hsnd_mw, env.hsnd_sh_eq, env.hag_snd]
      unfold peerWindow
      have hwin_tn : segSpec.header.window.toNat = seg.window.val := by
        rw [env.hwin_s, UInt16.toNat_ofNat_of_lt' (by
          have hb := seg.window.hBounds; simp [UScalarTy.numBits] at hb; omega)]
      have rawAgreed : c1.incarnation.agreed = row.incarnation.agreed := env.hc1_pres.agreed
      have rawSend : c1.incarnation.send = row.incarnation.send := env.hc1_pres.send
      rw [hwin_tn, hmaxw_v, rawAgreed, rawSend]
      simp only [hnsyn_seg, Bool.false_eq_true, ↓reduceIte, Nat.max_comm]
    have hmw_proc_le : maxw'.val ≤ 1073725440 := by
      have rawAgreed : c1.incarnation.agreed = row.incarnation.agreed := env.hc1_pres.agreed
      have rawSend : c1.incarnation.send = row.incarnation.send := env.hc1_pres.send
      rw [hmaxw_v, rawAgreed, rawSend]
      have hw_le : seg.window.val ≤ 65535 := by
        have hb := seg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
      have hpow : 2 ^ row.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.hsh_snd
      have hprod : seg.window.val * 2 ^ row.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
        Nat.mul_le_mul hw_le hpow
      exact Nat.max_le.mpr ⟨by exact hprod, env.hmaxw_le⟩
    have hts5 : c5.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)]) = some tc →
          tc.st.tsRecent = UInt32.ofNat c5.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat c5.last_ack_sent.val ∧
          tc.lastRecordMs = c5.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c5.now.val - c5.recv_cold.ts_recent_at.val) := by
      rw [hc5_ag, hc5_tsr, hc5_las, hc5_rc, hc5_now]; exact hT.ts
    -- `arrive_open_general_with` owes on every TIME-WAIT row (our FIN is sent); an
    -- unacceptable segment (the zero-window allowance), with length or without, also owes an ACK.
    have hc6_st : c6.state = conn.State.TimeWait := by
      cases hfb : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rw [hfin_f hfb]; exact hc5_st
      · obtain ⟨tm, hc6_eq, -⟩ := hfin_t hfb
        rw [hc6_eq]
    have hc6_fin : c6.send.fin = c1.send.fin := by
      have h5 : c5.send.fin = c1.send.fin := hc5W.send_fin
      cases hfb : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rw [hfin_f hfb]; exact h5
      · obtain ⟨tm, hc6_eq, -⟩ := hfin_t hfb
        rw [hc6_eq]; exact h5
    obtain ⟨at1, hat1⟩ := env.hc1_fin
    obtain ⟨ao7, hT7, hao7, hao7b⟩ := twOweTail_tw (twInWin row segSpec) hc6_st
      (hc6_fin.trans hat1)
    have hc2_eq' : c2 = { c6 with owes := true, incarnation.ack_owed := ao7 } := hc2_eq.trans hT7
    have hhon : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process).d.ceHonored = true →
        c5.ecn.ece_owed = true := by
      intro hh
      dsimp only [twMkRx, twCeHon] at hh
      simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨⟨⟨hce_dg, -⟩, hecn⟩, -⟩, inWindow⟩ := hh
      have hecn1 : c1.agreed.ecn = conn.Ecn.On := by
        rw [env.hc1_pres.agreed]; revert hecn; cases row.agreed.ecn <;> simp
      apply hc5_ce
      have hc4_ag : c4.agreed = c1.agreed := hT.core.agreed.trans hc3_ag
      rw [hc4_ag, hecn1, hce_of hce_dg hecn1, inWindow]; rfl
    refine env.hfinish_stay .process (Or.inr (Or.inr rfl)) (Or.inl hnsyn_seg) (fun _ => hrst_s) hact_ok ?_
      (fun _ hh => by
        rw [hc2_eq']
        cases hfb : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rw [hfin_f hfb]; exact hhon hh
        · obtain ⟨tm, hc6_eq, -⟩ := hfin_t hfb
          rw [hc6_eq]; exact hhon hh)
    cases hfin_f_b : ((seg.flags &&& arrive.FIN) != 0#u8)
    · have hc6_eq : c6 = c5 := hfin_f hfin_f_b
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [env.hfl_fin, hfin_f_b]; rfl
      subst hc6_eq
      subst hc2_eq'
      have hW : TwCoreW c6 ({ c6 with owes := true, incarnation.ack_owed := ao7 } : conn.Conn Bf Rn) :=
        ((TwCoreEq.refl c6).with_owes_ack true ao7).toW
      exact tw_mk_stay_gen env.hc1_pres env.hc1_step env.hc1_reset env.hc1_def
        env.hc1_times.2.1 (hc5W.trans hW) hc5_def
        (coldMaskSound_of_coreW hc5_sound hW rfl id) hc5_kao ⟨hc5_kf, hc5_lh⟩
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_eq)
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_le)
        (by
          dsimp only
          rw [hc5_ch, env.hc1_pres.challenge, hc5W.settings, env.hc1_pres.settings]
          exact env.hch_le0)
        hc5_ece_imp hts5
        (fun _ => rfl) (env.howed_of_owes_true .process rfl)
        (fun h => by dsimp only; exact hao7 (hc5_ao.trans h))
        (Or.inl (congrArg conn.Timers.retransmit hc5_tim))
        (Or.inl (congrArg conn.Timers.ack hc5_tim))
        (Or.inl (congrArg conn.Timers.persist hc5_tim))
        (by dsimp only; rw [hc5_tim, hc5_twf]; exact env.htw_unchanged .process (Or.inl hnsyn_seg) hrtw_f)
        ⟨by dsimp only; rw [hc5_tim]; exact env.hc1_idle.1, hc5_kaa, hc5_uta⟩
        (by dsimp only; rw [hc5_tim]; exact env.hc1_step.wake_eq)
        (hc2_rx _ rfl rfl) (hc2_alive _ rfl rfl rfl rfl) (fun h => by cases h)
        (fun _ hv => hao7b (by
          have hinw : twInWin row segSpec = false := by
            change twVerd row c1 seg segSpec = .outsideWindow at hv
            unfold twVerd twVerdW at hv; split_ifs at hv
            simp_all
          exact hinw))
        (hc2_ecn _ rfl)
        (Or.inl (by dsimp only; rw [hc5_ch]; exact env.hc1_pres.challenge))
    · obtain ⟨tm, hc6_eq, htm1, htm2, htm3, htm4, htm5, htm6⟩ := hfin_t hfin_f_b
      have hc5_now1 : c5.now = now1 := hc5W.now.trans env.hc1_pres.now
      rw [hc5_now1] at htm5
      have hrtw_t : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process) = true := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [env.hfl_fin, hfin_f_b, hrst_s]; rfl
      obtain ⟨htw_ex', hwk'⟩ := env.htw_restarted .process tm (Or.inl hnsyn_seg) hrtw_t
        htm1 htm2 htm3 htm4 htm5 htm6
      have hao7_t : ao7 = true := hao7 (by rw [hc6_eq])
      subst hao7_t
      subst hc2_eq'; subst hc6_eq
      have hW := (((TwCoreEq.refl c5).with_tw_fin hc5_st tm
        (decide (c5.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val))).with_owes_ack true true).toW
      exact tw_mk_stay_gen env.hc1_pres env.hc1_step env.hc1_reset env.hc1_def
        env.hc1_times.2.1 (hc5W.trans hW) hc5_def
        (coldMaskSound_of_coreW hc5_sound hW rfl id) hc5_kao ⟨hc5_kf, hc5_lh⟩
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_eq)
        (by dsimp only; rw [hc5_mw]; exact hmw_proc_le)
        (by
          dsimp only
          rw [hc5_ch, env.hc1_pres.challenge, hc5W.settings, env.hc1_pres.settings]
          exact env.hch_le0)
        hc5_ece_imp hts5
        (fun _ => rfl) (env.howed_of_owes_true .process rfl) (fun _ => rfl)
        (Or.inr htm1) (Or.inr ⟨htm2, rfl, rfl⟩) (Or.inr htm3)
        (by dsimp only; rw [hc5_now1]; exact htw_ex') ⟨htm4, rfl, rfl⟩ hwk'
        (hc2_rx _ rfl rfl) (hc2_alive _ rfl rfl rfl rfl) (fun h => by cases h) (fun _ _ => rfl)
        (hc2_ecn _ rfl)
        (Or.inl (by dsimp only; rw [hc5_ch]; exact env.hc1_pres.challenge))

/-- On an arrival whose action is not `.process` the RFC leaves the timestamp pair as it was. -/
private theorem tw_ts_non_proc {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (act : RxAction) (hact : act ≠ .process) :
    row.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) := by
  intro hst tc htc
  have h := (env.hpaws_rxEff act).2 hst tc htc
  cases hsp : seg.stamps with
  | none => rw [hsp] at h; exact h
  | some pr =>
    rcases pr with ⟨v, echo⟩
    rw [hsp] at h
    simp only [hact, false_and, and_false, ↓reduceIte] at h
    exact h

private theorem tw_branch_ack {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) act →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act))
    (hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
      finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (timestampPresent : twMiss c1 seg = false) (pawsAccepts : twPawsBool c1 seg = false)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (hce_of : dgCeBit dg = true → c1.agreed.ecn = conn.Ecn.On → ce = true)
    (hce_to : ce = true → dgCeBit dg = true)
    (h2_syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true →
      arrive.Conn.arrive_open_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c1 seg = ok c2)
    (h2_noack : ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = false → c2 = c1)
    (h2_ack : ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2a,
        arrive.Conn.arrive_ack_with
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c1 seg sack sack_len = ok (step, c2a) ∧
        ((step = arrive.Step.Drop ∧
          c2 = { c2a with owes := if c2a.ack_owed then true else c2a.owes }) ∨
         (step = arrive.Step.Go ∧
          ∃ c3 c4 c5 c6,
            alive.Conn.heard
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c2a c2a.now = ok c3 ∧
            (if twInWin row segSpec && (match c3.agreed.stamps with | .On => true | .Off => false)
             then arrive.Conn.note_timestamp
               mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
               mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
               c3 seg = ok c4
             else c4 = c3) ∧
            (let es := if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                          ((seg.flags &&& arrive.CWR) != 0#u8)
                       then { c4.ecn with ece_owed := false } else c4.ecn
             if ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) then
               ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                 (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                 ColdMaskSound c5
             else c5 = { c4 with incarnation.ecn := es }) ∧
            arrive.Conn.arrive_text
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c5 seg bytes = ok c6 ∧
            c2 = twOweTail (twInWin row segSpec) c6))) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  have hts_c1 : ∀ act, act ≠ .process → c1.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c1.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c1.last_ack_sent.val ∧
        tc.lastRecordMs = c1.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c1.now.val - c1.recv_cold.ts_recent_at.val) := by
    intro act hact hst tc htc
    rw [env.hc1_pres.agreed] at hst
    rw [env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]
    exact tw_ts_non_proc env act hact hst tc htc
  cases hsyn_f : ((seg.flags &&& arrive.SYN) != 0#u8)
  · have hsyn_s : segSpec.header.flags.syn = false := by rw [env.hfl_syn, hsyn_f]
    have hnsyn_seg : segSpec.isSyn = false := env.hseg_isSyn_f hsyn_f
    cases hack_f : ((seg.flags &&& arrive.ACK) != 0#u8)
    · -- `rst = false, syn = false, ack = false` → `.dropSilent`
      have hack_s : segSpec.header.flags.ack = false := by rw [env.hfl_ack, hack_f]
      have hc2_eq : c2 = c1 := h2_noack hsyn_f hack_f
      have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) := by
        apply hgate
        unfold SyncedActionOk
        simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, hsyn_s, hack_s,
          Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true, ↓reduceIte]
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx]; simp
      refine env.hfinish_stay .dropSilent (Or.inl rfl) (Or.inl hnsyn_seg) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
      subst c2
      exact env.hmk_stay .dropSilent (TwCoreEq.refl c1)
        (by rw [env.hmw_non_proc .dropSilent (by decide), env.hc1_pres.send])
        (by rw [env.hc1_pres.send]; exact env.hmaxw_le)
        (by rw [env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        rfl
        (fun hce' hece => by rw [env.hc1_pres.ecn_ece]; exact env.hece_non_proc .dropSilent (by decide) hce' hece)
        (hts_c1 .dropSilent (by decide)) id
        (env.howed_of_dropSilent (fun h => env.hc1_step.owes_mono h) env.hc1_def)
        id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (env.htw_unchanged .dropSilent (Or.inl hnsyn_seg) hrtw_f)
        ⟨env.hc1_idle.1, env.hc1_idle.2.1, env.hc1_idle.2.2.1⟩
        env.hc1_step.wake_eq
        (by decide) (fun h => by cases h)
        (Or.inl (by first | exact env.hc1_pres.challenge | exact hnr_ch.trans env.hc1_pres.challenge | (dsimp only; rw [hnr_ch]; exact env.hc1_pres.challenge)))
    · exact tw_branch_ack_go env hgate hfin_prev hrst_f hsyn_f hack_f sack sack_len ce hce_of hce_to
        (h2_ack hsyn_f hack_f)
  · -- `rst = false, syn = true` → RFC 5961 challenge ACK
    have hsyn_s : segSpec.header.flags.syn = true := by rw [env.hfl_syn, hsyn_f]
    obtain ⟨challenged, run, sent, ch, frame, _, _, hch_le', available, hch_start, hch_used⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c1
    have native := TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_runs_challenge
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c1 seg (by
        change c1.state ≠ .SynReceived
        rw [env.hc1_st]
        exact conn.State.noConfusion)
    rw [h2_syn hsyn_f, run, bind_ok, frame] at native
    have hc2'_eq := Result.ok_injective native
    set c3_ch : conn.Conn Bf Rn :=
      { c1 with incarnation.ack_owed := if sent then true else c1.ack_owed, incarnation.challenge := ch } with hc3_def
    have hc2_eq : c2 = if c3_ch.ack_owed then { c3_ch with owes := true } else c3_ch := hc2'_eq
    set actCh : RxAction := if sent then .replyAck else .dropSilent
    have hact_in : actCh = .dropSilent ∨ actCh = .replyAck ∨ actCh = .process := by
      dsimp only [actCh]; cases sent <;> simp
    have hact_ne_proc : actCh ≠ .process := by dsimp only [actCh]; cases sent <;> decide
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh) := by
      apply hgate
      unfold SyncedActionOk ChallengeOk
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, hsyn_s,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
        ↓reduceIte, and_self]
      cases sent <;>
        simp [actCh, twChallengeSuppressed, hrst_s, hsyn_s, timestampPresent, pawsAccepts, ← available]
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival, actCh]
      rw [hsyn_s]; cases sent <;> simp
    have hch_bound : ch.count.val ≤ c1.settings.challenge_limit.val :=
      hch_le' (by
        change c1.challenge.count.val ≤ c1.settings.challenge_limit.val
        rw [env.hc1_pres.challenge, env.hc1_pres.settings]
        exact env.hch_le0)
    have hc3_core : TwCoreEq c1 c3_ch :=
      (TwCoreEq.refl c1).with_challenge (if sent = true then true else c1.ack_owed) ch
    have hc2_core_all : TwCoreEq c1 c2 ∧
        c2.send.max_window = c1.send.max_window ∧ c2.challenge = ch ∧
        c2.ts_recent = c1.ts_recent ∧ c2.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
        c2.ecn.ece_owed = c1.ecn.ece_owed ∧ c2.timers = c1.timers ∧
        c2.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c2.keep_alive_at = c1.keep_alive_at ∧ c2.user_timeout_at = c1.user_timeout_at := by
      by_cases hao : c3_ch.ack_owed = true
      · have hc2_is : c2 = { c3_ch with owes := true } := by rw [hc2_eq]; simp only [hao, ↓reduceIte]
        rw [hc2_is]
        exact ⟨hc3_core.with_owes true, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hc2_is : c2 = c3_ch := by rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]
        rw [hc2_is]
        exact ⟨hc3_core, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hc2_core, hc2_mw, hc2_ch, hc2_tsr, hc2_tsra, hc2_ece, hc2_tim, hc2_twf, hc2_kaa, hc2_uta⟩ := hc2_core_all
    have hc2_owes_true_of_sent : sent = true → c2.owes = true := by
      intro hs
      have ha : c3_ch.ack_owed = true := by rw [hc3_def]; simp only [hs, ↓reduceIte]
      rw [hc2_eq]; simp only [ha, ↓reduceIte]
    have hc2_owes_mono : c1.owes = true → c2.owes = true := by
      intro ho
      by_cases hao : c3_ch.ack_owed = true
      · rw [hc2_eq]; simp only [hao, ↓reduceIte]
      · rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]; exact ho
    have hc2_ack_mono : c1.ack_owed = true → c2.ack_owed = true := by
      intro ha
      have hc3_ao : c3_ch.ack_owed = true := by
        rw [hc3_def]; dsimp only
        cases sent
        · exact ha
        · rfl
      rw [hc2_eq]; simp only [hc3_ao, ↓reduceIte, conn.Conn.ack_owed]
    have hc2_owed_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs actCh)]) ≠ [] →
        (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
        RowReadyOrDeferred c2 := by
      cases hs : sent
      · have hact_eq : actCh = .dropSilent := by simp [actCh, hs]
        rw [hact_eq]
        exact env.howed_of_dropSilent (fun h => hc2_owes_mono (env.hc1_step.owes_mono h))
          (by rw [hc2_core.cold_mask]; exact env.hc1_def)
      · exact env.howed_of_owes_true actCh (hc2_owes_true_of_sent hs)
    refine env.hfinish_stay actCh hact_in (Or.inr hact_ne_proc) (fun h => absurd h hact_ne_proc) hact_ok ?_ (fun h => absurd h hact_ne_proc)
    exact env.hmk_stay actCh hc2_core
      (by rw [env.hmw_non_proc actCh hact_ne_proc, hc2_mw, env.hc1_pres.send])
      (by rw [hc2_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by rw [hc2_ch, hc2_core.settings]; exact hch_bound)
      hc2_ece
      (fun hce hece => by rw [hc2_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actCh hact_ne_proc hce hece)
      (fun hst tc htc => by
        rw [hc2_core.agreed] at hst
        have h := hts_c1 actCh hact_ne_proc hst tc htc
        rw [hc2_tsr, hc2_tsra, hc2_core.last_ack_sent, hc2_core.now]; exact h)
      hc2_owes_mono hc2_owed_r hc2_ack_mono
      (Or.inl (congrArg conn.Timers.retransmit hc2_tim))
      (Or.inl (congrArg conn.Timers.ack hc2_tim))
      (Or.inl (congrArg conn.Timers.persist hc2_tim))
      (by rw [hc2_tim, hc2_twf]; exact env.htw_unchanged actCh (Or.inr hact_ne_proc) hrtw_f)
      ⟨by rw [hc2_tim]; exact env.hc1_idle.1, by rw [hc2_kaa]; exact env.hc1_idle.2.1, by rw [hc2_uta]; exact env.hc1_idle.2.2.1⟩
      (by rw [hc2_tim]; exact env.hc1_step.wake_eq)
      hact_ne_proc (fun hrep => by
          cases hs : sent
          · simp [actCh, hs] at hrep
          · have ha : c3_ch.ack_owed = true := by rw [hc3_def]; simp [hs]
            rw [hc2_eq]; simp only [ha, ↓reduceIte, conn.Conn.ack_owed])
      (Or.inr ⟨c1, env.hc1_pres.challenge, env.hc1_pres.settings, env.hc1_pres.now,
            (by rw [hc2_ch]; exact hch_start), (by rw [hc2_ch, hch_used, ← available]),
            fun hav rb k => by
              have hs : sent = true := available.trans hav
              have hv1 : twVerd row c1 seg segSpec ≠ .rejectSendAck := by
                dsimp only [twVerd, twVerdW]; rw [timestampPresent, pawsAccepts]
                cases twInWin row segSpec <;> simp
              have hv2 : twVerd row c1 seg segSpec ≠ .dropMissingTs := by
                dsimp only [twVerd, twVerdW]; rw [timestampPresent, pawsAccepts]
                cases twInWin row segSpec <;> simp
              unfold challengeAnswered
              simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, actCh, hs, hv1, hv2, hrst_s, hsyn_s,
                tcpLocalConfigOf]⟩)

/-- A non-RST segment without a TSopt on a row that negotiated timestamps: dropped
silently (`dropMissingTs`), the row unchanged. -/
private theorem tw_branch_miss {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_t : twMiss c1 seg = true)
    (hc2 : c2 = c1) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) := by
    unfold ActionOk
    simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, twVerd, hmiss_t]
    exact Or.inr (by simp)
  have hrtw_f : restartsTimeWait inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) = false := by
    unfold restartsTimeWait; dsimp only [twMkRx]; simp
  refine env.hfinish_stay .dropSilent (Or.inl rfl) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_
    (fun h => absurd h (by decide))
  subst c2
  exact env.hmk_stay .dropSilent (TwCoreEq.refl c1)
    (by rw [env.hmw_non_proc .dropSilent (by decide), env.hc1_pres.send])
    (by rw [env.hc1_pres.send]; exact env.hmaxw_le)
    (by rw [env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
    rfl
    (fun hce' hece => by rw [env.hc1_pres.ecn_ece]; exact env.hece_non_proc .dropSilent (by decide) hce' hece)
    (fun hst tc htc => by
      rw [env.hc1_pres.agreed] at hst
      rw [env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]
      exact tw_ts_non_proc env .dropSilent (by decide) hst tc htc)
    id
    (env.howed_of_dropSilent (fun h => env.hc1_step.owes_mono h) env.hc1_def)
    id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (env.htw_unchanged .dropSilent (Or.inr (by decide)) hrtw_f)
    ⟨env.hc1_idle.1, env.hc1_idle.2.1, env.hc1_idle.2.2.1⟩
    env.hc1_step.wake_eq
    (by decide) (fun h => by cases h)
    (Or.inl (by first | exact env.hc1_pres.challenge | exact hnr_ch.trans env.hc1_pres.challenge | (dsimp only; rw [hnr_ch]; exact env.hc1_pres.challenge)))

private theorem tw_paws_rxEff {Bf Rn : Type}
    {row c1 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (hps_some : (peerSyn inc.proto).isSome = true)
    (hts_ok_stamps : tsOkNow inc.agreed inc.proto =
      (match row.agreed.stamps with | .On => true | .Off => false))
    (hc1_pres : TwPreserved row c1 now1)
    (hnow_le : row.now.val ≤ now1.val)
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hstmp_s : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (hfl_rst : segSpec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8))
    (hseq_s : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (hts_sync : row.agreed.stamps = conn.Stamps.On →
      ∀ tc0, tsState inc.agreed inc.proto = some tc0 →
        tc0.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc0.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc0.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc0.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val))
    (h2g : TwPre2GHyp row inc seg segSpec)
    (act : RxAction) :
    (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)).1 = twVerdW row c1 seg segSpec ∧
    (row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        match seg.stamps with
        | none =>
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
        | some (v, _) =>
          if ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
          then
            tc.st.tsRecent = UInt32.ofNat v.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = now1.val ∧
            tc.st.tsRecentValid = true
          else
            tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
            (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) := by
  have hps_none : (peerSyn inc.proto).isNone = false := by
    cases h : peerSyn inc.proto <;> simp [h] at hps_some ⊢
  have htsStep_eq : tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) =
      (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)).2 := by
    unfold tsState; rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  cases hst : row.agreed.stamps with
  | Off =>
    have hpaws_f : twPawsBool c1 seg = false := by
      dsimp only [twPawsBool]; rw [hc1_pres.agreed, hst]; split <;> rfl
    have hts_f : tsOkNow inc.agreed inc.proto = false := by rw [hts_ok_stamps, hst]
    refine ⟨?_, fun h => by cases h⟩
    unfold rxEffect; rw [hps_none]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases tsState inc.agreed inc.proto <;> simp [hts_f, twVerdW, hpaws_f, twMkRx] <;> rfl
  | On =>
    have hts_t : tsOkNow inc.agreed inc.proto = true := by rw [hts_ok_stamps, hst]
    obtain ⟨tc0, htc0⟩ : ∃ tc0, tsState inc.agreed inc.proto = some tc0 := by
      have h := h2g.ts_isSome hst
      cases h0 : tsState inc.agreed inc.proto with
      | none => rw [h0] at h; cases h
      | some tc0 => exact ⟨tc0, rfl⟩
    obtain ⟨htc_r, htc_las, htc_lr, htc_inv⟩ := hts_sync hst tc0 htc0
    have htsVal_eq : twTsVal inc segSpec = seg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
      dsimp only [twTsVal]; rw [hts_t]; simp only [↓reduceIte]
      exact tsValues_head_eq hrep hstmp_s
    have hlt_le : ∀ a b : UInt32, lt32 a b = true → le32 b a = false := by
      intro a b hlt
      cases hl : le32 b a
      · rfl
      · exfalso
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at hlt
        unfold TcpProtoSpec.Before.lt32 at hlt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        unfold le32 at hl
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at hl
        unfold TcpProtoSpec.Before.lt32 at hl
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hl
        rcases hl with heq | hl
        · rw [heq, UInt32.sub_self, UInt32.toNat_zero] at hlt; omega
        · have h1 := a.toNat_lt
          have h2 := b.toNat_lt
          rw [UInt32.toNat_sub] at hlt hl; omega
    obtain ⟨st1, hst1⟩ : ∃ st1 : TsState, st1 =
        (if twInv row seg segSpec now1 then { tc0.st with tsRecentValid := false } else tc0.st) := ⟨_, rfl⟩
    obtain ⟨recd, hrecd⟩ : ∃ recd : Bool, recd =
        ((act == .process) && !segSpec.header.flags.syn && segSpec.header.flags.ack &&
          pawsRecords st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)) := ⟨_, rfl⟩
    have hrx_unfold : rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act) =
        ((paws st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)).1,
         some { st := if recd then (paws st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)).2 else st1,
                lastSegmentMs := now1.val,
                lastRecordMs := if recd then now1.val else tc0.lastRecordMs }) := by
      subst hst1 hrecd
      unfold rxEffect
      rw [hps_none, htc0, hts_t, h2g.paws_enabled]
      rfl
    have hst1_r : st1.tsRecent = UInt32.ofNat row.ts_recent.val := by
      rw [hst1]; split <;> exact htc_r
    have hst1_las : st1.lastAckSent = UInt32.ofNat row.last_ack_sent.val := by
      rw [hst1]; split <;> exact htc_las
    have hst1_inv : st1.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val := by
      rw [hst1]; split
      · next hinv =>
        intro _
        dsimp only [twInv] at hinv; rw [hst] at hinv
        split at hinv
        · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hinv
          exact hinv.2
        · cases hinv
      · intro hv; have := htc_inv hv; omega
    have hst1_valid : ((seg.flags &&& arrive.RST) != 0#u8) = false → seg.stamps.isSome = true →
        tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val → st1.tsRecentValid = false := by
      intro hrst hsome hidle
      have hinv : twInv row seg segSpec now1 = true := by
        dsimp only [twInv]; rw [hst]
        cases hsp : seg.stamps with
        | none => rw [hsp] at hsome; cases hsome
        | some _ => simp [hfl_rst, hrst, hidle]
      rw [hst1, hinv]; rfl
    have hpaws_c1 : twPawsBool c1 seg =
        if ((seg.flags &&& arrive.RST) != 0#u8) then false
        else match seg.stamps with
          | some (v, _) => lt32 (UInt32.ofNat v.val) (UInt32.ofNat row.ts_recent.val) &&
              decide (now1.val - row.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs)
          | none => false := by
      dsimp only [twPawsBool]
      rw [hc1_pres.agreed, hst, hc1_pres.now, hc1_pres.recv_cold, hc1_pres.ts_recent]
      cases seg.stamps <;> rfl
    rw [htsStep_eq, hrx_unfold]
    refine ⟨?_, fun _ tc htc => ?_⟩
    · -- the verdict
      dsimp only
      unfold twVerdW paws
      rw [hpaws_c1, hfl_rst]
      cases hrst : ((seg.flags &&& arrive.RST) != 0#u8)
      · cases hsp : seg.stamps with
        | none =>
          have htsV : twTsVal inc segSpec = none := by rw [htsVal_eq, hsp]; rfl
          simp only [htsV, Bool.false_eq_true, ↓reduceIte]
        | some pr =>
          rcases pr with ⟨v, echo⟩
          have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
          simp only [htsV, hst1_r, Bool.false_eq_true, ↓reduceIte]
          by_cases hidle : tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val
          · have hv := hst1_valid hrst (by rw [hsp]; rfl) hidle
            have hnle : decide (now1.val - row.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs) = false :=
              decide_eq_false (by omega)
            simp only [hv, hnle, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            cases twInWin row segSpec
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl
          · have hv : st1.tsRecentValid = true := by
              cases h : st1.tsRecentValid
              · exact absurd (hst1_inv h) hidle
              · rfl
            have hle : decide (now1.val - row.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs) = true :=
              decide_eq_true (by omega)
            simp only [hv, hle, Bool.true_and, Bool.and_true]
            cases lt32 (UInt32.ofNat v.val) (UInt32.ofNat row.ts_recent.val) <;>
              cases twInWin row segSpec
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl
            · simp only [↓reduceIte]
            · simp only [↓reduceIte]
      · simp only [Bool.false_eq_true, ↓reduceIte]
    · -- the timestamp state
      obtain rfl := Option.some.inj htc
      dsimp only
      have hrec_t : recd = true →
          ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
            segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
            ∃ v echo, seg.stamps = some (v, echo) ∧
              (st1.tsRecentValid = false ∨ le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true) ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true := by
        intro hr
        rw [hrecd] at hr
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hr
        obtain ⟨⟨⟨hact, hsyn⟩, hack⟩, hpr⟩ := hr
        unfold pawsRecords at hpr
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hpr
        obtain ⟨hrst_s, hpr⟩ := hpr
        have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by rw [← hfl_rst]; exact hrst_s
        cases hsp : seg.stamps with
        | none =>
          have htsV : twTsVal inc segSpec = none := by rw [htsVal_eq, hsp]; rfl
          rw [htsV] at hpr; cases hpr
        | some pr =>
          rcases pr with ⟨v, echo⟩
          have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
          rw [htsV] at hpr
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hpr
          obtain ⟨⟨hval, hinw⟩, hle⟩ := hpr
          refine ⟨hrst, hact, hsyn, hack, v, echo, rfl, ?_, hinw, ?_⟩
          · rw [hst1_r] at hval; exact hval
          · rw [← hseq_s, ← hst1_las]; exact hle
      have hrec_f : recd = false → ¬ (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
            segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
            ∃ v echo, seg.stamps = some (v, echo) ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true) := by
        rintro hr ⟨hrst, hact, hsyn, hack, v, echo, hsp, hts, hinw, hle⟩
        have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
        rw [hrecd] at hr
        unfold pawsRecords at hr
        rw [htsV] at hr
        rcases hts with h | h
        · simp [hst1_r, h, hinw, hst1_las, hseq_s, hle, hact, hsyn, hack, hfl_rst, hrst] at hr
        · simp [hst1_valid hrst (by rw [hsp]; rfl) h, hinw, hst1_las, hseq_s, hle, hact, hsyn, hack,
            hfl_rst, hrst] at hr
      have hpr2 : recd = true → ∀ v echo, seg.stamps = some (v, echo) →
          (paws st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)).2 =
            { st1 with tsRecent := UInt32.ofNat v.val, tsRecentValid := true } := by
        intro hr v echo hsp
        obtain ⟨hrst, -, -, -, v', echo', hsp', hval, hinw, hle⟩ := hrec_t hr
        rw [hsp] at hsp'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp')
        have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
        have hrst_s : segSpec.header.flags.rst = false := by rw [hfl_rst, hrst]
        unfold paws
        rw [htsV, hrst_s, hinw]
        have hnrej : (st1.tsRecentValid && lt32 (UInt32.ofNat v.val) st1.tsRecent) = false := by
          rcases hval with h | h
          · rw [h]; rfl
          · rw [hst1_r]
            cases hl : lt32 (UInt32.ofNat v.val) (UInt32.ofNat row.ts_recent.val)
            · simp
            · rw [hlt_le _ _ hl] at h; cases h
        have hcond : ((!st1.tsRecentValid || le32 st1.tsRecent (UInt32.ofNat v.val)) &&
            le32 segSpec.header.seq st1.lastAckSent) = true := by
          rw [hst1_r, hst1_las, hseq_s, hle]
          rcases hval with h | h
          · rw [h]; rfl
          · rw [h]; simp
        simp only [hnrej, hcond, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      cases hsp : seg.stamps with
      | none =>
        have hr : recd = false := by
          cases h : recd
          · rfl
          · obtain ⟨-, -, -, -, v, echo, hsp', -⟩ := hrec_t h; rw [hsp] at hsp'; cases hsp'
        simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hst1_r, hst1_las, htc_lr, hst1_inv⟩
      | some pr =>
        rcases pr with ⟨v, echo⟩
        dsimp only
        cases hr : recd
        · have hnc := hrec_f hr
          have hnot : ¬ (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) :=
            fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => hnc ⟨h1, h2, h3, h4, v, echo, hsp, h7, h5, h6⟩
          simp only [hnot, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hst1_r, hst1_las, htc_lr, hst1_inv⟩
        · obtain ⟨h1, h2, h3, h4, v', echo', hsp', hval, h5, h6⟩ := hrec_t hr
          rw [hsp] at hsp'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp')
          have h7 : le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
              tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val :=
            hval.elim (fun h => Or.inr (hst1_inv h)) Or.inl
          have hyes : ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) := ⟨h1, h2, h3, h4, h5, h6, h7⟩
          rw [hpr2 hr v echo hsp]
          simp only [hyes, and_self, ↓reduceIte, hst1_las, and_true]

/-- `arrive_open_with` on a row that cannot reopen is `arrive_open_general_with` with
the SACK blocks and CE bit it passes on; a CE mark on an ECN row is passed on. -/
private theorem tw_reduce_ce {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hno : reopenTwScope c seg = false)
    (hp3 : c.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hns : c.state ≠ conn.State.SynReceived) :
    ∃ (sk : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (skl : U8) (ce' : Bool),
      arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
        arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sk skl ce' ∧
      (ce = true → c.agreed.ecn = conn.Ecn.On → ce' = true) ∧ (ce' = true → ce = true) := by
  have hred := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec iR iM eR eM
    c decoded seg bytes ends ce now hno hp3 hns
  dsimp only at hred
  refine ⟨_, _, _, hred, fun hce hecn => ?_, fun hce' => ?_⟩
  · simp [hce, hecn]
  · revert hce'; split <;> simp

/-- Core branch classifier for `arrive_open_with` on a live `TimeWait` row with
`reopenTwScope row seg = false`. Constructs `x : Rx`, proves `RecvOk` and `AgreedOk`,
and produces either `TwStayRel` (with `action ∈ { dropSilent, replyAck, process }`)
or `TwResetRel` (with `action = .reset`). -/
theorem tw_branch_classify {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row row2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {now1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hrecv_fin : row.recv.fin = true)
    (hnow_le : row.now.val ≤ now1.val)
    (hst02 : TwLiveStep row row2 now1)
    (hno_reop : reopenTwScope row seg = false)
    (hrec_net : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hfl_s : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (hseq_s : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (hack_s : segSpec.header.ack = UInt32.ofNat seg.ack.val)
    (hwin_s : segSpec.header.window = UInt16.ofNat seg.window.val)
    (htxt_s : seg.text.val = segSpec.data.length)
    (hstmp_s : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (htext_le : seg.text.val ≤ 65535)
    (hdis_f : discardsSyn (dgArrival dg net segSpec) = false)
    (hloc_f : (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (haow : arrive.Conn.arrive_open_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 decoded seg bytes row.ends (dgCeBit dg) now1 = ok (arrive.Reply.None, c'))
    (h2g : TwPre2GHyp row inc seg segSpec) :
    ∃ x : Rx,
      x.t = now1.val ∧
      x.bytes = tcpOcts bytes.val ∧
      x.arrival = dgArrival dg net segSpec ∧
      (x.seg.isSyn = false ∨ x.d.action ≠ .process) ∧
      RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes key)
        inc.agreed inc.proto x ∧
      AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
        (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
        (inc.proto ++ [.received x]) inc.agreed ∧
      (∃ rs, receiveState inc.agreed inc.proto = some rs ∧ x.d.queued = rs.queued ∧ rs.finDone = true) ∧
      (x.d.timestampOffer = row.settings.offer_timestamps ∧ x.d.hostThrottled = false ∧
        (x.d.throttled = true → TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable row2 = false)) ∧
      (((x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process) ∧
        TwStayRel row c' now1 inc x) ∨
       (x.d.action = .reset ∧ TwResetRel row c' now1)) := by
  -- Extract baseline invariants on `row` and `inc`
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have hwf0 := hRows.slot_wf i row hslot
  have hch_le0 : row.challenge.count.val ≤ row.settings.challenge_limit.val :=
    hwf0.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, -, -, hmaxw_le, hsh_snd, -,
    hirs_lo, hirs_nxt, hnxt_edge, hW_le, -, hedge_lim, -, -, -, -, hkaf_le, -, hos_le, hlh_le, -⟩ :=
    hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    omega
  have hrx_lim : row.recv.next.val < seq.LIMIT.val := by omega
  have huna_lim : row.send.una.val < seq.LIMIT.val := by omega
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  have hsy_t : synced inc.agreed inc.proto = true := by unfold synced; rw [hph_sync]
  have hinc_mem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hact.2.2.1
  set net0 : TcpProtoSpec.Network := netSwap (TcpSegmentRfc.netOf net)
  obtain ⟨net0', hnet0_p, -, het0⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0' = net0 := by
    rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hvu0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0 inc.agreed inc.proto :=
    het0.2.2.2.2.1
  obtain ⟨rs, hrs, hrs_nxt, hrs_fd0, -, -⟩ := hrmi.rcv_sync h4t (by rw [htw]; intro h; cases h)
  have hrs_fd : rs.finDone = true := by rw [hrs_fd0, hrecv_fin]
  have hps_some : (peerSyn inc.proto).isSome = true := by
    have h := receiveState_isSome_iff_peerSyn_of_valid hvu0.2.2.2.2.2.2.2.2.2.2
    rw [hrs] at h; exact h.symm
  have hAg0 : AgreedOk net0.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      inc.proto inc.agreed := by
    cases hp : inc.proto using List.reverseRecOn with
    | nil => rw [hp] at hps_some; simp [peerSyn, rxs] at hps_some
    | append_singleton pre last =>
      have hlast := hvu0.2.2.2.2.2.2.2.2.2.2 (pre, last)
        (by rw [hp, withPrefix_snoc_local]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have h1 := hlast.1
      exact h1
  have hpf_eq : peerFinSeq inc.agreed inc.proto = some (UInt32.ofNat row.recv.next.val - 1) := by
    rw [← hrs_nxt]; exact peerFinSeq_eq_next_sub_one hvu0.2.2.2.2.2.2.2.2.2.2 hrs hrs_fd
  have hiss_lt : row.send.iss.val < row.send.max.val := by
    by_contra hge
    have heq : row.send.max.val = row.send.iss.val := by omega
    have hns := hrmi.unsent_syn_no_syns h4t heq
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    exact ourFinAcked_implies_ourSyns_ne_nil hvu0 hofa hns
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, -, hsnd_mw, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hfin_sent : ∃ at', row.send.fin = conn.Fin.Sent at' := by
    have hne : row.send.fin ≠ conn.Fin.None := hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    cases hf : row.send.fin with
    | None => exact absurd hf hne
    | Queued =>
      have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hf)
      unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
    | Sent at' => exact ⟨at', rfl⟩
  have hhs : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    have hos_ne : ourSyns inc.proto ≠ [] := by
      have hofa : ourFinAcked inc.agreed inc.proto = true := by
        have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
      exact fun h => ourFinAcked_implies_ourSyns_ne_nil hvu0 hofa h
    cases ho : ourSyns inc.proto with
    | nil => exact absurd ho hos_ne
    | cons _ _ => simp [hps_some]
  obtain ⟨hrcv_sh_eq, hsnd_sh_eq, hts_ok_eq⟩ :=
    TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled hAg0 hhs h2g.crossing_settled
  obtain ⟨-, hag_rcv, hag_snd, hag_ts, -, -⟩ := hrmi.agreed_sync h4t (by rw [htw]; intro h; cases h)
  -- Idle deadlines on a TIME-WAIT row are FAR (`idle_deadlines_exact`); the tick keeps them
  -- or clears them.
  have hid_ex := hNb.idle_deadlines_exact i row hslot
  have hkd : keepAliveDeadline row = seq.FAR.val := by unfold keepAliveDeadline; simp [htw]
  have hud : userTimeoutDeadline row = seq.FAR.val := by unfold userTimeoutDeadline; simp [htw]
  have hrow_kaa : row.keep_alive_at = seq.FAR := by
    cases hid : row.idle
    · exact (hid_ex.2.2.1 hid).1
    · exact UScalar.eq_of_val_eq ((hid_ex.2.2.2 hid).1.trans hkd)
  have hrow_uta : row.user_timeout_at = seq.FAR := by
    cases hid : row.idle
    · exact (hid_ex.2.2.1 hid).2.1
    · exact UScalar.eq_of_val_eq ((hid_ex.2.2.2 hid).2.trans hud)
  have hrow_idle : row.timers.idle = seq.FAR :=
    UScalar.eq_of_val_eq (by rw [hid_ex.1, hrow_kaa, hrow_uta, Nat.min_self])
  have hc1_idle : row2.timers.idle = seq.FAR ∧ row2.keep_alive_at = seq.FAR ∧
      row2.user_timeout_at = seq.FAR ∧
      (row2.keep_alive_owed = conn.KeepAlive.No ∨ row2.keep_alive_owed = row.keep_alive_owed) := by
    rcases hst02.idle_eq_or_far with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a.trans hrow_idle, b.trans hrow_kaa, c.trans hrow_uta, Or.inr d⟩
    · exact ⟨a, b, c, Or.inl d⟩
  have hno_reop2 : reopenTwScope row2 seg = false :=
    (hst02.pres.reopen_scope_eq htw seg).trans hno_reop
  -- The row the arrival runs on is `row2` (`c1`); its facts
  have hc1_st : row2.state = conn.State.TimeWait := hst02.pres.state
  have hc1_rfin : row2.recv.fin = true := by rw [hst02.pres.recv]; exact hrecv_fin
  have hc1_fsent : ∃ at', row2.send.fin = conn.Fin.Sent at' := by rw [hst02.pres.send]; exact hfin_sent
  have hc1_B : 4294967296 ≤ row2.recv.next.val := by rw [hst02.pres.recv]; exact hB
  have hc1_rxl : row2.recv.next.val < seq.LIMIT.val := by rw [hst02.pres.recv]; exact hrx_lim
  have hc1_W : row2.recv.edge.val - row2.recv.next.val ≤ 1073741824 := by
    rw [hst02.pres.recv]; exact hW_le
  have hc1_una : row2.send.una.val < seq.LIMIT.val := by rw [hst02.pres.send]; exact huna_lim
  have hc1_sh : row2.agreed.send_shift.val ≤ 14 := by rw [hst02.pres.agreed]; exact hsh_snd
  have hc1_pres : TwPreserved row row2 now1 := hst02.pres
  have hc1_step : TwLiveStep row row2 now1 := hst02
  have hc1_def : (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hst02.cold_def_eq
  have hc1_sound : ColdMaskSound row2 := hst02.cold_sound (hRows.cold_mask_sound i row hslot)
  have hc1_times : row2.keep_alive_from.val ≤ now1.val ∧
      row2.outstanding_since.val ≤ now1.val ∧ row2.last_heard.val ≤ now1.val :=
    hc1_step.times_le hkaf_le hos_le hlh_le hnow_le
  have hc1_reset : row2.reset = conn.Reset.None := by
    rw [hc1_pres.reset]; exact hRows.live_no_reset i row hslot (by rw [htw]; intro h; cases h)
  -- `arrive_open_with` is `arrive_open_general_with` with the effective SACK blocks and CE bit
  obtain ⟨sk', skl', ce', hred, hce_of, hce_to⟩ := tw_reduce_ce
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row2 decoded seg bytes row.ends (dgCeBit dg) now1 hno_reop2
    (Or.inl (by rw [hc1_st]; intro h; cases h))
    (by rw [hc1_st]; exact conn.State.noConfusion)
  rw [hred] at haow
  have hns : row2.state ≠ conn.State.SynReceived := by rw [hc1_st]; intro h; cases h
  have hack_total : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      ¬ (row2.agreed.stamps = conn.Stamps.On ∧ seg.stamps.isNone = true) →
      ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2, arrive.Conn.arrive_ack_with
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row2 seg sk' skl' = ok (step, c2) ∧
        step ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
        (∀ r, step ≠ arrive.Step.Reset r) ∧
        (step = arrive.Step.Go →
          c2.recv.next.val < seq.LIMIT.val ∧
          ∀ c5 : conn.Conn Bf Rn,
            c5.state = c2.state → c5.recv = c2.recv → c5.send = c2.send →
            c5.agreed = c2.agreed → c5.now = c2.now → c5.idle = c2.idle →
            c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
            (ColdMaskSound c2 → ColdMaskSound c5) →
            ∃ c6, arrive.Conn.arrive_text
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c5 seg bytes = ok c6) := by
    intro _ _ _ _
    obtain ⟨ack, -, step, c2, hacw, hbad, hgood⟩ :=
      TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 seg sk' skl' hc1_st hc1_una hc1_rxl hc1_sh
    have hstep : step = arrive.Step.Drop ∨
        (step = arrive.Step.Go ∧ c2.state = row2.state ∧ c2.recv = row2.recv) := by
      by_cases hb : ack.val < row2.send.una.val - row2.send.max_window.val ∨ ack.val > row2.send.max.val
      · exact Or.inl (hbad hb).1
      · obtain ⟨hs, maxw', -, hnt, ht⟩ := hgood hb
        refine Or.inr ⟨hs, ?_⟩
        by_cases hcond : row2.send.una = row2.send.iss ∧ row2.send.una.val < ack.val
        · obtain ⟨_, _, _, -, -, hc⟩ := ht hcond
          rw [hc]; exact ⟨rfl, rfl⟩
        · rw [hnt hcond]; exact ⟨rfl, rfl⟩
    refine ⟨step, c2, hacw, ?_, ?_, ?_⟩
    · rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
    · intro r; rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
    · intro hgo
      rcases hstep with h | ⟨-, hst, hrecv⟩
      · rw [h] at hgo; cases hgo
      · refine ⟨by rw [hrecv]; exact hc1_rxl, fun c5 h5st h5recv _ _ _ _ _ _ _ => ?_⟩
        obtain ⟨c6, hc6, -, -⟩ := arrive_text_tw_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 seg bytes (h5st.trans (hst.trans hc1_st))
          (by
            change c5.recv.fin = true
            rw [h5recv, hrecv]
            exact hc1_rfin)
          (by
            change c5.recv.next.val < seq.LIMIT.val
            rw [h5recv, hrecv]
            exact hc1_rxl)
        exact ⟨c6, hc6⟩
  obtain ⟨lifted, hlifted, c'', hgen, hb_rst, hb_miss, hb_rej, hb_pass⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 seg bytes sk' skl' ce' hns hc1_B hc1_rxl hc1_W htext_le hack_total
  rw [haow] at hgen
  obtain ⟨-, hc''⟩ := Prod.mk.inj (Result.ok_injective hgen)
  subst hc''
  -- Relate Rust's `paws`, `acc` and zero-window allowance on `row2` to the RFC's
  obtain ⟨hfl_fin, hfl_syn, hfl_rst, hfl_ack, hfl_cwr⟩ := seg_flags_eq hfl_s
  have hfl_urg : segSpec.header.flags.urg = ((seg.flags &&& arrive.URG) != 0#u8) := by
    rw [hfl_s]; exact (flags_bit_of_val seg.flags arrive.URG 5 (by unfold arrive.URG; decide)).symm
  have hsegLen_eq : segSpec.segLen =
      seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
    unfold Segment.segLen; rw [htxt_s, hfl_syn, hfl_fin]
  have hacc_eq :
      TcpLayerAcceptable.layerOk row2.recv.next.val (row2.recv.edge.val - row2.recv.next.val)
        seg.seq.val (seg.text.val +
          (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
          (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)) =
      twInWin row segSpec := by
    rw [hc1_pres.recv]
    have hs_lt : seg.seq.val < 4294967296 := seg.seq.hBounds
    have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
      rw [hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using hs_lt)]
    have hL_lt : seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) < 1073741824 := by
      have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
      have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
      omega
    exact TcpLayerAcceptable.layerOk_eq row.recv.next.val (row.recv.edge.val - row.recv.next.val)
      seg.seq.val _ hB hs_lt hW_le hL_lt segSpec hseq_tn hsegLen_eq
  have hlift_row : seq.lift_seq row.recv.next seg.seq = ok lifted := by
    rw [← hc1_pres.recv] at *; exact hlifted
  have hlim62 : row.recv.next.val < 2 ^ 62 := by
    have hl : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
    omega
  have hat_next : lifted = row.recv.next ↔ segSpec.header.seq = twRcvNxt row := by
    dsimp only [twRcvNxt]; rw [hseq_s]
    exact lift_seq_eq_base_iff hB hlim62 hlift_row
  have hat_next1 : lifted.val = row.recv.next.val + 1 →
      segSpec.header.seq = twRcvNxt row + 1 := by
    intro h; dsimp only [twRcvNxt]; rw [hseq_s]
    exact lift_seq_eq_next1 hB hlim62 hlift_row h
  have hW_row : row2.recv.edge.val - row2.recv.next.val = twRcvWnd row := by
    rw [hc1_pres.recv]; rfl
  -- Common `RxDecision` facts
  have hts_ok_stamps : tsOkNow inc.agreed inc.proto =
      (match row.agreed.stamps with | .On => true | .Off => false) := by
    rw [hts_ok_eq, hag_ts]; cases row.agreed.stamps <;> rfl
  have hpaws_rxEff := fun act => tw_paws_rxEff (dg := dg) (net := net) (bytes := bytes) (rs := rs)
    hps_some hts_ok_stamps hc1_pres hnow_le hrep hstmp_s hfl_rst hseq_s
    (fun hst tc0 htc0 =>
      let h := (hrmi.ts_sync h4t hst).2.2.2.2.2.2 tc0 htc0
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) h2g act
  have hverd_ok : ∀ act,
      (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.verdict =
        (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
          (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)).1 ∨
      ((twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.verdict = .dropMissingTs ∧
        missingTs inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = true) := by
    intro act
    cases hm : twMiss row2 seg
    · left
      show twVerd row row2 seg segSpec = _
      have hv : twVerd row row2 seg segSpec = twVerdW row row2 seg segSpec := by
        unfold twVerd; rw [hm]; rfl
      rw [hv]; exact (hpaws_rxEff act).1.symm
    · right
      refine ⟨show twVerd row row2 seg segSpec = .dropMissingTs by unfold twVerd; rw [hm]; rfl, ?_⟩
      dsimp only [twMiss] at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      obtain ⟨⟨hrst0, hst0⟩, hnone⟩ := hm
      have hst_on : row.agreed.stamps = conn.Stamps.On := by
        rw [← hc1_pres.agreed]; revert hst0; cases row2.agreed.stamps <;> simp
      have hsn : seg.stamps = none := Option.isNone_iff_eq_none.mp hnone
      unfold missingTs
      have htv : segSpec.tsValues = [] := by
        have h := tsValues_head_eq hrep hstmp_s
        rw [hsn] at h
        cases hl : segSpec.tsValues with
        | nil => rfl
        | cons _ _ => rw [hl] at h; simp at h
      simp [twMkRx, Rx.seg, dgArrival, hsy_t, hts_ok_stamps, hst_on, hfl_rst, hrst0, htv]
  -- Shared `RecvOk` builder given `ActionOk`, `isSyn = false ∨ act ≠ .process`, and `act = .process → rst = false`
  have hmk_recvOk : ∀ act,
      (segSpec.isSyn = false ∨ act ≠ .process) →
      (act = .process → segSpec.header.flags.rst = false) →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) →
      RecvOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) := by
    intro act hnsyn hproc_nrst hact_ok
    have hnot_hs : isHandshakeSyn inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = false :=
      (peerSyns_snoc_tw_settled (x := twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) hnsyn h2g.crossing_settled).2
    refine ⟨hrec_net, ?_, ?_, hverd_ok act, ?_, ?_, trivial, ?_, ?_, ?_, ?_⟩
    · dsimp only [twMkRx, Rx.seg, dgArrival, twRstEcho]
      split
      · exact optionChoice_head_map _
      · rfl
    · rw [hnot_hs]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold PawsTsInput; dsimp only [twMkRx, Rx.seg, dgArrival, twTsVal]
      split
      · exact optionChoice_head_map _
      · rfl
    · unfold InvalidateOk
      cases hts_st : tsState inc.agreed inc.proto with
      | none =>
        have hst_off : row.agreed.stamps = conn.Stamps.Off := by
          cases h0 : row.agreed.stamps with
          | Off => rfl
          | On => have := h2g.ts_isSome h0; rw [hts_st] at this; cases this
        dsimp only [twMkRx, twInv]; rw [hst_off]
      | some tc0 =>
        cases hst0 : row.agreed.stamps with
        | Off =>
          have hts_f : tsOkNow inc.agreed inc.proto = false := by rw [hts_ok_stamps, hst0]
          simp [hts_f, twMkRx, twInv, hst0]
        | On =>
          have hts_t : tsOkNow inc.agreed inc.proto = true := by rw [hts_ok_stamps, hst0]
          obtain ⟨-, -, htc_lr, -, -, -⟩ := (hrmi.ts_sync h4t hst0).2.2.2.2.2.2 tc0 hts_st
          obtain ⟨hlr_le, -, -, -⟩ := tsState_lastRecord_le_lastSegment inc.agreed inc.proto hvu0.2.2.2.2.2.2.1 tc0 hts_st
          cases hrst_b : segSpec.header.flags.rst with
          | true =>
            simp only [twMkRx, Rx.seg, dgArrival, twInv, hst0, hrst_b, Bool.not_true, Bool.and_false,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases seg.stamps <;> rfl
          | false =>
            simp only [twMkRx, Rx.seg, dgArrival, h2g.paws_enabled, hts_t, hrst_b, Bool.not_false,
              Bool.and_true, ↓reduceIte, twInv, hst0, Bool.true_and]
            cases hsp : seg.stamps with
            | none =>
              have htsV : twTsVal inc segSpec = none := by
                dsimp only [twTsVal]; rw [hts_t]; simp only [↓reduceIte]
                rw [tsValues_head_eq hrep hstmp_s, hsp]; rfl
              refine ⟨fun ⟨_, v, hv, _⟩ => (by rw [htsV] at hv; cases hv), fun h => by cases h⟩
            | some pr =>
              refine ⟨fun ⟨hgt, _⟩ => ?_, fun h => ?_⟩
              · rw [decide_eq_true_iff]; omega
              · rw [decide_eq_true_iff] at h; omega
    · unfold ReceiveQueueOk receiveArrival
      rw [hrs]
      cases ht : (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).taken <;> simp [ht, hrs_fd, twMkRx]
    · have hg_f : (discardsSyn (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).arrival ||
          ((twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).seg.header.flags.syn && net0.localGroup)) = false := by
        change (discardsSyn (dgArrival dg net segSpec) || (segSpec.header.flags.syn && net0.localGroup)) = false
        rw [hdis_f, hloc_f]; rfl
      rw [hg_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hact_ok
    · intro hce; dsimp only [twMkRx, Rx.seg, dgArrival, twCeHon] at hce ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hce
      exact ⟨hce.1.1.1.1, hsy_t, hce.1.1.1.2⟩
    · intro h; rw [hsy_t] at h; cases h
    · intro _
      refine ⟨inWindowOk_of_sentAcksBounded h2g.sentAcks_bounded, ?_, ?_, ?_⟩
      · unfold RcvNxtOk; rw [hrs]; exact hrs_nxt.symm
      · rw [hrcv_sh_eq, hag_rcv]; exact h2g.edge_shift_bound
      · intro hce hacc hact_p _ hreq
        have hecn_on : row.agreed.ecn = conn.Ecn.On := h2g.ecn_req hreq
        have hrst_f : segSpec.header.flags.rst = false := hproc_nrst hact_p
        have hact_eq : act = .process := hact_p
        have hinw : twInWin row segSpec = true := by
          revert hacc; dsimp only [twMkRx, twVerd, twVerdW]
          cases twMiss row2 seg <;> cases twPawsBool row2 seg <;> cases twInWin row segSpec <;> simp
        dsimp only [twMkRx, Rx.ce, dgArrival] at hce
        dsimp only [twMkRx, twCeHon]; subst hact_eq; simp [hce, hrst_f, hecn_on, hinw]
  -- Shared RFC & state helpers
  have htw_ex0 := hNb.time_wait_exact i row inc hact htw
  have hrst_echo_acc : ∀ act,
      rstEchoAccepted (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = true := by
    intro act; unfold rstEchoAccepted
    dsimp only; split_ifs
    · rfl
    · cases (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.rstEcho <;> rfl
  have hecn_ece0 : eceOn inc.proto = true → row.ecn.ece_owed = true := ((hrmi.ecn_sync h4t).2.2.2.1).mp
  have hseg_isSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isSyn = false := by
    intro h; unfold Segment.isSyn; rw [hfl_syn, h]
  have hseg_isInitSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isInitialSyn = false := by
    intro h; unfold Segment.isInitialSyn; rw [hfl_syn, h]; rfl
  have htw_stay_proto : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      timeWait inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) = true := fun act hnsyn =>
    (state_snoc_tw htw_proto hph_sync (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn).1
  have htw_anc_stay : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) =
        if restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) then now1.val
        else twAnchor inc.agreed inc.proto := fun act hnsyn =>
    twAnchor_snoc_tw htw_proto (htw_stay_proto act hnsyn)
  have hmw_non_proc : ∀ act, act ≠ .process →
      (sndState inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)])).maxWnd =
        row.send.max_window.val := by
    intro act hnp
    have hst := sndState_snoc_tw (x := twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)
      (by rw [hsnd_iss]; rfl) huna_nxt_p (Or.inr hnp)
    have hbf : (act == .process) = false := beq_eq_false_iff_ne.mpr hnp
    rw [hst.2.2.2.2]; dsimp only [twMkRx]; simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hsnd_mw
  have hece_non_proc : ∀ act, act ≠ .process →
      (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = false →
      eceOn (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) = true →
      row.ecn.ece_owed = true := by
    intro act hnp hce_f hece
    rw [eceOn_snoc_received, hce_f] at hece
    have hbf : (act == .process) = false := beq_eq_false_iff_ne.mpr hnp
    dsimp only [twMkRx] at hece
    simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hece
    exact hecn_ece0 hece
  have hfinish_stay : ∀ act,
      (act = .dropSilent ∨ act = .replyAck ∨ act = .process) →
      (segSpec.isSyn = false ∨ act ≠ .process) →
      (act = .process → segSpec.header.flags.rst = false) →
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) →
      TwStayPre row c' now1 inc (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) →
      (act = .process → (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = true →
        c'.ecn.ece_owed = true) →
      TwBranchResult config key row row2 c' now1 inc dg net bytes segSpec := by
    intro act hact_in hnsyn hproc_nrst hact_ok hpre hce
    refine ⟨twMkRx row row2 now1 inc dg net bytes seg segSpec rs act, rfl, rfl, rfl, hnsyn,
      hmk_recvOk act hnsyn hproc_nrst hact_ok,
      agreedOk_snoc_tw_settled hnsyn h2g.crossing_settled hAg0,
      ⟨rs, hrs, rfl, hrs_fd⟩,
      twMkRx_policy_read row row2 now1 inc dg net bytes seg segSpec rs act,
      Or.inl ⟨hact_in, hpre.to_rel (fun hh => ?_) (fun hh => ?_)⟩⟩
    rotate_left
    · revert hh
      dsimp only [twMkRx, twCeHon]
      cases e : row.agreed.ecn <;> simp
    cases hp : (act == .process)
    · have hf : (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act).d.ceHonored = false := by
        dsimp only [twMkRx, twCeHon]; rw [hp]; simp
      rw [hf] at hh; cases hh
    · exact hce (beq_iff_eq.mp hp) hh
  have hts_unchanged : ∀ act, act ≠ .process →
      row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) := by
    intro act hnp hst tc htc
    have hts := (hpaws_rxEff act).2 hst tc htc
    cases hsp : seg.stamps with
    | none => rw [hsp] at hts; exact hts
    | some pr =>
      rcases pr with ⟨v, echo⟩
      rw [hsp] at hts
      dsimp only at hts
      split at hts
      · rename_i h; exact absurd h.2.1 hnp
      · exact hts
  have howed_of_owes_true : ∀ (act : RxAction), c'.owes = true →
      owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c' := fun _ ho _ _ => Or.inl ho
  have howed_of_dropSilent : (row.owes = true → c'.owes = true) →
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs .dropSilent)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c' := by
    intro hm hdef hne hpre
    rw [owedReplies_snoc_tw hph_sync] at hne
    rcases hpre hne with ho | hd
    · exact Or.inl (hm ho)
    · exact Or.inr (by rw [hdef]; exact hd)
  have htw_unchanged : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = false →
      row2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
      row2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val) := by
    intro act hnsyn hnr
    rw [htw_anc_stay act hnsyn, hnr, hc1_pres.time_wait]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨htw_ex0.1, hc1_pres.tw_at_far.trans htw_ex0.2⟩
  have htw_restarted : ∀ act (tm : conn.Timers), (segSpec.isSyn = false ∨ act ≠ .process) →
      restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) = true →
      tm.retransmit = seq.FAR → tm.ack = seq.FAR → tm.persist = seq.FAR → tm.idle = seq.FAR →
      tm.time_wait.val = min (now1.val + 2 * mslMs) seq.FAR.val → tm.wake = tm.time_wait →
      (tm.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs) seq.FAR.val ∧
       decide (now1.val + 2 * mslMs = seq.FAR.val) =
         decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act)]) + 2 * mslMs = seq.FAR.val)) ∧
      tm.wake.val = min tm.retransmit.val (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) := by
    intro act tm hnsyn hrst_tw h1 h2 h3 h4 h5 h6
    rw [htw_anc_stay act hnsyn, hrst_tw]
    refine ⟨⟨h5, rfl⟩, ?_⟩
    rw [h6, h1, h2, h3, h4]
    have hle : tm.time_wait.val ≤ seq.FAR.val := by rw [h5]; exact Nat.min_le_right _ _
    simp only [Nat.min_self, Nat.min_eq_left hle, Nat.min_eq_right hle]
  let env : TwBranchEnv mem config key row row2 c' c' now1 inc dg net bytes seg segSpec rs :=
    { h2g := h2g, hB := hB, hrx_lim := hrx_lim, huna_lim := huna_lim, hW_le := hW_le,
      hnxt_edge := hnxt_edge, hmaxw_le := hmaxw_le, hsh_snd := hsh_snd, hch_le0 := hch_le0,
      huna_max := huna_max, hiss_lo := hiss_lo, hiss_una := hiss_una,
      hiss_lt_una := by rw [huna_max]; exact hiss_lt, htext_le := htext_le,
      hph_sync := hph_sync, hpf_eq := hpf_eq, hsnd_iss := hsnd_iss, hsnd_una := hsnd_una,
      hsnd_nxt := hsnd_nxt, hsnd_mw := hsnd_mw, huna_nxt_p := huna_nxt_p, hsnd_sh_eq := hsnd_sh_eq,
      hag_snd := hag_snd, hseq_s := hseq_s, hack_s := hack_s, hwin_s := hwin_s, htxt_s := htxt_s,
      hfl_fin := hfl_fin, hfl_syn := hfl_syn, hfl_rst := hfl_rst, hfl_ack := hfl_ack,
      hfl_cwr := hfl_cwr, hsegLen_eq := hsegLen_eq, hc1_st := hc1_st, hc1_rfin := hc1_rfin,
      hc1_fin := hc1_fsent, hc1_rxl := hc1_rxl, hc1_una := hc1_una, hc1_sh := hc1_sh,
      hc1_pres := hc1_pres, hc1_step := hc1_step, hc1_idle := hc1_idle, hc1_def := hc1_def,
      hc1_reset := hc1_reset, hc1_sound := hc1_sound, hc1_times := hc1_times,
      hrs := hrs, hrs_fd := hrs_fd, hAg0 := hAg0, hecn_ece0 := hecn_ece0, hce_f := rfl,
      hseg_isSyn_f := hseg_isSyn_f, hseg_isInitSyn_f := hseg_isInitSyn_f,
      hts_las_sync := fun hst tc0 htc0 =>
        let h := (hrmi.ts_sync h4t hst).2.2.2.2.2.2 tc0 htc0
        ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩,
      hpaws_rxEff := hpaws_rxEff, hmk_recvOk := hmk_recvOk, hrst_echo_acc := hrst_echo_acc,
      hmw_non_proc := hmw_non_proc, hece_non_proc := hece_non_proc, hfinish_stay := hfinish_stay,
      hmk_stay := tw_mk_stay hc1_pres hc1_step hc1_reset hc1_sound hc1_def hc1_idle hc1_times,
      hts_unchanged := hts_unchanged, howed_of_owes_true := howed_of_owes_true,
      howed_of_dropSilent := howed_of_dropSilent, htw_unchanged := htw_unchanged,
      htw_restarted := htw_restarted }
  cases hrst_b : ((seg.flags &&& arrive.RST) != 0#u8)
  swap
  · exact tw_branch_rst env hrst_b (hb_rst hrst_b)
  have hrst_s : segSpec.header.flags.rst = false := by rw [hfl_rst, hrst_b]
  by_cases hmiss : row2.agreed.stamps = conn.Stamps.On ∧ seg.stamps = none
  · have hmiss_t : twMiss row2 seg = true := by
      dsimp only [twMiss]; rw [hrst_b, hmiss.1, hmiss.2]; rfl
    exact tw_branch_miss env hrst_b hmiss_t (hb_miss hrst_b hmiss.1 hmiss.2)
  have hmiss_f : twMiss row2 seg = false := by
    dsimp only [twMiss]; rw [hrst_b]
    cases hs2 : row2.agreed.stamps
    · rfl
    · cases hss : seg.stamps
      · exact absurd ⟨hs2, hss⟩ hmiss
      · rfl
  by_cases hrej : twPawsBool row2 seg = true ∨
      (twInWin row segSpec = false ∧
        (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))) = false)
  · obtain ⟨h1_paws, h1_oob⟩ := hb_rej hrst_b hmiss
      (by rcases hrej with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by rw [hacc_eq]; exact h1, h2⟩)
    refine tw_branch_rej env hrst_b hmiss_f
      (hrej.imp id (fun h => h.1)) ?_ h1_paws h1_oob
    intro hpf ⟨hw0, hsy0, hsq0, hurg⟩
    rcases hrej with h | ⟨-, hzw⟩
    · rw [hpf] at h; cases h
    have hlv : lifted.val = row2.recv.next.val := by
      rw [hc1_pres.recv]; exact congrArg UScalar.val (hat_next.mpr hsq0)
    have hsyn_b : ((seg.flags &&& arrive.SYN) != 0#u8) = false := by rw [← hfl_syn]; exact hsy0
    have hurg_b : ((seg.flags &&& arrive.URG) != 0#u8) = true := by rw [← hfl_urg]; exact hurg
    rw [hW_row, hw0, hsyn_b, hlv, hurg_b] at hzw
    simp at hzw
  · have hpaws_f : twPawsBool row2 seg = false := by
      cases h : twPawsBool row2 seg
      · rfl
      · exact absurd (Or.inl h) hrej
    have hpass : twInWin row segSpec = true ∨
        (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))) = true := by
      cases h1 : twInWin row segSpec
      · right
        cases h2 : (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8))))
        · exact absurd (Or.inr ⟨h1, h2⟩) hrej
        · rfl
      · exact Or.inl rfl
    obtain ⟨h2_syn, h2_noack, h2_ack⟩ := hb_pass hrst_b hmiss hpaws_f
      (hpass.imp (fun h => by rw [hacc_eq]; exact h) id)
    -- The segment passed: by acceptability, or by the zero-window allowance
    have hzw_spec : twInWin row segSpec = false →
        twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
        (segSpec.header.seq = twRcvNxt row ∨
          (segSpec.header.flags.ack = true ∧ segSpec.header.seq = twRcvNxt row + 1)) ∧
        (segSpec.header.seq = twRcvNxt row →
          (segSpec.header.flags.ack = true ∨ segSpec.header.flags.urg = true)) := by
      intro hinw
      have hz := hpass.resolve_left (by rw [hinw]; decide)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
      obtain ⟨⟨hw0, hsy0⟩, hcase⟩ := hz
      refine ⟨by rw [← hW_row]; exact hw0, by rw [hfl_syn]; exact hsy0, ?_, ?_⟩
      · rcases hcase with ⟨hl, -⟩ | ⟨hl, ha⟩
        · left; exact hat_next.mp (UScalar.eq_of_val_eq (by rw [hl, hc1_pres.recv]))
        · right; exact ⟨by rw [hfl_ack]; exact ha, hat_next1 (by rw [hl, hc1_pres.recv])⟩
      · intro hsq
        rcases hcase with ⟨-, hfl⟩ | ⟨hl, -⟩
        · rcases hfl with ha | hu
          · left; rw [hfl_ack]; exact ha
          · right; rw [hfl_urg]; exact hu
        · exfalso
          have h1 := congrArg UScalar.val (hat_next.mpr hsq)
          rw [hc1_pres.recv] at hl; omega
    have hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) act →
        ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
          (twMkRx row row2 now1 inc dg net bytes seg segSpec rs act) := by
      intro act hsync
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte, twVerd, hmiss_f, twVerdW, hpaws_f]
      refine Or.inr ?_
      cases hinw : twInWin row segSpec
      · obtain ⟨hw0, hsy0, hsq, hurg_of⟩ := hzw_spec hinw
        simp only [hinw, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, false_and, and_false]
        split
        · exact hsync
        · exact Or.inr (Or.inr ⟨hw0, hsy0, hsq, hsync⟩)
      · simp only [hinw, ↓reduceIte, reduceCtorEq]
        exact hsync
    have hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
        finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1 := by
      intro hsy hff heq
      cases hinw : twInWin row segSpec
      · obtain ⟨-, -, hsq, -⟩ := hzw_spec hinw
        rcases hsq with hsq | ⟨-, hsq⟩
        · exact fin_ne_prev_of_seq (Or.inl hsq) hff hsy (by rw [← htxt_s]; exact htext_le) heq
        · exact fin_ne_prev_of_seq (Or.inr hsq) hff hsy (by rw [← htxt_s]; exact htext_le) heq
      · have hf := acceptable_false_of_finSeq_eq_prev hff hsy
          (by rw [← htxt_s]; exact htext_le) hW_le heq
        change twInWin row segSpec = false at hf
        rw [hinw] at hf; cases hf
    refine tw_branch_ack env hgate hfin_prev hrst_b hmiss_f hpaws_f sk' skl' ce'
      hce_of hce_to h2_syn h2_noack ?_
    intro hsyn_f hack_f
    obtain ⟨step, c2a, haa, hcases⟩ := h2_ack hsyn_f hack_f
    refine ⟨step, c2a, haa, hcases.imp id ?_⟩
    rintro ⟨hgo, c3, c4, c5, c6, hh, hts, hce5, htxt, -, -, -, -, -, -, -, hc'⟩
    refine ⟨hgo, c3, c4, c5, c6, hh, ?_, ?_, htxt, ?_⟩
    · rw [hacc_eq] at hts; exact hts
    · rw [hacc_eq] at hce5; exact hce5
    · rw [hacc_eq] at hc'
      exact hc'

#print axioms TcpLayerTopCloseArriveTwClassify.take_general_tw_spec
#print axioms TcpLayerTopCloseArriveTwClassify.tw_branch_classify

end TcpLayerTopCloseArriveTwClassify
