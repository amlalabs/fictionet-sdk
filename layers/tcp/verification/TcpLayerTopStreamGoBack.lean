import TcpLayerTopRowEmitRecordsRecoveryOrigin
import TcpLayerTopRowEmitRecordsRecoveryC
import TcpLayerTopRowSack
import TcpLayerSackRecovery
import TcpLayerTopTimersBurstSentPlan

/-! # TcpLayerTopStreamGoBack: the go-back records across a row emit

After a retransmission timeout with data outstanding and no processed SACK option since, the
scoreboard holds nothing (`RowSackCong.sack_board` reads it against the SACK blocks since the
last timeout, and a timeout empties those), so an occupying planned segment starts at SND.NXT or
at SND.UNA (`plan_owed_origin`, `plan_first_rfc`, `plan_lost_board_ne_nil`). A send therefore
extends the go-back cover (`GoBackCover`) and takes positions off the owed range
(`GoBackPending`) without a gap. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_agreed)
open TcpLayerTopRowRecovery (RowRecovery GoBackCover GoBackPending)
open TcpLayerTopRowEmitRecords
set_option autoImplicit false

namespace TcpLayerTopStreamGoBack

/-! ## The SACK history after a timeout -/

/-- A timeout empties the SACK history; processed arrivals with no SACK option since add
nothing to it (`sackHistStep`). -/
theorem sackedBlocks_nil_of_timer (a : Agreed) :
    ∀ (tr : List (Entry Msg)) (i t : Nat), tr[i]? = some (.timerExpired t) →
      (∀ k r m, i < k → tr[k]? = some (.received r m) → r.d.action = .process →
        r.seg.sackValues = []) →
      sackedBlocksSinceRto a tr = [] := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro i t hi; simp at hi
  | append_singleton pre e ih =>
    intro i t hi hno
    rw [sackedBlocksSinceRto_snoc]
    have hlen : i < pre.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simpa using this
    by_cases hlt : i < pre.length
    · have hi' : pre[i]? = some (.timerExpired t) := by
        rwa [List.getElem?_append_left hlt] at hi
      have hacc := ih i t hi' (fun k r m hik hk hact => hno k r m hik (by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk) hact)
      rw [hacc]
      cases e with
      | received r m =>
        unfold sackHistStep
        dsimp only
        split
        · rename_i hc
          have hact : r.d.action = .process := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact hc.1
          have hs := hno pre.length r m hlt (by simp) hact
          simp [hs]
        · rfl
      | _ => rfl
    · have hi_eq : i = pre.length := by omega
      subst hi_eq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rfl

/-- A board whose runs hold no octet is empty, when its runs are apart (each run is
nonempty). -/
theorem board_nil_of_no_octet {b : List (Nat × Nat)} (hap : TcpProtoSpec.SackRecovery.Apart b)
    (hno : ∀ r ∈ b, ∀ p, r.1 ≤ p → p < r.2 → False) : b = [] := by
  cases b with
  | nil => rfl
  | cons r rest =>
    exfalso
    have hr : r.1 < r.2 := by
      cases rest with
      | nil => exact hap
      | cons q rest' => exact hap.1
    exact hno r List.mem_cons_self r.1 (Nat.le_refl _) hr

/-! ## The emit -/

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- A timeout with data outstanding and no processed SACK option since. -/
def NoSackSinceRto (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  ∃ i t, tr[i]? = some (.timerExpired t) ∧
    earliestOutstanding a (proj (tr.take i)) ≠ none ∧
    ∀ k r m, i < k → tr[k]? = some (.received r m) → r.d.action = .process →
      r.seg.sackValues = []

/-- **The scoreboard is empty** after a timeout with no SACK since. -/
theorem emit_board_empty
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log)) :
    row.sacked.len.val = 0 := by
  obtain ⟨i, t, hi, -, hno⟩ := nosack
  have hnil := sackedBlocks_nil_of_timer inc.agreed (entries inc.log) i t hi hno
  have hsack := C.hRowsP.sack (inc := inc) C.hslot (by rw [C.hcs_nm]; simp)
  have covered := hsack.sack_board C.hfour
  rw [TcpLayerTopRowSack.BoardCovered, hnil] at covered
  have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.1
  have hboard := board_nil_of_no_octet hinv.apart (fun r hr p h1 h2 => by
    obtain ⟨b, hb, -⟩ := covered r hr p h1 h2
    cases hb)
  have hle := hinv.len_le
  unfold TcpLayerSackInv.boardOf at hboard
  rw [List.map_eq_nil_iff, List.take_eq_nil_iff] at hboard
  rcases hboard with h0 | hrows
  · exact h0
  · have h0 : ((runsLaw laws).view row.sacked.rows).val.length = 0 := by rw [hrows]; rfl
    exact Nat.le_zero.mp (le_trans hle (Nat.le_of_eq h0))

/-- **An occupying send starts at SND.NXT or at SND.UNA** after a timeout with no SACK since:
at SND.NXT, or the first segment again at SND.UNA; `plan_lost` gives nothing with an empty board. -/
theorem emit_seq_origin
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = s'.built.plan.seq) :
    s'.built.plan.seq.val = row.send.next.val ∨ s'.built.plan.seq.val = row.send.una.val := by
  have hlen0 := emit_board_empty C nosack
  have hoccP : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := C.hcur.end_ne.mp occ
  obtain ⟨src, srcEq, -, srcPlan⟩ := C.ready.plan_source hoccP
  have esend : src.incarnation.send = row.incarnation.send :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have esack : src.sacked = row.sacked :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
  obtain ⟨_, _, unaNext, _, _, _, _⟩ := hwf
  obtain ⟨issUna, hun, nextMax, _, _⟩ := emit_send_wf C
  have issNext : row.send.iss.val ≤ row.send.next.val := Nat.le_trans issUna hun
  have unaMax : row.send.una.val ≤ row.send.max.val := Nat.le_trans hun nextMax
  rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ src s'.built.plan
      (fun _ => by rw [esend]; exact issUna) (fun _ => by rw [esend]; exact issNext)
      (fun _ _ => by rw [esend]; exact unaNext) (fun _ => by rw [esend]; exact nextMax)
      (fun _ => by rw [esend]; exact unaMax) srcPlan hoccP with
    atNext | ⟨_, first⟩ | ⟨_, lost⟩
  · have e := congrArg UScalar.val atNext
    rw [esend] at e
    exact Or.inl e
  · have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
      (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.1
    have hap : TcpProtoSpec.SackRecovery.Apart
        (TcpLayerSackInv.boardOf ((runsLaw laws).view src.sacked.rows) src.sacked.len) := by
      rw [esack]; exact hinv.apart
    obtain ⟨-, -, atUna, -⟩ := TcpLayerSackRecovery.plan_first_rfc _ _ _ _ (runsLaw laws) src
      s'.built.plan first hap (by rw [esend]; exact unaMax)
    have e := congrArg UScalar.val (atUna (Or.inl (by rw [esack]; exact hlen0)))
    rw [esend] at e
    exact Or.inr e
  · exfalso
    have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
      (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.1
    apply TcpLayerSackRecovery.plan_lost_board_ne_nil _ _ _ _ (runsLaw laws) src s'.built.plan lost
      (by rw [esack]; exact hinv.apart)
      (fun r hr => by
        rw [esack] at hr; show r.2 ≤ src.incarnation.send.max.val; rw [esend]; exact (hinv.within r hr).2)
    rw [esack]
    simp [hlen0]

/-- **An occupying send starts at or below SND.NXT** after a timeout with no SACK since. -/
theorem emit_seq_le_next
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = s'.built.plan.seq) :
    s'.built.plan.seq.val ≤ row.send.next.val := by
  obtain ⟨_, hun, _, _, _⟩ := emit_send_wf C
  rcases emit_seq_origin C nosack occ with e | e
  · exact Nat.le_of_eq e
  · rw [e]; exact hun

/-- A lifted position at or past a segment's start and below its end is one it occupies. -/
theorem occupies_lift {s : Segment} {σ z : Nat} (seq : s.header.seq = UInt32.ofNat σ)
    (h1 : σ ≤ z) (h2 : z < σ + s.segLen) :
    occupies s (UInt32.ofNat z) = true := by
  unfold occupies
  rw [seq, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq]
  simp only [UInt32.toNat_ofNat']
  omega

/-- A lifted position past a segment's end, within one cycle of its start, is not one it
occupies. -/
theorem occupies_lift_false {s : Segment} {σ z : Nat} (seq : s.header.seq = UInt32.ofNat σ)
    (h1 : σ + s.segLen ≤ z) (_hw : z - σ < 4294967296) :
    occupies s (UInt32.ofNat z) = false := by
  unfold occupies
  rw [seq, TcpLayerAcceptable.inRange32_eq, decide_eq_false_iff_not]
  simp only [UInt32.toNat_ofNat']
  omega

/-- **`RowRecovery.go_back` across the emit.** -/
theorem emit_go_back
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    GoBackCover row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  obtain ⟨_, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hnext := C.hcur.next_val
  have hmax := C.hcur.max_val
  refine h.go_back.of_sent (fun _ => C.hfour) (Nat.le_of_eq (congrArg UScalar.val hu.symm)) ?_
    (appendOwn_agreed _ _) hent ?_
  · intro hlt
    show row.incarnation.send.next.val < row.incarnation.send.max.val
    change row'.incarnation.send.next.val < row'.incarnation.send.max.val at hlt
    rw [hnext, hmax] at hlt
    split_ifs at hlt with hocc
    · have : end1.val = s'.built.plan.seq.val := congrArg UScalar.val hocc
      dsimp only [conn.Conn.send] at *
      omega
    · dsimp only [conn.Conn.send] at *
      omega
  · intro nosack z hz1 hz2
    change row.incarnation.send.next.val ≤ z at hz1
    change z < row'.incarnation.send.next.val at hz2
    rw [hnext] at hz2
    split_ifs at hz2 with hocc
    · omega
    · have hle := emit_seq_le_next C nosack hocc
      refine ⟨emit_stream C hocc, ?_⟩
      apply occupies_lift (σ := s'.built.plan.seq.val) (by rw [htxseg]; exact C.hseq)
      · dsimp only [conn.Conn.send] at *; omega
      · dsimp only [conn.Conn.send] at *; omega

/-- **`RowRecovery.go_back_pending` across the emit.** -/
theorem emit_go_back_pending
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    GoBackPending row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  obtain ⟨issUna, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hnext := C.hcur.next_val
  have hmax := C.hcur.max_val
  refine h.go_back_pending.of_sent (fun hf z hz1 hzu hz2 => ?_) (appendOwn_agreed _ _) hent
  change row'.incarnation.send.next.val ≤ z at hz1
  change row'.incarnation.send.una.val ≤ z at hzu
  change z < row'.incarnation.send.max.val at hz2
  rw [hnext] at hz1
  rw [hmax] at hz2
  have hu' : row'.incarnation.send.una.val = row.incarnation.send.una.val := congrArg UScalar.val hu
  rw [hu'] at hzu
  by_cases hocc : end1 = s'.built.plan.seq
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hocc)] at hz1
    have hev : end1.val = s'.built.plan.seq.val := congrArg UScalar.val hocc
    refine ⟨C.hfour, hz1, hzu, by dsimp only [conn.Conn.send] at *; omega, Or.inl ?_,
      fun hz hs => ⟨by rw [hiss]; exact hz, ?_⟩⟩
    · unfold occupies
      have hl0 : tx.seg.segLen = 0 := by omega
      rw [hl0, TcpLayerAcceptable.inRange32_eq]
      simp
    · -- no sequence space: no SYN, so our SYNs are unchanged by this segment
      have hsyn0 : tx.seg.isSyn = false := by
        rw [htxseg]
        unfold Segment.isSyn
        rw [C.hsyn]
        cases hb : s'.built.plan.flags.val.testBit 1
        · rfl
        · rw [hb] at hend; simp only [↓reduceIte] at hend; omega
      change (ourSyns (proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log))).any
        (·.isSynAck) = false
      rw [hent, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
        TcpLayerTopInv.ourSyns_snoc_sent_keep _ _ hsyn0]
      exact hs
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hocc)] at hz1
    have occ' : 0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := C.hcur.end_ne.mp hocc
    obtain ⟨_, _, una_next, next_max, _⟩ :=
      (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
    have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
      C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ'
    have hev : end1.val ≠ s'.built.plan.seq.val := fun e => hocc (UScalar.eq_of_val_eq e)
    refine ⟨C.hfour, by dsimp only [conn.Conn.send] at *; omega, hzu,
      by dsimp only [conn.Conn.send] at *; omega, Or.inl ?_, fun hz _ => ?_⟩
    · exact occupies_lift_false (by rw [htxseg]; exact C.hseq)
        (by dsimp only [conn.Conn.send] at *; omega)
        (by dsimp only [conn.Conn.send] at *; omega)
    · exfalso
      have hz' : z = row.incarnation.send.iss.val := hz
      dsimp only [conn.Conn.send] at *
      omega

/-- A position in range from a lifted SND.UNA is a lifted position. -/
theorem lift_of_inRange32 {u n : Nat} {z : UInt32}
    (h : TcpProtoSpec.inRange32 (UInt32.ofNat u) n z = true) (_hn : n ≤ 4294967296) :
    ∃ Z, u ≤ Z ∧ Z < u + n ∧ UInt32.ofNat Z = z := by
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at h
  simp only [UInt32.toNat_ofNat'] at h
  refine ⟨u + (z.toNat + 4294967296 - u % 4294967296) % 4294967296, by omega, by omega, ?_⟩
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat']
  have hz := z.toNat_lt
  omega

/-- **`EmitStreamOblResidual.timResend_new` at the emit** (RFC 2018 section 5.1, RFC 6675
section 5.1): after a timeout with data outstanding and no SACK since, a data segment that
sends its first octet again starts at SND.NXT, with every position from SND.UNA to it taken by
a stream send after the timeout (`GoBackCover`), or at SND.UNA with nothing below it. -/
theorem emit_timResend_new
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc)
    (htext_acked : 0 < s'.built.plan.text.val → row.send.iss.val < row.send.una.val) :
    let a := inc.agreed
    let tr := entries inc.log
    let x := tx
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      let nxt₀ := (sndState a (proj (tr.take i))).nxt
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj tr)).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj tr) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj tr)).una
          (x.seg.firstDataSeq - (sndState a (proj tr)).una).toNat z = true →
        ∃ k y n, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true := by
  intro a tr x i t _ hi hout _ _ hsack _ hdata hret z hz
  have htxseg : tx.seg = seg := by rw [C.htx]
  have htext : 0 < s'.built.plan.text.val := by
    have hl := C.hdlen
    rw [← htxseg] at hl
    cases hd' : tx.seg.data with
    | nil => exact absurd hd' hdata
    | cons _ _ => rw [hd'] at hl; simp at hl; omega
  obtain ⟨hsu, -, hnoSyn⟩ := C.hspan htext
  have hissMax : row.send.iss.val < row.send.max.val := by
    have := htext_acked htext
    obtain ⟨_, hun, hnm, _, _⟩ := emit_send_wf C
    omega
  obtain ⟨_, hsuna, hsnxt, _⟩ := C.hrm0.snd_sync C.hfour hissMax
  have hfirst : tx.seg.firstDataSeq = UInt32.ofNat s'.built.plan.seq.val := by
    unfold Segment.firstDataSeq
    rw [htxseg, C.hsyn, hnoSyn]
    simp [C.hseq]
  obtain ⟨_, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  -- the first octet is outstanding: below SND.MAX
  have hseq_lt : s'.built.plan.seq.val < row.send.max.val := by
    unfold retransmits outstanding at hret
    simp only [Bool.and_eq_true] at hret
    have hin := hret.2.2
    change TcpProtoSpec.inRange32 (sndState inc.agreed inc.proto).una
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat
      x.seg.firstDataSeq = true at hin
    rw [hsuna, hsnxt, hfirst, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at hin
    rw [UInt32.toNat_sub] at hin
    simp only [UInt32.toNat_ofNat'] at hin
    dsimp only [conn.Conn.send] at *
    omega
  have hocc : ¬ end1 = s'.built.plan.seq := by
    intro e
    have := C.hcur.end_ne
    exact this.mpr (Or.inl htext) e |>.elim
  have nosack : NoSackSinceRto inc.agreed (entries inc.log) :=
    ⟨i, t, hi, hout, fun k r m hik hk hact =>
      hsack k hik (List.getElem?_eq_some_iff.mp hk).1 r m hk hact⟩
  change TcpProtoSpec.inRange32 (sndState inc.agreed inc.proto).una
    (x.seg.firstDataSeq - (sndState inc.agreed inc.proto).una).toNat z = true at hz
  rw [hsuna, hfirst] at hz
  have hlen : (UInt32.ofNat s'.built.plan.seq.val - UInt32.ofNat row.send.una.val).toNat =
      s'.built.plan.seq.val - row.send.una.val := by
    rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
    dsimp only [conn.Conn.send] at *
    omega
  rw [hlen] at hz
  obtain ⟨Z, hZ1, hZ2, rfl⟩ := lift_of_inRange32 hz (by dsimp only [conn.Conn.send] at *; omega)
  rcases emit_seq_origin C nosack hocc with atNext | atUna
  · obtain ⟨k, y, n, hik, hk, hstream, hocc'⟩ :=
      h.go_back C.hfour (by dsimp only [conn.Conn.send] at *; omega) i t hi hout
        (fun k r m hik hk hact => hsack k hik (List.getElem?_eq_some_iff.mp hk).1 r m hk hact) Z hZ1
        (by dsimp only [conn.Conn.send] at *; omega)
    exact ⟨k, y, n, hik, (List.getElem?_eq_some_iff.mp hk).1, hk, hstream, hocc'⟩
  · exfalso
    dsimp only [conn.Conn.send] at *
    omega

#print axioms emit_go_back
#print axioms emit_go_back_pending
#print axioms emit_timResend_new

end TcpLayerTopStreamGoBack
