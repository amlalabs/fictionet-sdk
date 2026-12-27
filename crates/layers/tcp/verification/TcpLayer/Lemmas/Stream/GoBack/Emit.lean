import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.PathRetry.Source
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopStreamGoBackEmit: `timResend_new` at a row emit, from the row's facts

After a retransmission timeout with data outstanding and no processed SACK option since, the
scoreboard holds nothing (`RowSackCong.sack_board` reads it against the SACK blocks since the
last timeout, and a timeout empties those), so an occupying planned segment starts at SND.NXT or
at SND.UNA (`plan_owed_origin`, `plan_first_rfc`, `plan_lost_board_ne_nil`). A data segment that
sends its first octet again therefore starts at SND.NXT, with every position from SND.UNA to it
taken by a stream send after the timeout (`GoBackCover`).

These lemmas read only the row's own facts at the emit (its slot invariant, `RowSackCong`,
`RowRecovery`, the prepared plan and the sent cursor), so the row-emit assembly
(`rowEmitStepResidual_of_minimal`) can use them; `TcpLayerTopStreamGoBack` restates them over
`EmitRecCtx`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowRecovery (RowRecovery GoBackCover GoBackPending)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamGoBack

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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

/-- A timeout with data outstanding and no processed SACK option since. -/
def NoSackSinceRto (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  ∃ i t, tr[i]? = some (.timerExpired t) ∧
    earliestOutstanding a (proj (tr.take i)) ≠ none ∧
    ∀ k r m, i < k → tr[k]? = some (.received r m) → r.d.action = .process →
      r.seg.sackValues = []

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

/-! ## The emit, from the row's facts -/

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {inc : Inc Msg} {built : output.Built} {len : Usize} {end1 : U64}

/-- **The scoreboard is empty** after a timeout with no SACK since. -/
theorem row_board_empty
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log)) :
    row.sacked.len.val = 0 := by
  obtain ⟨i, t, hi, -, hno⟩ := nosack
  have hnil := sackedBlocks_nil_of_timer inc.agreed (entries inc.log) i t hi hno
  have covered := sackRow.sack_board four
  rw [TcpLayerTopRowSack.BoardCovered, hnil] at covered
  have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (rows.slot_wf at_ row slot).sack_board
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

/-- **Where an occupying send starts** after a timeout with no SACK since: at SND.NXT, or the
first segment again at SND.UNA, or it is a path repair the planner chose (`plan_path_retry`,
RFC 1191 section 6.4); `plan_lost` gives nothing with an empty board. -/
theorem row_seq_plan
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (hcur : SentCursor row built.plan row' end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = built.plan.seq) :
    built.plan.seq.val = row.send.next.val ∨ built.plan.seq.val = row.send.una.val ∨
      ∃ src, TcpLayerPathRetry.PlanSource mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row src built.plan := by
  have hlen0 := row_board_empty rows slot four sackRow nosack
  have hoccP : 0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := hcur.end_ne.mp occ
  obtain ⟨src, srcEq, -, srcPlan⟩ := ready.plan_source hoccP
  have esend : src.incarnation.send = row.incarnation.send :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have esack : src.sacked = row.sacked :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have hwf := (rows.slot_wf at_ row slot).connected four
  have issUna := hwf.iss_le_una
  have unaNext := hwf.una_le_next
  have nextMax := hwf.next_le_max
  have issNext : row.send.iss.val ≤ row.send.next.val := Nat.le_trans issUna unaNext
  have unaMax : row.send.una.val ≤ row.send.max.val := Nat.le_trans unaNext nextMax
  rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ src built.plan
      (fun _ => by rw [esend]; exact issUna) (fun _ => by rw [esend]; exact issNext)
      (fun _ _ => by rw [esend]; exact unaNext) (fun _ => by rw [esend]; exact nextMax)
      (fun _ => by rw [esend]; exact unaMax) srcPlan hoccP with
    atNext | ⟨_, first⟩ | ⟨_, lost⟩ | ⟨_, running, chosen⟩
  · have e := congrArg UScalar.val atNext
    rw [esend] at e
    exact Or.inl e
  · have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
      (rows.slot_wf at_ row slot).sack_board
    have hap : TcpProtoSpec.SackRecovery.Apart
        (TcpLayerSackInv.boardOf ((runsLaw laws).view src.sacked.rows) src.sacked.len) := by
      rw [esack]; exact hinv.apart
    obtain ⟨-, -, atUna, -⟩ := TcpLayerSackRecovery.plan_first_rfc _ _ _ _ (runsLaw laws) src
      built.plan first hap (by rw [esend]; exact unaMax)
    have e := congrArg UScalar.val (atUna (Or.inl (by rw [esack]; exact hlen0)))
    rw [esend] at e
    exact Or.inr (Or.inl e)
  · exfalso
    have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
      (rows.slot_wf at_ row slot).sack_board
    apply TcpLayerSackRecovery.plan_lost_board_ne_nil _ _ _ _ (runsLaw laws) src built.plan lost
      (by rw [esack]; exact hinv.apart)
      (fun r hr => by
        rw [esack] at hr; show r.2 ≤ src.incarnation.send.max.val; rw [esend]; exact (hinv.within r hr).2)
    rw [esack]
    simp [hlen0]
  · exact Or.inr (Or.inr ⟨src,
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.flight) srcEq; exact e, esend,
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.agreed) srcEq; exact e,
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.recover) srcEq
         exact e,
      running, chosen⟩)

/-- **An occupying send starts at SND.NXT or at SND.UNA, or is a path repair** after a timeout
with no SACK since (RFC 1191 section 6.4): at SND.NXT, or the first segment again at SND.UNA, or a
repair of a packet the path-MTU reduction cut. The repair starts at an outstanding position with
SND.NXT at SND.MAX, and its first position meets the path-MTU arm of the retransmission timing
rule against the row's log: the reduction that armed the retry, the position's last packet above
the new limit at that reduction, and no stream send of it since (`RowPathRetry`). -/
theorem row_seq_origin
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (hcur : SentCursor row built.plan row' end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = built.plan.seq)
    (retry : TcpLayerPathRetry.RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log))
    (flightWf : RowFlightWf (runsLaw laws) row) :
    built.plan.seq.val = row.send.next.val ∨ built.plan.seq.val = row.send.una.val ∨
      (row.send.next = row.send.max ∧ row.send.una.val ≤ built.plan.seq.val ∧
        built.plan.seq.val < row.send.max.val ∧
        TcpLayerPathRetry.PathRetryArm inc.agreed (entries inc.log)
          (UInt32.ofNat built.plan.seq.val)) := by
  rcases row_seq_plan rows slot four sackRow ready hcur nosack occ with atNext | atUna | ⟨src, source⟩
  · exact Or.inl atNext
  · exact Or.inr (Or.inl atUna)
  · obtain ⟨atMax, low, high, _⟩ := source.span
    exact Or.inr (Or.inr ⟨atMax, low, high, source.first_arm retry flightWf
      ((rows.slot_wf at_ row slot).connected four).max_lt_limit⟩)

/-- **`EmitStreamOblResidual.timResend_new` at the emit** (RFC 2018 section 5.1, RFC 6675
section 5.1): after a timeout with data outstanding and no SACK since, a data segment that
sends its first octet again starts at SND.NXT, with every position from SND.UNA to it taken by
a stream send after the timeout (`GoBackCover`), or at SND.UNA with nothing below it. -/
theorem row_timResend_new {nm : Nat} {x : Tx}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (h : RowRecovery row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hcur : SentCursor row built.plan row' end1)
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hseq : x.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hdlen : x.seg.data.length = built.plan.text.val)
    (hsyn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (htext_acked : 0 < built.plan.text.val → row.send.iss.val < row.send.una.val) :
    let a := inc.agreed
    let tr := entries inc.log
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
  intro a tr i t _ hi hout _ _ hsack _ hdata hret z hz
  have htext : 0 < built.plan.text.val := by
    have hl := hdlen
    cases hd' : x.seg.data with
    | nil => exact absurd hd' hdata
    | cons _ _ => rw [hd'] at hl; simp at hl; omega
  obtain ⟨hsu, -, hnoSyn⟩ := hspan htext
  have hun := ((rows.slot_wf at_ row slot).connected four).una_le_next
  have hnm := ((rows.slot_wf at_ row slot).connected four).next_le_max
  have hspan5 := ((rows.slot_wf at_ row slot).connected four).send_room
  have hspanw : row.send.max.val - row.send.una.val ≤ 1073741826 := span_of_room hspan5
  have hissMax : row.send.iss.val < row.send.max.val := by
    have := htext_acked htext
    dsimp only [conn.Conn.send] at *
    omega
  obtain ⟨_, hsuna, hsnxt, _⟩ := hrm0.snd_sync four hissMax
  have hfirst : x.seg.firstDataSeq = UInt32.ofNat built.plan.seq.val := by
    unfold Segment.firstDataSeq
    rw [hsyn, hnoSyn]
    simp [hseq]
  have hseq_le : built.plan.seq.val ≤ row.send.max.val := ready.plan_facts.seq_le_max
  -- the first octet is outstanding: below SND.MAX
  have hseq_lt : built.plan.seq.val < row.send.max.val := by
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
  have hocc : ¬ end1 = built.plan.seq := by
    intro e
    have := hcur.end_ne
    exact this.mpr (Or.inl htext) e |>.elim
  have nosack : NoSackSinceRto inc.agreed (entries inc.log) :=
    ⟨i, t, hi, hout, fun k r m hik hk hact =>
      hsack k hik (List.getElem?_eq_some_iff.mp hk).1 r m hk hact⟩
  change TcpProtoSpec.inRange32 (sndState inc.agreed inc.proto).una
    (x.seg.firstDataSeq - (sndState inc.agreed inc.proto).una).toNat z = true at hz
  rw [hsuna, hfirst] at hz
  have hlen : (UInt32.ofNat built.plan.seq.val - UInt32.ofNat row.send.una.val).toNat =
      built.plan.seq.val - row.send.una.val := by
    rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
    dsimp only [conn.Conn.send] at *
    omega
  rw [hlen] at hz
  obtain ⟨Z, hZ1, hZ2, rfl⟩ := lift_of_inRange32 hz (by dsimp only [conn.Conn.send] at *; omega)
  rcases row_seq_plan rows slot four sackRow ready hcur nosack hocc with atNext | atUna | ⟨src, source⟩
  · obtain ⟨k, y, n, hik, hk, hstream, hocc'⟩ :=
      h.go_back four (by dsimp only [conn.Conn.send] at *; omega) i t hi hout
        (fun k r m hik hk hact => hsack k hik (List.getElem?_eq_some_iff.mp hk).1 r m hk hact) Z hZ1
        (by dsimp only [conn.Conn.send] at *; omega)
    exact ⟨k, y, n, hik, (List.getElem?_eq_some_iff.mp hk).1, hk, hstream, hocc'⟩
  · exfalso
    dsimp only [conn.Conn.send] at *
    omega
  · -- a path repair: while SND.UNA is at or below `recover` it starts at SND.UNA
    by_cases inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover
    · exfalso
      have atUna := congrArg UScalar.val (source.at_una inRecovery)
      dsimp only [conn.Conn.send] at *
      omega
    · -- SND.UNA is past `recover`: every position from SND.UNA to the repair was sent after
      -- the timeout (`RecoverCover`).
      have hrec : row.incarnation.congestion.recover.val < row.incarnation.send.una.val :=
        Nat.lt_of_not_le (fun hle => inRecovery hle)
      obtain ⟨k, y, n, hik, hk, hstream, hocc'⟩ :=
        h.recover_cover four i t hi hout Z
          (by dsimp only [conn.Conn.send, conn.Conn.congestion] at *; omega) hZ1
          (by dsimp only [conn.Conn.send] at *; omega)
      exact ⟨k, y, n, hik, (List.getElem?_eq_some_iff.mp hk).1, hk, hstream, hocc'⟩

end TcpLayerTopStreamGoBack

#print axioms TcpLayerTopStreamGoBack.row_board_empty
#print axioms TcpLayerTopStreamGoBack.row_seq_plan
#print axioms TcpLayerTopStreamGoBack.row_seq_origin
#print axioms TcpLayerTopStreamGoBack.row_timResend_new
