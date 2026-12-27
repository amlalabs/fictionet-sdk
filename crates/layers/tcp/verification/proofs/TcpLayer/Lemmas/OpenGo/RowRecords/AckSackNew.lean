import TcpLayer.Lemmas.AckStage.SackCount
import TcpLayer.Lemmas.AckStage.SackRead
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.Row.Sack.Unsacked

/-! # An ACK with a new SACK block, in the row and in the log

`isSackDupAck` (RFC 6675 section 2) reads the history of SACK blocks; the row reads its scoreboard.
`ack_sack_news` says that both take the same ACKs as new, unless the scoreboard has dropped runs
above SND.UNA. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerSackInv (boardOf)
open TcpLayerTopAckStageSackCount
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopAssembly TcpLayerTopInv
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralRxBridge
open TcpLayerTopOpenGoFacts
open TcpLayerTopRowSack
open TcpLayerTopRowSackMerge (seqOff_ofNat le32_seqOff_iff lt32_seqOff_iff lt32_base_iff)
open TcpLayerTopRowSackNative (HistOk specValid)
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

/-- `le32` between two numbers in the forward half of one base. -/
private theorem le32_of_points {base a b : Nat} (low : base ≤ a) (le : a ≤ b)
    (near : b - base < 2147483648) : le32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  have offA := seqOff_ofNat low (by omega)
  have offB := seqOff_ofNat (Nat.le_trans low le) (by omega)
  rw [le32_seqOff_iff base _ _ (by omega) (by omega), offA, offB]
  omega

/-- The lifted ACK is the ACK on the wire, and is at or past SND.UNA when the wire says so. -/
private theorem lifted_wire {una ack : U64} {wire : U32} (cycle : 4294967296 ≤ una.val)
    (limit : una.val < seq.LIMIT.val) (lift : seq.lift_seq una wire = ok ack) :
    UInt32.ofNat wire.val = UInt32.ofNat ack.val ∧
      (le32 (UInt32.ofNat una.val) (UInt32.ofNat ack.val) = true ↔ una.val ≤ ack.val) := by
  have small : wire.val < 4294967296 := wire.hBounds
  obtain ⟨_, run, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec una wire (by rw [seq.LIMIT_val] at limit; exact limit))
  rw [Library.ok_inj (run.symm.trans lift)] at value
  have cases := TcpLayerAcceptable.lifted_cases una.val wire.val
  rw [← value] at cases
  unfold TcpLayerAcceptable.dist at cases
  constructor
  · apply UInt32.toNat_inj.mp
    rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
    omega
  · rw [SendStream.le32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
    omega

/-- The row's scoreboard clauses as the history the ingest reads. -/
theorem histOk {Bf Rn : Type} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} (sack : RowSackCong lwE row inc)
    (four : HasFourTuple row.state) :
    HistOk row.send.una.val row.send.max.val row.sacked.dropped.val
      (boardOf (lwE.view row.sacked.rows) row.sacked.len)
      (sackedBlocksSinceRto inc.agreed (entries inc.log)) :=
  ⟨sack.sack_right four, sack.sack_above four, sack.sack_hist four, sack.sack_crossed four⟩

/-- What the ACK stage and the log make of one ACK. `prepared` is the row with the ACK's blocks on its
scoreboard, `learned` says that the row took one of them as new. -/
structure SackNews {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} (lwE : PoolProofs.Lawful eR eM)
    (before prepared after : conn.Conn B E) (seg : arrive.Seg) (ack : U64) (hasSack learned : Bool)
    (a : Agreed) (tr : List (Entry Msg)) (x : Rx) : Prop where
  una : after.send.una = unaAfter before ack
  agreed : sackAgreed (proj tr) = true ↔ before.agreed.sack = .On
  acks : acksNew a (proj tr) x = decide (before.send.una.val < ack.val)
  count : SackCount before after seg ack hasSack learned
  board : BoardRead lwE before prepared ack (sackedBlocksSinceRto a tr)
    (if sackAgreed (proj tr) then x.seg.sackValues.flatten.filter
      (specValid before.send.una.val before.send.max.val) else []) learned
  cut : Pruned (unaAfter before ack).val (boardOf (lwE.view prepared.sacked.rows) prepared.sacked.len)
    prepared.sacked.dropped.val (boardOf (lwE.view after.sacked.rows) after.sacked.len)
    after.sacked.dropped.val
  new : learned = true → FlightLeft before ack → isSackDupAck a tr x = true
  seen : isSackDupAck a tr x = true → before.send.una.val ≤ ack.val ∧ hasSack = true ∧
    FlightLeft before ack ∧ (after.congestion.recovery ≠ .Fast →
      after.sacked.dropped.val ≤ (unaAfter before ack).val → learned = true)
  repaired : after.congestion.recovery ≠ .Fast → isSackDupAck a tr x = true →
    (lossEpisode a tr).1.isSome = true → repairs a tr x = true

section Count

variable {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)} {lwE : PoolProofs.Lawful eR eM}
  {before prepared after : conn.Conn B E} {seg : arrive.Seg} {ack : U64} {hasSack learned : Bool}
  {a : Agreed} {tr : List (Entry Msg)} {x : Rx}

/-- The log counts an ACK that the row counts. -/
theorem SackNews.counted (news : SackNews lwE before prepared after seg ack hasSack learned a tr x)
    (slow : after.congestion.recovery ≠ .Fast) (dup : isSackDupAck a tr x = true) (m : RecvMore) :
    sackDupAcks a (tr ++ [.received x m]) =
      (if before.send.una.val < ack.val then 0 else sackDupAcks a tr) + 1 := by
  simpa only [news.acks, decide_eq_true_eq] using
    TcpLayerTopRowSackDup.sackDupAcks_snoc_received_new m dup (news.repaired slow dup)

/-- The row's count stays the log's (`SackDups`) across the ACK. -/
theorem SackNews.dups (news : SackNews lwE before prepared after seg ack hasSack learned a tr x)
    (max : after.send.max = before.send.max)
    (old : SackDups before.send_cold.sack_dups before.congestion.recovery before.sacked.dropped
      before.send.una before.send.max (sackDupAcks a tr)) (m : RecvMore) :
    SackDups after.send_cold.sack_dups after.congestion.recovery after.sacked.dropped after.send.una
      after.send.max (sackDupAcks a (tr ++ [.received x m])) := by
  have bounds := TcpLayerTopRowSackDup.sackDupAcks_snoc_received_bounds a tr x m
  simp only [news.acks, decide_eq_true_eq] at bounds
  have fromLe : (dupsFrom before ack).val ≤
      if before.send.una.val < ack.val then 0 else sackDupAcks a tr := by
    unfold dupsFrom
    split
    · exact Nat.le_refl _
    · exact old.le
  have fromFull (slow : after.congestion.recovery ≠ .Fast)
      (sure : after.sacked.dropped.val ≤ (unaAfter before ack).val)
      (left : unaAfter before ack ≠ before.send.max) :
      min 3 (if before.send.una.val < ack.val then 0 else sackDupAcks a tr) ≤
        (dupsFrom before ack).val := by
    unfold dupsFrom
    unfold unaAfter at sure left
    split at sure
    · rename_i moves
      simp only [moves, ↓reduceIte]
      exact Nat.zero_le _
    · rename_i still
      simp only [still, ↓reduceIte] at left ⊢
      exact old.full (fun fast => still (news.count.exits slow fast).1)
        ((news.board.marker.trans news.cut.marker).trans sure) left
  rw [news.una, max]
  by_cases counts : learned = true ∧ FlightLeft before ack
  · have grows (slow) := news.counted slow (news.new counts.1 counts.2) m
    have native (slow) := congrArg UScalar.val (news.count.counted slow counts.1 counts.2)
    simp only [TcpEffect.enterSackDups_val] at native
    constructor
    · by_cases fast : after.congestion.recovery = .Fast
      · exact (news.count.fast fast).trans (fromLe.trans bounds.1)
      · rw [native fast, grows fast]
        split <;> omega
    · intro slow sure left
      have := fromFull slow sure left
      rw [native slow, grows slow]
      generalize (if before.send.una.val < ack.val then 0 else sackDupAcks a tr) = prior at this ⊢
      split <;> omega
  · have native (slow) := news.count.kept slow counts
    constructor
    · by_cases fast : after.congestion.recovery = .Fast
      · exact (news.count.fast fast).trans (fromLe.trans bounds.1)
      · rw [native fast]
        exact fromLe.trans bounds.1
    · intro slow sure left
      have none : ¬ isSackDupAck a tr x = true := fun dup =>
        counts ⟨(news.seen dup).2.2.2 slow sure, (news.seen dup).2.2.1⟩
      rw [ite_eq_right none] at bounds
      have := fromFull slow sure left
      rw [native slow]
      omega

/-- With nothing left in flight the count is zero. -/
theorem SackNews.dups_idle
    (news : SackNews lwE before prepared after seg ack hasSack learned a tr x)
    (max : after.send.max = before.send.max)
    (old : before.send.max.val ≤ before.send.una.val → before.send_cold.sack_dups = 0#u8)
    (idle : after.send.max.val ≤ after.send.una.val) : after.send_cold.sack_dups = 0#u8 := by
  rw [news.una, max] at idle
  have zero : dupsFrom before ack = 0#u8 := by
    unfold dupsFrom
    unfold unaAfter at idle
    split
    · rfl
    · rename_i still
      rw [ite_eq_right still] at idle
      exact old idle
  by_cases fast : after.congestion.recovery = .Fast
  · have := news.count.fast fast
    rw [zero] at this
    exact UScalar.eq_of_val_eq (Nat.le_zero.mp this)
  · rw [news.count.kept fast fun counts => Nat.not_lt_of_le idle counts.2.2, zero]

end Count

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {c c2 : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
  {sg : arrive.Seg} {x : Rx} {ds : fictionet_proto_tcp.segment.Summary}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}

theorem ack_sack_news
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
    (hcs : cs (slotRecordId at_ c) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (processed : x.d.action = .process) (segment : SegRel sg x.seg)
    (ackFlag : x.seg.header.flags.ack = true) (options : TcpSegmentRfc.Rep ds x.seg.options)
    (sackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ ds.sack_len = 0#u8))) :
    ∃ ack prepared hasSack learned, seq.lift_seq c.send.una sg.ack = ok ack ∧
      SackNews (runsLaw laws) c prepared c2 sg ack hasSack learned inc.agreed (entries inc.log) x := by
  have four := hst.four
  obtain ⟨issSome, unaIs, nxtIs, inOrder, flight, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨ack, lifted, upper, row, ⟨prepared, acked, selected, learned, facts⟩, finished, una⟩ :=
    ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ row c2 finished
  have unaNow : c2.send.una = unaAfter c ack := una
  obtain ⟨afterUna, -, -, -, -, -, ack1, lifted1, -, -, -, acks, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws) henv hm sent
      segment processed ackFlag hack
  cases Library.ok_inj (lifted1.symm.trans lifted)
  rw [unaNow] at afterUna
  have span : c.send.max.val - c.send.una.val < 2147483648 := by omega
  have cycle : 4294967296 ≤ c.send.una.val := by
    have := henv.iss_lo
    rw [seq.CYCLE_val] at this
    exact this.trans henv.iss_le_una
  have limit : c.send.una.val < seq.LIMIT.val := inOrder.trans_lt henv.max_lim
  obtain ⟨wireVal, wireLe⟩ := lifted_wire cycle limit lifted
  have wire : x.seg.header.ack = UInt32.ofNat ack.val := segment.ack.trans wireVal
  have low : c.send.una.val ≤ (unaAfter c ack).val := by unfold unaAfter; split <;> omega
  have high : (unaAfter c ack).val ≤ c.send.max.val := by unfold unaAfter; split <;> omega
  have atAck (lower : c.send.una.val ≤ ack.val) : (unaAfter c ack).val = ack.val := by
    unfold unaAfter; split <;> omega
  -- SACK is agreed in the log exactly when the row has it on, and the row reads the wire's blocks
  have notSynSent : c.state ≠ .SynSent := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => nomatch h
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => nomatch h
  have agreedIff : sackAgreed (proj (entries inc.log)) = true ↔ c.agreed.sack = .On := by
    obtain ⟨peer, ours⟩ := hm.agreed_sack_sync four notSynSent notTimeWait
    unfold sackAgreed
    rw [Bool.and_eq_true]
    refine ⟨fun both => peer.mpr both.2, fun on => ⟨ours on fun none => ?_, peer.mp on⟩⟩
    cases issSome.symm.trans (congrArg Option.isSome
      (TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed _ none))
  have four4 : sack_len.val ≤ 4 := by
    rcases sackArg with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact options.len
    · decide
  have values (on : c.agreed.sack = .On) :
      (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten := by
    have : x.seg.sackValues = x.seg.options.filterMap TcpSegmentRfc.sackOf := by
      unfold TcpProtoSpec.Segment.sackValues
      refine congrArg (List.filterMap · x.seg.options) (funext fun o => ?_)
      cases o <;> rfl
    rw [this, ← options.sack]
    rcases sackArg with ⟨rfl, rfl⟩ | ⟨zero, off | none⟩
    · rfl
    · rw [off] at on; cases on
    · rw [zero, none]
      rfl
  generalize readsEq : ((sack_len > 0#u8) &&
    (match c.agreed.sack with | .Off => false | .On => true)) = hasSack at facts
  have reads (on : c.agreed.sack = .On) : hasSack = true ↔ 0 < sack_len.val := by
    rw [← readsEq, on, Bool.and_true, decide_eq_true_eq]
    rfl
  have old := histOk hrec.2.2.2 four
  have board := board_read (history := sackedBlocksSinceRto inc.agreed (entries inc.log))
    (blocks := if sackAgreed (proj (entries inc.log)) then x.seg.sackValues.flatten.filter
      (specValid c.send.una.val c.send.max.val) else []) facts.sack_read (by
      by_cases on : c.agreed.sack = .On
      · rw [ite_eq_left (agreedIff.mpr on), ← values on]
        split
        · rfl
        · rename_i unread
          rw [reads on, Nat.not_lt, Nat.le_zero] at unread
          rw [unread]
          rfl
      · rw [ite_eq_right (mt agreedIff.mp on), ite_eq_right]
        cases off : c.agreed.sack
        · simp [← readsEq, off]
        · exact absurd off on) four4 henv.sacked cycle limit inOrder span old
  have cut := pruned facts board.ordered
  rw [← go.board] at cut
  have count := (sack_count facts henv.cong.1 (hrec.1.fast_gate four).2.2.1 upper).after go.congestion
    go.send_cold go.board
  -- what the log's test reads, in the row's numbers
  have newIff : isSackDupAck inc.agreed (entries inc.log) x = true ↔
      c.agreed.sack = .On ∧ c.send.iss.val < c.send.una.val ∧ c.send.una.val ≤ ack.val ∧
        (unaAfter c ack).val < c.send.max.val ∧ ∃ block ∈ x.seg.sackValues.flatten,
          hasUnsackedOctet (UInt32.ofNat (unaAfter c ack).val) (UInt32.ofNat c.send.max.val)
            (sackedBlocksSinceRto inc.agreed (entries inc.log)) block = true := by
    have synAcked := (hm.snd_sync four sent).2.2.2.1
    have flightLeft : lt32 (UInt32.ofNat (unaAfter c ack).val) (UInt32.ofNat c.send.max.val) = true ↔
        (unaAfter c ack).val < c.send.max.val := by
      rw [lt32_base_iff, seqOff_ofNat high (by omega)]
      omega
    unfold isSackDupAck
    dsimp only
    rw [show (sndState inc.agreed (proj (entries inc.log))).synAcked = _ from synAcked,
      show (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = _ from afterUna,
      processed, ackFlag, issSome, unaIs, nxtIs, wire]
    simp only [Bool.and_eq_true, beq_self_eq_true, true_and, and_true, agreedIff, decide_eq_true_eq, wireLe,
      flightLeft, List.any_eq_true]
    constructor
    · rintro ⟨⟨⟨⟨⟨on, synced⟩, lower⟩, -⟩, left⟩, new⟩
      exact ⟨on, synced, lower, left, new⟩
    · rintro ⟨on, synced, lower, left, new⟩
      exact ⟨⟨⟨⟨⟨on, synced⟩, lower⟩, le32_of_points lower upper span⟩, left⟩, new⟩
  refine ⟨ack, prepared, hasSack, learned, lifted, unaNow, agreedIff, acks, count, board, cut, ?_, ?_, ?_⟩
  · -- learned in the row: the octet the scoreboard did not hold is in no block of the history
    intro new left
    obtain ⟨block, member, p, dropped, start, stop, absent, far⟩ := board.found new
    have inspected := board.inspected new
    unfold TcpEffect.acceptAckInspectNew at inspected
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inspected
    have lower : c.send.una.val ≤ ack.val := inspected.1.1
    have agreed : sackAgreed (proj (entries inc.log)) = true := by
      by_contra off
      rw [ite_eq_right off] at member
      cases member
    rw [ite_eq_left agreed] at member
    obtain ⟨listed, valid⟩ := List.mem_filter.mp member
    unfold specValid at valid
    simp only [Bool.and_eq_true, lt32_base_iff] at valid
    obtain ⟨⟨⟨leftEnd, ordered⟩, rightEnd⟩, inside⟩ := valid
    have wide := (lt32_seqOff_iff _ _ _ leftEnd.2 rightEnd.2).mp ordered
    have inside := (le32_seqOff_iff c.send.una.val _ _ rightEnd.2
      (by rw [seqOff_ofNat inOrder (by omega)]; omega)).mp inside
    rw [seqOff_ofNat inOrder (by omega)] at inside
    refine newIff.mpr ⟨agreedIff.mp agreed, ?_, lower, left.2, block, listed, ?_⟩
    · refine Nat.lt_of_le_of_ne henv.iss_le_una fun same => ?_
      have short := (una_iss_short hRows hslot hst hm hrec henv (UScalar.eq_of_val_eq same.symm)).2
      have synced := left.1
      rw [atAck lower] at synced
      omega
    · rw [atAck lower]
      exact TcpLayerTopRowSackDup.hasUnsackedOctet_of_uncovered lower upper span far (by omega)
        (by omega) start stop (old.uncovered span (by omega) (by omega) dropped absent)
  · -- new in the log: an octet in no block of the history is not on the scoreboard
    intro new
    obtain ⟨on, synced, lower, left, block, listed, fresh⟩ := newIff.mp new
    refine ⟨lower, (reads on).mpr ?_, ⟨by omega, left⟩, fun slow sure => ?_⟩
    · refine Nat.pos_of_ne_zero fun zero => ?_
      rw [← values on, zero] at listed
      cases listed
    · obtain ⟨valid, p, past, start, stop, uncovered⟩ := TcpLayerTopRowSackDup.uncovered_of_hasUnsackedOctet
        low high span old.right (sackedBlocksSinceRto_narrow _ _) fresh
      have inspect : TcpEffect.acceptAckInspectNew c ack = true := by
        unfold TcpEffect.acceptAckInspectNew
        rw [decide_eq_true (show c.send.una ≤ ack from lower),
          decide_eq_true (show ack ≤ c.send.max from upper), Bool.true_and, Bool.true_and]
        split
        · rename_i fast
          exact decide_eq_true (count.exits slow fast).2
        · rfl
      rw [atAck lower] at past
      rcases board.learns inspect block (by rw [ite_eq_left (agreedIff.mpr on)]
                                            exact List.mem_filter.mpr ⟨listed, valid⟩) p past start stop
        (fun ⟨run, member, first, last⟩ => by
          obtain ⟨held, inHistory, covers⟩ := hrec.2.2.2.sack_board four run member p first last
          exact uncovered held inHistory covers) with new | dropped | ⟨run, member, first, last⟩
      · exact new
      · have := cut.marker
        have := atAck lower
        omega
      · have := atAck lower
        rcases cut.gone run member with kept | acked | gone
        · have := (cut.kept run kept).2
          omega
        · omega
        · omega
  · intro slow new isOpen
    obtain ⟨ep, episode⟩ := Option.isSome_iff_exists.mp isOpen
    have live : established inc.agreed inc.proto = true := by
      unfold established
      rw [henv.peer_syn, (hm.snd_sync four sent).2.2.2.1]
      exact decide_eq_true (newIff.mp new).2.1
    obtain ⟨-, -, -, -, -, fast, -, episodes, -⟩ := hm.cong_sync four live
    obtain ⟨recover, -, start, -⟩ := episodes ep episode
    obtain ⟨moves, past⟩ := count.exits slow (fast.mpr (.inr isOpen))
    unfold repairs
    rw [episode]
    dsimp only
    rw [show acksNew inc.agreed (proj (entries inc.log)) x = _ from acks, decide_eq_true moves,
      Bool.and_true, recover,
      show (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = _ from afterUna,
      atAck moves.le]
    exact le32_of_points start past (by omega)

end Go

end TcpLayerTopOpenGoRowRecords
