import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard.FirstHoleTotal
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsAddAt
import TcpLayer.Effect.Assemble.RunsAdd
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Lemmas.Row.Sack.Native.BoardHistory

/-! # The SACK blocks of an ACK against the text's history

`ingest_sack_blocks` moves the scoreboard to the SND.UNA the ACK sets and records the blocks of the segment that begin
above it (`ingest_sack_blocks_hist`); the text's history makes the same step (`sackedBlocks_snoc_ack`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopRowSackNative

open TcpLayerTopRowSack

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopRowSackMerge (seqOff)

/-- What recording the blocks `blocks` of one ACK at SND.UNA `U` makes of the scoreboard with `places` places and the
learned flag, against the history `H` and the runs `counted` of the text. -/
structure Ingested (lw : PoolProofs.Lawful eR eM) (U M places : Nat) (H counted blocks : List SackBlock)
    (before after : assemble.Runs E × Bool × Bool) : Prop where
  runs : RunsInv lw after.1 (U + 1) M
  hist : HistOk U M after.1.dropped.val (boardOf (lw.view after.1.rows) after.1.len) (H ++ blocks)
    (blocks.foldl (sackRunsAdd places) counted)
  size : (lw.view after.1.rows).length = places
  marker : before.1.dropped.val ≤ after.1.dropped.val
  held : ∀ p, inBoard (boardOf (lw.view before.1.rows) before.1.len) p →
    inBoard (boardOf (lw.view after.1.rows) after.1.len) p
  learned : after.2.2 = true → before.2.2 = true ∨ ∃ b ∈ blocks, ∃ p, before.1.dropped.val ≤ p ∧ InBlock U b p ∧
    ¬ inBoard (boardOf (lw.view before.1.rows) before.1.len) p

section
variable {lw : PoolProofs.Lawful eR eM} {U M places : Nat} {H counted : List SackBlock}
  {before mid after : assemble.Runs E × Bool × Bool}

theorem Ingested.none (runs : RunsInv lw before.1 (U + 1) M)
    (hist : HistOk U M before.1.dropped.val (boardOf (lw.view before.1.rows) before.1.len) H counted)
    (size : (lw.view before.1.rows).length = places) : Ingested lw U M places H counted [] before before :=
  ⟨runs, by rwa [List.append_nil], size, Nat.le_refl _, fun _ => id, .inl⟩

theorem Ingested.trans {first rest : List SackBlock} (one : Ingested lw U M places H counted first before mid)
    (two : Ingested lw U M places (H ++ first) (first.foldl (sackRunsAdd places) counted) rest mid after) :
    Ingested lw U M places H counted (first ++ rest) before after where
  runs := two.runs
  hist := by rw [← List.append_assoc, List.foldl_append]; exact two.hist
  size := two.size
  marker := one.marker.trans two.marker
  held p := two.held p ∘ one.held p
  learned yes := by
    simp only [List.mem_append, or_and_right, exists_or]
    refine (two.learned yes).elim (fun yes => (one.learned yes).imp_right .inl) fun ⟨b, member, p, past, in_, off⟩ => ?_
    exact .inr (.inr ⟨b, member, p, one.marker.trans past, in_, off ∘ one.held p⟩)

/-- One round of the loop records its block when the text finds it valid, and nothing else. -/
theorem ingest_step_hist {sndUna una mx last : U64} {inspect : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {i : Usize}
    {block : fictionet_proto_tcp.segment.SackBlock} (read : Array.index_usize sack i = ok block)
    (step : TcpEffect.IngestSackStep eR eM sndUna mx sack inspect last una i before after)
    (low : 4294967296 ≤ sndUna.val) (limit : sndUna.val < seq.LIMIT.val) (le : sndUna.val ≤ una.val)
    (inside : una.val ≤ mx.val) (span : mx.val - sndUna.val < 2147483648)
    (runs : RunsInv lw before.1 (una.val + 1) mx.val)
    (hist : HistOk una.val mx.val before.1.dropped.val (boardOf (lw.view before.1.rows) before.1.len) H counted)
    (size : (lw.view before.1.rows).length = places) :
    Ingested lw una.val mx.val places H counted ([TcpSegmentRfc.blk block].filter (specValid una.val mx.val)) before after := by
  -- a block the code takes: the board, and the flags the round sets
  have take {left right : U64} {r r' : assemble.Runs E} {added covered learned learned' : Bool}
      (lift_left : seq.lift_seq sndUna block.left = ok left) (lift_right : seq.lift_seq sndUna block.right = ok right)
      (above : una < left) (nonempty : left < right) (le_max : right ≤ mx)
      (add : assemble.Runs.add eR eM r left right = ok (added, r'))
      (runs : RunsInv lw r (una.val + 1) mx.val)
      (hist : HistOk una.val mx.val r.dropped.val (boardOf (lw.view r.rows) r.len) H counted)
      (size : (lw.view r.rows).length = places)
      (new : learned' = true → learned = true ∨ ∃ p, r.dropped.val ≤ p ∧ left.val ≤ p ∧ p < right.val ∧
        ¬ inBoard (boardOf (lw.view r.rows) r.len) p) :
      Ingested lw una.val mx.val places H counted ([TcpSegmentRfc.blk block].filter (specValid una.val mx.val))
        (r, covered, learned) (r', covered || TcpEffect.sackBlockCovers left right last, learned') := by
    obtain ⟨test, ends⟩ := block_valid lift_left lift_right low limit le inside span
    have valid := test.mp ⟨above, nonempty, le_max⟩
    obtain ⟨atLeft, atRight⟩ := ends valid
    have in_ (p : Nat) (low : left.val ≤ p) (high : p < right.val) : InBlock una.val (TcpSegmentRfc.blk block) p :=
      ⟨atLeft ▸ low, atRight ▸ high⟩
    obtain ⟨_, _, run, runs', marker, held, from_, placed, size'⟩ := runs_add_board lw r left right _ _ runs above le_max
    cases TcpLayerArrive.ok_inj (add.symm.trans run)
    rw [show [TcpSegmentRfc.blk block].filter (specValid una.val mx.val) = [TcpSegmentRfc.blk block] by
      rw [List.filter_singleton, valid]; rfl]
    exact {
      runs := runs'
      hist := histOk_add hist runs.apart (fun q member => (runs.within q member).imp_left Nat.le_of_succ_le) (by omega)
        runs'.apart (by
          rw [boardOf, List.length_map, List.length_take]
          exact (Nat.min_le_right _ _).trans (size'.trans size).le)
        above nonempty le_max atLeft.symm atRight.symm marker held from_ (size ▸ placed)
      size := size'.trans size
      marker, held
      learned := fun yes => (new yes).imp_right fun ⟨p, past, low, high, off⟩ =>
        ⟨_, List.mem_singleton_self _, p, past, in_ p low high, off⟩ }
  cases step with
  | skip read' lift_left lift_right out =>
    cases TcpLayerArrive.ok_inj (read.symm.trans read')
    have invalid := out ∘ (block_valid lift_left lift_right low limit le inside span).1.mpr
    rw [show [TcpSegmentRfc.blk block].filter (specValid una.val mx.val) = [] by
      rw [List.filter_singleton, Bool.eq_false_of_not_eq_true invalid]; rfl]
    exact .none runs hist size
  | add_plain read' lift_left lift_right above nonempty le_max _ add =>
    cases TcpLayerArrive.ok_inj (read.symm.trans read')
    exact take lift_left lift_right above nonempty le_max add runs hist size .inl
  | @add_inspect r _ _ _ _ _ _ left _ holeStart holeEnd read' lift_left lift_right above nonempty le_max _ _ hole add =>
    cases TcpLayerArrive.ok_inj (read.symm.trans read')
    refine take lift_left lift_right above nonempty le_max add runs hist size fun yes => .inr ⟨holeStart.val, ?_⟩
    have wide : holeStart.val < holeEnd.val := of_decide_eq_true yes
    rw [TcpLayerScoreboard.runs_first_hole_eq eR eM lw] at hole
    have from_ := TcpEffect.greater_val left r.dropped
    rcases TcpLayerScoreboard.first_hole_rfc _ _ _ _ _ _ hole runs.apart with
      ⟨_, _, _⟩ | ⟨_, _, _, ⟨_, _, free⟩ | ⟨_, _⟩⟩
    · omega
    · refine ⟨by omega, by omega, by omega, fun ⟨run, member, low, high⟩ => ?_⟩
      have taken : TcpProtoSpec.SackRecovery.sacked (boardOf (lw.view r.rows) r.len) holeStart.val = true :=
        List.any_eq_true.mpr ⟨run, member, by simp [low, high]⟩
      exact Bool.noConfusion (taken.symm.trans (free _ (Nat.le_refl _) wide))
    · omega

private theorem read_getElem? {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {i : Usize}
    {block : fictionet_proto_tcp.segment.SackBlock} (read : Array.index_usize sack i = ok block) :
    sack.val[i.val]? = some block := by
  unfold Array.index_usize at read
  split at read
  · simp at read
  · cases TcpLayerArrive.ok_inj read
    assumption

/-- The covered flag is set only by a block the text finds valid against the SND.UNA before the ACK that holds the
position `last`. -/
theorem ingest_fold_covered {sndUna una mx last : U64} {inspect : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {limit i : Usize}
    (fold : Loop.LoopFold limit (TcpEffect.IngestSackStep eR eM sndUna mx sack inspect last una) i before after)
    (low : 4294967296 ≤ sndUna.val) (below : sndUna.val < seq.LIMIT.val) (le : sndUna.val ≤ una.val)
    (inside : sndUna.val ≤ mx.val) (span : mx.val - sndUna.val < 2147483648) (yes : after.2.1 = true) :
    before.2.1 = true ∨ ∃ b ∈ ((sack.val.take limit.val).map TcpSegmentRfc.blk).filter
      (specValid sndUna.val mx.val), InBlock sndUna.val b last.val := by
  induction fold with
  | done => exact .inl yes
  | @step i _ _ _ _ inRange st _ _ ih =>
    refine (ih yes).elim (fun yes => ?_) .inr
    cases st with
    | skip => exact .inl yes
    | add_plain read lift_left lift_right above nonempty le_max | add_inspect read lift_left lift_right above nonempty le_max =>
      refine (Bool.or_eq_true_iff.mp yes).imp_right fun covers => ?_
      obtain ⟨test, ends⟩ := block_valid lift_left lift_right low below (Nat.le_refl _) inside span
      have valid := test.mp ⟨Nat.lt_of_le_of_lt le above, nonempty, le_max⟩
      obtain ⟨atLeft, atRight⟩ := ends valid
      obtain ⟨from_, to_⟩ := (TcpEffect.sackBlockCovers_iff _ _ _).mp covers
      have member := List.mem_of_getElem? ((List.getElem?_take_of_lt inRange).trans (read_getElem? read))
      exact ⟨_, List.mem_filter.mpr ⟨List.mem_map_of_mem member, valid⟩, atLeft ▸ from_, atRight ▸ to_⟩

/-- The rounds from block `i` on record the blocks from there that the text finds valid. -/
theorem ingest_fold_hist {sndUna una mx last : U64} {inspect : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {limit i : Usize}
    (fold : Loop.LoopFold limit (TcpEffect.IngestSackStep eR eM sndUna mx sack inspect last una) i before after)
    (four : limit.val ≤ 4)
    (low : 4294967296 ≤ sndUna.val) (below : sndUna.val < seq.LIMIT.val) (le : sndUna.val ≤ una.val)
    (inside : una.val ≤ mx.val) (span : mx.val - sndUna.val < 2147483648)
    (runs : RunsInv lw before.1 (una.val + 1) mx.val)
    (hist : HistOk una.val mx.val before.1.dropped.val (boardOf (lw.view before.1.rows) before.1.len) H counted)
    (size : (lw.view before.1.rows).length = places) :
    Ingested lw una.val mx.val places H counted
      ((((sack.val.take limit.val).drop i.val).map TcpSegmentRfc.blk).filter (specValid una.val mx.val)) before after := by
  induction fold generalizing H counted with
  | done past =>
    rw [List.drop_eq_nil_of_le ((List.length_take_le _ _).trans (Nat.not_lt.mp past))]
    exact .none runs hist size
  | @step i next _ _ _ inRange st inc _ ih =>
    have short : i.val < sack.val.length := inRange.trans_le (four.trans sack.property.ge)
    have read : Array.index_usize sack i = ok sack.val[i.val] := by
      unfold Array.index_usize
      simp [List.getElem?_eq_getElem short]
    obtain ⟨_, inc', value⟩ := Loop.loopIndex_next i limit inRange
    cases TcpLayerArrive.ok_inj (inc.symm.trans inc')
    have one := ingest_step_hist read st low below le inside span runs hist size
    rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take, ← value, List.map_cons,
      ← List.singleton_append, List.filter_append]
    exact one.trans (ih one.runs one.hist one.size)

end

variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- **The native SACK step.** `ingest_sack_blocks` on a row whose scoreboard meets the history clause against `H` drops
the runs that do not begin above the SND.UNA the ACK sets, with them the blocks of `H` that end there, and records the
blocks of the segment that the text finds valid against it. Only SND.NXT of the send state may move. -/
theorem ingest_sack_blocks_hist (lwE : PoolProofs.Lawful eR eM) (c c' : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspect : Bool) (new_una : U64) {learned : Bool}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect new_una = ok (learned, c'))
    (hlen : sack_len.val ≤ 4)
    (hinv : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hU : 4294967296 ≤ c.send.una.val) (hulim : c.send.una.val < seq.LIMIT.val)
    (hUM : c.send.una.val ≤ c.send.max.val) (hNM : new_una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 2147483648) {H counted : List SackBlock}
    (hok : HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (boardOf (lwE.view c.sacked.rows) c.sacked.len) H counted) :
    let una := max c.send.una.val new_una.val
    c'.send = { c.send with next := c'.send.next } ∧
      RunsInv lwE c'.sacked (una + 1) c.send.max.val ∧
      HistOk una c.send.max.val c'.sacked.dropped.val (boardOf (lwE.view c'.sacked.rows) c'.sacked.len)
        (H.filter (fun b => lt32 (UInt32.ofNat una) b.right) ++
          ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter (specValid una c.send.max.val))
        ((((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter (specValid una c.send.max.val)).foldl
          (sackRunsAdd (lwE.view c'.sacked.rows).length)
          (counted.filter fun run => lt32 (UInt32.ofNat una) run.left)) ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (learned = true → ∃ b ∈ (sack.val.take sack_len.val).map TcpSegmentRfc.blk,
        specValid c.send.una.val c.send.max.val b = true ∧ ∃ p, c.sacked.dropped.val ≤ p ∧
          c.send.una.val + seqOff c.send.una.val b.left ≤ p ∧ p < c.send.una.val + seqOff c.send.una.val b.right ∧
          ¬ inBoard (boardOf (lwE.view c.sacked.rows) c.sacked.len) p ∧
          una < c.send.una.val + seqOff c.send.una.val b.left) := by
  intro una
  obtain ⟨prune, fold, skip, refresh⟩ := (TcpEffect.ingest_sack_blocks_effect iR iM eR eM c sack sack_len inspect new_una _).mp h
  rename_i pruned r covered moved
  have at_ : (TcpEffect.greater c.incarnation.send.una new_una).val = una := TcpEffect.greater_val _ _
  have una_low : c.incarnation.send.una.val ≤ una := Nat.le_max_left _ _
  have una_high : una ≤ c.incarnation.send.max.val := Nat.max_le.mpr ⟨hUM, hNM⟩
  dsimp only [conn.Conn.send] at hU hulim hspan ⊢
  obtain ⟨runs, marker, keep, fate⟩ := runs_prune_board lwE hinv (by omega) prune
  have hist := histOk_prune (U' := una) (Nat.le_max_left _ _) (by omega) hspan hok
    (fun q member => (hinv.within q member).imp_left Nat.le_of_succ_le) hinv.apart runs.apart marker (at_ ▸ keep) (at_ ▸ fate)
  have size := (TcpLayerSackInv.runs_prune_below_inv_above lwE _ _ _ _ _ hinv prune).2
  have ingested := ingest_fold_hist fold (TcpEffect.ingestSackLimit_le _) hU hulim (by rw [at_]; omega) (by rw [at_]; omega) hspan runs
    (by rw [at_]; exact hist) size
  rw [at_, TcpEffect.ingestSackLimit_val hlen] at ingested
  obtain ⟨_⟩ := (TcpEffect.skip_sacked_effect iR iM eR eM _ _).mp skip
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
  obtain ⟨_, -, shape⟩ := TcpEffect.ingestSackRound_shape c r covered
  rw [shape]
  refine ⟨rfl, ingested.runs, by rw [ingested.size]; exact ingested.hist, ingested.size, fun yes => ?_⟩
  obtain ⟨b, member, p, past, ⟨start, stop⟩, off⟩ := (ingested.learned yes).resolve_left Bool.false_ne_true
  obtain ⟨member, valid⟩ := List.mem_filter.mp member
  obtain ⟨before, left, right⟩ := specValid_back valid una_low una_high hspan
  have offsets := specValid_off valid (by omega) (by omega)
  refine ⟨b, member, before, p, marker.trans past, left ▸ start, right ▸ stop, fun ⟨run, held, low, high⟩ => ?_,
    by omega⟩
  rcases fate run held with kept | acked | trimmed
  · exact off ⟨run, kept, low, high⟩
  · rw [at_] at acked
    omega
  · exact absurd (trimmed.trans past) (by omega)

/-- An incoming block with a hole above the dropped marker cannot be contained
in any reported block. The marker also accounts for blocks crossed by SND.UNA. -/
theorem sack_hole_is_new {una maxSeq dropped : Nat} {board : List (Nat × Nat)}
    {a : Agreed} {tr : List (Entry Msg)} {runs : List SackBlock} {block : SackBlock} {p : Nat}
    (span : maxSeq - una < 2147483648)
    (history : HistOk una maxSeq dropped board (sackedBlocksSinceRto a tr) runs)
    (valid : specValid una maxSeq block = true)
    (start : una + seqOff una block.left ≤ p) (stop : p < una + seqOff una block.right)
    (aboveMarker : dropped ≤ p) (absent : ¬ inBoard board p) :
    ((sackedBlocksSinceRto a tr).any (fun prior => SackBlock.within block prior)) = false := by
  apply List.any_eq_false.mpr
  intro prior member
  cases contained : SackBlock.within block prior
  · decide
  · obtain ⟨_, bound⟩ := history.right prior member
    have priorRight : seqOff una prior.right < 2147483648 := Nat.lt_of_le_of_lt bound span
    have blockRight : seqOff una block.right < 2147483648 := by
      simp only [specValid, Bool.and_eq_true] at valid
      exact (TcpLayerTopRowSackMerge.lt32_base_iff una block.right).mp valid.1.2 |>.2
    obtain ⟨right, left⟩ := sackWithin_offsets una block prior (by omega) blockRight priorRight
      (sackedBlocksSinceRto_narrow a tr prior member) contained
    by_cases normal : 0 < seqOff una prior.left ∧ seqOff una prior.left < seqOff una prior.right
    · rcases history.hist prior member normal.1 normal.2 with present | trimmed
      · exact (absent (present p (by have := left normal.2; omega) (by omega))).elim
      · omega
    · have := history.crossed prior member normal
      omega

/-- **The text's history across a processed ACK** that sets SND.UNA to `U`: it keeps the blocks that end past `U` and
gains the segment's blocks that are valid against `U`, when SACK is agreed (`sackHistStep`). -/
theorem sackedBlocks_snoc_ack (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    {U M : Nat} (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (huna : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat U) :
    sackedBlocksSinceRto a (tr ++ [.received x m]) =
      (sackedBlocksSinceRto a tr).filter (fun b => lt32 (UInt32.ofNat U) b.right) ++
        (if sackAgreed (proj tr) then x.seg.sackValues.flatten.filter (specValid U M) else []) := by
  rw [sackedBlocksSinceRto_snoc]
  simp only [sackHistStep, validSackBlocks, hact, hack, beq_self_eq_true, Bool.and_self, ↓reduceIte, huna, hnxt,
    List.filter_append]
  refine congrArg _ (List.filter_eq_self.mpr fun b member => ?_)
  split at member
  · have valid := (List.mem_filter.mp member).2
    simp only [Bool.and_eq_true] at valid
    exact valid.1.2
  · cases member

/-- **The text's runs across a processed ACK** that sets SND.UNA to `U`: the runs that begin above `U` stay, and the
segment's blocks that are valid against `U` are added when SACK is agreed (`sackRunsStep`). -/
theorem sackedRuns_snoc_ack (places : Nat) (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    {U M : Nat} (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (huna : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat U) :
    sackedRuns places a (tr ++ [.received x m]) =
      (if sackAgreed (proj tr) then x.seg.sackValues.flatten.filter (specValid U M) else []).foldl (sackRunsAdd places)
        ((sackedRuns places a tr).filter fun run => lt32 (UInt32.ofNat U) run.left) := by
  rw [sackedRuns_snoc]
  simp only [sackRunsStep, validSackBlocks, hact, hack, beq_self_eq_true, Bool.and_self, ↓reduceIte, huna, hnxt]
  rfl

end TcpLayerTopRowSackNative

#print axioms TcpLayerTopRowSackNative.ingest_sack_blocks_hist
#print axioms TcpLayerTopRowSackNative.sackedBlocks_snoc_ack
