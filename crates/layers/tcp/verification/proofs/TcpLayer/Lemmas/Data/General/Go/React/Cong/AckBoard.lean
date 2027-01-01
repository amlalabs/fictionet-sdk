import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Row.Sack.DupAcks
import TcpLayer.Lemmas.Row.Sack.Native.AckBoardHist
import TcpLayer.Lemmas.Sack.SegmentBlocks

/-! # The scoreboard after the ACK stage against the text's history

`ack_board`: the scoreboard the ACK stage leaves meets the history clause at the new SND.UNA. `sack_dup_of_learned`: a
segment whose blocks teach the scoreboard something new is a duplicate ACK of RFC 6675 section 2. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopRowSackMerge (seqOff)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopRowSackNative
open TcpLayerTopDataGeneralClassify (OpenEnv)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoReactCong

variable {deviceMtu : U32} {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
  {ds : fictionet_proto_tcp.segment.Summary} {ack : U64}

/-- The SACK blocks the ACK check reads (the arguments the dispatch passes, `hsackArg`: the decoded blocks, or none when
SACK is off or the segment carries none) are the segment's when SACK is on, at most four; when none is read, the text
finds none (`validSackBlocks`). -/
theorem sack_read_added (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8))) :
    sack_len.val ≤ 4 ∧
    (c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true ∧
      (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten) ∧
    ((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) → ∀ valid : SackBlock → Bool,
      (if sackAgreed inc.proto then x.seg.sackValues.flatten.filter valid else []) = []) := by
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨peer, our⟩ := hm.agreed_sack_sync four (by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> nofun)
    (by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> nofun)
  have agreed : sackAgreed inc.proto = true ↔ c.agreed.sack = conn.Sack.On := by
    unfold sackAgreed
    rw [Bool.and_eq_true]
    exact ⟨fun both => peer.mpr both.2, fun on =>
      ⟨our on (List.isEmpty_eq_false_iff.mp env.our_syns), peer.mp on⟩⟩
  have read := TcpLayerSackInv.sack_read hrep hsackArg
  refine ⟨?_, fun on => ⟨agreed.mpr on, read on⟩, fun why valid => ?_⟩
  · rcases hsackArg with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hrep.len
    · decide
  · split
    · rename_i yes
      have on := agreed.mp yes
      have none : sack_len.val = 0 := by
        refine Nat.eq_zero_of_not_pos (why.resolve_right fun off => ?_)
        rw [off] at on
        cases on
      rw [← read on, none]
      rfl
    · rfl

/-- The row's history clause at its own SND.UNA. -/
theorem row_histOk (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc) :
    HistOk c.send.una.val c.send.max.val c.sacked.dropped.val (boardOf (lwE.view c.sacked.rows) c.sacked.len)
      (sackedBlocksSinceRto inc.agreed (entries inc.log))
      (sackedRuns (lwE.view c.sacked.rows).length inc.agreed (entries inc.log)) := by
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  exact ⟨hsc.sack_right four, hsc.sack_above four, hsc.sack_hist four, hsc.sack_crossed four, hsc.sack_runs four
    (by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> nofun)⟩

/-- **The scoreboard after the ACK stage** (`arrive_ack_with`) meets the history clause at the new SND.UNA, against the
text's history after the segment. -/
theorem ack_board (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    {seg : arrive.Seg} {step : arrive.Step} {m : RecvMore}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (inside : TcpEffect.AckInside c ack)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (huna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat (max c.send.una.val ack.val)) :
    RunsInv lwE c2.sacked (max c.send.una.val ack.val + 1) c.send.max.val ∧
      HistOk (max c.send.una.val ack.val) c.send.max.val c2.sacked.dropped.val
        (boardOf (lwE.view c2.sacked.rows) c2.sacked.len)
        (sackedBlocksSinceRto inc.agreed (entries inc.log ++ [.received x m]))
        (sackedRuns (lwE.view c2.sacked.rows).length inc.agreed (entries inc.log ++ [.received x m])) := by
  obtain ⟨four, read, none⟩ := sack_read_added env hm hrep hsackArg
  have cycle := seq.CYCLE_val
  have low := env.iss_lo
  have issLe := env.iss_le_una
  have unaLe := env.una_le_max
  have flight := env.flight_le
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have limit := Nat.lt_of_le_of_lt unaLe env.max_lim
  obtain ⟨-, -, -, -, -, -, row, sk1, sacked, una, mx, blocks, same, moved⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack iR iM eR eM lwB lwE c seg sack sack_len ack lifted inside
      env.state env.cold env.send_buf env.flight.planning env.sacked low (Nat.lt_of_le_of_lt issLe limit) issLe unaLe
      env.max_lim.le limit env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded width run
  rw [sackedBlocks_snoc_ack inc.agreed (entries inc.log) x m hact hack env.snd_nxt huna,
    sackedRuns_snoc_ack _ inc.agreed (entries inc.log) x m hact hack env.snd_nxt huna]
  obtain ⟨runs, hist, size⟩ := ack_board_hist iR iM lwE c sk1 c2.sacked sack sack_len ack
    (added := if sackAgreed (proj (entries inc.log)) then
      x.seg.sackValues.flatten.filter (specValid (max c.send.una.val ack.val) c.send.max.val) else []) (by
      rcases blocks with ⟨skipped, rfl⟩ | ⟨taken, inspect, learned, c1, ingest, rfl⟩
      · refine .inl ⟨none ?_ _, rfl⟩
        cases setting : c.agreed.sack
        · exact .inr rfl
        · rw [setting, Bool.and_true, decide_eq_false_iff_not] at skipped
          exact .inl skipped
      · have on : c.agreed.sack = conn.Sack.On := by
          cases setting : c.agreed.sack
          · rw [setting, Bool.and_false] at taken
            cases taken
          · rfl
        refine .inr ⟨row, c1, inspect, learned, sacked, una, mx, ingest, rfl, ?_⟩
        rw [(read on).2]
        exact (ite_eq_left (read on).1).symm)
    same moved four env.sacked (by omega) limit unaLe inside.2 (by omega) (row_histOk env hsc)
  rw [size] at hist ⊢
  exact ⟨runs, hist⟩

/-- The block of the segment that taught the scoreboard something new, on the row before it: it begins above the new
SND.UNA, and one of its octets is neither held nor below the dropped marker. -/
theorem learned_block (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (on : c.agreed.sack = conn.Sack.On) {row c1 : conn.Conn B E} {inspect : Bool}
    (sacked : row.sacked = c.sacked) (una : row.send.una = c.send.una) (mx : row.send.max = c.send.max)
    (ingest : arrive.Conn.ingest_sack_blocks iR iM eR eM row sack sack_len inspect ack = ok (true, c1))
    (inside : ack.val ≤ c.send.max.val) :
    ∃ block ∈ x.seg.sackValues.flatten, specValid c.send.una.val c.send.max.val block = true ∧
      ∃ p, c.sacked.dropped.val ≤ p ∧ c.send.una.val + seqOff c.send.una.val block.left ≤ p ∧
        p < c.send.una.val + seqOff c.send.una.val block.right ∧
        ¬ inBoard (boardOf (lwE.view c.sacked.rows) c.sacked.len) p ∧
        max c.send.una.val ack.val < c.send.una.val + seqOff c.send.una.val block.left := by
  obtain ⟨four, read, -⟩ := sack_read_added env hm hrep hsackArg
  have cycle := seq.CYCLE_val
  have low := env.iss_lo
  have issLe := env.iss_le_una
  have flight := env.flight_le
  obtain ⟨-, -, -, -, learned⟩ := ingest_sack_blocks_hist iR iM lwE row c1 sack sack_len inspect ack ingest four
    (by rw [sacked, una, mx]; exact env.sacked) (by rw [una]; omega)
    (by rw [una]; exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim)
    (by rw [una, mx]; exact env.una_le_max) (by rw [mx]; exact inside) (by rw [una, mx]; omega)
    (by rw [sacked, una, mx]; exact row_histOk env hsc)
  have found := learned rfl
  rwa [(read on).2, sacked, una, mx] at found

/-- **A segment whose blocks teach the scoreboard something new is a SACK duplicate ACK** (RFC 6675 section 2), while
text past it is in flight. -/
theorem sack_dup_of_learned (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (on : c.agreed.sack = conn.Sack.On) {row c1 : conn.Conn B E} {inspect : Bool}
    (sacked : row.sacked = c.sacked) (una : row.send.una = c.send.una) (mx : row.send.max = c.send.max)
    (ingest : arrive.Conn.ingest_sack_blocks iR iM eR eM row sack sack_len inspect ack = ok (true, c1))
    (hiu : c.send.iss.val < c.send.una.val) (le : c.send.una.val ≤ ack.val) (past : ack.val < c.send.max.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hseg : x.seg.header.ack = UInt32.ofNat ack.val)
    (huna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val) :
    isSackDupAck inc.agreed (entries inc.log) x = true := by
  have agreed := ((sack_read_added env hm hrep hsackArg).2.1 on).1
  have flight := env.flight_le
  have span : c.send.max.val - c.send.una.val < 2147483648 := by omega
  obtain ⟨block, member, valid, p, marker, start, stop, absent, above⟩ :=
    learned_block env hm hsc hrep hsackArg on sacked una mx ingest past.le
  rw [Nat.max_eq_right le] at above
  have offsets := specValid_off valid env.una_le_max span
  have unsacked := TcpLayerTopRowSackDup.hasUnsackedOctet_of_uncovered le past.le span above (by omega) (by omega)
    start stop ((row_histOk env hsc).uncovered span (by omega) (by omega) marker absent)
  have started : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync (by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial) (by omega)).1]
    rfl
  have forward {a b : Nat} (from_ : c.send.una.val ≤ a) (lt : a < b) (to_ : b ≤ c.send.max.val) :
      lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
    rw [TcpLayerTopRowSackMerge.lt32_base_iff, TcpLayerTopRowSackMerge.seqOff_ofNat lt.le (by omega)]
    omega
  have reached : le32 (UInt32.ofNat c.send.una.val) (UInt32.ofNat ack.val) = true := by
    rcases Nat.eq_or_lt_of_le le with same | lt
    · simp [le32, same]
    · simp [le32, forward (Nat.le_refl _) lt past.le]
  have ahead := forward le past (Nat.le_refl _)
  have before : le32 (UInt32.ofNat ack.val) (UInt32.ofNat c.send.max.val) = true := by simp [le32, ahead]
  unfold isSackDupAck
  change (_ && sackAgreed inc.proto && (sndState inc.agreed inc.proto).iss.isSome &&
    (sndState inc.agreed inc.proto).synAcked && _ && _ && _ && _) = true
  simp only [show proj (entries inc.log) = inc.proto from rfl, hact, hack, agreed, started, env.syn_acked, hiu, hseg,
    huna, env.snd_una, env.snd_nxt, reached, ahead, before, beq_self_eq_true,
    decide_true, Bool.and_self, Bool.true_and]
  exact List.any_eq_true.mpr ⟨block, member, unsacked⟩

end TcpLayerTopDataGeneralGoReactCong

#print axioms TcpLayerTopDataGeneralGoReactCong.ack_board
#print axioms TcpLayerTopDataGeneralGoReactCong.sack_dup_of_learned
