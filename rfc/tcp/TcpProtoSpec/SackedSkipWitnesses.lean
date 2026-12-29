import TcpProtoSpec.TcpAuditR3Witnesses

/-! # Witnesses of `SackedSkipAtSend`

Eight octets, 1001 to 1008, went in four segments of two. The timer expired and the first
segment went again. Each log below goes on with ACKs of the peer; after it one segment is let
go and another is refused. -/

namespace TcpProtoSpec.SackedSkipWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

/-- The four segments, the timeout, and the first segment again. -/
def resent : List (Entry Unit) :=
  sackRoundPrefix.take 9 ++ [.timerExpired 1020, .sent { lbD1 with t := 1020 } sMore]

/-- A segment of two octets from `seq`, sent after the peer's ACKs. -/
def again (seq : UInt32) : Tx := mkTx 1040 seq 5001 fAck (data := [0, 0])

/-- The octets of `again seq`. -/
theorem again_octets {seq y : UInt32}
    (carried : inRange32 (again seq).seg.firstDataSeq (again seq).seg.data.length y = true) :
    y = seq ∨ y = seq + 1 := by
  obtain ⟨k, below, rfl⟩ := PrivateHelpers.inRange32_some carried
  have below : k < 2 := below
  have first : (again seq).seg.firstDataSeq = seq := rfl
  rw [first]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact .inl (by simp)
  · exact .inr rfl

/-- A segment that carries the octet `y` of the run `run` the sender holds is refused. -/
theorem refused {places : Nat} {log : List (Entry Unit)} {x : Tx} (run : SackBlock) (y : UInt32)
    (held : run ∈ sackedRuns places agreed log)
    (carried : inRange32 x.seg.firstDataSeq x.seg.data.length y = true)
    (inside : (le32 run.left y && lt32 y run.right) = true) : ¬ SackedSkipAtSend places agreed log x :=
  fun skip => absurd (skip run held y carried) (by rw [inside]; decide)

/-! ## The run of the test: the peer acknowledges four octets and reports the last two -/

/-- ACK 1005 with the block 1007 to 1009. -/
def reported : List (Entry Unit) :=
  resent ++ [.received (mkRx 1030 5001 1005 fAck 5001 (opts := [.sack [⟨1007, 1009⟩]])) rMore]

theorem reported_runs : sackedRuns 1 agreed reported = [⟨1007, 1009⟩] := by decide +kernel

/-- The right log: the two octets not reported go again. -/
theorem unreported_allowed : SackedSkipAtSend 1 agreed reported (again 1005) := by
  intro run held y carried
  rw [reported_runs, List.mem_singleton] at held
  subst held
  rcases again_octets carried with rfl | rfl <;> decide +kernel

/-- The wrong log, the one the test saw: the two reported octets go again. -/
theorem reported_refused : ¬ SackedSkipAtSend 1 agreed reported (again 1007) :=
  refused ⟨1007, 1009⟩ 1007 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Two blocks apart and one place: only the block without a place is excused -/

/-- A duplicate ACK with the blocks 1003 to 1005 and 1007 to 1009, in this order. -/
def twoBlocks : List (Entry Unit) :=
  resent ++ [.received (mkRx 1030 5001 1001 fAck 5001
    (opts := [.sack [⟨1003, 1005⟩, ⟨1007, 1009⟩]])) rMore]

theorem twoBlocks_one_place : sackedRuns 1 agreed twoBlocks = [⟨1003, 1005⟩] := by decide +kernel

/-- With one place the second block is not held, and its text may go again. -/
theorem unplaced_allowed : SackedSkipAtSend 1 agreed twoBlocks (again 1007) := by
  intro run held y carried
  rw [twoBlocks_one_place, List.mem_singleton] at held
  subst held
  rcases again_octets carried with rfl | rfl <;> decide +kernel

/-- The first block is held, and its text may not. -/
theorem placed_refused : ¬ SackedSkipAtSend 1 agreed twoBlocks (again 1003) :=
  refused ⟨1003, 1005⟩ 1003 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- With two places both are held: the text of the second may not go either. -/
theorem two_places_refused : ¬ SackedSkipAtSend 2 agreed twoBlocks (again 1007) :=
  refused ⟨1007, 1009⟩ 1007 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## A block that was not held is held once a place is free -/

/-- After the two blocks the peer acknowledges up to 1005 and reports 1007 to 1009 again. The
ACK frees the one place, and its block takes it. -/
def placeFreed : List (Entry Unit) :=
  twoBlocks ++ [.received (mkRx 1031 5001 1005 fAck 5001 (opts := [.sack [⟨1007, 1009⟩]])) rMore]

theorem later_block_refused : ¬ SackedSkipAtSend 1 agreed placeFreed (again 1007) :=
  refused ⟨1007, 1009⟩ 1007 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## SND.UNA stops inside a run: that run is void, the run beside it is still held -/

/-- The peer reports 1003 to 1005 and 1007 to 1009, and then acknowledges up to 1004. -/
def stoppedInside : List (Entry Unit) :=
  resent ++
    [.received (mkRx 1030 5001 1001 fAck 5001 (opts := [.sack [⟨1003, 1005⟩, ⟨1007, 1009⟩]])) rMore,
     .received (mkRx 1031 5001 1004 fAck 5001) rMore]

theorem stoppedInside_runs : sackedRuns 2 agreed stoppedInside = [⟨1007, 1009⟩] := by decide +kernel

/-- The rest of the void run may go again. -/
theorem void_run_allowed : SackedSkipAtSend 2 agreed stoppedInside (again 1004) := by
  intro run held y carried
  rw [stoppedInside_runs, List.mem_singleton] at held
  subst held
  rcases again_octets carried with rfl | rfl <;> decide +kernel

/-- The text of the other run may not. -/
theorem run_beside_refused : ¬ SackedSkipAtSend 2 agreed stoppedInside (again 1007) :=
  refused ⟨1007, 1009⟩ 1007 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## A block that begins at or below the SND.UNA of its own ACK marks nothing -/

/-- One ACK acknowledges up to 1005 and carries the blocks 1003 to 1006 and 1007 to 1009. -/
def straddling : List (Entry Unit) :=
  resent ++ [.received (mkRx 1030 5001 1005 fAck 5001
    (opts := [.sack [⟨1003, 1006⟩, ⟨1007, 1009⟩]])) rMore]

theorem straddling_runs : sackedRuns 2 agreed straddling = [⟨1007, 1009⟩] := by decide +kernel

/-- The octets of the first block above SND.UNA may go again. -/
theorem straddling_block_allowed : SackedSkipAtSend 2 agreed straddling (again 1005) := by
  intro run held y carried
  rw [straddling_runs, List.mem_singleton] at held
  subst held
  rcases again_octets carried with rfl | rfl <;> decide +kernel

/-- The text of the second block may not. -/
theorem block_beside_refused : ¬ SackedSkipAtSend 2 agreed straddling (again 1007) :=
  refused ⟨1007, 1009⟩ 1007 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Such a block is no report for loss detection either -/

/-- Before any timeout the peer acknowledges up to 1003 with the block 1002 to 1007, and then
sends three ACKs of 1003 whose windows differ, with the blocks 1004 to 1005, 1004 to 1006 and
1004 to 1007. -/
def lateReports : List (Entry Unit) :=
  sackRoundPrefix.take 9 ++
    [.received (mkRx 1030 5001 1003 fAck 5001 (opts := [.sack [⟨1002, 1007⟩]])) rMore,
     .received (mkRx 1031 5001 1003 fAck 5001 (window := 4001) (opts := [.sack [⟨1004, 1005⟩]])) rMore,
     .received (mkRx 1032 5001 1003 fAck 5001 (window := 4002) (opts := [.sack [⟨1004, 1006⟩]])) rMore,
     .received (mkRx 1033 5001 1003 fAck 5001 (window := 4003) (opts := [.sack [⟨1004, 1007⟩]])) rMore]

/-- The first block reported nothing, so each later one reports new text: three duplicate
ACKs, and the loss of the octet at SND.UNA may be detected. -/
theorem late_reports_counted : sackDupAcks agreed lateReports = 3 := by decide +kernel

/-! ## A timeout clears the runs: the left edge goes again, reported or not -/

/-- After `reported` the timer expires. -/
def expiredAgain : List (Entry Unit) := reported ++ [.timerExpired 3000]

theorem after_timeout_allowed : SackedSkipAtSend 1 agreed expiredAgain (again 1007) := by
  intro run held
  rw [show sackedRuns 1 agreed expiredAgain = [] by decide +kernel] at held
  cases held

#print axioms unreported_allowed
#print axioms reported_refused
#print axioms unplaced_allowed
#print axioms placed_refused
#print axioms two_places_refused
#print axioms later_block_refused
#print axioms void_run_allowed
#print axioms run_beside_refused
#print axioms straddling_block_allowed
#print axioms block_beside_refused
#print axioms after_timeout_allowed

end TcpProtoSpec.SackedSkipWitnesses
