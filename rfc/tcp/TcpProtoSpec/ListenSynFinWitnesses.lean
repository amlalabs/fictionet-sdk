import TcpProtoSpec

/-! # Witnesses for `ListenOk` under `dropSynFin`

Shows that:
- with the default canonical profile (`dropSynFin = false`), `ListenOk` keeps
  its opening rule verbatim for `<SYN,FIN>`, and an MSS option of 0 counts
  as `minSendMss` and leaves room, so it opens rather than permitting the
  zero-effective-MSS reset;
- with `dropSynFin = true`, a `<SYN,FIN>` without `RST` or `ACK` is silently
  ignored and excluded from both opening and the zero-effective-MSS reset path,
  while earlier `RST` and `ACK` checks and plain `<SYN>` handling stay intact. -/

namespace TcpProtoSpec.ListenSynFinWitnesses

open TcpProtoSpec

private def lp : UInt16 := 80
private def rp : UInt16 := 10000

private def fFin : Nat := 0x01
private def fSyn : Nat := 0x02
private def fRst : Nat := 0x04
private def fAck : Nat := 0x10

private def mkSeg (sp dp : UInt16) (seq ack : UInt32) (flags : Nat)
    (opts : List TcpOption := []) : Segment :=
  { header :=
      { srcPort := sp, dstPort := dp, seq := seq, ack := ack,
        dataOffset := 5, reserved := 0, flags := Flags.ofNat flags,
        window := 65535, checksum := 0, urgent := 0 },
    options := opts, data := [] }

private def listenSyn (m : UInt16) : Arrival :=
  { segment := mkSeg rp lp 5000 0 fSyn (opts := [.mss m]) }

private def listenRst : Segment := mkSeg lp rp 0 5001 (fRst + fAck)

private def listenSynFin (m : Option UInt16 := none) : Arrival :=
  { segment := mkSeg rp lp 5000 0 (fSyn + fFin)
      (opts := match m with | some v => [.mss v] | none => []) }

private def listenSynFinRst : Segment := mkSeg lp rp 0 5002 (fRst + fAck)

private def listenSynFinRstIn : Arrival :=
  { segment := mkSeg rp lp 5000 0 (fSyn + fFin + fRst) }

private def listenSynFinAckIn : Arrival :=
  { segment := mkSeg rp lp 5000 7000 (fSyn + fFin + fAck) }

private def listenSynFinAckRst : Segment := mkSeg lp rp 7000 0 fRst

/-- **Positive & Negative (default canonical profile, `dropSynFin = false`):**
`<SYN,FIN>` still opens a connection and is not ignored; with MSS 0, taken as
`minSendMss`, it opens too and permits no zero-effective-MSS reset. -/
theorem listen_syn_fin_canonical :
    ListenOk 1480 false (listenSynFin none) .opens ∧
    ¬ ListenOk 1480 false (listenSynFin none) .ignore ∧
    ListenOk 1480 false (listenSynFin (some 0)) .opens ∧
    ¬ ListenOk 1480 false (listenSynFin (some 0)) (.reply listenSynFinRst) := by
  exact ⟨by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel⟩

/-- **Positive & Negative (`dropSynFin = true`):** `<SYN,FIN>` without RST or
ACK must be silently ignored (neither opened nor answered with a zero-MSS
reset). -/
theorem listen_syn_fin_dropped :
    ListenOk 1480 false (listenSynFin none) .ignore true ∧
    ¬ ListenOk 1480 false (listenSynFin none) .opens true ∧
    ListenOk 1480 false (listenSynFin (some 0)) .ignore true ∧
    ¬ ListenOk 1480 false (listenSynFin (some 0)) (.reply listenSynFinRst) true := by
  exact ⟨by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel⟩

/-- **Positive & Negative (`dropSynFin = true`):** earlier RST and ACK checks
still run before the SYN+FIN check, and plain `<SYN>` opening stays intact,
with MSS 0 (taken as `minSendMss`) as with MSS 536: no zero-MSS reset. -/
theorem listen_syn_fin_other_branches_preserved :
    ListenOk 1480 false listenSynFinRstIn .ignore true ∧
    ListenOk 1480 false listenSynFinAckIn (.reply listenSynFinAckRst) true ∧
    ¬ ListenOk 1480 false listenSynFinAckIn .ignore true ∧
    ListenOk 1480 false (listenSyn 536) .opens true ∧
    ListenOk 1480 false (listenSyn 0) .opens true ∧
    ¬ ListenOk 1480 false (listenSyn 0) (.reply listenRst) true := by
  exact ⟨by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel,
    by simp only [ListenOk]; decide +kernel⟩

end TcpProtoSpec.ListenSynFinWitnesses
