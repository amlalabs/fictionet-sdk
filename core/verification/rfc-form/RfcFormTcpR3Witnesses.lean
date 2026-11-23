import RfcFormTcpHost

/-! # Round-3 TCP `rfc-form` Positive & Negative Witnesses (`R3-C9`, `R3-m5`)

Self-contained positive and negative witnesses exercising the Round-3
whole-host and cross-incarnation TCP specification obligations in
`RfcFormTcp` and `RfcFormTcpHost`:

1. `R3-C9` (`HostForm.HostRules` 4-tuple uniqueness across distinct live
   connection records):
   - Positive: two distinct live records (`nm = 1`, `nm = 2`) owning different
     4-tuples (`p1 ≠ p2`) satisfy full `HostForm.HostRules`, including
     `.openActive` on `nm = 2` for `p2` while `nm = 1` holds `p1`.
   - Negative (1): two distinct live records (`nm = 1 ≠ nm = 2`) holding the
     same 4-tuple `p1` simultaneously violate `HostForm.HostRules`.
   - Negative (2): record `nm = 2` issuing `.openActive` for `p1` while
     `nm = 1` already holds a live TCB for `p1` violates `HostForm.HostRules`.

2. `R3-m5` (cross-incarnation / host-level timestamp monotonicity and
   `Arriving.s.ip.localAddress` / `SegmentIn.ip.localAddress` consistency):
   - Positive: non-decreasing timestamps across host events with matching
     `a.s.ip.localAddress = a.destination` (`.closed`) and
     `s.ip.localAddress = dst` (`.discarded`) satisfy `HostForm.EvOk` and
     full `HostForm.HostRules`.
   - Negative (1): decreasing timestamps across incarnations (`t = 100` then
     `t = 50`) violate `TcpProtoSpec.Reads` and `HostForm.HostRules`.
   - Negative (2): `.closed` and `.discarded` host events with
     `s.ip.localAddress ≠ dst` violate `HostForm.EvOk`.
-/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## Concrete test fixtures -/

private def addr1 : AddressesRoutes.Address := .v4 0x0a000001#32
private def addr2 : AddressesRoutes.Address := .v4 0x0a000002#32

private theorem addr1_ne_addr2 : addr1 ≠ addr2 := by decide

private def p1 : Pair AddressesRoutes.Address :=
  ⟨⟨addr1, 1000⟩, ⟨addr2, 80⟩⟩

private def p2 : Pair AddressesRoutes.Address :=
  ⟨⟨addr1, 1001⟩, ⟨addr2, 80⟩⟩

private theorem p1_ne_p2 : p1 ≠ p2 := by decide

private def net12 : Network := .ipv4 0x0a000001#32 0x0a000002#32

private def agreed0 : Agreed :=
  { sendMss := 536, rcvShift := 0, sndShift := 0, tsOk := false, pawsEnabled := true }

private def synFlags : Flags :=
  { cwr := false, ece := false, urg := false, ack := false
    psh := false, rst := false, syn := true, fin := false }

private def sendLocal0 : SendLocal :=
  { rcvWnd := 4096, mmsS := 536, ipOptionSize := 0, sndUp := none, held := fun _ => false }

private def sendMore1 : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none
    rcvBuff := 4096, rcvUser := 0, localAddress := addr1 }

private def mkSynSeg (srcPort dstPort : UInt16) : Segment :=
  { header :=
      { srcPort := srcPort
        dstPort := dstPort
        seq := 1000
        ack := 0
        dataOffset := 5
        reserved := 0
        flags := synFlags
        window := 4096
        checksum := 0
        urgent := 0 }
    options := []
    data := [] }

private def mkSynTx (t : Nat) (srcPort dstPort : UInt16) : Tx :=
  { t := t
    bytes := []
    seg := mkSynSeg srcPort dstPort
    ect := false
    dontFragment := true
    pathProbeLimit := none
    loc := sendLocal0 }

private def evSyn (p : Pair AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨some p, none, .entry (.sent (mkSynTx t p.localSocket.port p.remoteSocket.port) sendMore1)⟩

private def evOpenActive (p : Pair AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨some p, some (.active p.localSocket.port p.remoteSocket),
    .entry (.user t (.openActive (some p.localSocket.address) false none))⟩

private theorem ended_nil_ev :
    ended (proj (entries ([] : List (Ev Unit)))) = false := rfl

private theorem phase_nil_ev :
    phase agreed0 (proj (entries ([] : List (Ev Unit)))) = .start := rfl

private theorem ended_open (p : Pair AddressesRoutes.Address) (t : Nat) :
    ended (proj (entries [(evOpenActive p t).ev])) = false := rfl

private theorem phase_open (p : Pair AddressesRoutes.Address) (t : Nat) :
    phase agreed0 (proj (entries [(evOpenActive p t).ev])) = .start := rfl

private theorem ended_syn (p : Pair AddressesRoutes.Address) (t : Nat) :
    ended (proj (entries [(evSyn p t).ev])) = false := rfl

private theorem phase_syn (p : Pair AddressesRoutes.Address) (t : Nat) :
    phase agreed0 (proj (entries [(evSyn p t).ev])) = .synSent := rfl

private theorem ended_open_syn (p : Pair AddressesRoutes.Address) (t1 t2 : Nat) :
    ended (proj (entries [(evOpenActive p t1).ev, (evSyn p t2).ev])) = false := rfl

private theorem phase_open_syn (p : Pair AddressesRoutes.Address) (t1 t2 : Nat) :
    phase agreed0 (proj (entries [(evOpenActive p t1).ev, (evSyn p t2).ev])) = .synSent := rfl

/-! ## R3-C9: 4-tuple uniqueness across distinct live connection records -/

/-- Positive witness log for `R3-C9`: record `1` sends a SYN for `p1` (creating a live
TCB for `p1`), then record `2` issues `.openActive` for `p2 ≠ p1` and sends a SYN for
`p2` (creating a second live TCB for `p2`). -/
private def r3c9PosLog : List (HostEv Unit) :=
  [ .conn 1 (evSyn p1 10)
  , .conn 2 (evOpenActive p2 20)
  , .conn 2 (evSyn p2 30) ]

private def r3c9PosCs : Nat → List (Inc Unit)
  | 1 => [⟨⟨.fresh, agreed0, [], [(evSyn p1 10).ev]⟩, p1⟩]
  | 2 => [⟨⟨.fresh, agreed0, [], [(evOpenActive p2 20).ev, (evSyn p2 30).ev]⟩, p2⟩]
  | _ => []

private theorem r3c9Pos_recordAt_1_after_1 :
    (recordAt r3c9PosCs (r3c9PosLog.take 1) 1).tcbs = [p1] := by
  simp [recordAt, stateOf, current, subLog, r3c9PosLog, r3c9PosCs, ended_syn, phase_syn]

private theorem r3c9Pos_recordAt_1_after_3 :
    (recordAt r3c9PosCs r3c9PosLog 1).tcbs = [p1] := by
  simp [recordAt, stateOf, current, subLog, r3c9PosLog, r3c9PosCs, ended_syn, phase_syn]

private theorem r3c9Pos_recordAt_2_after_3 :
    (recordAt r3c9PosCs r3c9PosLog 2).tcbs = [p2] := by
  simp [recordAt, stateOf, current, subLog, r3c9PosLog, r3c9PosCs,
    ended_open_syn, phase_open_syn]

/-- `R3-C9` positive witness: two distinct live records (`nm = 1` and `nm = 2`) owning
different 4-tuples (`p1 ≠ p2`) satisfy `HostForm.HostRules` in full, including
`.openActive` on `nm = 2` for `p2` while `nm = 1` already holds `p1`. -/
theorem r3c9_pos_distinct_four_tuples_hostRules :
    HostRules r3c9PosLog r3c9PosCs ∧
    p1 ∈ (recordAt r3c9PosCs (r3c9PosLog.take 1) 1).tcbs ∧
    p1 ∈ (recordAt r3c9PosCs r3c9PosLog 1).tcbs ∧
    p2 ∈ (recordAt r3c9PosCs r3c9PosLog 2).tcbs ∧
    p1 ≠ p2 := by
  refine ⟨⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?times⟩, ?live1, ?live1End, ?live2End, p1_ne_p2⟩
  · intro i e hi
    match i with
    | 0 => simp [r3c9PosLog] at hi; subst hi; trivial
    | 1 => simp [r3c9PosLog] at hi; subst hi; trivial
    | 2 => simp [r3c9PosLog] at hi; subst hi; trivial
    | i + 3 => simp [r3c9PosLog] at hi
  · intro i nm x hi hpass
    match i with
    | 0 =>
      simp [r3c9PosLog] at hi
      rcases hi with ⟨-, rfl⟩
      rcases hpass with ⟨_, _, h⟩
      simp [evSyn] at h
    | 1 =>
      simp [r3c9PosLog] at hi
      rcases hi with ⟨-, rfl⟩
      rcases hpass with ⟨_, _, h⟩
      simp [evOpenActive] at h
    | 2 =>
      simp [r3c9PosLog] at hi
      rcases hi with ⟨-, rfl⟩
      rcases hpass with ⟨_, _, h⟩
      simp [evSyn] at h
    | i + 3 => simp [r3c9PosLog] at hi
  · intro i t l la hi
    match i with
    | 0 | 1 | 2 | i + 3 => simp [r3c9PosLog] at hi
  · intro i nm₁ nm₂ p hne h1 h2
    have hrec : ∀ nm, (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs ≠ [] →
        (nm = 1 ∧ (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs = [p1]) ∨
        (nm = 2 ∧ (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs = [p2]) := by
      intro nm hnonempty
      cases nm with
      | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hnonempty
      | succ n =>
        cases n with
        | zero =>
          left
          refine ⟨rfl, ?_⟩
          cases i with
          | zero =>
            simp [recordAt, stateOf, current, subLog, awaitsAt, r3c9PosLog, r3c9PosCs,
              ended_nil_ev, phase_nil_ev] at hnonempty
          | succ i =>
            simp [recordAt, stateOf, current, subLog, r3c9PosLog, r3c9PosCs, ended_syn, phase_syn]
        | succ m =>
          cases m with
          | zero =>
            right
            refine ⟨rfl, ?_⟩
            match i with
            | 0 =>
              simp [recordAt, stateOf, current, subLog, awaitsAt, r3c9PosLog, r3c9PosCs,
                ended_nil_ev, phase_nil_ev] at hnonempty
            | 1 =>
              simp [recordAt, stateOf, current, subLog, awaitsAt, r3c9PosLog, r3c9PosCs,
                ended_nil_ev, phase_nil_ev] at hnonempty
            | 2 =>
              have haw : awaitsAt 2 [HostEv.conn 1 (evSyn p1 10), HostEv.conn 2 (evOpenActive p2 20)] = none := rfl
              simp [recordAt, stateOf, current, subLog, r3c9PosLog, r3c9PosCs,
                ended_open, phase_open, haw] at hnonempty
            | i + 3 =>
              simp [recordAt, stateOf, current, subLog, r3c9PosLog, r3c9PosCs,
                ended_open_syn, phase_open_syn]
          | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hnonempty
    have hne1 : (recordAt r3c9PosCs (r3c9PosLog.take i) nm₁).tcbs ≠ [] :=
      List.ne_nil_of_mem h1
    have hne2 : (recordAt r3c9PosCs (r3c9PosLog.take i) nm₂).tcbs ≠ [] :=
      List.ne_nil_of_mem h2
    rcases hrec nm₁ hne1 with ⟨rfl, ht1⟩ | ⟨rfl, ht1⟩ <;>
    rcases hrec nm₂ hne2 with ⟨rfl, ht2⟩ | ⟨rfl, ht2⟩
    · exact hne rfl
    · rw [ht1, List.mem_singleton] at h1
      rw [ht2, List.mem_singleton] at h2
      exact p1_ne_p2 (h1.symm.trans h2)
    · rw [ht1, List.mem_singleton] at h1
      rw [ht2, List.mem_singleton] at h2
      exact p1_ne_p2 (h2.symm.trans h1)
    · exact hne rfl
  · intro i nm x t l b r p hi hev hpair nm' hne' hmem
    match i with
    | 0 =>
      simp [r3c9PosLog] at hi
      rcases hi with ⟨-, rfl⟩
      simp [evSyn] at hev
    | 1 =>
      simp [r3c9PosLog] at hi
      rcases hi with ⟨rfl, rfl⟩
      simp [evOpenActive] at hpair
      subst hpair
      cases nm' with
      | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
      | succ n =>
        cases n with
        | zero =>
          rw [r3c9Pos_recordAt_1_after_1, List.mem_singleton] at hmem
          exact p1_ne_p2 hmem.symm
        | succ m =>
          cases m with
          | zero => exact hne' rfl
          | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
    | 2 =>
      simp [r3c9PosLog] at hi
      rcases hi with ⟨-, rfl⟩
      simp [evSyn] at hev
    | i + 3 => simp [r3c9PosLog] at hi
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
    · intro b hb ta tb hta htb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;>
      · simp [HostEv.time, Ev.time, Entry.time, evSyn, evOpenActive, mkSynTx] at hta htb
        omega
    · intro b hb ta tb hta htb
      simp only [List.mem_singleton] at hb
      subst hb
      simp [HostEv.time, Ev.time, Entry.time, evSyn, evOpenActive, mkSynTx] at hta htb
      omega
    · intro b hb
      cases hb
  · rw [r3c9Pos_recordAt_1_after_1]
    exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_1_after_3]
    exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_2_after_3]
    exact List.mem_singleton.mpr rfl

/-- Negative witness (1) for `R3-C9`: two distinct live records (`nm = 1` and `nm = 2`)
holding the identical 4-tuple `p1` simultaneously. -/
private def r3c9NegDupLog : List (HostEv Unit) :=
  [ .conn 1 (evSyn p1 10)
  , .conn 2 (evSyn p1 20) ]

private def r3c9NegDupCs : Nat → List (Inc Unit)
  | 1 => [⟨⟨.fresh, agreed0, [], [(evSyn p1 10).ev]⟩, p1⟩]
  | 2 => [⟨⟨.fresh, agreed0, [], [(evSyn p1 20).ev]⟩, p1⟩]
  | _ => []

/-- Both distinct records hold the identical live TCB `p1` after `r3c9NegDupLog`. -/
theorem r3c9_neg_dup_both_live :
    p1 ∈ (recordAt r3c9NegDupCs (r3c9NegDupLog.take 2) 1).tcbs ∧
    p1 ∈ (recordAt r3c9NegDupCs (r3c9NegDupLog.take 2) 2).tcbs := by
  constructor <;>
    simp [recordAt, stateOf, current, subLog, r3c9NegDupLog, r3c9NegDupCs, ended_syn, phase_syn]

/-- `R3-C9` negative witness (1): two distinct live records (`1 ≠ 2`) simultaneously
holding the identical 4-tuple `p1` violate `HostForm.HostRules`. -/
theorem r3c9_neg_duplicate_four_tuple_violates_hostRules :
    ¬ HostRules r3c9NegDupLog r3c9NegDupCs := by
  intro h
  have huniq := h.2.2.1 2 1 2 p1 (by decide) r3c9_neg_dup_both_live.1
  exact huniq r3c9_neg_dup_both_live.2

/-- Negative witness (2) for `R3-C9`: record `2` issues `.openActive` for `p1` while
record `1` already holds a live TCB for `p1`. -/
private def r3c9NegOpenLog : List (HostEv Unit) :=
  [ .conn 1 (evSyn p1 10)
  , .conn 2 (evOpenActive p1 20) ]

private def r3c9NegOpenCs : Nat → List (Inc Unit)
  | 1 => [⟨⟨.fresh, agreed0, [], [(evSyn p1 10).ev]⟩, p1⟩]
  | 2 => [⟨⟨.fresh, agreed0, [], [(evOpenActive p1 20).ev]⟩, p1⟩]
  | _ => []

/-- Record `1` holds a live TCB for `p1` right before record `2`'s `.openActive` at index `1`. -/
theorem r3c9_neg_open_record1_live :
    p1 ∈ (recordAt r3c9NegOpenCs (r3c9NegOpenLog.take 1) 1).tcbs := by
  simp [recordAt, stateOf, current, subLog, r3c9NegOpenLog, r3c9NegOpenCs, ended_syn, phase_syn]

/-- `R3-C9` negative witness (2): record `2` issuing `.openActive` for 4-tuple `p1` while
record `1` already holds a live TCB for `p1` violates `HostForm.HostRules`. -/
theorem r3c9_neg_openActive_collision_violates_hostRules :
    ¬ HostRules r3c9NegOpenLog r3c9NegOpenCs := by
  intro h
  have hno := h.2.2.2.1 1 2 (evOpenActive p1 20) 20 (some addr1) false none p1
    rfl rfl rfl 1 (by decide)
  exact hno r3c9_neg_open_record1_live

/-! ## R3-m5: Cross-incarnation / host-level timestamp monotonicity & `localAddress` consistency -/

/-- A 20-byte fixed-header TCP RST segment (srcPort = 80, dstPort = 1000, DO = 5, RST = 1)
with checksum zeroed, used to compute the valid IPv4 TCP checksum over `net12`. -/
private def rstBytesZero : Bytes :=
  [ 0x00, 0x50, 0x03, 0xe8
  , 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00
  , 0x50, 0x04, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00 ]

private def rstChecksum : Nat :=
  computedChecksum net12 rstBytesZero

private def rstBytes : Bytes :=
  [ 0x00, 0x50, 0x03, 0xe8
  , 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00
  , 0x50, 0x04, 0x00, 0x00
  , UInt8.ofNat (rstChecksum / 256), UInt8.ofNat (rstChecksum % 256)
  , 0x00, 0x00 ]

private def rstSeg : Segment :=
  { header := parseHeader rstBytes, options := [], data := [] }

private def mkRstArriving (reportedLocal : AddressesRoutes.Address) : Arriving :=
  { source := addr2
    destination := addr1
    s := { bytes := rstBytes
           facts := { segment := (), broadcastDestination := false, sourceValid := true
                      more := false, ce := false, returnRoute := none }
           ip := { localAddress := reportedLocal, ipOptions := [] } }
    seg := rstSeg }

private def mkDiscardSegIn (reportedLocal : AddressesRoutes.Address) : SegmentIn :=
  { bytes := []
    facts := { segment := (), broadcastDestination := false, sourceValid := true
               more := false, ce := false, returnRoute := none }
    ip := { localAddress := reportedLocal, ipOptions := [] } }

private theorem rstBytes_received :
    Received net12 rstBytes (.accept rstSeg) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, by decide, ?_⟩
  have hopt : optionArea rstBytes = [] := by decide
  rw [hopt]
  exact OptionsTolerated.nil

private theorem rstArriving_accepted (reportedLocal : AddressesRoutes.Address) :
    (mkRstArriving reportedLocal).Accepted :=
  ⟨net12, rfl, rstBytes_received⟩

/-- `R3-m5` positive witness (`.closed` event): `a.s.ip.localAddress = a.destination`
satisfies `HostForm.EvOk`. -/
theorem r3m5_pos_closed_localAddress_evOk :
    EvOk (fun _ => ([] : List (Inc Unit))) []
      (.closed 10 (mkRstArriving addr1) none) := by
  refine ⟨rfl, rstArriving_accepted addr1, trivial, ?_⟩
  refine ⟨by simp [held, names], by simp [held, names], ?_⟩
  have hrst : (mkRstArriving addr1).arrival.segment.header.flags.rst = true := by decide
  simp [ClosedOk, hrst]

/-- `R3-m5` positive witness (`.discarded` event): `s.ip.localAddress = dst`
satisfies `HostForm.EvOk`. -/
theorem r3m5_pos_discarded_localAddress_evOk :
    EvOk (fun _ => ([] : List (Inc Unit))) []
      (.discarded 20 addr2 addr1 (mkDiscardSegIn addr1) .tooShort) := by
  refine ⟨rfl, net12, rfl, ?_⟩
  change ([] : Bytes).length < fixedHeaderLen
  decide

private def r3m5PosLog : List (HostEv Unit) :=
  [ .closed 10 (mkRstArriving addr1) none
  , .discarded 20 addr2 addr1 (mkDiscardSegIn addr1) .tooShort ]

/-- `R3-m5` positive witness (whole host): non-decreasing timestamps (`10 ≤ 20`) across
host events together with matching `localAddress = destination` / `dst` satisfy full
`HostForm.HostRules`. -/
theorem r3m5_pos_hostRules_monotonic_and_localAddress :
    HostRules r3m5PosLog (fun _ => []) := by
  refine ⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?times⟩
  · intro i e hi
    match i with
    | 0 =>
      simp [r3m5PosLog] at hi
      subst hi
      exact r3m5_pos_closed_localAddress_evOk
    | 1 =>
      simp [r3m5PosLog] at hi
      subst hi
      exact r3m5_pos_discarded_localAddress_evOk
    | i + 2 => simp [r3m5PosLog] at hi
  · intro i nm x hi
    match i with
    | 0 | 1 | i + 2 => simp [r3m5PosLog] at hi
  · intro i t l la hi
    match i with
    | 0 | 1 | i + 2 => simp [r3m5PosLog] at hi
  · intro i nm₁ nm₂ p _ h1
    simp [recordAt, stateOf, current] at h1
  · intro i nm x t l b r p hi
    match i with
    | 0 | 1 | i + 2 => simp [r3m5PosLog] at hi
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)
    · intro b hb ta tb hta htb
      simp only [List.mem_singleton] at hb
      subst hb
      simp [HostEv.time] at hta htb
      omega
    · intro b hb
      cases hb

private def evAt100 : Ev Unit := .entry (.user 100 .status)
private def evAt50 : Ev Unit := .entry (.user 50 .status)

private def inc1At100 : Conn Unit := ⟨.fresh, agreed0, [], [evAt100]⟩
private def inc2At50 : Conn Unit := ⟨.fresh, agreed0, [], [evAt50]⟩

/-- `R3-m5` negative witness (1a): decreasing timestamps across incarnations (`t = 100`
then `t = 50`) violate `TcpProtoSpec.Reads` for the two-incarnation decomposition
`[inc1At100, inc2At50]` (and in fact for any `cs`). -/
theorem r3m5_neg_decreasing_timestamps_violates_reads {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) :
    ¬ Reads cfgOf secret net tolPpm cfg [evAt100, evAt50] [inc1At100, inc2At50] := by
  intro h
  have hpw := h.2.2.2.2.2.1
  rw [List.pairwise_cons] at hpw
  have hle := hpw.1 evAt50 List.mem_cons_self 100 50 rfl rfl
  omega

/-- Stronger form of `R3-m5` negative witness (1a): decreasing timestamps (`t = 100` then
`t = 50`) violate `TcpProtoSpec.Reads` for every `cs` (hence `¬ form.Allowed`). -/
theorem r3m5_neg_decreasing_timestamps_not_allowed {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) :
    ¬ (TcpProtoSpec.form Unit cfgOf secret net tolPpm cfg).Allowed [evAt100, evAt50] := by
  rintro ⟨cs, h⟩
  have hpw := h.2.2.2.2.2.1
  rw [List.pairwise_cons] at hpw
  have hle := hpw.1 evAt50 List.mem_cons_self 100 50 rfl rfl
  omega

private def r3m5NegTimeHostLog : List (HostEv Unit) :=
  [ .conn 1 ⟨some p1, none, evAt100⟩
  , .conn 1 ⟨some p1, none, evAt50⟩ ]

private def r3m5NegTimeHostCs : Nat → List (Inc Unit)
  | 1 => [⟨inc1At100, p1⟩, ⟨inc2At50, p1⟩]
  | _ => []

/-- `R3-m5` negative witness (1b): decreasing timestamps across incarnations (`t = 100`
then `t = 50`) violate `HostForm.HostRules` (both for the two-incarnation map
`r3m5NegTimeHostCs` and for any `cs`). -/
theorem r3m5_neg_decreasing_timestamps_violates_hostRules :
    ¬ HostRules r3m5NegTimeHostLog r3m5NegTimeHostCs := by
  intro h
  have hpw := h.2.2.2.2
  simp only [r3m5NegTimeHostLog, List.pairwise_cons] at hpw
  have hle := hpw.1 (.conn 1 ⟨some p1, none, evAt50⟩) List.mem_cons_self 100 50 rfl rfl
  omega

/-- Stronger form of `R3-m5` negative witness (1b): decreasing host timestamps violate
`HostForm.HostRules` for every `cs`. -/
theorem r3m5_neg_decreasing_timestamps_violates_hostRules_any
    (cs : Nat → List (Inc Unit)) :
    ¬ HostRules r3m5NegTimeHostLog cs := by
  intro h
  have hpw := h.2.2.2.2
  simp only [r3m5NegTimeHostLog, List.pairwise_cons] at hpw
  have hle := hpw.1 (.conn 1 ⟨some p1, none, evAt50⟩) List.mem_cons_self 100 50 rfl rfl
  omega

/-- `R3-m5` negative witness (2a): a `.closed` host event whose `a.s.ip.localAddress`
differs from `a.destination` (`addr2 ≠ addr1`) violates `HostForm.EvOk` (even though
the segment itself is validly accepted and `ClosedOk` holds). -/
theorem r3m5_neg_closed_localAddress_mismatch_violates_evOk
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk cs pre (.closed 10 (mkRstArriving addr2) none) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

/-- `R3-m5` negative witness (2b): a `.discarded` host event whose `s.ip.localAddress`
differs from `dst` (`addr2 ≠ addr1`) violates `HostForm.EvOk` (even though `Received`
accepts `.drop .tooShort`). -/
theorem r3m5_neg_discarded_localAddress_mismatch_violates_evOk
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk cs pre (.discarded 20 addr2 addr1 (mkDiscardSegIn addr2) .tooShort) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

#print axioms r3c9_pos_distinct_four_tuples_hostRules
#print axioms r3c9_neg_dup_both_live
#print axioms r3c9_neg_duplicate_four_tuple_violates_hostRules
#print axioms r3c9_neg_open_record1_live
#print axioms r3c9_neg_openActive_collision_violates_hostRules
#print axioms r3m5_pos_closed_localAddress_evOk
#print axioms r3m5_pos_discarded_localAddress_evOk
#print axioms r3m5_pos_hostRules_monotonic_and_localAddress
#print axioms r3m5_neg_decreasing_timestamps_violates_reads
#print axioms r3m5_neg_decreasing_timestamps_not_allowed
#print axioms r3m5_neg_decreasing_timestamps_violates_hostRules
#print axioms r3m5_neg_decreasing_timestamps_violates_hostRules_any
#print axioms r3m5_neg_closed_localAddress_mismatch_violates_evOk
#print axioms r3m5_neg_discarded_localAddress_mismatch_violates_evOk

end R3Witnesses
end TcpProtoSpec
