import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Late.PrefixFront
import TcpProtoSpec.Progress

/-! # When the peer's SYN again refuses ECN

`ecnRefused` reads the peer's SYNs and the copies of its opening SYN (RFC 3168 sections 6.1.1
and 6.1.1.1). The lemmas here say what one more event does to it, and so to `ecnMayMark` and
`ecnRequired`: only a segment received can refuse ECN, and a refusal stays. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerEcnRefused

variable {p : List Event} {x : Rx}

/-- This arrival is the opening SYN again, without ECN: from it on ECN is refused. -/
def refusesEcn (p : List Event) (x : Rx) : Bool := x.seg.isNonEcnSetup && repeatsOpeningSyn p x

/-! ## Segments that refuse nothing -/

theorem refusesEcn_of_other (other : repeatsOpeningSyn p x = false) : refusesEcn p x = false := by
  simp [refusesEcn, other]

theorem refusesEcn_of_no_retry {a : Agreed} (noRetry : passiveSynRetry a p x = false) :
    refusesEcn p x = false :=
  refusesEcn_of_other ((passiveSynRetry_eq a p x).symm.trans noRetry)

theorem refusesEcn_of_no_syn (noSyn : x.seg.header.flags.syn = false) : refusesEcn p x = false :=
  refusesEcn_of_other (by simp [repeatsOpeningSyn, noSyn])

theorem refusesEcn_of_rst (rst : x.seg.header.flags.rst = true) : refusesEcn p x = false :=
  refusesEcn_of_other (by simp [repeatsOpeningSyn, rst])

theorem refusesEcn_of_ack (ack : x.seg.header.flags.ack = true) : refusesEcn p x = false :=
  refusesEcn_of_other (by simp [repeatsOpeningSyn, ack])

theorem repeatsOpeningSyn_of_synchronized {a : Agreed} (synced : phase a p = .synchronized) :
    repeatsOpeningSyn p x = false :=
  (passiveSynRetry_eq a p x).symm.trans
    (TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized a p x synced)

theorem refusesEcn_of_no_peerSyn (unheard : peerSyn p = none) : refusesEcn p x = false :=
  refusesEcn_of_other (by simp [repeatsOpeningSyn, unheard])

/-! ## One more event -/

/-- An event that is no receipt refuses nothing. -/
theorem ecnRefused_snoc {e : Event} (peers : peerSyns (p ++ [e]) = peerSyns p)
    (noReceipt : e.rx? = none) : ecnRefused (p ++ [e]) = ecnRefused p := by
  unfold ecnRefused
  rw [peers, Progress.withPrefix_append, List.any_append]
  cases e with
  | received => cases noReceipt
  | _ => simp

/-- A receipt that adds no SYN of the peer refuses ECN when it is the opening SYN again
without ECN. -/
theorem ecnRefused_snoc_received (peers : peerSyns (p ++ [.received x]) = peerSyns p) :
    ecnRefused (p ++ [.received x]) =
      (ecnRefused p || refusesEcn p x) := by
  unfold ecnRefused refusesEcn
  rw [peers, Progress.withPrefix_append, List.any_append]
  simp [Bool.or_assoc]

/-- A receipt that adds no SYN of the peer and refuses nothing. -/
theorem ecnRefused_snoc_kept (peers : peerSyns (p ++ [.received x]) = peerSyns p)
    (heard : refusesEcn p x = false) :
    ecnRefused (p ++ [.received x]) = ecnRefused p := by
  rw [ecnRefused_snoc_received peers, heard, Bool.or_false]

/-- One more SYN of the peer refuses ECN when it is no ECN-setup one. -/
theorem ecnRefused_snoc_peerSyn (peers : peerSyns (p ++ [.received x]) = peerSyns p ++ [x.seg])
    (heard : refusesEcn p x = false) :
    ecnRefused (p ++ [.received x]) = (ecnRefused p || x.seg.isNonEcnSetup) := by
  unfold refusesEcn at heard
  unfold ecnRefused
  rw [peers, Progress.withPrefix_append, List.any_append, List.any_append]
  simp [heard, Bool.or_right_comm]

/-- The peer's first SYN: before it nothing was refused. -/
theorem ecnRefused_snoc_first (unheard : peerSyn p = none) :
    ecnRefused (p ++ [.received x]) = (peerSyns (p ++ [.received x])).any (·.isNonEcnSetup) := by
  have before : ∀ {pe : List Event × Event}, pe ∈ withPrefix (p ++ [.received x]) →
      peerSyn pe.1 = none := by
    intro pe inLog
    rw [Progress.withPrefix_append, List.mem_append, List.mem_singleton] at inLog
    rcases inLog with earlier | rfl
    · obtain ⟨rest, split⟩ := (List.prefix_append _ _).trans (TcpLayerLate.withPrefix_front earlier)
      rw [← split, peerSyn, rxs, List.filterMap_append, List.find?_append, Option.or_eq_none_iff]
        at unheard
      exact unheard.1
    · exact unheard
  unfold ecnRefused
  rw [Bool.or_eq_left_iff_imp]
  intro refused
  obtain ⟨pe, inLog, refuses⟩ := List.any_eq_true.mp refused
  split at refuses
  · exact absurd refuses (Bool.eq_false_iff.mp (refusesEcn_of_no_peerSyn (before inLog)))
  · cases refuses

/-- The peer's first SYN is an ECN-setup one: nothing is refused. -/
theorem ecnRefused_first_setup (unheard : peerSyn p = none)
    (single : ∀ s ∈ peerSyns (p ++ [.received x]), s = x.seg)
    (setup : (peerSyns (p ++ [.received x])).any (·.isEcnSetupSyn) = true) :
    ecnRefused (p ++ [.received x]) = false := by
  obtain ⟨s, inPeers, isSetup⟩ := List.any_eq_true.mp setup
  rw [single s inPeers] at isSetup
  rw [ecnRefused_snoc_first unheard, List.any_eq_false]
  intro t member
  rw [single t member]
  simp [Segment.isNonEcnSetup, Segment.isEcnSetup, isSetup]

/-! ## What the marking rules keep -/

theorem peerSyns_of_not_refused (kept : ecnRefused p = false) :
    (peerSyns p).any (·.isNonEcnSetup) = false :=
  (Bool.or_eq_false_iff.mp kept).1

/-- An event that is no receipt keeps `ecnMayMark` with the SYNs both sides sent. -/
theorem ecnMayMark_snoc {e : Event} (sent : txs (p ++ [e]) = txs p)
    (peers : peerSyns (p ++ [e]) = peerSyns p) (noReceipt : e.rx? = none) :
    ecnMayMark (p ++ [e]) = ecnMayMark p := by
  unfold ecnMayMark
  rw [sent, peers, ecnRefused_snoc peers noReceipt]

theorem ecnRequired_snoc {e : Event} (sent : txs (p ++ [e]) = txs p)
    (peers : peerSyns (p ++ [e]) = peerSyns p) (noReceipt : e.rx? = none) :
    ecnRequired (p ++ [e]) = ecnRequired p := by
  unfold ecnRequired
  rw [sent, ecnRefused_snoc peers noReceipt]

/-- An event that sends, receives and closes nothing keeps what was refused and both rules. -/
theorem ecnRefused_quiet {e : Event} (quiet : Progress.Quiet e) :
    ecnRefused (p ++ [e]) = ecnRefused p :=
  ecnRefused_snoc (Progress.peerSyns_quiet quiet p) quiet.2

theorem ecnMayMark_quiet {e : Event} (quiet : Progress.Quiet e) :
    ecnMayMark (p ++ [e]) = ecnMayMark p :=
  ecnMayMark_snoc (Progress.txs_quiet quiet p) (Progress.peerSyns_quiet quiet p) quiet.2

theorem ecnRefused_append {es : List Event} (quiet : ∀ e ∈ es, Progress.Quiet e) :
    ecnRefused (p ++ es) = ecnRefused p := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton es e ih =>
    rw [← List.append_assoc, ecnRefused_quiet (quiet e (by simp)),
      ih fun e' member => quiet e' (List.mem_append_left _ member)]

theorem ecnRequired_quiet {e : Event} (quiet : Progress.Quiet e) :
    ecnRequired (p ++ [e]) = ecnRequired p :=
  ecnRequired_snoc (Progress.txs_quiet quiet p) (Progress.peerSyns_quiet quiet p) quiet.2

private theorem txs_snoc_received : txs (p ++ [.received x]) = txs p := by
  simp [txs, Event.tx?]

/-- A receipt that refuses nothing keeps `ecnMayMark`. -/
theorem ecnMayMark_snoc_kept (peers : peerSyns (p ++ [.received x]) = peerSyns p)
    (heard : refusesEcn p x = false) :
    ecnMayMark (p ++ [.received x]) = ecnMayMark p := by
  unfold ecnMayMark
  rw [txs_snoc_received, peers, ecnRefused_snoc_kept peers heard]

theorem ecnRequired_snoc_kept (peers : peerSyns (p ++ [.received x]) = peerSyns p)
    (heard : refusesEcn p x = false) :
    ecnRequired (p ++ [.received x]) = ecnRequired p := by
  unfold ecnRequired
  rw [txs_snoc_received, ecnRefused_snoc_kept peers heard]

/-- No receipt makes marking allowed when it adds no SYN of the peer. -/
theorem ecnMayMark_of_snoc (peers : peerSyns (p ++ [.received x]) = peerSyns p)
    (may : ecnMayMark (p ++ [.received x]) = true) : ecnMayMark p = true := by
  unfold ecnMayMark at may ⊢
  rw [txs_snoc_received, peers, ecnRefused_snoc_received peers] at may
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at may ⊢
  exact ⟨may.1, may.2.1⟩

/-- No receipt makes ECN required when it adds no SYN of the peer. -/
theorem ecnRequired_of_snoc (peers : peerSyns (p ++ [.received x]) = peerSyns p)
    (must : ecnRequired (p ++ [.received x]) = true) : ecnRequired p = true := by
  unfold ecnRequired at must ⊢
  rw [txs_snoc_received, ecnRefused_snoc_received peers] at must
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at must ⊢
  exact ⟨must.1, must.2.1⟩

/-- ECN is required after the peer's one SYN only when that SYN and one of ours are ECN-setup. -/
theorem setup_of_required (peers : peerSyns (p ++ [.received x]) = [x.seg])
    (syn : x.seg.isSyn = true) (must : ecnRequired (p ++ [.received x]) = true) :
    (∃ t ∈ txs p, t.seg.isEcnSetup = true) ∧ x.seg.isEcnSetup = true := by
  simp only [ecnRequired, txs_snoc_received, Bool.and_eq_true, Bool.not_eq_true'] at must
  have kept := peerSyns_of_not_refused must.2
  simp only [peers, List.any_cons, List.any_nil, Bool.or_false, Segment.isNonEcnSetup, syn,
    Bool.true_and, Bool.not_eq_false'] at kept
  exact ⟨List.any_eq_true.mp must.1, kept⟩

/-- Once ECN is refused, no segment may be marked and no ECN is required. -/
theorem ecnMayMark_of_refused (refused : ecnRefused p = true) : ecnMayMark p = false := by
  simp [ecnMayMark, refused]

theorem ecnRequired_of_refused (refused : ecnRefused p = true) : ecnRequired p = false := by
  simp [ecnRequired, refused]

end TcpLayerEcnRefused
