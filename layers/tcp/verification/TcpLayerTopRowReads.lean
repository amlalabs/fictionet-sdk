import TcpLayerTopInv
import TcpLayerTopChallengeCount
import TcpProtoSpec.Progress

/-! # Row reads carried next to `RowMatchesInc`

`RowReads row inc` holds six facts of a live row that its consumers read and
that `RowMatchesInc` does not carry:

* keep-alives off: no keep-alive is counted unanswered (`ka_off_probes`);
* TIME-WAIT counts no unanswered keep-alive (`tw_probes_zero`);
* ECN not agreed: no ECN-Echo is owed (`ecn_off_quiet`);
* ECN agreed past SYN-SENT: the log allows ECT marking (`ecn_may_mark`,
  RFC 3168 section 6.1.1);
* TIME-WAIT has no first segment waiting for the link (`tw_no_handoff`);
* the native challenge-ACK window starts no later than the row's clock and
  its count is at most the challenge ACKs the log answered since that start
  (`challenge_sync`, RFC 5961 section 7).

`TcpLayerTopRowsInvPlus` carries it for every live row. The producers below
build each field from the old row's field and what a step changed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

/-- The row reads kept outside `RowMatchesInc` for the row `row` against its
last log `inc`. -/
structure RowReads {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  ka_off_probes  : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8
  tw_probes_zero : row.state = .TimeWait → row.probes_unanswered = 0#u8
  ecn_off_quiet  : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false
  ecn_may_mark   : HasFourTuple row.state → row.state ≠ .SynSent → row.agreed.ecn = conn.Ecn.On →
                     TcpProtoSpec.ecnMayMark inc.proto = true
  tw_no_handoff  : row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None
  challenge_sync : HasFourTuple row.state → row.challenge.window_ms.val ≤ row.now.val ∧
                     ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
                       TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
                         (entries inc.log) row.challenge.window_ms.val

section
variable {Bf Rn : Type}

theorem four_of_timeWait {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) :
    HasFourTuple row.state := by
  rw [h]; trivial

/-- A row without a four-tuple (CLOSED or LISTEN) has every row read. -/
theorem RowReads.of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowReads row inc where
  ka_off_probes four := absurd four h
  tw_probes_zero tw := absurd (four_of_timeWait tw) h
  ecn_off_quiet four := absurd four h
  ecn_may_mark four := absurd four h
  tw_no_handoff tw := absurd (four_of_timeWait tw) h
  challenge_sync four := absurd four h

/-! ## `ka_off_probes` and `tw_probes_zero` -/

theorem kaOffProbes_of_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 := by
  intro four off
  rw [state] at four
  rw [ka] at off
  rw [probes]
  exact old four off

theorem kaOffProbes_of_zero {row' : conn.Conn Bf Rn} (probes : row'.probes_unanswered = 0#u8) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 :=
  fun _ _ => probes

/-- A count that only drops to zero, or stays, keeps `ka_off_probes`. -/
theorem kaOffProbes_of_zero_or_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = 0#u8 ∨ row'.probes_unanswered = row.probes_unanswered) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 := by
  rcases probes with zero | same
  · exact kaOffProbes_of_zero zero
  · exact kaOffProbes_of_same old state ka same

theorem twProbesZero_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (probes : row'.probes_unanswered = row.probes_unanswered) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 := by
  intro tw
  rw [state] at tw
  rw [probes]
  exact old tw

theorem twProbesZero_of_zero {row' : conn.Conn Bf Rn} (probes : row'.probes_unanswered = 0#u8) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 :=
  fun _ => probes

theorem twProbesZero_of_not_tw {row' : conn.Conn Bf Rn} (state : row'.state ≠ .TimeWait) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 :=
  fun tw => absurd tw state

/-- A count that only drops to zero, or stays, keeps `tw_probes_zero`. -/
theorem twProbesZero_of_zero_or_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state)
    (probes : row'.probes_unanswered = 0#u8 ∨ row'.probes_unanswered = row.probes_unanswered) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 := by
  rcases probes with zero | same
  · exact twProbesZero_of_zero zero
  · exact twProbesZero_of_same old state same

/-! ## `ecn_off_quiet` -/

theorem ecnOffQuiet_of_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false := by
  intro four off
  rw [state] at four
  rw [ecn] at off
  rw [ece]
  exact old four off

theorem ecnOffQuiet_of_clear {row' : conn.Conn Bf Rn} (ece : row'.ecn.ece_owed = false) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false :=
  fun _ _ => ece

/-- An ECN-Echo raised only by a CE mark taken with ECN agreed keeps
`ecn_off_quiet`. -/
theorem ecnOffQuiet_of_or {row row' : conn.Conn Bf Rn} {b : Bool}
    (old : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ece : row'.ecn.ece_owed = (row.ecn.ece_owed || b))
    (marked : b = true → row.agreed.ecn = conn.Ecn.On) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false := by
  intro four off
  rw [state] at four
  rw [ecn] at off
  rw [ece, old four off, Bool.false_or]
  cases hb : b
  · rfl
  · rw [marked hb] at off; cases off

/-! ## `ecn_may_mark` -/

private theorem any_filterMap_or {α : Type} (o1 o2 o1' o2' : Option α) (f : α → Bool)
    (h : ([o1, o2].filterMap id).any f = true) :
    ([o1.or o1', o2.or o2'].filterMap id).any f = true := by
  cases o1 <;> cases o2 <;> cases o1' <;> cases o2' <;> simp_all

theorem peerSyns_any_append (p es : List Event) (f : Segment → Bool)
    (h : (peerSyns p).any f = true) : (peerSyns (p ++ es)).any f = true := by
  unfold peerSyns at h ⊢
  dsimp only at h ⊢
  have hr : rxs (p ++ es) = rxs p ++ rxs es := by simp [rxs, List.filterMap_append]
  have hw : withPrefix (p ++ es) = withPrefix p ++ withPrefixAux p es := by
    simpa [withPrefix] using TcpProtoSpec.Progress.withPrefixAux_append_list [] p es
  rw [hr, hw, List.find?_append, List.findSome?_append, Option.map_or]
  exact any_filterMap_or _ _ _ _ f h

/-- Events appended with no SYN sent keep `ecnMayMark`. -/
theorem ecnMayMark_append (p es : List Event) (noSyn : ∀ x ∈ txs es, x.seg.isSyn = false)
    (h : ecnMayMark p = true) : ecnMayMark (p ++ es) = true := by
  unfold ecnMayMark at h ⊢
  have ht : txs (p ++ es) = txs p ++ txs es := by simp [txs, List.filterMap_append]
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨⟨setup, peer⟩, nonSetup⟩ := h
  rw [ht, List.any_append, List.any_append]
  refine ⟨⟨by rw [setup, Bool.true_or], peerSyns_any_append p es _ peer⟩, ?_⟩
  rw [nonSetup, Bool.false_or, List.any_eq_false]
  intro x mem
  simp [Segment.isNonEcnSetup, noSyn x mem]

theorem ecnMayMark_of_mono {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .SynSent → row.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc.proto = true)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (mono : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → row'.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro four syn on
  rw [state] at four syn
  rw [ecn] at on
  exact mono (old four syn on)

theorem ecnMayMark_of_off {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (off : row'.agreed.ecn = conn.Ecn.Off) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → row'.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro _ _ on
  rw [off] at on; cases on

/-! ## `tw_no_handoff` -/

theorem twNoHandoff_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None)
    (state : row'.state = row.state) (handoff : row'.retrans.first_handoff = row.retrans.first_handoff) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None := by
  intro tw
  rw [state] at tw
  rw [handoff]
  exact old tw

theorem twNoHandoff_of_none {row' : conn.Conn Bf Rn}
    (handoff : row'.retrans.first_handoff = conn.FirstHandoff.None) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None :=
  fun _ => handoff

theorem twNoHandoff_of_not_tw {row' : conn.Conn Bf Rn} (state : row'.state ≠ .TimeWait) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None :=
  fun tw => absurd tw state

/-! ## `challenge_sync` -/

/-- `challenge_sync` after log entries are appended, for a row that keeps its state
and challenge window and whose clock does not go back. -/
theorem challengeSync_of_append {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {M : Type}
    {a : TcpProtoSpec.Agreed} {tr es : List (TcpProtoSpec.Entry M)}
    (old : HasFourTuple row.state →
      row.challenge.window_ms.val ≤ row.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) a tr
          row.challenge.window_ms.val)
    (state : row'.state = row.state) (clock : row.now.val ≤ row'.now.val)
    (same : row'.challenge = row.challenge) :
    HasFourTuple row'.state →
      row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) a (tr ++ es)
          row'.challenge.window_ms.val := by
  intro four
  rw [state] at four
  obtain ⟨window, count⟩ := old four
  rw [same]
  exact ⟨Nat.le_trans window clock, fun rb key =>
    Nat.le_trans (count rb key) (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ es _)⟩

/-- A fresh challenge counter (count zero) at a window start no later than the
clock. -/
theorem challengeSync_of_zero {row' : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)}
    (window : row'.challenge.window_ms.val ≤ row'.now.val) (count : row'.challenge.count = 0#u32) :
    HasFourTuple row'.state → row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) a tr
          row'.challenge.window_ms.val := by
  intro _
  refine ⟨window, fun _ _ => ?_⟩
  rw [count]
  exact Nat.zero_le _

/-! ## The whole record -/

/-- A step that keeps every read field, keeps the agreed options, does not move
the clock back, and only appends to the log, with no SYN sent, keeps the row
reads. -/
theorem RowReads.of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : RowReads row inc)
    (state : row'.state = row.state) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered)
    (ecn : row'.agreed.ecn = row.agreed.ecn) (ece : row'.ecn.ece_owed = row.ecn.ece_owed)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (clock : row.now.val ≤ row'.now.val) (challenge : row'.challenge = row.challenge)
    (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (mono : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true) :
    RowReads row' inc' where
  ka_off_probes := kaOffProbes_of_same old.ka_off_probes state ka probes
  tw_probes_zero := twProbesZero_of_same old.tw_probes_zero state probes
  ecn_off_quiet := ecnOffQuiet_of_same old.ecn_off_quiet state ecn ece
  ecn_may_mark := ecnMayMark_of_mono old.ecn_may_mark state ecn mono
  tw_no_handoff := twNoHandoff_of_same old.tw_no_handoff state handoff
  challenge_sync := by
    rw [agreed, log]
    exact challengeSync_of_append old.challenge_sync state clock challenge

end

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.RowReads.of_same
#print axioms TcpLayerTopRowReads.ecnMayMark_append
