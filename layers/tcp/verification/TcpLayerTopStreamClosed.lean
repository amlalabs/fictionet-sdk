import TcpLayerTopFrame
import TcpLayerTopDataRfc

/-! # TcpLayerTopStreamClosed: `RowMatchesInc.stream_closed` across appended entries, and at a send

`StreamClosed` says every trigger of a mandatory congestion or CWR response in the connection
log is followed by its record. Appending entries that hold no trigger keeps it:

* `QuietEntry`: an entry that is no trigger: not a processed arrival, not a congestion record,
  not a path-MTU reduction. A non-processed arrival leaves SND.UNA, so it acknowledges nothing
  new (`sndState_snoc_rx_nonProcess`).
* `StreamClosed.append`: the closing records of the old triggers stay in the longer log.

At a send, each record lies before the send (`StreamClosed.congRec_new_ack` and the other four
field producers): they are the `EmitStreamOblResidual` fields of the same names, read off the
log the send is appended to.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopStreamClosed

/-- An entry that triggers no response `StreamClosed` reads. -/
def QuietEntry : Entry Msg → Prop
  | .received r _ => r.d.action ≠ .process
  | .congestion _ _ => False
  | .wire (.pathMtuReduced _ _) => False
  | _ => True

/-- A non-processed arrival leaves `SND` as it was. -/
theorem sndState_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [Uniq.withPrefix_snoc, List.foldl_append]
  have hb : (x.d.action == .process) = false := by
    cases h : x.d.action <;> simp_all
  simp [sndStep, hb]

private theorem split_getElem {tr sfx : List (Entry Msg)} {i : Nat} {e : Entry Msg}
    (h : (tr ++ sfx)[i]? = some e) :
    (i < tr.length ∧ tr[i]? = some e) ∨ e ∈ sfx := by
  by_cases hi : i < tr.length
  · rw [List.getElem?_append_left hi] at h
    exact Or.inl ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    exact List.mem_of_getElem? h

private theorem old_record {tr sfx : List (Entry Msg)} {k : Nat} {e : Entry Msg}
    (hk : k < tr.length) (h : tr[k]? = some e) :
    k < (tr ++ sfx).length ∧ (tr ++ sfx)[k]? = some e := by
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem?_append_left hk]
  exact h

/-- **Entries with no trigger keep `StreamClosed`.** -/
theorem StreamClosed.append {net? : Option Network} {a : Agreed} {tr sfx : List (Entry Msg)}
    (h : StreamClosed net? a tr) (quiet : ∀ e ∈ sfx, QuietEntry e) :
    StreamClosed net? a (tr ++ sfx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i r m' hi hacks hrec hlep pc hpc
    rcases split_getElem hi with ⟨hlt, hi'⟩ | hmem
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hacks hrec hlep hpc
      obtain ⟨k, t, c, hik, hkl, hk, hle⟩ := h.ack i r m' hi' hacks hrec hlep pc hpc
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t, c, hik, hkl', hk', hle⟩
    · have hq : r.d.action ≠ .process := quiet _ hmem
      exfalso
      unfold acksNew at hacks
      rw [sndState_snoc_nonProcess _ _ _ hq, TcpLayerArrive.lt32_nat] at hacks
      simp at hacks
  · intro i t n hi pc hpc net rb key hnet hcap
    rcases split_getElem hi with ⟨hlt, hi'⟩ | hmem
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hpc
      rw [List.take_append_of_le_length (by omega : i + 1 ≤ tr.length)] at hcap
      obtain ⟨k, t', c, hik, hkl, hk⟩ := h.pmtu i t n hi' pc hpc net rb key hnet hcap
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', c, hik, hkl', hk'⟩
    · exact (quiet _ hmem).elim
  · intro i r m' pc hi hact hece hest hmay hpc hred
    rcases split_getElem hi with ⟨hlt, hi'⟩ | hmem
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hmay hpc hred ⊢
      obtain ⟨k, t, c, hik, hkl, hk, h1, h2⟩ := h.ecn i r m' pc hi' hact hece hest hmay hpc hred
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t, c, hik, hkl', hk', h1, h2⟩
    · exact absurd hact (quiet _ hmem)
  · intro i t c pc hi hpc hlt' hdef hect
    rcases split_getElem hi with ⟨hlt, hi'⟩ | hmem
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hpc hdef hect
      obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndCong i t c pc hi' hpc hlt' hdef hect
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', hik, hkl', hk'⟩
    · exact (quiet _ hmem).elim
  · intro i r m' pc hi hact hece hest hmay hect hpc hcw hred
    rcases split_getElem hi with ⟨hlt, hi'⟩ | hmem
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hmay hect hpc hred
      obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndEce i r m' pc hi' hact hece hest hmay hect hpc hcw hred
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', hik, hkl', hk'⟩
    · exact absurd hact (quiet _ hmem)

/-- **A step whose entries hold no trigger keeps `Obs.closures`.** -/
theorem closures_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {sfx : List (Ev Msg)}
    (quiet : ∀ e ∈ entries sfx, QuietEntry e) :
    TcpLayerTopFrame.Obs.closures.Kept nm l inc l' sfx := by
  show StreamClosed (network inc.pair) inc.agreed (entries inc.log) →
    StreamClosed (network (TcpLayerTopFrame.Inc.appendOwn inc sfx).pair) inc.agreed
      (entries (TcpLayerTopFrame.Inc.appendOwn inc sfx).log)
  intro h
  rw [TcpLayerTopFrame.appendOwn_entries]
  exact h.append quiet

/-- One entry that is no trigger keeps `Obs.closures`. -/
theorem closures_kept_one {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {e : Entry Msg}
    (quiet : QuietEntry e) :
    TcpLayerTopFrame.Obs.closures.Kept nm l inc l' [.entry e] :=
  closures_kept (by
    intro e' he'
    rw [TcpLayerTopDataRfc.entries_snoc_entry [] e] at he'
    simp only [List.nil_append, List.mem_singleton] at he'
    subst he'
    exact quiet)

/-! ## The send fields

Each is the closure read off the log `tr` the send is appended to; the send's own premises are
not needed. -/

section Send
variable {M : Type} {net : Network} {a : Agreed} {tr : List (Entry Msg)}

theorem StreamClosed.congRec_new_ack (h : StreamClosed (some net) a tr) :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') →
      acksNew a (proj (tr.take i)) r = true →
      inRecovery a (tr.take i) = true →
      (lossEpisode a (tr.take i)).1.isNone = true →
      ∀ pc, congestionNow (tr.take i) = some pc →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ pc.ssthresh :=
  fun i r m' _ hi hacks hrec hlep pc hpc => h.ack i r m' hi hacks hrec hlep pc hpc

theorem StreamClosed.congRec_new_pmtu (h : StreamClosed (some net) a tr) (rb : Usize)
    (key : Std.Array U8 32#usize) :
    ∀ i t limit, i < tr.length → tr[i]? = some (.wire (.pathMtuReduced t limit)) →
      ∀ pc, congestionNow (tr.take i) = some pc →
      smssCap (tcpLocalConfigOf rb key) net a (tr.take (i + 1)) < pc.smss →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) :=
  fun i t limit _ hi pc hpc hcap => h.pmtu i t limit hi pc hpc net rb key rfl hcap

theorem StreamClosed.ecnResp_new (h : StreamClosed (some net) a tr) :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
      reducedThisWindow a (tr.take i) = false →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss :=
  fun i r m' pc _ hi hact hece hest hmay hpc hred => h.ecn i r m' pc hi hact hece hest hmay hpc hred

theorem StreamClosed.cwndRed_new_cong (h : StreamClosed (some net) a tr) :
    ∀ i t c pc, i < tr.length → tr[i]? = some (.congestion t c) →
      congestionNow (tr.take i) = some pc → c.cwnd < pc.cwnd →
      isRecoveryDeflation a (tr.take i) = false → ectEver (proj (tr.take i)) = true →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t')) :=
  fun i t c pc _ hi hpc hlt hdef hect => h.cwndCong i t c pc hi hpc hlt hdef hect

theorem StreamClosed.cwndRed_new_ece (h : StreamClosed (some net) a tr) :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      congestionNow (tr.take i) = some pc →
      pc.cwnd ≤ pc.smss → reducedThisWindow a (tr.take i) = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t')) :=
  fun i r m' pc _ hi hact hece hest hmay hect hpc hcw hred =>
    h.cwndEce i r m' pc hi hact hece hest hmay hect hpc hcw hred

end Send

end TcpLayerTopStreamClosed
