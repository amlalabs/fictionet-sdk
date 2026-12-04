import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Emit.Retrans.Outstanding
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # The specification's stall clock with nothing outstanding

`stalledSince` (RFC 9293 §3.8.3) at a position starts on the first stream transmission of it and
is cleared by any later entry that leaves the position not outstanding. On a valid log:

* `stall_outstanding`: a running clock at `y` has `y` outstanding at the end of the log, or SND.UNA
  is not `y`. A stream send that occupies SND.UNA puts it outstanding (a segment is shorter than
  half the sequence space), a send never takes a position out of the flight, and before ISS is
  chosen a segment other than our SYN occupies no sequence space (no octet is queued and no FIN
  goes before ISS, `sentOctets_nil_of_iss_none`, `iss_isSome_of_ourFinSeq`).
* `stall_none_of_iss_none`: before ISS is chosen there is no clock at all. -/

open TcpProtoSpec
open TcpLayerTopRowRecoveryKarnOnce (u32_sub_val u32_add_val u32_ofNat_val lt32_iff outstanding_iff
  occupies_iff sndState_snoc mem_withPrefix_mid withPrefix_prefix_sub segLen_le_of_encodes)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopEmitRetransStallIdle

section Events

variable {net : Network} {cfg : LocalConfig} {a : Agreed}

/-- A sent segment's queue step adds an octet for each data octet. -/
theorem fold_ne_nil (t : Tx) (inside : Bool) (O : List SentOctet) (n : Nat) (hn : 0 < n) :
    (List.range n).foldl (TcpProtoSpec.SendStream.octetStep t inside) O ≠ [] := by
  intro h
  obtain ⟨h', hm, -⟩ := TcpProtoSpec.SendStream.octetStep_fold_mem t inside O n 0 hn
  rw [h] at hm
  cases hm

/-- A send that is neither an RST nor a keep-alive, before ISS is chosen, that is not a SYN,
leaves ISS unchosen. -/
theorem iss_none_snoc_sent {p : List Event} {t : Tx}
    (hiss : (sndState a p).iss = none) (hsyn : t.seg.header.flags.syn = false) :
    (sndState a (p ++ [.sent t])).iss = none := by
  rw [sndState_snoc]
  unfold sndStep
  dsimp only
  split
  · exact hiss
  · rw [hiss]
    simp only [Segment.isSyn, hsyn, Bool.false_eq_true, ↓reduceIte]
    exact hiss

/-- **Before ISS is chosen, a segment other than our SYN occupies no sequence space**: no octet
is queued and no FIN goes before ISS. -/
theorem segLen_zero_of_iss_none {p : List Event} {t : Tx}
    (events : ∀ pe ∈ withPrefix (p ++ [.sent t]), EventOk net cfg a pe)
    (hiss : (sndState a p).iss = none) (hrst : t.seg.header.flags.rst = false)
    (hka : keepAliveForm (sndState a p) t.seg = false) (hsyn : t.seg.header.flags.syn = false) :
    t.seg.segLen = 0 := by
  have after := iss_none_snoc_sent (a := a) hiss hsyn
  have hdata : t.seg.data = [] := by
    cases hd : t.seg.data with
    | nil => rfl
    | cons d ds =>
      exfalso
      have nil := TcpProtoSpec.SendStream.sentOctets_nil_of_iss_none events after
      rw [TcpProtoSpec.SendStream.sentOctets_sent, hrst, hka] at nil
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at nil
      exact fold_ne_nil t _ _ _ (by rw [hd]; simp) nil
  have hfin : t.seg.header.flags.fin = false := by
    cases hf : t.seg.header.flags.fin with
    | false => rfl
    | true =>
      exfalso
      have some : (ourFinSeq (p ++ [.sent t])).isSome = true := by
        unfold ourFinSeq
        rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.find?_append]
        cases hfp : (txs p).find? (fun u => u.seg.header.flags.fin && !u.seg.header.flags.rst) with
        | some u => simp
        | none => simp [hf, hrst]
      obtain ⟨f, hfeq⟩ := Option.isSome_iff_exists.mp some
      have := TcpProtoSpec.SendStream.iss_isSome_of_ourFinSeq events hfeq
      rw [after] at this
      cases this
  unfold Segment.segLen
  simp [hdata, hsyn, hfin]

/-- A send that is neither an RST nor a keep-alive, with ISS chosen, keeps SND.UNA. -/
theorem una_snoc_sent {p : List Event} {t : Tx} {i : UInt32}
    (hiss : (sndState a p).iss = some i) :
    (sndState a (p ++ [.sent t])).una = (sndState a p).una := by
  rw [sndState_snoc]
  unfold sndStep
  dsimp only
  split
  · rfl
  · rw [hiss]

/-- A send before ISS is chosen that is not a SYN, or that is an RST or a keep-alive, changes
nothing. -/
theorem sndState_snoc_sent_same {p : List Event} {t : Tx}
    (h : (t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg) = true ∨
      ((sndState a p).iss = none ∧ t.seg.header.flags.syn = false)) :
    sndState a (p ++ [.sent t]) = sndState a p := by
  rw [sndState_snoc]
  unfold sndStep
  dsimp only
  rcases h with skip | ⟨hiss, hsyn⟩
  · rw [ite_eq_left skip]
  · split
    · rfl
    · rw [hiss]
      simp only [Segment.isSyn, hsyn, Bool.false_eq_true, ↓reduceIte]

/-- Our first SYN fixes ISS at its sequence number with SND.UNA there, and that position is
outstanding after it. -/
theorem syn_snoc_sent {p : List Event} {t : Tx}
    (hiss : (sndState a p).iss = none) (hrst : t.seg.header.flags.rst = false)
    (hka : keepAliveForm (sndState a p) t.seg = false) (hsyn : t.seg.header.flags.syn = true)
    (hlen : t.seg.segLen ≤ 65537) :
    (sndState a (p ++ [.sent t])).una = t.seg.header.seq ∧
      outstanding (sndState a (p ++ [.sent t])) t.seg.header.seq = true := by
  have hpos : 1 ≤ t.seg.segLen := by
    unfold Segment.segLen; simp only [hsyn, ↓reduceIte]; split <;> omega
  rw [sndState_snoc]
  unfold sndStep
  dsimp only
  rw [hrst, hka]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, hiss, Segment.isSyn, hsyn]
  refine ⟨by simp, ?_⟩
  rw [outstanding_iff]
  refine ⟨by simp, ?_⟩
  dsimp only
  have hs := t.seg.header.seq.toNat_lt
  rw [u32_sub_val, u32_sub_val, u32_add_val, u32_ofNat_val _ (by omega)]
  omega

/-- A stream send that occupies SND.UNA, with ISS chosen, leaves SND.UNA outstanding. -/
theorem occupy_una_snoc_sent {p : List Event} {t : Tx} {y : UInt32}
    (hiss : (sndState a p).iss.isSome = true) (huna : (sndState a p).una = y)
    (hrst : t.seg.header.flags.rst = false) (hka : keepAliveForm (sndState a p) t.seg = false)
    (hocc : occupies t.seg y = true) (hlen : t.seg.segLen ≤ 65537) :
    outstanding (sndState a (p ++ [.sent t])) y = true := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hiss
  rw [occupies_iff] at hocc
  rw [sndState_snoc]
  unfold sndStep
  dsimp only
  rw [hrst, hka]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, hi]
  rw [outstanding_iff]
  refine ⟨by simp, ?_⟩
  dsimp only
  rw [huna]
  have hs := t.seg.header.seq.toNat_lt
  have hy := y.toNat_lt
  have hn := (sndState a p).nxt.toNat_lt
  rw [u32_sub_val] at hocc
  split
  · rw [u32_sub_val, u32_sub_val, u32_add_val, u32_ofNat_val _ (by omega)]
    omega
  · rename_i hnlt
    rw [lt32_iff, u32_sub_val, u32_add_val, u32_ofNat_val _ (by omega)] at hnlt
    rw [u32_sub_val, u32_sub_val]
    omega

/-- The events of a log's prefix. -/
theorem events_init {p : List Event} {e : Event}
    (h : ∀ pe ∈ withPrefix (p ++ [e]), EventOk net cfg a pe) :
    ∀ pe ∈ withPrefix p, EventOk net cfg a pe :=
  fun pe hpe => h pe (withPrefix_prefix_sub hpe)

/-- The event of a log's last entry. -/
theorem event_last {p : List Event} {e : Event}
    (h : ∀ pe ∈ withPrefix (p ++ [e]), EventOk net cfg a pe) : EventOk net cfg a (p, e) :=
  h _ (mem_withPrefix_mid p [] e)

end Events

theorem proj_snoc_sent {M : Type} (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    proj (tr ++ [Entry.sent x m]) = proj tr ++ [.sent x] := by
  rw [TcpProtoSpec.SendStream.proj_snoc]
  rfl

/-- **A running stall clock at `y` has `y` outstanding, or SND.UNA elsewhere.** -/
theorem stall_outstanding {M : Type} (a : Agreed) (net : Network) (cfg : LocalConfig)
    (y : UInt32) :
    ∀ tr : List (Entry M), (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) →
      stalledSince a tr y ≠ none →
      outstanding (sndState a (proj tr)) y = true ∨ (sndState a (proj tr)).una ≠ y := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _ h; exact absurd rfl h
  | append_singleton init e ih =>
    intro events hne
    rw [TcpLayerTopTimersUserTimeout.stalledSince_snoc] at hne
    cases e with
    | sent x m =>
      rw [proj_snoc_sent] at events ⊢
      have evInit := events_init events
      have hsend : SendOk net cfg a (proj init) x := (event_last events).2.2.2.2.2.2
      have hlen := segLen_le_of_encodes hsend.1
      dsimp only at hne
      by_cases hso : (streamSend a (proj init) x.seg && occupies x.seg y) = true
      · simp only [Bool.and_eq_true] at hso
        obtain ⟨hstream, hocc⟩ := hso
        simp only [streamSend, Bool.and_eq_true, Bool.not_eq_true'] at hstream
        obtain ⟨hrst, hka⟩ := hstream
        cases hi : (sndState a (proj init)).iss with
        | none =>
          cases hs : x.seg.header.flags.syn with
          | false =>
            exfalso
            have z := segLen_zero_of_iss_none events hi hrst hka hs
            rw [occupies_iff, z] at hocc
            omega
          | true =>
            obtain ⟨hu, ho⟩ := syn_snoc_sent hi hrst hka hs hlen
            by_cases hy : x.seg.header.seq = y
            · left; rw [← hy]; exact ho
            · right; rw [hu]; exact hy
        | some i =>
          by_cases hy : (sndState a (proj init)).una = y
          · left; exact occupy_una_snoc_sent (by rw [hi]; rfl) hy hrst hka hocc hlen
          · right; rw [una_snoc_sent hi]; exact hy
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hso)] at hne
        rcases ih evInit hne with ho | hu
        · left
          have hsel : (sndState a (proj init)).iss.isSome = true := ((outstanding_iff _ _).mp ho).1
          have flight := TcpProtoSpec.SendStream.sndFlight_lt_half_of_eventOk evInit hsel
          rw [sndState_snoc]
          exact TcpLayerTopEmitRetransOutstanding.outstanding_sndStep_sent a _ (proj init) x y
            flight ho
        · right
          cases hi : (sndState a (proj init)).iss with
          | some i => rw [una_snoc_sent hi]; exact hu
          | none =>
            by_cases hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a (proj init)) x.seg) = true
            · rw [sndState_snoc_sent_same (Or.inl hskip)]; exact hu
            · cases hs : x.seg.header.flags.syn with
              | false => rw [sndState_snoc_sent_same (Or.inr ⟨hi, hs⟩)]; exact hu
              | true =>
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hskip
                obtain ⟨hrst, hka⟩ := hskip
                obtain ⟨hu', _⟩ := syn_snoc_sent hi hrst hka hs hlen
                rw [hu']
                intro hy
                apply hso
                have hpos : 1 ≤ x.seg.segLen := by
                  unfold Segment.segLen; simp only [hs, ↓reduceIte]; split <;> omega
                have hocc : occupies x.seg y = true := by
                  rw [occupies_iff, ← hy, UInt32.sub_self]
                  simp only [UInt32.toNat_zero]
                  omega
                simp [streamSend, hrst, hka, hocc]
    | received r m =>
      dsimp only at hne
      left
      cases ho : outstanding (sndState a (proj (init ++ [Entry.received r m]))) y with
      | false => simp [ho] at hne
      | true => rfl
    | _ =>
      dsimp only at hne
      split at hne
      · left; assumption
      · exact absurd rfl hne

/-- **Before ISS is chosen there is no stall clock.** -/
theorem stall_none_of_iss_none {M : Type} (a : Agreed) (net : Network) (cfg : LocalConfig)
    (y : UInt32) :
    ∀ tr : List (Entry M), (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) →
      (sndState a (proj tr)).iss = none → stalledSince a tr y = none := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton init e ih =>
    intro events hiss
    rw [TcpLayerTopTimersUserTimeout.stalledSince_snoc]
    cases e with
    | sent x m =>
      rw [proj_snoc_sent] at events hiss
      have evInit := events_init events
      have hi : (sndState a (proj init)).iss = none :=
        TcpProtoSpec.SendStream.iss_none_before hiss
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => ?_)]
      · exact ih evInit hi
      · exfalso
        simp only [Bool.and_eq_true] at h
        obtain ⟨hstream, hocc⟩ := h
        simp only [streamSend, Bool.and_eq_true, Bool.not_eq_true'] at hstream
        obtain ⟨hrst, hka⟩ := hstream
        have hsend : SendOk net cfg a (proj init) x := (event_last events).2.2.2.2.2.2
        cases hs : x.seg.header.flags.syn with
        | false =>
          have z := segLen_zero_of_iss_none events hi hrst hka hs
          rw [occupies_iff, z] at hocc
          omega
        | true =>
          have hlen := segLen_le_of_encodes hsend.1
          have ho := (syn_snoc_sent hi hrst hka hs hlen).2
          rw [outstanding_iff, hiss] at ho
          cases ho.1
    | received r m =>
      dsimp only
      have hno : outstanding (sndState a (proj (init ++ [Entry.received r m]))) y = false := by
        simp [outstanding, hiss]
      simp [hno]
    | _ =>
      dsimp only
      split
      · rename_i ho
        rw [outstanding_iff, hiss] at ho
        cases ho.1
      · rfl

end TcpLayerTopEmitRetransStallIdle
