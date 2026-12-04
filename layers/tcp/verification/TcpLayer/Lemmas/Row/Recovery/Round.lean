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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Round.Spec.Episode
import TcpLayer.Lemmas.Round.Spec.Log
import TcpLayer.Lemmas.Scoreboard

/-! # The recovery rounds still open, against the row (`SpecRound`)

RFC 5681 section 4.3: "until all lost segments in the window of data in question are repaired,
the number of segments transmitted in each RTT MUST be no more than half the number of
outstanding segments when the loss was detected". `RecoveryRoundOk` reads one round per send
(`TcpLayerTopRoundSpec`). `SpecRound` is what the row knows about the rounds of the active
episode that no received segment has ended yet:

* with SACK repair, each counts at most `ep_seg_sent` sends, SACK was agreed at its start, its
  smoothed round trip ends by `ep_round_until`, and SND.UNA is at or below the round's last
  send (`ep_last_seq`);
* without SACK, a round with no retransmission has room for one more send under the budget,
  every retransmission in it starts at SND.UNA (so the next ACK of new data ends the round),
  a first resend is owed only while no open round holds a retransmission, and before the
  episode's first partial ACK the round counts at most `ep_seg_sent` sends, one fewer when it
  holds no retransmission; no `Lost` resend is owed, and before the first partial ACK with
  nothing counted the first resend is owed.

The log-side parts (`SackRounds`, `PartialRounds`) are stated over numbers, with their steps
across entries that send nothing, across a send, and the bound a send needs. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRoundSpec

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- No stream send with octets from `i` on starts at an outstanding position. -/
def NoRetx (a : Agreed) (tr : List (Entry Msg)) (i : Nat) : Prop :=
  ∀ k z m, i ≤ k → tr[k]? = some (.sent z m) → streamSend a (proj (tr.take k)) z.seg = true →
    0 < z.seg.segLen → outstanding (sndState a (proj (tr.take k))) z.seg.header.seq = false

/-- Every stream send with octets from `i` on that starts at an outstanding position starts
at `una`. -/
def RetxAtUna (a : Agreed) (tr : List (Entry Msg)) (i una : Nat) : Prop :=
  ∀ k z m, i ≤ k → tr[k]? = some (.sent z m) → streamSend a (proj (tr.take k)) z.seg = true →
    0 < z.seg.segLen → outstanding (sndState a (proj (tr.take k))) z.seg.header.seq = true →
    z.seg.header.seq = UInt32.ofNat una

/-- The smoothed round trip `recoveryRoundBound` reads at the send `i`. -/
def roundTripAt (a : Agreed) (tr : List (Entry Msg)) (i : Nat) : Rat :=
  max 1 (((rtoAfter tcpEndpointConfig.rto a (tr.take i)).estimate.map Prod.fst).getD
    tcpEndpointConfig.rto.initial)

/-- `tr[i]` starts a round of the active episode that is still open. -/
def OpenRound (a : Agreed) (tr : List (Entry Msg)) (i : Nat) (s : Tx) : Prop :=
  (∃ m, tr[i]? = some (.sent s m)) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
    0 < s.seg.segLen ∧ (lossEpisode a tr).1.isSome = true ∧
    lossEpisodeStart a (tr.take i) = lossEpisodeStart a tr ∧
    SpecOpen a tr tcpEndpointConfig.rto i

/-- The open rounds with SACK repair. A saturated deadline can end only through coverage. -/
def SackRounds (a : Agreed) (tr : List (Entry Msg)) (n until_ una last : Nat) : Prop :=
  ∀ i s, OpenRound a tr i s →
    specCount a tr i ≤ n ∧ sackAgreed (proj (tr.take i)) = true ∧
      (until_ < seq.FAR.val → (s.t : Rat) + roundTripAt a tr i ≤ (until_ : Rat)) ∧
      una ≤ last

/-- The open rounds without SACK. -/
def PartialRounds (a : Agreed) (tr : List (Entry Msg)) (n b una : Nat) (first notYet : Prop) :
    Prop :=
  ∀ i s, OpenRound a tr i s →
    (NoRetx a tr i → specCount a tr i + 1 ≤ b) ∧ RetxAtUna a tr i una ∧
      (first → NoRetx a tr i) ∧
      (notYet → specCount a tr i ≤ n ∧ (NoRetx a tr i → specCount a tr i + 1 ≤ n))

/-- **The open recovery rounds against the row.** -/
def SpecRound {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → established inc.agreed inc.proto = true →
    (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
    row.congestion.recovery = .Fast →
    (row.congestion.repair = .Sack →
      SackRounds inc.agreed (entries inc.log) row.send_cold.ep_seg_sent.val
        row.send_cold.ep_round_until.val row.send.una.val row.send_cold.ep_last_seq.val) ∧
    (row.congestion.repair = .Partial →
      row.incarnation.resend ≠ .Lost ∧
      (row.send_cold.ep_partial = .NotYet → row.send_cold.ep_seg_sent.val = 0 →
        row.incarnation.resend = .First) ∧
      PartialRounds inc.agreed (entries inc.log) row.send_cold.ep_seg_sent.val
        row.send_cold.ep_seg_budget.val row.send.una.val (row.incarnation.resend = .First)
        (row.send_cold.ep_partial = .NotYet))

/-- The send-side fields read by the recovery-round invariant. -/
def RoundColdKept {Bf Rn : Type} (row after : conn.Conn Bf Rn) : Prop :=
  after.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent ∧
  after.send_cold.ep_round_until = row.send_cold.ep_round_until ∧
  after.send_cold.ep_last_seq = row.send_cold.ep_last_seq ∧
  after.send_cold.ep_partial = row.send_cold.ep_partial ∧
  after.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget

/-! ## The log side -/

section Log

variable {a : Agreed} {tr es : List (Entry Msg)}

theorem OpenRound.lt {i : Nat} {s : Tx} (h : OpenRound a tr i s) : i < tr.length := by
  obtain ⟨⟨m, hget⟩, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hget).1

/-- An open round of a log extended by entries that send nothing was an open round of the
log. -/
theorem OpenRound.of_append_quiet {i : Nat} {s : Tx} (hes : ∀ e ∈ es, ∀ z n, e ≠ .sent z n)
    (h : OpenRound a (tr ++ es) i s) : OpenRound a tr i s := by
  obtain ⟨⟨m, hget⟩, hs, hl, hep, hst, hopen⟩ := h
  have hit : i < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes _ (List.mem_of_getElem? hget) s m rfl
  rw [List.getElem?_append_left hit] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hit)] at hs hst
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (lossEpisodeStart_isSome a _ hep)
  have hsame : lossEpisodeStart a (tr ++ es) = lossEpisodeStart a tr := by
    rcases lossEpisodeStart_append_cases a tr es with h1 | h1 | ⟨q, h1, hq⟩
    · exact h1
    · rw [h1] at hq'; cases hq'
    · exfalso
      rw [h1] at hst
      have := lossEpisodeStart_lt a (tr.take i) q hst
      rw [List.length_take] at this
      omega
  rw [hsame] at hst hq'
  exact ⟨⟨m, hget⟩, hs, hl, lossEpisode_isSome_of_start a tr hq', hst, hopen.of_append hit⟩

theorem NoRetx.append_quiet {i : Nat} (hes : ∀ e ∈ es, ∀ z n, e ≠ .sent z n)
    (h : NoRetx a tr i) : NoRetx a (tr ++ es) i := by
  intro k z m hik hget hs hl
  have hkt : k < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes _ (List.mem_of_getElem? hget) z m rfl
  rw [List.getElem?_append_left hkt] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hkt)] at hs ⊢
  exact h k z m hik hget hs hl

theorem NoRetx.of_append {i : Nat} (h : NoRetx a (tr ++ es) i) : NoRetx a tr i := by
  intro k z m hik hget hs hl
  have hkt : k < tr.length := (List.getElem?_eq_some_iff.mp hget).1
  have := h k z m hik (by rw [List.getElem?_append_left hkt]; exact hget)
    (by rw [List.take_append_of_le_length (Nat.le_of_lt hkt)]; exact hs) hl
  rwa [List.take_append_of_le_length (Nat.le_of_lt hkt)] at this

theorem RetxAtUna.append_quiet {i una : Nat} (hes : ∀ e ∈ es, ∀ z n, e ≠ .sent z n)
    (h : RetxAtUna a tr i una) : RetxAtUna a (tr ++ es) i una := by
  intro k z m hik hget hs hl hout
  have hkt : k < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes _ (List.mem_of_getElem? hget) z m rfl
  rw [List.getElem?_append_left hkt] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hkt)] at hs hout
  exact h k z m hik hget hs hl hout

theorem roundTripAt_append {i : Nat} (hi : i ≤ tr.length) :
    roundTripAt a (tr ++ es) i = roundTripAt a tr i := by
  unfold roundTripAt
  rw [List.take_append_of_le_length hi]

/-- A round with no retransmission holds none starting at an outstanding position. -/
theorem NoRetx.retxAtUna {i una : Nat} (h : NoRetx a tr i) : RetxAtUna a tr i una := by
  intro k z m hik hget hs hl hout
  rw [h k z m hik hget hs hl] at hout
  cases hout

/-! ### Entries that send nothing -/

theorem SackRounds.append_quiet {n n' u u' una una' last last' : Nat}
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) (h : SackRounds a tr n u una last)
    (hn : n ≤ n') (hu : u ≤ u') (hl : una ≤ last → una' ≤ last') :
    SackRounds a (tr ++ es) n' u' una' last' := by
  intro i s ho
  have ho' := ho.of_append_quiet hes
  have hit := ho'.lt
  obtain ⟨c, sk, t, l⟩ := h i s ho'
  refine ⟨?_, ?_, ?_, hl l⟩
  · rw [specCount_append_quiet (Nat.le_of_lt hit) hes]; omega
  · rw [List.take_append_of_le_length (Nat.le_of_lt hit)]; exact sk
  · rw [roundTripAt_append (Nat.le_of_lt hit)]
    have : (u : Rat) ≤ (u' : Rat) := by exact_mod_cast hu
    intro finite
    exact le_trans (t (Nat.lt_of_le_of_lt hu finite)) this

/-- With SACK repair, when every round open before has ended. -/
theorem SackRounds.of_closed {n u una last : Nat} (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (hclosed : ∀ i s, OpenRound a tr i s → ¬ SpecOpen a (tr ++ es) tcpEndpointConfig.rto i) :
    SackRounds a (tr ++ es) n u una last :=
  fun i s ho => absurd ho.2.2.2.2.2 (hclosed i s (ho.of_append_quiet hes))

theorem PartialRounds.append_quiet {n n' b b' una : Nat} {first first' notYet notYet' : Prop}
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) (h : PartialRounds a tr n b una first notYet)
    (hb : b ≤ b') (hf : first' → first) (hny : notYet' → notYet) (hn : n ≤ n') :
    PartialRounds a (tr ++ es) n' b' una first' notYet' := by
  intro i s ho
  have ho' := ho.of_append_quiet hes
  have hit := ho'.lt
  obtain ⟨c1, r, f, ny⟩ := h i s ho'
  rw [specCount_append_quiet (Nat.le_of_lt hit) hes]
  refine ⟨fun hno => ?_, r.append_quiet hes, fun h' => (f (hf h')).append_quiet hes,
    fun h' => ?_⟩
  · have := c1 hno.of_append; omega
  · obtain ⟨d1, d2⟩ := ny (hny h')
    exact ⟨by omega, fun hno => by have := d2 hno.of_append; omega⟩

/-- Without SACK, when every round open before that held a retransmission has ended (an ACK
of new data), after the episode's first partial ACK. -/
theorem PartialRounds.of_retx_closed {n n' b b' una una' : Nat}
    {first first' notYet notYet' : Prop}
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) (h : PartialRounds a tr n b una first notYet)
    (hclosed : ∀ i s, OpenRound a tr i s → ¬ NoRetx a tr i →
      ¬ SpecOpen a (tr ++ es) tcpEndpointConfig.rto i)
    (hb : b ≤ b') (hny : ¬ notYet') :
    PartialRounds a (tr ++ es) n' b' una' first' notYet' := by
  intro i s ho
  have ho' := ho.of_append_quiet hes
  have hit := ho'.lt
  by_cases hr : NoRetx a tr i
  · obtain ⟨c1, -, -, -⟩ := h i s ho'
    rw [specCount_append_quiet (Nat.le_of_lt hit) hes]
    exact ⟨fun _ => by have := c1 hr; omega, (hr.append_quiet hes).retxAtUna,
      fun _ => hr.append_quiet hes, fun h' => absurd h' hny⟩
  · exact absurd ho.2.2.2.2.2 (hclosed i s ho' hr)

/-! ### One more send -/

variable {x : Tx} {m : SendMore}

theorem OpenRound.of_snoc_sent {i : Nat} {s : Tx} (hi : i < tr.length)
    (h : OpenRound a (tr ++ [.sent x m]) i s) : OpenRound a tr i s := by
  obtain ⟨⟨m', hget⟩, hs, hl, hep, hst, hopen⟩ := h
  rw [List.getElem?_append_left hi] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hs hst
  rw [lossEpisodeStart_snoc_sent] at hst
  rw [lossEpisode_snoc_sent_fst] at hep
  exact ⟨⟨m', hget⟩, hs, hl, hep, hst, hopen.of_append hi⟩

theorem OpenRound.of_snoc_sent_last {s : Tx} (h : OpenRound a (tr ++ [.sent x m]) tr.length s) :
    s = x ∧ streamSend a (proj tr) x.seg = true ∧ 0 < x.seg.segLen ∧
      (lossEpisode a tr).1.isSome = true := by
  obtain ⟨⟨m', hget⟩, hs, hl, hep, -, -⟩ := h
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
  cases hget
  rw [List.take_left' rfl] at hs
  rw [lossEpisode_snoc_sent_fst] at hep
  exact ⟨rfl, hs, hl, hep⟩

theorem OpenRound.le_of_snoc {e : Entry Msg} {i : Nat} {s : Tx} (h : OpenRound a (tr ++ [e]) i s) :
    i ≤ tr.length := by
  have := h.lt
  rw [List.length_append, List.length_singleton] at this
  omega

theorem specCount_self : specCount a tr tr.length = 0 := by
  have := roundCountTo_le a tr tr.length tr.length
  unfold specCount
  omega

theorem specCount_snoc_le {e : Entry Msg} {i : Nat} (hi : i ≤ tr.length) :
    specCount a (tr ++ [e]) i ≤ specCount a tr i + 1 := by
  rw [specCount_snoc e hi]
  split <;> omega

theorem specCount_snoc_uncounted {i : Nat} (hi : i ≤ tr.length)
    (hx : ¬ (streamSend a (proj tr) x.seg = true ∧ 0 < x.seg.segLen)) :
    specCount a (tr ++ [.sent x m]) i = specCount a tr i := by
  rw [specCount_snoc _ hi, roundSendAt_snoc_sent x m hi]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd h.1 hx
  · rfl

theorem NoRetx.of_snoc {e : Entry Msg} {i : Nat} (h : NoRetx a (tr ++ [e]) i) : NoRetx a tr i :=
  h.of_append

theorem NoRetx.snoc_sent {i : Nat} (h : NoRetx a tr i)
    (hx : streamSend a (proj tr) x.seg = true → 0 < x.seg.segLen →
      outstanding (sndState a (proj tr)) x.seg.header.seq = false) :
    NoRetx a (tr ++ [.sent x m]) i := by
  intro k z m' hik hget hs hl
  by_cases hkt : k < tr.length
  · rw [List.getElem?_append_left hkt] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hkt)] at hs ⊢
    exact h k z m' hik hget hs hl
  · have hk : k = tr.length := by
      have := (List.getElem?_eq_some_iff.mp hget).1
      rw [List.length_append, List.length_singleton] at this
      omega
    subst hk
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
    cases hget
    rw [List.take_left' rfl] at hs ⊢
    exact hx hs hl

/-- With SACK repair, across a send. -/
theorem SackRounds.snoc_sent {n n' u u' una last last' : Nat}
    (h : SackRounds a tr n u una last) (hn : n ≤ n') (hu : u ≤ u')
    (hl : una ≤ last → una ≤ last')
    (hcnt : streamSend a (proj tr) x.seg = true → 0 < x.seg.segLen →
      (lossEpisode a tr).1.isSome = true →
      n + 1 ≤ n' ∧ sackAgreed (proj tr) = true ∧
        (u' < seq.FAR.val → (x.t : Rat) + roundTripAt a tr tr.length ≤ (u' : Rat)) ∧
        una ≤ last') :
    SackRounds a (tr ++ [.sent x m]) n' u' una last' := by
  intro i s ho
  have hile := ho.le_of_snoc
  rcases Nat.lt_or_eq_of_le hile with hit | rfl
  · have ho' := ho.of_snoc_sent hit
    obtain ⟨c, sk, t, l⟩ := h i s ho'
    refine ⟨?_, ?_, ?_, hl l⟩
    · rw [specCount_snoc _ hile]
      split
      · rename_i hc
        rw [roundSendAt_snoc_sent x m hile] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have := (hcnt hc.1.1 hc.1.2 ho'.2.2.2.1).1
        omega
      · omega
    · rw [List.take_append_of_le_length hile]; exact sk
    · rw [roundTripAt_append hile]
      have : (u : Rat) ≤ (u' : Rat) := by exact_mod_cast hu
      intro finite
      exact le_trans (t (Nat.lt_of_le_of_lt hu finite)) this
  · obtain ⟨rfl, hs, hlen, hep⟩ := ho.of_snoc_sent_last
    obtain ⟨c, sk, t, l⟩ := hcnt hs hlen hep
    refine ⟨?_, ?_, ?_, l⟩
    · have := specCount_snoc_le (a := a) (tr := tr) (e := .sent s m) (Nat.le_refl _)
      rw [specCount_self] at this
      omega
    · rw [List.take_left' rfl]; exact sk
    · rw [roundTripAt_append (Nat.le_refl _)]; exact t

/-- Without SACK, across the first resend: a stream send with octets that starts at SND.UNA,
outstanding. -/
theorem PartialRounds.snoc_retx {n n' b una : Nat} {first notYet notYet' : Prop}
    (h : PartialRounds a tr n b una first notYet) (hfirst : first)
    (hs : streamSend a (proj tr) x.seg = true) (hl : 0 < x.seg.segLen)
    (hout : outstanding (sndState a (proj tr)) x.seg.header.seq = true)
    (hseq : x.seg.header.seq = UInt32.ofNat una)
    (hn : notYet' → notYet ∧ n + 1 ≤ n') :
    PartialRounds a (tr ++ [.sent x m]) n' b una False notYet' := by
  intro i s ho
  have hile := ho.le_of_snoc
  have hretx : ¬ NoRetx a (tr ++ [.sent x m]) i := by
    intro hno
    have := hno tr.length x m hile (by simp) (by rw [List.take_left' rfl]; exact hs) hl
    rw [List.take_left' rfl, hout] at this
    cases this
  have hold : i < tr.length → NoRetx a tr i := fun hit => (h i s (ho.of_snoc_sent hit)).2.2.1 hfirst
  refine ⟨fun hno => absurd hno hretx, ?_, False.elim, fun hny => ⟨?_, fun hno => absurd hno hretx⟩⟩
  · intro k z m' hik hget hs' hl' hout'
    by_cases hkt : k < tr.length
    · exfalso
      rw [List.getElem?_append_left hkt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hkt)] at hs' hout'
      rw [hold (by omega) k z m' hik hget hs' hl'] at hout'
      cases hout'
    · have hk : k = tr.length := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        rw [List.length_append, List.length_singleton] at this
        omega
      subst hk
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
      cases hget
      exact hseq
  · obtain ⟨hny0, hn'⟩ := hn hny
    have hle := specCount_snoc_le (a := a) (tr := tr) (e := .sent x m) hile
    rcases Nat.lt_or_eq_of_le hile with hit | rfl
    · have := ((h i s (ho.of_snoc_sent hit)).2.2.2 hny0).1
      omega
    · rw [specCount_self] at hle
      omega

/-- Without SACK, across a send of new sequence space before the episode's first partial ACK,
with the budget's room and one send already counted. -/
theorem PartialRounds.snoc_new {n n' b una : Nat} {first first' notYet notYet' : Prop}
    (h : PartialRounds a tr n b una first notYet)
    (hout : outstanding (sndState a (proj tr)) x.seg.header.seq = false)
    (hny : notYet) (hlt : n < b) (hpos : 1 ≤ n) (hn : n + 1 ≤ n') (hf : first' → first) :
    PartialRounds a (tr ++ [.sent x m]) n' b una first' notYet' := by
  intro i s ho
  have hile := ho.le_of_snoc
  have hle := specCount_snoc_le (a := a) (tr := tr) (e := .sent x m) hile
  have hnew : ∀ k z m', (tr ++ [Entry.sent x m])[k]? = some (.sent z m') → ¬ k < tr.length →
      outstanding (sndState a (proj ((tr ++ [Entry.sent x m]).take k))) z.seg.header.seq = false := by
    intro k z m' hget hkt
    have hk : k = tr.length := by
      have := (List.getElem?_eq_some_iff.mp hget).1
      rw [List.length_append, List.length_singleton] at this
      omega
    subst hk
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
    cases hget
    rw [List.take_left' rfl]
    exact hout
  rcases Nat.lt_or_eq_of_le hile with hit | rfl
  · obtain ⟨c1, r, f, ny⟩ := h i s (ho.of_snoc_sent hit)
    obtain ⟨d1, d2⟩ := ny hny
    refine ⟨fun hno => ?_, ?_, fun h' => (f (hf h')).snoc_sent (fun _ _ => hout),
      fun _ => ⟨by omega, fun hno => ?_⟩⟩
    · have := d2 hno.of_snoc; omega
    · intro k z m' hik hget hs' hl' hout'
      by_cases hkt : k < tr.length
      · rw [List.getElem?_append_left hkt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hkt)] at hs' hout'
        exact r k z m' hik hget hs' hl' hout'
      · rw [hnew k z m' hget hkt] at hout'; cases hout'
    · have := d2 hno.of_snoc; omega
  · rw [specCount_self] at hle
    refine ⟨fun _ => by omega, ?_, fun _ => ?_, fun _ => ⟨by omega, fun _ => by omega⟩⟩
    · intro k z m' hik hget hs' hl' hout'
      rw [hnew k z m' hget (by omega)] at hout'; cases hout'
    · intro k z m' hik hget hs' hl'
      exact hnew k z m' hget (by omega)

/-- Without SACK, across a send the rounds do not count (no octets, or not of the stream). -/
theorem PartialRounds.snoc_uncounted {n n' b una : Nat} {first first' notYet notYet' : Prop}
    (h : PartialRounds a tr n b una first notYet)
    (hx : ¬ (streamSend a (proj tr) x.seg = true ∧ 0 < x.seg.segLen))
    (hf : first' → first) (hny : notYet' → notYet) (hn : n ≤ n') :
    PartialRounds a (tr ++ [.sent x m]) n' b una first' notYet' := by
  intro i s ho
  have hile := ho.le_of_snoc
  rcases Nat.lt_or_eq_of_le hile with hit | rfl
  · obtain ⟨c1, r, f, ny⟩ := h i s (ho.of_snoc_sent hit)
    have hx' : streamSend a (proj tr) x.seg = true → 0 < x.seg.segLen →
        outstanding (sndState a (proj tr)) x.seg.header.seq = false :=
      fun h1 h2 => absurd ⟨h1, h2⟩ hx
    rw [specCount_snoc_uncounted hile hx]
    refine ⟨fun hno => c1 hno.of_snoc, ?_, fun h' => (f (hf h')).snoc_sent hx', fun h' => ?_⟩
    · intro k z m' hik hget hs' hl' hout'
      by_cases hkt : k < tr.length
      · rw [List.getElem?_append_left hkt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hkt)] at hs' hout'
        exact r k z m' hik hget hs' hl' hout'
      · exfalso
        have hk : k = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hget).1
          rw [List.length_append, List.length_singleton] at this
          omega
        subst hk
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
        cases hget
        rw [List.take_left' rfl] at hs'
        exact hx ⟨hs', hl'⟩
    · obtain ⟨d1, d2⟩ := ny (hny h')
      exact ⟨by omega, fun hno => by have := d2 hno.of_snoc; omega⟩
  · obtain ⟨rfl, hs, hlen, -⟩ := ho.of_snoc_sent_last
    exact absurd ⟨hs, hlen⟩ hx

/-- **`RecoveryRoundOk` after a send**, from the room every open round of the active episode
has for it under the row's budget, itself at most the episode's. -/
theorem recoveryRoundOk_snoc_of_rounds {b : Nat}
    (hLR : RecoveryRoundOk a tr tcpEndpointConfig.rto)
    (hbud : ∀ ep, (lossEpisode a tr).1 = some ep → b ≤ max (ep.segments / 2) 1)
    (hrounds : streamSend a (proj tr) x.seg = true → 0 < x.seg.segLen →
      (lossEpisode a tr).1.isSome = true → ∀ i s, OpenRound a tr i s → specCount a tr i + 1 ≤ b) :
    RecoveryRoundOk a (tr ++ [.sent x m]) tcpEndpointConfig.rto := by
  refine recoveryRoundOk_snoc_sent hLR ?_
  intro i s n ep hget hs hl hep hopen hcounts
  have hit : i < tr.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [roundSendAt_snoc_sent x m (Nat.le_of_lt hit)] at hcounts
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcounts
  obtain ⟨⟨hsx, hlx⟩, hmark⟩ := hcounts
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (lossEpisodeStart_isSome a (tr.take i) (by rw [hep]; rfl))
  have hsome : (lossEpisode a tr).1.isSome = true :=
    lossEpisode_isSome_of_start a tr (hmark.trans hq)
  have heq := lossEpisode_eq_of_start_eq a tr i (Nat.le_of_lt hit) hsome hmark.symm
  rw [hep] at heq
  exact le_trans (hrounds hsx hlx hsome i s ⟨⟨n, hget⟩, hs, hl, hsome, hmark.symm, hopen⟩)
    (hbud ep heq.symm)

end Log

/-- Unchanged round fields preserve the bound when the log adds entries without sends,
including a transition between states that both have a four-tuple. -/
theorem specRound_append_kept {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {es : List (Entry Msg)}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : RoundColdKept row after)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ es)
    (establishedBefore : established next.agreed next.proto = true →
      established inc.agreed inc.proto = true)
    (episodeBefore : (lossEpisode next.agreed (entries next.log)).1.isSome = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (noSends : ∀ e ∈ es, ∀ tx m, e ≠ .sent tx m) :
    SpecRound after next := by
  intro four establishedNow episode fast
  obtain ⟨sack, partialRounds⟩ := prior (fourBefore four) (establishedBefore establishedNow)
    (episodeBefore episode) (recovery ▸ fast)
  obtain ⟨sent, deadline, last, phase, budget⟩ := cold
  rw [repair, una, sent, deadline, last, phase, budget, resend, agreement, history]
  refine ⟨fun h => (sack h).append_quiet noSends (Nat.le_refl _) (Nat.le_refl _) id, ?_⟩
  intro h
  obtain ⟨notLost, firstOwed, rounds⟩ := partialRounds h
  exact ⟨notLost, firstOwed, rounds.append_quiet noSends (Nat.le_refl _) id id (Nat.le_refl _)⟩

end TcpLayerTopRowRecovery
