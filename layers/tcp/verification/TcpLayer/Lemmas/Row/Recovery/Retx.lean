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
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard

/-! # HighRxt and the lost-segment resend (`RxtHigh`, `LostFast`)

Two row clauses carried in `RowRecovery` for the resends of a loss episode:

* `RxtHigh`: in an open loss episode, every position from SND.UNA to SND.MAX that the
  episode resent (`episodeRetransmitted`) lies below `HighRxt` (`send_cold.rxt`, RFC 6675
  section 5 step C.2), or it is the FIN at SND.UNA or at `HighRxt` (a FIN-only resend leaves
  `HighRxt`: `output.rs` `resent` returns early when no octet went).
* `LostFast`: a `Lost` resend (RFC 6675 `NextSeg` rule 1) with data outstanding is owed only in
  fast recovery:
  `arrive.rs` `sack_recovery` sets it there, and every exit from fast recovery (a full
  acknowledgment, the retransmission timeout) sets the resend to `No` or `First`.

The log side: an appended entry that is no send leaves `episodeRetransmitted` as it was or
clears it (`episodeRetransmitted_snoc`), so `RxtHigh` carries across any such entries for a
row that keeps the parts it reads (`RxtHigh.append_nosent`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- HighRxt bounds the positions the open loss episode resent, except a FIN at SND.UNA or at
HighRxt. -/
def RxtHigh {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
    ∀ z, row.send.una.val ≤ z → z < row.send.max.val →
      episodeRetransmitted inc.agreed (entries inc.log) (UInt32.ofNat z) = true →
      z < row.send_cold.rxt.val ∨
        (∃ p, row.send.fin = .Sent p ∧ p.val = z ∧
          (z = row.send.una.val ∨ z = row.send_cold.rxt.val))

/-- A `Lost` resend owed with data outstanding is owed only in fast recovery. -/
def LostFast {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.send.una.val < row.send.max.val →
    row.incarnation.resend = .Lost → row.congestion.recovery = .Fast

/-! ## The log side -/

/-- `episodeRetransmitted` after one more entry. -/
theorem episodeRetransmitted_snoc (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) :
    episodeRetransmitted a (tr ++ [e]) y =
      if (lossEpisode a tr).1.isNone then false
      else match e with
        | .sent z _ => episodeRetransmitted a tr y || retransmits a (proj tr) z.seg y
        | _ => episodeRetransmitted a tr y := by
  unfold episodeRetransmitted
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  cases e <;> rfl

/-- An entry that is no send of the stream (an <RST> at most): a position resent in the episode
after it was resent in the episode before it, and an episode was open before it. -/
theorem episodeRetransmitted_snoc_rst {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {y : UInt32} (rst : ∀ s n, e = .sent s n → s.seg.header.flags.rst = true)
    (h : episodeRetransmitted a (tr ++ [e]) y = true) :
    (lossEpisode a tr).1.isSome = true ∧ episodeRetransmitted a tr y = true := by
  rw [episodeRetransmitted_snoc] at h
  cases hep : (lossEpisode a tr).1 with
  | none => simp [hep] at h
  | some ep =>
    simp only [hep, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    cases e with
    | sent s n =>
      have hr := rst s n rfl
      simp only [retransmits, streamSend, hr, Bool.not_true, Bool.false_and, Bool.or_false] at h
      exact h
    | _ => exact h

/-- Entries that are no sends of the stream: as `episodeRetransmitted_snoc_rst`. -/
theorem episodeRetransmitted_append_rst {a : Agreed} {tr : List (Entry Msg)}
    {es : List (Entry Msg)} {y : UInt32}
    (rst : ∀ e ∈ es, ∀ s n, e = .sent s n → s.seg.header.flags.rst = true)
    (h : episodeRetransmitted a (tr ++ es) y = true) :
    episodeRetransmitted a tr y = true ∧ (es ≠ [] → (lossEpisode a tr).1.isSome = true) := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨by simpa using h, fun ne => absurd rfl ne⟩
  | append_singleton es e ih =>
    rw [← List.append_assoc] at h
    obtain ⟨hep, h1⟩ := episodeRetransmitted_snoc_rst (rst e (by simp)) h
    obtain ⟨h0, hne⟩ := ih (fun e' he' => rst e' (by simp [he'])) h1
    refine ⟨h0, fun _ => ?_⟩
    by_cases es0 : es = []
    · subst es0; simpa using hep
    · exact hne es0

/-- An entry that is no send: a position resent in the episode after it was resent in the
episode before it, and an episode was open before it. -/
theorem episodeRetransmitted_snoc_nosent {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {y : UInt32} (nosent : ∀ s n, e ≠ .sent s n)
    (h : episodeRetransmitted a (tr ++ [e]) y = true) :
    (lossEpisode a tr).1.isSome = true ∧ episodeRetransmitted a tr y = true := by
  rw [episodeRetransmitted_snoc] at h
  cases hep : (lossEpisode a tr).1 with
  | none => simp [hep] at h
  | some ep =>
    simp only [hep, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    cases e with
    | sent s n => exact absurd rfl (nosent s n)
    | _ => exact h

/-- Entries that are no sends: a position resent in the episode after them was resent in the
episode before them, and with at least one entry an episode was open before them. -/
theorem episodeRetransmitted_append_nosent {a : Agreed} {tr : List (Entry Msg)}
    {es : List (Entry Msg)} {y : UInt32} (nosent : ∀ e ∈ es, ∀ s n, e ≠ .sent s n)
    (h : episodeRetransmitted a (tr ++ es) y = true) :
    episodeRetransmitted a tr y = true ∧ (es ≠ [] → (lossEpisode a tr).1.isSome = true) := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨by simpa using h, fun ne => absurd rfl ne⟩
  | append_singleton es e ih =>
    rw [← List.append_assoc] at h
    obtain ⟨hep, h1⟩ := episodeRetransmitted_snoc_nosent (nosent e (by simp)) h
    obtain ⟨h0, hne⟩ := ih (fun e' he' => nosent e' (by simp [he'])) h1
    refine ⟨h0, fun _ => ?_⟩
    by_cases es0 : es = []
    · subst es0; simpa using hep
    · exact hne es0

/-- With no loss episode open after `T`, no position is resent in the episode after one or more
further entries that are no sends. -/
theorem episodeRetransmitted_false_of_closed {a : Agreed} {T es : List (Entry Msg)} {y : UInt32}
    (closed : (lossEpisode a T).1 = none) (ne : es ≠ [])
    (nosent : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) : episodeRetransmitted a (T ++ es) y = false := by
  induction es using List.reverseRecOn with
  | nil => exact absurd rfl ne
  | append_singleton es e ih =>
    rw [← List.append_assoc, episodeRetransmitted_snoc]
    by_cases es0 : es = []
    · subst es0
      simp [closed]
    · cases hep : (lossEpisode a (T ++ es)).1 with
      | none => simp
      | some ep =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        have h0 := ih es0 (fun e' he' => nosent e' (by simp [he']))
        cases e with
        | sent s n => exact absurd rfl (nosent _ (by simp) s n)
        | _ => exact h0

/-- After a retransmission timeout no loss episode is open. -/
theorem lossEpisode_fst_snoc_timer (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    (lossEpisode a (tr ++ [.timerExpired t])).1 = none := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

/-- A row part kept by a step whose new row is written as the old one with other fields
changed, or given by an equation in context. -/
macro "rr_keep" : tactic =>
  `(tactic| first | rfl | assumption | (subst_vars; rfl) | (simp only [*]))

/-- The R1 reported mark and the report switch kept by a step whose new row is written as the
old one with other fields changed, or with equations in context. -/
macro "rr_adv" : tactic =>
  `(tactic| first | exact fun _ a s => ⟨a, s⟩ | (intro _ a s; simp only [*] at a s; exact ⟨a, s⟩))

/-! ## Frames -/

theorem RxtHigh.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RxtHigh row inc := fun f => absurd f h

/-- Nothing outstanding: no position to bound. -/
theorem RxtHigh.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.una.val) : RxtHigh row inc :=
  fun _ _ _ lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.not_lt.mpr h)

/-- No loss episode open. -/
theorem RxtHigh.of_noEp {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : (lossEpisode inc.agreed (entries inc.log)).1 = none) : RxtHigh row inc :=
  fun _ ep => by rw [h] at ep; cases ep

/-- Nothing resent in the open episode. -/
theorem RxtHigh.of_noEp' {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ z, episodeRetransmitted inc.agreed (entries inc.log) z = false) : RxtHigh row inc :=
  fun _ _ z _ _ hz => by rw [h] at hz; cases hz

/-- The row frame: a row that keeps (or narrows) what the clause reads. SND.UNA may move up,
SND.MAX down; HighRxt and a sent FIN are kept. -/
theorem RxtHigh.of_step {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RxtHigh row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row'.send.max.val ≤ row.send.max.val)
    (fin : ∀ p, row.send.fin = .Sent p → row'.send.fin = .Sent p)
    (rxt : row'.send_cold.rxt = row.send_cold.rxt) :
    RxtHigh row' inc := by
  intro hf hep z lo hi hz
  rw [una] at lo
  rcases h (four hf) hep z lo (Nat.lt_of_lt_of_le hi smax) hz with l | ⟨p, hp, pz, e⟩
  · exact Or.inl (by rw [rxt]; exact l)
  · exact Or.inr ⟨p, fin p hp, pz, by rw [una, rxt]; exact e⟩

/-- **The log frame.** Entries that are no sends keep the clause for the same row. -/
theorem RxtHigh.append_nosent {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RxtHigh row inc) (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (nosent : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) : RxtHigh row inc' := by
  intro hf hep' z lo hi hz
  rw [agreed, log] at hz
  obtain ⟨hz0, hne⟩ := episodeRetransmitted_append_nosent nosent hz
  by_cases es0 : es = []
  · subst es0
    rw [agreed, log, List.append_nil] at hep'
    exact h hf hep' z lo hi hz0
  · exact h hf (hne es0) z lo hi hz0

/-- **The log frame with <RST> sends.** Entries that are no sends of the stream keep the clause
for the same row. -/
theorem RxtHigh.append_rst {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RxtHigh row inc) (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (rst : ∀ e ∈ es, ∀ s n, e = .sent s n → s.seg.header.flags.rst = true) : RxtHigh row inc' := by
  intro hf hep' z lo hi hz
  rw [agreed, log] at hz
  obtain ⟨hz0, hne⟩ := episodeRetransmitted_append_rst rst hz
  by_cases es0 : es = []
  · subst es0
    rw [agreed, log, List.append_nil] at hep'
    exact h hf hep' z lo hi hz0
  · exact h hf (hne es0) z lo hi hz0

theorem LostFast.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : ¬ HasFourTuple row.state) : LostFast row := fun f => absurd f h

/-- No `Lost` resend owed. -/
theorem LostFast.of_not_lost {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.resend ≠ .Lost) : LostFast row := fun _ _ l => absurd l h

/-- Nothing outstanding. -/
theorem LostFast.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.send.max.val ≤ row.send.una.val) : LostFast row :=
  fun _ lt => absurd (Nat.lt_of_lt_of_le lt h) (Nat.lt_irrefl _)

/-- In fast recovery. -/
theorem LostFast.of_fast {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.congestion.recovery = .Fast) : LostFast row := fun _ _ _ => h

/-- The row frame. -/
theorem LostFast.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : LostFast row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (recovery : row'.congestion.recovery = row.congestion.recovery) : LostFast row' :=
  fun hf lt l => by
    rw [recovery]
    exact h (four hf) (by rw [← una, ← smax]; exact lt) (by rw [← resend]; exact l)

end TcpLayerTopRowRecovery
