module

public import TcpLayer.Lemmas.Sack.Recovery.Helpers
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.TsByteRoom
import TcpLayer.Effect.Output.StampHeld
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Arrive.SackRecovery
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerScoreboard

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

public section

namespace TcpLayerSackRecovery

/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

variable {B E : Type}
  (rB : core.convert.AsRef B (Slice U8)) (mB : core.convert.AsMut B (Slice U8))
  (rE : core.convert.AsRef E (Slice assemble.Run))
  (mE : core.convert.AsMut E (Slice assemble.Run))


/-- RFC 6675 section 4, `NextSeg` rule (1), and RFC 5681 section 2: a
segment `plan_lost` answers, on a scoreboard that is `Apart` and within
`una ≤ start`, `stop ≤ max` (under the storage law `PoolProofs.Lawful` for
the scoreboard's storage), starts at the smallest octet that meets rule
(1) and is "one segment of up to SMSS octets" (`NextSeg1Ok`); none of its
octets is SACKed; and it lies in cwnd ("the sum of the highest
acknowledged sequence number and the minimum of cwnd and rwnd"). Its
length is positive because the send buffer holds every octet sent and not
acknowledged, but for a FIN (`hbuf`), and `send_mss` is positive; it is at
most SMSS because `send_mss` is at most the congestion control's `mss`. -/
theorem plan_lost_rfc (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.incarnation.send.una.val ≤ r.1 ∧ r.2 ≤ c.incarnation.send.max.val)
    (_hbuf : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ c.send_buffer.len.val + 1)
    (hmss0 : 0 < c.incarnation.agreed.send_mss.val)
    (hmss : c.incarnation.agreed.send_mss.val ≤ c.incarnation.congestion.mss.val)
    (noDrops : c.sacked.dropped = 0#u64) :
    NextSeg1Ok board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val c.incarnation.send.una.val
      c.incarnation.send.max.val c.incarnation.send_cold.rxt.val pl.seq.val pl.text.val ∧
    (∀ s, pl.seq.val ≤ s → s < pl.seq.val + pl.text.val →
      sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val := by
  have zero : c.sacked.dropped.val = 0 := congrArg UScalar.val noDrops
  simpa only [zero, nextSeg1OkKept_zero] using
    plan_lost_kept rB mB rE mE lw c pl h hap hin hmss0 hmss


/-- RFC 6675 section 4, `NextSeg` rule (1), and RFC 5681 section 2: when
`plan_lost` answers none, either no octet meets rule (1), or the segment
the rule names (from the smallest octet that meets it, at most `send_mss`
octets, none SACKed) does not lie in cwnd. -/
theorem plan_lost_none_rfc (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E)
    (h : output.Conn.plan_lost rB mB rE mE c = ok none)
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.incarnation.send.una.val ≤ r.1 ∧ r.2 ≤ c.incarnation.send.max.val)
    (_hbuf : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ c.send_buffer.len.val + 1)
    (hmss0 : 0 < c.incarnation.agreed.send_mss.val)
    (noDrops : c.sacked.dropped = 0#u64) :
    (∀ s, ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
      c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) ∨
    (∃ start text : Nat,
      Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val c.incarnation.send.una.val
        c.incarnation.send.max.val c.incarnation.send_cold.rxt.val start ∧
      (∀ s, s < start → ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧
        c.incarnation.congestion.mss.val c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) ∧
      text ≤ c.incarnation.agreed.send_mss.val ∧
      (∀ s, start ≤ s → s < start + text →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
      (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val < start + text ∨
       c.incarnation.send.una.val + c.incarnation.send.window.val ≤ start)) := by
  have zero : c.sacked.dropped.val = 0 := congrArg UScalar.val noDrops
  simpa only [zero, rule1Kept_zero] using
    plan_lost_none_kept rB mB rE mE lw c h hap hin _hbuf hmss0

/-! ## `sack_recovery`: the window and step C -/


/-- RFC 6675 section 5, steps B and C: after `sack_recovery`, on a
scoreboard that is `Apart` and within `una ≤ start`, `stop ≤ max` (under
the storage law `PoolProofs.Lawful` for the scoreboard's storage), and
with a positive SMSS, for the pipe `p` that `SetPipe ()` gives (`PipeOk`):
cwnd is the smaller of cwnd and `ssthresh + (flight - p)`, with `flight =
max - una`, and nothing else of the congestion state changes; a fast
retransmit owed stays owed and nothing else changes; otherwise the lost
segments are owed exactly when "cwnd - pipe >= 1 SMSS" (`RoomOk`, with
ssthresh, the cwnd of RFC 6675 in loss recovery) and some octet meets
`NextSeg` rule (1), with the room `ssthresh - p`, and no segment is owed
when not. No other field changes. -/
theorem sack_recovery_rfc (lw : PoolProofs.Lawful rE mE) (c c' : conn.Conn B E)
    (h : arrive.Conn.sack_recovery rB mB rE mE c = ok c')
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.incarnation.send.una.val ≤ r.1 ∧ r.2 ≤ c.incarnation.send.max.val)
    (hmss : 0 < c.incarnation.congestion.mss.val)
    (noDrops : c.sacked.dropped = 0#u64) :
    ∀ p, PipeOk board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
        c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val p →
      c'.incarnation.congestion = { c.incarnation.congestion with cwnd := c'.incarnation.congestion.cwnd } ∧
      c'.incarnation.congestion.cwnd.val =
        min c.incarnation.congestion.cwnd.val
          (c.incarnation.congestion.ssthresh.val + (c.incarnation.send.max.val - c.incarnation.send.una.val - p)) ∧
      (c.incarnation.resend = conn.Resend.First →
        c' = { c with incarnation := { c.incarnation with
          congestion := c'.incarnation.congestion,
          send_cold := { c.incarnation.send_cold with sack_resent := 0#u64 } } }) ∧
      (c.incarnation.resend ≠ conn.Resend.First →
        ((c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
            RoomOk c.incarnation.congestion.ssthresh.val p c.incarnation.congestion.mss.val ∧
            ∃ s, Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
              c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) →
          c' = { c with incarnation := { c.incarnation with
              resend := conn.Resend.Lost,
              congestion := c'.incarnation.congestion,
              send_cold := { c.incarnation.send_cold with room := c'.incarnation.send_cold.room, sack_resent := 0#u64 } } } ∧
          c'.incarnation.send_cold.room.val = c.incarnation.congestion.ssthresh.val - p) ∧
        (¬ (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
            RoomOk c.incarnation.congestion.ssthresh.val p c.incarnation.congestion.mss.val ∧
            ∃ s, Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.congestion.mss.val
              c.incarnation.send.una.val c.incarnation.send.max.val c.incarnation.send_cold.rxt.val s) →
          c' = { c with incarnation := { c.incarnation with
            resend := conn.Resend.No,
            congestion := c'.incarnation.congestion,
            send_cold := { c.incarnation.send_cold with sack_resent := 0#u64 } } })) := by
  have zero : c.sacked.dropped.val = 0 := congrArg UScalar.val noDrops
  simpa only [zero, pipeOkKept_zero, rule1Kept_zero] using
    sack_recovery_kept rB mB rE mE lw c c' h hap hin hmss

/-! ## `resent`: steps C.2, C.4 and C.5 -/


/-- RFC 5681 section 3.2, step 3 ("The lost segment starting at SND.UNA
MUST be retransmitted"), with the scoreboard of RFC 6675: the segment
`plan_first` answers, on a scoreboard that is `Apart` (under the storage
law `PoolProofs.Lawful` for the scoreboard's storage) and with `una ≤
max`, is at most `send_mss` octets and ends at or before `max`. With no
scoreboard runs, or with nothing sent again past `una` and `una` not
SACKed, it starts at `SND.UNA`. With runs, when some octet at or past
`max una (min rxt max)` and below `max` is not SACKed, it starts at the
first such octet and none of its octets is SACKed; when every such octet
is SACKed, it starts at `SND.UNA`. -/
theorem plan_first_rfc (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first rB mB rE mE c = ok (some pl))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hum : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) :
    pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val ∧
    ((c.sacked.len.val = 0 ∨
        (c.incarnation.send_cold.rxt.val ≤ c.incarnation.send.una.val ∧
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.incarnation.send.una.val = false)) →
      pl.seq = c.incarnation.send.una) ∧
    ((c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.next = c.incarnation.send.una ∧
        c.incarnation.send.una.val < c.incarnation.send.max.val ∧
        c.incarnation.congestion.recovery = .None ∧
        pl.seq = c.incarnation.send.una ∧ pl.text.val = 1) ∨
    (0 < c.sacked.len.val →
      (∀ s, max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) ≤ s →
        s < c.incarnation.send.max.val →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false →
        max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) ≤ pl.seq.val ∧
        pl.seq.val ≤ s ∧
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ pl.seq.val = false ∧
        ∀ t, pl.seq.val ≤ t → t < pl.seq.val + pl.text.val →
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ t = false) ∧
      ((∀ s, max c.incarnation.send.una.val (min c.incarnation.send_cold.rxt.val c.incarnation.send.max.val) ≤ s →
          s < c.incarnation.send.max.val →
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = true) →
        pl.seq = c.incarnation.send.una))) := by
  have hrun := (TcpEffect.plan_first_effect rB mB rE mE c (some pl)).mp h
  generalize hout : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .probe (mss := d0) (mss_ok := hd0) (probe := hc) .. =>
    obtain rfl := Option.some.inj hout
    obtain ⟨hd_le, _⟩ := data_mss_bounds rB mB rE mE _ d0 hd0
    dsimp only [TcpEffect.planFirstZeroWinProbe] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hw, hn⟩, hum'⟩, hrec_bool⟩, _⟩, hdpos⟩ := hc
    have hrec : c.incarnation.congestion.recovery = .None := by
      cases hrc : c.incarnation.congestion.recovery
      · rfl
      all_goals (rw [hrc] at hrec_bool; simp [TcpEffect.planFirstNotRecovering] at hrec_bool)
    have hd1 : 0 < d0.val := hdpos
    have hum'' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum'
    refine ⟨?_, ?_, fun _ => rfl, Or.inl ⟨hw, hn, hum'', hrec, rfl, rfl⟩⟩
    · show (1#u64).val ≤ _
      have : d0.val ≤ c.agreed.send_mss.val := hd_le
      simp only [conn.Conn.agreed] at this
      simp; omega
    · show c.incarnation.send.una.val + (1#u64).val ≤ _
      simp; omega
  | .dropped .. => cases hout
  | .planned (mss := dm) (rxtClamped := i) (fromSeq := frm) (hStart := hs) (hEnd := he)
      (start := start) (avail := avail) (availMss := i0) (text := i1) (p := p)
      (mss_ok := hdm) (rxt_ok := hi) (from_ok := hfrm) (hole_ok := hhole) (span := hspan)
      (min1_ok := hi0) (min2_ok := hi1) (again_ok := hp) .. =>
    have hpl_eq : p = pl := (Option.some.inj hout).symm
    subst hpl_eq
    have hiv := TcpEffect.min64_val hi
    have hfrmv := TcpEffect.max64_val hfrm
    obtain ⟨hdm_le, _⟩ := data_mss_bounds rB mB rE mE c dm hdm
    have hi0v := TcpEffect.min64_val hi0
    have hi1v : i1.val ≤ min avail.val dm.val := by
      have := TcpEffect.min64_val hi1; omega
    obtain ⟨hseq, htext⟩ := plan_again_ok rB mB rE mE c start i1 p hp
    rw [runs_first_hole_eq rE mE lw] at hhole
    have hF := first_hole_rfc _ _ frm c.send.max hs he hhole hap
    match hspan with
    | .hole (holeLen := j3) (has_hole := hc) (hole_len_ok := hj3) (avail_ok := hj4) .. =>
      rw [hseq, htext]
      dsimp only [TcpEffect.planFirstHasHole] at hc
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      have hlen : 0 < c.sacked.len.val := hc.1
      have hlt : hs.val < he.val := hc.2
      have hj3v := sub_ok he hs j3 hj3
      have hj4v := TcpEffect.min64_val hj4
      simp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.agreed] at *
      rcases hF with ⟨_, e1, e2⟩ | ⟨f1, f2, f3, f4⟩
      · omega
      rcases f4 with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
      swap
      · omega
      refine ⟨by omega, by omega, ?_, Or.inr (fun _ => ⟨?_, ?_⟩)⟩
      · intro hh
        rcases hh with h0 | ⟨hr, hu⟩
        · omega
        · have hsu : hs.val = c.incarnation.send.una.val := by
            by_contra hne
            have hsk := f3 c.incarnation.send.una.val (by omega) (by omega)
            rw [hu] at hsk
            cases hsk
          exact UScalar.eq_of_val_eq hsu
      · intro s0 h1 h2 h3
        refine ⟨by omega, ?_, g3 hs.val (Nat.le_refl _) g1, fun t ht1 ht2 => g3 t ht1 (by omega)⟩
        by_contra hne
        have hsk := f3 s0 (by omega) (by omega)
        rw [h3] at hsk
        cases hsk
      · intro hall
        have hsk := hall hs.val (by omega) (by omega)
        rw [g3 hs.val (Nat.le_refl _) g1] at hsk
        cases hsk
    | .no_hole (sent := k1) (no_hole := hc) (sent_ok := hk1) (avail_ok := hk3) =>
      rw [hseq, htext]
      have hc' : ¬ (0 < c.sacked.len.val ∧ hs.val < he.val) := by
        intro ⟨h1, h2⟩
        have ht : TcpEffect.planFirstHasHole c hs he = true := by
          dsimp only [TcpEffect.planFirstHasHole]
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨h1, h2⟩
        rw [ht] at hc
        cases hc
      have hk1v := sub0_val hk1
      have hk3v := TcpEffect.min64_val hk3
      simp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.agreed] at *
      refine ⟨by omega, by omega, fun _ => trivial, Or.inr (fun hlen => ⟨?_, fun _ => trivial⟩)⟩
      intro s0 h1 h2 h3
      exfalso
      rcases hF with ⟨e0, _, _⟩ | ⟨f1, f2, f3, f4⟩
      · omega
      rcases f4 with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
      · exact hc' ⟨hlen, g1⟩
      · have hsk := f3 s0 (by omega) (by omega)
        rw [h3] at hsk
        cases hsk

/-! ## `plan_owed`: which segment is owed -/

/-- RFC 6675 section 5, step C, and RFC 5681 section 3.2, step 3: when
lost segments are owed (`Resend.Lost`), `plan_owed` answers the segment of
`plan_lost` when it has one, and exactly what `plan_new` answers when it
has none; otherwise it answers the segment of `plan_first` when it has one,
and `plan_new` when it has none. -/
theorem plan_owed_rfc (c : conn.Conn B E) (hts : c.agreed.stamps = conn.Stamps.Off) :
    (c.resend = conn.Resend.Lost →
      ∀ pl, output.Conn.plan_lost rB mB rE mE c = ok (some pl) →
        output.Conn.plan_owed rB mB rE mE c = ok (output.Planned.Segment pl)) ∧
    (c.resend = conn.Resend.Lost →
      output.Conn.plan_lost rB mB rE mE c = ok none →
        output.Conn.plan_owed rB mB rE mE c = output.Conn.plan_new rB mB rE mE c) ∧
    (c.resend ≠ conn.Resend.Lost →
      ∀ pl, output.Conn.plan_first rB mB rE mE c = ok (some pl) →
        output.Conn.plan_owed rB mB rE mE c = ok (output.Planned.Segment pl)) := by
  have hroom : output.Conn.ts_byte_room rB mB rE mE c = ok seq.FAR :=
    (TcpEffect.ts_byte_room_effect rB mB rE mE c seq.FAR).mpr (.stamps_off hts)
  have hnot_gt : ∀ p : output.Plan, ((p.text > 0#u64) && (p.text > seq.FAR)) = false := by
    intro p
    have hle : ¬ (p.text > seq.FAR) := by
      show ¬ (seq.FAR.val < p.text.val)
      have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have hb := p.text.hBounds
      simp only [UScalarTy.numBits, UScalar.cMax] at hb
      omega
    simp [hle]
  have hheld : ∀ p : output.Plan, output.Conn.stamp_held rB mB rE mE c p = ok false := fun p => by
    have hr := (TcpEffect.stamp_held_effect rB mB rE mE c p _).mpr (.mk hroom)
    rw [hnot_gt p] at hr
    exact hr
  refine ⟨fun hr pl hl => ?_, fun hr hl => ?_, fun hr pl hf => ?_⟩
  · have hres := (TcpEffect.plan_resend_effect rB mB rE mE c (some pl)).mpr (.lost hr hl)
    exact (TcpEffect.plan_owed_effect rB mB rE mE c (.Segment pl)).mpr (.direct hres (hheld pl))
  · have hres := (TcpEffect.plan_resend_effect rB mB rE mE c none).mpr (.lost hr hl)
    exact TcpEffect.plan_owed_of_resend_none rB mB rE mE hres
  · have hres := (TcpEffect.plan_resend_effect rB mB rE mE c (some pl)).mpr (.first hr hf)
    exact (TcpEffect.plan_owed_effect rB mB rE mE c (.Segment pl)).mpr (.direct hres (hheld pl))

/-! ## Witnesses

A connection in loss recovery over the example table of
`TcpLayerScoreboard` (one run, `[12, 20)`): `una = 10`, `max = 24`,
nothing sent again (`rxt = 10`), SMSS and `send_mss` 2, ssthresh 6, a send
buffer of 14 octets, SACK agreed. Every field the functions do not read is
that of any connection `c0`, so each witness holds from any connection.
The octets 10 and 11 are lost, pipe is 4, and the room is `6 - 4 = 2`: one
segment. -/

section Witnesses

/-- Storage that is a slice of runs: `AsRef` shows it as it is. -/
@[expose] def runsRef : core.convert.AsRef (Slice assemble.Run) (Slice assemble.Run) :=
  ⟨fun s => ok s⟩

/-- Storage that is a slice of runs: `AsMut` shows it as it is. -/
@[expose] def runsMut : core.convert.AsMut (Slice assemble.Run) (Slice assemble.Run) :=
  ⟨fun s => ok (s, fun y => y)⟩

/-- A slice of runs keeps the storage law. -/
@[expose] def runsLawful : PoolProofs.Lawful runsRef runsMut where
  view := fun s => s
  as_ref := fun _ => rfl
  as_mut := fun _ => ⟨fun y => y, rfl, fun _ _ => rfl⟩

/-- A send buffer on a slice of octets. -/
@[expose] def bufRef : core.convert.AsRef (Slice U8) (Slice U8) := ⟨fun s => ok s⟩

/-- A send buffer on a slice of octets. -/
@[expose] def bufMut : core.convert.AsMut (Slice U8) (Slice U8) := ⟨fun s => ok (s, fun y => y)⟩

/-- The example connection: `c0` with the loss recovery state above, the
segment owed `r` and the congestion window `cwnd`. -/
@[expose] def exConn (c0 : conn.Conn (Slice U8) (Slice assemble.Run)) (r : conn.Resend)
    (cwnd : U64) : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { c0 with
    incarnation := { c0.incarnation with
      cold_mask := 0#u8
      resend := r
      send :=
        { c0.send with
          una := 10#u64, max := 24#u64, window := 20#u64, fin := conn.Fin.None }
      send_cold :=
        { c0.send_cold with
          rxt := 10#u64, room := 2#u64, sack_resent := 0#u64,
          ep_seg_budget := 2#u64, ep_seg_sent := 0#u64 }
      congestion :=
        { c0.congestion with
          cwnd := cwnd, ssthresh := 6#u64, mss := 2#u64, repair := congestion.Repair.Sack }
      agreed := { c0.agreed with send_mss := 2#u64, stamps := conn.Stamps.Off } }
    send_buffer := { c0.send_buffer with len := 14#usize }
    sacked := { rows := exRows, len := 1#usize, dropped := 0#u64 } }

variable (c0 : conn.Conn (Slice U8) (Slice assemble.Run)) (r : conn.Resend) (w : U64)

/-- The example's scoreboard is `Apart`. -/
theorem ex_apart :
    Apart board⟦runsLawful.view (exConn c0 r w).sacked.rows, (exConn c0 r w).sacked.len⟧ :=
  witness_apart

/-- The example's run lies in `una ≤ start` and `stop ≤ max`. -/
theorem ex_within :
    ∀ q ∈ board⟦runsLawful.view (exConn c0 r w).sacked.rows, (exConn c0 r w).sacked.len⟧,
      (exConn c0 r w).send.una.val ≤ q.1 ∧ q.2 ≤ (exConn c0 r w).send.max.val :=
  witness_within

/-- The example's send buffer holds the 14 octets from `una` to `max`. -/
theorem ex_buffer :
    (exConn c0 r w).send.max.val - (exConn c0 r w).send.una.val ≤
      (exConn c0 r w).send_buffer.len.val + 1 := by
  simp [exConn]

theorem ex_send_mss_pos : 0 < (exConn c0 r w).agreed.send_mss.val := by
  simp [exConn]

theorem ex_send_mss_le :
    (exConn c0 r w).agreed.send_mss.val ≤ (exConn c0 r w).congestion.mss.val := by
  simp [exConn]

theorem ex_mss_pos : 0 < (exConn c0 r w).congestion.mss.val := by
  simp [exConn]

theorem ex_una_le_max : (exConn c0 r w).send.una.val ≤ (exConn c0 r w).send.max.val := by
  simp [exConn]

private theorem sat_add_lit {x y z : U64} (h : x.val + y.val = z.val) :
    core.num.U64.saturating_add x y = z := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.saturating_add_val_eq]
  have hz : z.val ≤ UScalar.max .U64 := by scalar_tac
  omega

/-- `plan_lost` on the example with cwnd 8: it answers a segment. -/
theorem witness_plan_lost :
    ∃ pl, output.Conn.plan_lost bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 8#u64) = ok (some pl) := by
  let c := exConn c0 conn.Resend.Lost 8#u64
  let pl : output.Plan :=
    { seq := 10#u64, text := 2#u64, flags := TcpEffect.planAgainBaseFlags c 10#u64 2#u64 }
  have hfrm : seq.max64 c.incarnation.send.una c.incarnation.send_cold.rxt = ok 10#u64 := by
    simp [c, exConn, TcpEffect.max64_eq, TcpEffect.greater]
  have hedge : assemble.Runs.lost_edge runsRef runsMut c.sacked c.incarnation.congestion.mss =
      ok 12#u64 := by
    simp [c, exConn, runs_lost_edge_eq runsRef runsMut runsLawful, runsLawful, witness_lost_edge]
  have hhole : assemble.Runs.first_hole runsRef runsMut c.sacked 10#u64 12#u64 =
      ok (10#u64, 12#u64) := by
    simp [c, exConn, runs_first_hole_eq runsRef runsMut runsLawful, runsLawful, witness_first_hole]
  have hhas : ¬ (10#u64 ≥ 12#u64) := by decide
  have hoff : seq.sub0 10#u64 c.incarnation.send.una = ok 0#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp)]
  have hheld : seq.sub0 (UScalar.cast .U64 c.send_buffer.len) 0#u64 = ok 14#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, cast_lit (x := 14#usize) (z := 14#u64) (by simp),
      sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp)]
  have hroom : seq.sub0
      (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window) 10#u64 =
      ok 20#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq,
      sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
      sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp)]
  have hlen : 12#u64 - 10#u64 = ok 2#u64 := by
    simp [sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp)]
  have hmin1 : seq.min64 2#u64 14#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hmss : output.Conn.data_mss bufRef bufMut runsRef runsMut c = ok 2#u64 := by
    simpa [c, exConn] using
      TcpEffect.data_mss_hot bufRef bufMut runsRef runsMut c (by simp [c, exConn, conn.COLD_TX_eq])
  have hmin2 : seq.min64 2#u64 2#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have htext : seq.min64 2#u64 20#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hblk : TcpEffect.planLostBlocked c 10#u64 2#u64 = false := by
    simp [TcpEffect.planLostBlocked, c, exConn,
      sat_add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp),
      sat_add_lit (x := 10#u64) (y := 8#u64) (z := 18#u64) (by simp)]
  have hagain : output.Conn.plan_again bufRef bufMut runsRef runsMut c 10#u64 2#u64 = ok pl :=
    (TcpEffect.plan_again_effect bufRef bufMut runsRef runsMut c 10#u64 2#u64 pl).mpr
      (.not_sent (endSeq := 12#u64) (fun _ h => by simp [c, exConn] at h) (by obtain ⟨z, hz, hv⟩ := TcpLayerScoreboard.ok_of_spec (U64.add_spec (x := 10#u64) (y := 2#u64) (by scalar_tac)); have hz12 : z = 12#u64 := UScalar.eq_of_val_eq (by scalar_tac); subst hz12; exact hz))
  exact ⟨pl, (TcpEffect.plan_lost_effect bufRef bufMut runsRef runsMut c (some pl)).mpr
    (.planned hfrm hedge hhole hhas hoff hheld hroom hlen hmin1 hmss hmin2 htext hblk hagain)⟩

/-- `plan_lost_rfc` on the example: its hypotheses hold together. -/
example (pl : output.Plan)
    (h : output.Conn.plan_lost bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 8#u64) = ok (some pl)) :=
  plan_lost_rfc bufRef bufMut runsRef runsMut runsLawful _ pl h (ex_apart c0 _ _)
    (ex_within c0 _ _) (ex_buffer c0 _ _) (ex_send_mss_pos c0 _ _) (ex_send_mss_le c0 _ _) rfl

/-- `plan_lost` on the example with cwnd 0: the segment rule (1) names,
`[10, 12)`, does not lie in cwnd, and it answers none. -/
theorem witness_plan_lost_none :
    output.Conn.plan_lost bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 0#u64) = ok none := by
  let c := exConn c0 conn.Resend.Lost 0#u64
  have hfrm : seq.max64 c.incarnation.send.una c.incarnation.send_cold.rxt = ok 10#u64 := by
    simp [c, exConn, TcpEffect.max64_eq, TcpEffect.greater]
  have hedge : assemble.Runs.lost_edge runsRef runsMut c.sacked c.incarnation.congestion.mss =
      ok 12#u64 := by
    simp [c, exConn, runs_lost_edge_eq runsRef runsMut runsLawful, runsLawful, witness_lost_edge]
  have hhole : assemble.Runs.first_hole runsRef runsMut c.sacked 10#u64 12#u64 =
      ok (10#u64, 12#u64) := by
    simp [c, exConn, runs_first_hole_eq runsRef runsMut runsLawful, runsLawful, witness_first_hole]
  have hhas : ¬ (10#u64 ≥ 12#u64) := by decide
  have hoff : seq.sub0 10#u64 c.incarnation.send.una = ok 0#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp)]
  have hheld : seq.sub0 (UScalar.cast .U64 c.send_buffer.len) 0#u64 = ok 14#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq, cast_lit (x := 14#usize) (z := 14#u64) (by simp),
      sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp)]
  have hroom : seq.sub0
      (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window) 10#u64 =
      ok 20#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq,
      sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
      sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp)]
  have hlen : 12#u64 - 10#u64 = ok 2#u64 := by
    simp [sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp)]
  have hmin1 : seq.min64 2#u64 14#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hmss : output.Conn.data_mss bufRef bufMut runsRef runsMut c = ok 2#u64 := by
    simpa [c, exConn] using
      TcpEffect.data_mss_hot bufRef bufMut runsRef runsMut c (by simp [c, exConn, conn.COLD_TX_eq])
  have hmin2 : seq.min64 2#u64 2#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have htext : seq.min64 2#u64 20#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hblk : TcpEffect.planLostBlocked c 10#u64 2#u64 = true := by
    simp [TcpEffect.planLostBlocked, c, exConn,
      sat_add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp),
      sat_add_lit (x := 10#u64) (y := 0#u64) (z := 10#u64) (by simp)]
  exact (TcpEffect.plan_lost_effect bufRef bufMut runsRef runsMut c none).mpr
    (.blocked hfrm hedge hhole hhas hoff hheld hroom hlen hmin1 hmss hmin2 htext hblk)

/-- `plan_lost_none_rfc` on the example: its hypotheses hold together. -/
example :=
  plan_lost_none_rfc bufRef bufMut runsRef runsMut runsLawful _ (witness_plan_lost_none c0)
    (ex_apart c0 _ _) (ex_within c0 _ _) (ex_buffer c0 _ _) (ex_send_mss_pos c0 _ _) rfl

/-- `sack_recovery` on the example with nothing owed: pipe 4 leaves one
segment of room under ssthresh 6, and the lost segments are owed. -/
theorem witness_sack_recovery :
    ∃ c', arrive.Conn.sack_recovery bufRef bufMut runsRef runsMut
        (exConn c0 conn.Resend.No 8#u64) = ok c' ∧
      c'.resend = conn.Resend.Lost := by
  have hedge : assemble.Runs.lost_edge runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64).sacked
      (exConn c0 conn.Resend.No 8#u64).incarnation.congestion.mss = ok 12#u64 := by
    rw [runs_lost_edge_eq runsRef runsMut runsLawful]
    simpa [exConn, runsLawful] using witness_lost_edge
  have hpipe : assemble.Runs.pipe runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64).sacked 10#u64 24#u64 12#u64 10#u64 = ok 4#u64 := by
    rw [runs_pipe_eq runsRef runsMut runsLawful]
    simpa [exConn, runsLawful] using witness_pipe
  have hfl : congestion.flight 10#u64 24#u64 = ok 14#u64 := by
    rw [TcpEffect.Congestion.flight_eq]
    simp [TcpEffect.sub0_eq, sat_lit (x := 24#u64) (y := 10#u64) (z := 14#u64) (by simp)]
  have hsw : congestion.sack_window (exConn c0 conn.Resend.No 8#u64).incarnation.congestion
      14#u64 4#u64 = ok { (exConn c0 conn.Resend.No 8#u64).incarnation.congestion with cwnd := 8#u64 } := by
    have hsat : core.num.U64.saturating_add 6#u64 10#u64 = 16#u64 := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.saturating_add_val_eq]
      have h16 : (16#u64).val ≤ UScalar.max .U64 := by scalar_tac
      have h16v : (16#u64).val = 16 := rfl
      change min (UScalar.max .U64) (6 + 10) = 16
      omega
    have hwin := TcpEffect.Congestion.sack_window_of_sub0
      (c := (exConn c0 conn.Resend.No 8#u64).incarnation.congestion) (flight := 14#u64)
      (pipe := 4#u64) (diff := 10#u64)
      (by simp [TcpEffect.sub0_eq, sat_lit (x := 14#u64) (y := 4#u64) (z := 10#u64) (by simp)])
    simpa [exConn, hsat, TcpEffect.min64_eq, TcpEffect.lesser] using hwin
  have hneeded : (4#u64 + 2#u64 : Result U64) = ok 6#u64 :=
    add_lit (x := 4#u64) (y := 2#u64) (z := 6#u64) (by simp)
  have hfrom : seq.max64 10#u64 10#u64 = ok 10#u64 := by
    simp [TcpEffect.max64_eq, TcpEffect.greater]
  have hhole : assemble.Runs.first_hole runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64).sacked 10#u64 12#u64 = ok (10#u64, 12#u64) := by
    rw [runs_first_hole_eq runsRef runsMut runsLawful]
    simpa [exConn, runsLawful] using witness_first_hole
  have hroom : (6#u64 - 4#u64 : Result U64) = ok 2#u64 :=
    sub_lit (x := 6#u64) (y := 4#u64) (z := 2#u64) (by simp)
  exact ⟨_, (TcpEffect.sack_recovery_effect bufRef bufMut runsRef runsMut _ _).mpr
    (.resend_lost hedge hpipe hfl hsw (by simp [exConn]) (by simp [exConn]) hneeded (by simp [exConn])
      hfrom hhole (by decide) hroom), rfl⟩

/-- `sack_recovery_rfc` on the example: its hypotheses hold together. -/
example (c' : conn.Conn (Slice U8) (Slice assemble.Run))
    (h : arrive.Conn.sack_recovery bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.No 8#u64) = ok c') :=
  sack_recovery_rfc bufRef bufMut runsRef runsMut runsLawful _ c' h (ex_apart c0 _ _)
    (ex_within c0 _ _) (ex_mss_pos c0 _ _) rfl

/-- `resent` on the example for the segment `[10, 12)` sent again while
lost segments are owed: the room of 2 is used up, and none is owed. -/
theorem witness_resent :
    ∃ c', output.Conn.resent bufRef bufMut runsRef runsMut
        (exConn c0 conn.Resend.Lost 8#u64) 10#u64 2#u64 24#u64 = ok c' ∧
      c'.resend = conn.Resend.No := by
  let c := exConn c0 conn.Resend.Lost 8#u64
  let c' := TcpEffect.resentLostRow c 12#u64 2#u64 0#u64
  have hlt : decide (0#u64 < 2#u64) = true := decide_eq_true (by simp)
  have hres : c'.resend = conn.Resend.No := by
    simp [c', TcpEffect.resentLostRow, c, exConn, hlt]
  have hrun : TcpEffect.ResentRun c 10#u64 2#u64 24#u64 c' :=
    .other (by decide)
      (by simp [add_lit (x := 10#u64) (y := 2#u64) (z := 12#u64) (by simp)])
      (by simp [c, exConn])
      (by simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 2#u64) (y := 2#u64) (z := 0#u64) (by simp)])
  exact ⟨c', (TcpEffect.resent_effect bufRef bufMut runsRef runsMut c 10#u64 2#u64 24#u64 c').mpr
    hrun, hres⟩

/-- `assemble.first_hole` on the example table from 10 up to `max = 24`:
the hole `[10, 12)`. -/
theorem witness_first_hole_max :
    assemble.first_hole exRows 1#usize 10#u64 24#u64 = ok (10#u64, 12#u64) := by
  have hmin : seq.min64 12#u64 24#u64 = ok 12#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  exact (TcpEffect.first_hole_effect exRows 1#usize 10#u64 24#u64 (10#u64, 12#u64)).mpr <|
    .scan (by decide)
      (.done (.gap (run := { start := 12#u64, «end» := 20#u64 })
        (by decide) exRows_index (by decide) (by decide) hmin))

/-- `plan_first` on the example with a fast retransmit owed: it answers a
segment. -/
theorem witness_plan_first :
    ∃ pl, output.Conn.plan_first bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.First 8#u64) = ok (some pl) := by
  let c := exConn c0 conn.Resend.First 8#u64
  let unsent : U64 := core.num.U64.saturating_sub 14#u64 (core.num.U64.saturating_sub c0.send.next 10#u64)
  let pl : output.Plan :=
    { seq := 10#u64, text := 2#u64, flags := TcpEffect.planAgainBaseFlags c 10#u64 2#u64 }
  have hunsent : conn.Conn.unsent bufRef bufMut runsRef runsMut c = ok unsent := by
    simp [conn.Conn.unsent_eq, c, exConn, TcpEffect.sub0_eq, lift,
      cast_lit (x := 14#usize) (z := 14#u64) (by simp), unsent]
  have hmss : output.Conn.data_mss bufRef bufMut runsRef runsMut c = ok 2#u64 := by
    simpa [c, exConn] using
      TcpEffect.data_mss_hot bufRef bufMut runsRef runsMut c (by simp [c, exConn, conn.COLD_TX_eq])
  have hnw : decide (20#u64 = 0#u64) = false := decide_eq_false (by simp)
  have hnot_probe : TcpEffect.planFirstZeroWinProbe c unsent 2#u64 = false := by
    simp [TcpEffect.planFirstZeroWinProbe, c, exConn, hnw]
  have hrxt : seq.min64 c.incarnation.send_cold.rxt c.incarnation.send.max = ok 10#u64 := by
    simp [c, exConn, TcpEffect.min64_eq, TcpEffect.lesser]
  have hfrom : seq.max64 c.incarnation.send.una 10#u64 = ok 10#u64 := by
    simp [c, exConn, TcpEffect.max64_eq, TcpEffect.greater]
  have hhole : assemble.Runs.first_hole runsRef runsMut c.sacked 10#u64 c.incarnation.send.max =
      ok (10#u64, 12#u64) := by
    simp [c, exConn, runs_first_hole_eq runsRef runsMut runsLawful, runsLawful,
      witness_first_hole_max]
  have hspan : TcpEffect.PlanFirstSpan c 10#u64 12#u64 10#u64 2#u64 :=
    .hole (off := 0#u64) (held := 14#u64) (holeLen := 2#u64)
      (has_hole := by simp [TcpEffect.planFirstHasHole, c, exConn])
      (off_ok := by
        simp [c, exConn, TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp)])
      (held_ok := by
        simp [c, exConn, TcpEffect.sub0_eq, cast_lit (x := 14#usize) (z := 14#u64) (by simp),
          sat_lit (x := 14#u64) (y := 0#u64) (z := 14#u64) (by simp)])
      (hole_len_ok := by simp [sub_lit (x := 12#u64) (y := 10#u64) (z := 2#u64) (by simp)])
      (avail_ok := by simp [TcpEffect.min64_eq, TcpEffect.lesser])
  have hroom : seq.sub0
      (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window) 10#u64 =
      ok 20#u64 := by
    simp [c, exConn, TcpEffect.sub0_eq,
      sat_add_lit (x := 10#u64) (y := 20#u64) (z := 30#u64) (by simp),
      sat_lit (x := 30#u64) (y := 10#u64) (z := 20#u64) (by simp)]
  have hmin1 : seq.min64 2#u64 2#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hmin2 : seq.min64 2#u64 20#u64 = ok 2#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have hagain : output.Conn.plan_again bufRef bufMut runsRef runsMut c 10#u64 2#u64 = ok pl :=
    (TcpEffect.plan_again_effect bufRef bufMut runsRef runsMut c 10#u64 2#u64 pl).mpr
      (.not_sent (endSeq := 12#u64) (fun _ h => by simp [c, exConn] at h) (by obtain ⟨z, hz, hv⟩ := TcpLayerScoreboard.ok_of_spec (U64.add_spec (x := 10#u64) (y := 2#u64) (by scalar_tac)); have hz12 : z = 12#u64 := UScalar.eq_of_val_eq (by scalar_tac); subst hz12; exact hz))
  have hnz : decide (2#u64 = 0#u64) = false := decide_eq_false (by simp)
  have hng : decide (10#u64 > 10#u64) = false := decide_eq_false (by simp)
  have hkeep : TcpEffect.planFirstDropped c 10#u64 pl = false := by
    simp [TcpEffect.planFirstDropped, pl, c, exConn, hnz, hng]
  exact ⟨pl, (TcpEffect.plan_first_effect bufRef bufMut runsRef runsMut c (some pl)).mpr
    (.planned hunsent hmss hnot_probe hrxt hfrom hhole hspan hroom hmin1 hmin2 hagain hkeep)⟩

/-- `plan_first_rfc` on the example: its hypotheses hold together. -/
example (pl : output.Plan)
    (h : output.Conn.plan_first bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.First 8#u64) = ok (some pl)) :=
  plan_first_rfc bufRef bufMut runsRef runsMut runsLawful _ pl h (ex_apart c0 _ _)
    (ex_una_le_max c0 _ _)

/-- `plan_owed_rfc` on the example: with lost segments owed and a segment
from `plan_lost`, `plan_owed` answers that segment. -/
theorem witness_plan_owed_lost :
    ∃ pl, output.Conn.plan_owed bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.Lost 8#u64) = ok (output.Planned.Segment pl) := by
  obtain ⟨pl, hpl⟩ := witness_plan_lost c0
  exact ⟨pl, (plan_owed_rfc bufRef bufMut runsRef runsMut _ (by simp [exConn])).1 rfl pl hpl⟩

/-- `plan_owed_rfc` on the example: with lost segments owed and none in
cwnd, `plan_owed` answers what `plan_new` answers. -/
theorem witness_plan_owed_new :
    output.Conn.plan_owed bufRef bufMut runsRef runsMut (exConn c0 conn.Resend.Lost 0#u64) =
      output.Conn.plan_new bufRef bufMut runsRef runsMut (exConn c0 conn.Resend.Lost 0#u64) :=
  (plan_owed_rfc bufRef bufMut runsRef runsMut _ (by simp [exConn])).2.1 rfl (witness_plan_lost_none c0)

/-- `plan_owed_rfc` on the example: with a fast retransmit owed,
`plan_owed` answers the segment of `plan_first`. -/
theorem witness_plan_owed_first :
    ∃ pl, output.Conn.plan_owed bufRef bufMut runsRef runsMut
      (exConn c0 conn.Resend.First 8#u64) = ok (output.Planned.Segment pl) := by
  obtain ⟨pl, hpl⟩ := witness_plan_first c0
  exact ⟨pl, (plan_owed_rfc bufRef bufMut runsRef runsMut _ (by simp [exConn])).2.2 (by simp [exConn]) pl hpl⟩

end Witnesses

end TcpLayerSackRecovery

end
