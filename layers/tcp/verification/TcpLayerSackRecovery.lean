module

public import FictionetLayerTcp
public import TcpProtoSpec.SackRecovery
public import Pool
public import TcpLayerScoreboard

/-! # The connection's SACK loss recovery, against RFC 6675

The connection-level functions of `layers/tcp` that run loss recovery from
the SACK scoreboard (`arrive.rs` `sack_recovery`; `output.rs` `plan_lost`,
`plan_first`, `plan_resend`, `plan_owed`, `resent`), each against
`TcpProtoSpec.SackRecovery` (`rfc/tcp`), through the slice-level theorems
of `TcpLayerScoreboard`.

The scoreboard is `Conn.sacked`, a `Runs<E>` on the caller's storage. Where
a theorem reads it, it assumes the storage law `PoolProofs.Lawful` of
`core/verification/Pool.lean` for `E` (the storage shows one slice through
`AsRef` and `AsMut`), and the board is that of the rows the law's `view`
shows: `board⟦lw.view c.sacked.rows, c.sacked.len⟧`, a notation.

* `plan_lost_rfc`: a segment `plan_lost` answers is RFC 6675 section 4
  `NextSeg` rule (1) (`NextSeg1Ok`), lies in a hole, and lies in cwnd
  (RFC 5681 section 2). `plan_lost_none_rfc`: when it answers none, no
  octet meets rule (1), or the segment the rule names does not lie in
  cwnd.
* `sack_recovery_rfc`: cwnd is held to `ssthresh + (flight - pipe)` with
  the spec's pipe (`PipeOk`); a fast retransmit owed stays owed; otherwise
  lost segments are owed exactly when `RoomOk` holds (step C) and some
  octet meets rule (1), with the room `ssthresh - pipe`.
* `resent_rfc`: after a retransmission `rxt` is `RetransmittedOk` (C.2),
  cwnd falls by the octets sent with SACK (C.4), and lost segments stay
  owed exactly while the room left holds a segment (C.5).
* `plan_first_rfc`: the fast retransmit starts at `SND.UNA`, or with a
  scoreboard at the first octet at or past `max una (min rxt max)` that is
  not SACKed, stays in that hole, and is at most one `send_mss` and within
  `max`.
* `plan_owed_rfc`: `plan_owed` answers `plan_lost`'s segment when lost
  segments are owed, `plan_first`'s otherwise, and `plan_new` when
  `plan_lost` has none to give. -/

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

/-! ## Helpers -/

private theorem plan_again_ok (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again rB mB rE mE c start text = ok p) :
    p.seq = start ∧ p.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  obtain ⟨flags, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨f1, _, h⟩ := bind_ok_inv h
    have hp := ok_inj h
    subst hp
    exact ⟨rfl, rfl⟩
  · have hp := ok_inj h
    subst hp
    exact ⟨rfl, rfl⟩

private theorem foldl_max_le (l : List Nat) (init m : Nat) (hi : init ≤ m)
    (h : ∀ x ∈ l, x ≤ m) : l.foldl max init ≤ m := by
  induction l generalizing init with
  | nil => simpa using hi
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha := h a List.mem_cons_self
    exact ih (max init a) (by omega) (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem highest_le {b : Board} {m : Nat} (h : ∀ r ∈ b, r.2 ≤ m) :
    highestSacked b ≤ m := by
  unfold highestSacked
  apply foldl_max_le _ _ _ (Nat.zero_le _)
  intro x hx
  obtain ⟨r, hr, hrx⟩ := List.mem_map.1 hx
  rw [← hrx]
  exact h r hr

private theorem resend_cases (r : conn.Resend) :
    r = conn.Resend.No ∨ r = conn.Resend.First ∨ r = conn.Resend.Lost := by
  cases r <;> simp

private theorem repair_cases (r : congestion.Repair) :
    r = congestion.Repair.Partial ∨ r = congestion.Repair.Sack := by
  cases r <;> simp

/-! ## `plan_lost`: `NextSeg` rule (1) -/

/-- What `plan_lost` computes before it answers: the hole `NextSeg` rule
(1) names, or that there is none. -/
private theorem plan_lost_hole (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E)
    (frm edge hs he : U64)
    (hfrm : seq.max64 c.send.una c.send_cold.rxt = ok frm)
    (hedge : assemble.Runs.lost_edge rE mE c.sacked c.congestion.mss = ok edge)
    (hhole : assemble.Runs.first_hole rE mE c.sacked frm edge = ok (hs, he))
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.send.una.val ≤ r.1 ∧ r.2 ≤ c.send.max.val) :
    (hs.val < he.val →
      Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val c.send.una.val
        c.send.max.val c.send_cold.rxt.val hs.val ∧
      (∀ s, s < hs.val → ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧
        c.congestion.mss.val c.send.una.val c.send.max.val c.send_cold.rxt.val s) ∧
      (∀ s, hs.val ≤ s → s < he.val →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false)) ∧
    (¬ hs.val < he.val →
      ∀ s, ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val
        c.send.una.val c.send.max.val c.send_cold.rxt.val s) := by
  rw [runs_lost_edge_eq rE mE lw] at hedge
  rw [runs_first_hole_eq rE mE lw] at hhole
  exact next_lost_rfc _ _ c.congestion.mss c.send.una c.send.max c.send_cold.rxt frm edge hs he
    hfrm hhole hap (fun r hr => (hin r hr).2) (lost_edge_rfc _ _ _ _ hedge hap)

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
      c.send.una.val ≤ r.1 ∧ r.2 ≤ c.send.max.val)
    (hbuf : c.send.max.val - c.send.una.val ≤ c.send.buffer.len.val + 1)
    (hmss0 : 0 < c.agreed.send_mss.val)
    (hmss : c.agreed.send_mss.val ≤ c.congestion.mss.val) :
    NextSeg1Ok board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val c.send.una.val
      c.send.max.val c.send_cold.rxt.val pl.seq.val pl.text.val ∧
    (∀ s, pl.seq.val ≤ s → s < pl.seq.val + pl.text.val →
      sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
    pl.seq.val + pl.text.val ≤ c.send.una.val + c.congestion.cwnd.val := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap hin
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · rename_i hlt
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv : i.val = c.send.buffer.len.val := by
      rw [← ok_inj hi]; exact cast_usize_u64 _
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hi1v := sub0_val hi1
    obtain ⟨held, hheld, h⟩ := bind_ok_inv h
    have hheldv := sub0_val hheld
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hi2v := sub_ok he hs i2 hi2
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    have hi3v := min64_val hi3
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htextv := min64_val htext
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    have hi4v := add_ok hs text i4 hi4
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    have hi5v := add_ok c.send.una c.congestion.cwnd i5 hi5
    split at h
    · cases ok_inj h
    · rename_i hcw
      have hcwv : ¬ (i5.val < i4.val) := hcw
      obtain ⟨p, hp, h⟩ := bind_ok_inv h
      have hpl : p = pl := Option.some.inj (ok_inj h)
      subst hpl
      obtain ⟨hseq, htxt⟩ := plan_again_ok rB mB rE mE c hs text p hp
      rw [hseq, htxt]
      have hR' := hR
      unfold Rule1 at hR'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR'
      have hhi := highest_le (fun r hr => (hin r hr).2)
      refine ⟨⟨hR, hmin, by omega, by omega⟩, ?_, by omega⟩
      intro s hs1 hs2
      exact hun s hs1 (by omega)

/-- RFC 6675 section 4, `NextSeg` rule (1), and RFC 5681 section 2: when
`plan_lost` answers none, either no octet meets rule (1), or the segment
the rule names (from the smallest octet that meets it, at most `send_mss`
octets, none SACKed) does not lie in cwnd. -/
theorem plan_lost_none_rfc (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E)
    (h : output.Conn.plan_lost rB mB rE mE c = ok none)
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hin : ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧,
      c.send.una.val ≤ r.1 ∧ r.2 ≤ c.send.max.val) :
    (∀ s, ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val
      c.send.una.val c.send.max.val c.send_cold.rxt.val s) ∨
    (∃ start text : Nat,
      Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val c.send.una.val
        c.send.max.val c.send_cold.rxt.val start ∧
      (∀ s, s < start → ¬ Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧
        c.congestion.mss.val c.send.una.val c.send.max.val c.send_cold.rxt.val s) ∧
      text ≤ c.agreed.send_mss.val ∧
      (∀ s, start ≤ s → s < start + text →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false) ∧
      c.send.una.val + c.congestion.cwnd.val < start + text) := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap hin
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hge
    have hgev : ¬ (hs.val < he.val) := by
      have : he.val ≤ hs.val := hge
      omega
    exact Or.inl (hN.2 hgev)
  · rename_i hlt
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hlt
      omega
    obtain ⟨hR, hmin, hun⟩ := hN.1 hltv
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨held, hheld, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hi2v := sub_ok he hs i2 hi2
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    have hi3v := min64_val hi3
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htextv := min64_val htext
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    have hi4v := add_ok hs text i4 hi4
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    have hi5v := add_ok c.send.una c.congestion.cwnd i5 hi5
    split at h
    · rename_i hcw
      have hcwv : i5.val < i4.val := hcw
      refine Or.inr ⟨hs.val, text.val, hR, hmin, by omega, ?_, by omega⟩
      intro s hs1 hs2
      exact hun s hs1 (by omega)
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      cases ok_inj h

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
      c.send.una.val ≤ r.1 ∧ r.2 ≤ c.send.max.val)
    (hmss : 0 < c.congestion.mss.val) :
    ∀ p, PipeOk board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val
        c.send.una.val c.send.max.val c.send_cold.rxt.val p →
      c'.congestion = { c.congestion with cwnd := c'.congestion.cwnd } ∧
      c'.congestion.cwnd.val =
        min c.congestion.cwnd.val
          (c.congestion.ssthresh.val + (c.send.max.val - c.send.una.val - p)) ∧
      (c.resend = conn.Resend.First → c' = { c with congestion := c'.congestion }) ∧
      (c.resend ≠ conn.Resend.First →
        ((RoomOk c.congestion.ssthresh.val p c.congestion.mss.val ∧
            ∃ s, Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val
              c.send.una.val c.send.max.val c.send_cold.rxt.val s) →
          c' = { c with
              resend := conn.Resend.Lost,
              congestion := c'.congestion,
              send_cold := { c.send_cold with room := c'.send_cold.room } } ∧
          c'.send_cold.room.val = c.congestion.ssthresh.val - p) ∧
        (¬ (RoomOk c.congestion.ssthresh.val p c.congestion.mss.val ∧
            ∃ s, Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val
              c.send.una.val c.send.max.val c.send_cold.rxt.val s) →
          c' = { c with resend := conn.Resend.No, congestion := c'.congestion })) := by
  intro p hp
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨pv, hpipe, h⟩ := bind_ok_inv h
  obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  have hedge' := hedge
  rw [runs_lost_edge_eq rE mE lw] at hedge'
  rw [runs_pipe_eq rE mE lw] at hpipe
  have hE := lost_edge_rfc _ _ _ _ hedge' hap
  have hP := pipe_rfc _ _ c.congestion.mss _ _ _ _ _ hpipe hap hin hE
  have hpe : pv.val = p := by
    unfold PipeOk at hP hp
    rw [hP, hp]
  have hfl : flight.val = c.send.max.val - c.send.una.val := by
    unfold congestion.flight at hflight
    exact sub0_val hflight
  unfold congestion.sack_window at hcg
  obtain ⟨j, hj, hcg⟩ := bind_ok_inv hcg
  have hjv := sub0_val hj
  obtain ⟨j1, hj1, hcg⟩ := bind_ok_inv hcg
  have hj1v := add_ok c.congestion.ssthresh j j1 hj1
  obtain ⟨j2, hj2, hcg⟩ := bind_ok_inv hcg
  have hj2v := min64_val hj2
  have hcgv := ok_inj hcg
  subst hcgv
  have hcw : j2.val = min c.congestion.cwnd.val
      (c.congestion.ssthresh.val + (c.send.max.val - c.send.una.val - p)) := by omega
  rcases resend_cases c.resend with hr | hr | hr
  rotate_left
  · -- A fast retransmit is owed.
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    have hc := ok_inj h
    subst hc
    refine ⟨rfl, hcw, fun _ => ?_, fun hne => absurd hr hne⟩
    rw [← hr]
  all_goals
    have hne : c.resend ≠ conn.Resend.First := by rw [hr]; simp
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := add_ok pv c.congestion.mss i hi
    split at h
    · rename_i hlt
      have hltv : c.congestion.ssthresh.val < i.val := hlt
      have hc := ok_inj h
      subst hc
      refine ⟨rfl, hcw, fun hh => absurd hh hne, fun _ => ⟨fun hroom => ?_, fun _ => rfl⟩⟩
      have hro := hroom.1
      unfold RoomOk at hro
      omega
    · rename_i hge
      have hgev : ¬ (c.congestion.ssthresh.val < i.val) := hge
      obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
      obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
      have hN := plan_lost_hole rE mE lw c frm edge hs he hfrm hedge hhole hap hin
      simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hhe
        have hhev : ¬ (hs.val < he.val) := by
          have : he.val ≤ hs.val := hhe
          omega
        have hc := ok_inj h
        subst hc
        refine ⟨rfl, hcw, fun hh => absurd hh hne, fun _ => ⟨fun hroom => ?_, fun _ => rfl⟩⟩
        obtain ⟨s, hs1⟩ := hroom.2
        exact absurd hs1 (hN.2 hhev s)
      · rename_i hhe
        have hhev : hs.val < he.val := by
          have : ¬ (he.val ≤ hs.val) := hhe
          omega
        obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
        have hi4v := sub_ok c.congestion.ssthresh pv i4 hi4
        have hc := ok_inj h
        subst hc
        have hroom : RoomOk c.congestion.ssthresh.val p c.congestion.mss.val ∧
            ∃ s, Rule1 board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.congestion.mss.val
              c.send.una.val c.send.max.val c.send_cold.rxt.val s := by
          refine ⟨?_, hs.val, (hN.1 hhev).1⟩
          unfold RoomOk
          omega
        refine ⟨rfl, hcw, fun hh => absurd hh hne,
          fun _ => ⟨fun _ => ⟨rfl, ?_⟩, fun hn => absurd hroom hn⟩⟩
        show i4.val = c.congestion.ssthresh.val - p
        omega

/-! ## `resent`: steps C.2, C.4 and C.5 -/

/-- What `resent` leaves when no fast retransmit was owed. -/
private theorem resent_else (c c' : conn.Conn B E) (i W text : U64) (R : conn.Resend)
    (hR : R = c.resend) (hne : c.resend ≠ conn.Resend.First)
    (h : (if core.num.U64.saturating_sub c.send_cold.room text < c.congestion.mss then
        ok
          { c with
            resend := conn.Resend.No,
            congestion := { c.congestion with cwnd := W },
            send_cold :=
              { c.send_cold with
                rxt := i, room := core.num.U64.saturating_sub c.send_cold.room text } }
      else
        ok
          { c with
            resend := R,
            congestion := { c.congestion with cwnd := W },
            send_cold :=
              { c.send_cold with
                rxt := i, room := core.num.U64.saturating_sub c.send_cold.room text } }) =
      ok c') :
    c' = { c with
        resend := c'.resend,
        congestion := { c.congestion with cwnd := c'.congestion.cwnd },
        send_cold := { c.send_cold with rxt := c'.send_cold.rxt, room := c'.send_cold.room } } ∧
    c'.congestion.cwnd = W ∧ c'.send_cold.rxt = i ∧
    c'.send_cold.room.val = c.send_cold.room.val - text.val ∧
    (c'.resend = conn.Resend.Lost ↔
      c.resend = conn.Resend.Lost ∧
        c.congestion.mss.val ≤ c.send_cold.room.val - text.val) ∧
    (c'.resend ≠ conn.Resend.Lost → c'.resend = conn.Resend.No) := by
  subst hR
  have hsat := sat_val c.send_cold.room text
  split at h
  · rename_i hlt
    have hltv : (core.num.U64.saturating_sub c.send_cold.room text).val <
        c.congestion.mss.val := hlt
    have hc := ok_inj h
    subst hc
    refine ⟨rfl, rfl, rfl, hsat, ⟨fun hh => ?_, fun hh => ?_⟩, fun _ => rfl⟩
    · cases hh
    · exfalso
      have := hh.2
      omega
  · rename_i hge
    have hgev : ¬ ((core.num.U64.saturating_sub c.send_cold.room text).val <
        c.congestion.mss.val) := hge
    have hc := ok_inj h
    subst hc
    refine ⟨rfl, rfl, rfl, hsat, ⟨fun hh => ⟨hh, by omega⟩, fun hh => hh.1⟩, fun hnl => ?_⟩
    rcases resend_cases c.resend with h1 | h1 | h1
    · exact h1
    · exact absurd h1 hne
    · exact absurd h1 hnl

/-- RFC 6675 section 5, steps C.2, C.4 and C.5: after `resent` for a
segment of `text` octets from `start`, with `prev_max` the highest
position sent before it. A segment at or past `prev_max` is new text: no
segment is owed again and nothing else changes. Otherwise `rxt` is one
past the segment ("HighRxt MUST be set to the highest sequence number of
the retransmitted segment", `RetransmittedOk`); with SACK cwnd falls by
the octets sent, to 0 at least (step C.4 seen through the window that
`sack_recovery_rfc` holds), and without it cwnd stays; a fast retransmit
owed is owed no more; otherwise the room falls by the octets sent, and
lost segments stay owed exactly while they were owed and the room left
holds a segment ("If cwnd - pipe >= 1 SMSS, return to (C.1)"). No other
field changes. -/
theorem resent_rfc (c c' : conn.Conn B E) (start text prev_max : U64)
    (h : output.Conn.resent rB mB rE mE c start text prev_max = ok c') :
    (prev_max.val ≤ start.val → c' = { c with resend := conn.Resend.No }) ∧
    (start.val < prev_max.val →
      RetransmittedOk start.val text.val c'.send_cold.rxt.val ∧
      c' = { c with
          resend := c'.resend,
          congestion := { c.congestion with cwnd := c'.congestion.cwnd },
          send_cold :=
            { c.send_cold with rxt := c'.send_cold.rxt, room := c'.send_cold.room } } ∧
      (c.congestion.repair = congestion.Repair.Sack →
        c'.congestion.cwnd.val = c.congestion.cwnd.val - text.val) ∧
      (c.congestion.repair = congestion.Repair.Partial →
        c'.congestion.cwnd = c.congestion.cwnd) ∧
      (c.resend = conn.Resend.First →
        c'.resend = conn.Resend.No ∧ c'.send_cold.room = c.send_cold.room) ∧
      (c.resend ≠ conn.Resend.First →
        c'.send_cold.room.val = c.send_cold.room.val - text.val ∧
        (c'.resend = conn.Resend.Lost ↔
          c.resend = conn.Resend.Lost ∧
            c.congestion.mss.val ≤ c.send_cold.room.val - text.val) ∧
        (c'.resend ≠ conn.Resend.Lost → c'.resend = conn.Resend.No))) := by
  unfold output.Conn.resent at h
  split at h
  · rename_i hge
    have hgev : prev_max.val ≤ start.val := hge
    have hc := ok_inj h
    subst hc
    exact ⟨fun _ => rfl, fun hlt => absurd hgev (by omega)⟩
  · rename_i hlt
    have hltv : ¬ (prev_max.val ≤ start.val) := hlt
    refine ⟨fun hh => absurd hh hltv, fun _ => ?_⟩
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv : i.val = start.val + text.val := add_ok start text i hi
    rcases repair_cases c.congestion.repair with hrep | hrep <;>
      rcases resend_cases c.resend with hres | hres | hres <;>
      simp only [hrep, hres, seq.sub0, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at h <;>
      rw [← hrep] at h
    · -- without SACK, nothing owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by rw [hres]; simp) h
      exact ⟨(by rw [E3]; exact hiv), E1, fun hh => (by rw [hrep] at hh; cases hh), fun _ => E2,
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩
    · -- without SACK, a fast retransmit owed
      have hc := ok_inj h
      subst hc
      exact ⟨hiv, rfl, fun hh => (by rw [hrep] at hh; cases hh), fun _ => rfl,
        fun _ => ⟨rfl, rfl⟩, fun hne => absurd hres hne⟩
    · -- without SACK, lost segments owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by rw [hres]; simp) h
      exact ⟨(by rw [E3]; exact hiv), E1, fun hh => (by rw [hrep] at hh; cases hh), fun _ => E2,
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩
    · -- with SACK, nothing owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by rw [hres]; simp) h
      exact ⟨(by rw [E3]; exact hiv), E1, fun _ => (by rw [E2]; exact sat_val _ _),
        fun hh => (by rw [hrep] at hh; cases hh),
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩
    · -- with SACK, a fast retransmit owed
      have hc := ok_inj h
      subst hc
      exact ⟨hiv, rfl, fun _ => sat_val _ _, fun hh => (by rw [hrep] at hh; cases hh),
        fun _ => ⟨rfl, rfl⟩, fun hne => absurd hres hne⟩
    · -- with SACK, lost segments owed
      obtain ⟨E1, E2, E3, E4, E5, E6⟩ :=
        resent_else c c' i _ text _ hres.symm (by rw [hres]; simp) h
      exact ⟨(by rw [E3]; exact hiv), E1, fun _ => (by rw [E2]; exact sat_val _ _),
        fun hh => (by rw [hrep] at hh; cases hh),
        fun hh => (by rw [hres] at hh; cases hh), fun _ => ⟨E4, E5, E6⟩⟩

/-! ## `plan_first`: the fast retransmit -/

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
    (h : output.Conn.plan_first rB mB rE mE c = ok pl)
    (hap : Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧)
    (hum : c.send.una.val ≤ c.send.max.val) :
    pl.text.val ≤ c.agreed.send_mss.val ∧
    pl.seq.val + pl.text.val ≤ c.send.max.val ∧
    ((c.sacked.len.val = 0 ∨
        (c.send_cold.rxt.val ≤ c.send.una.val ∧
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ c.send.una.val = false)) →
      pl.seq = c.send.una) ∧
    (0 < c.sacked.len.val →
      (∀ s, max c.send.una.val (min c.send_cold.rxt.val c.send.max.val) ≤ s →
        s < c.send.max.val →
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = false →
        max c.send.una.val (min c.send_cold.rxt.val c.send.max.val) ≤ pl.seq.val ∧
        pl.seq.val ≤ s ∧
        sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ pl.seq.val = false ∧
        ∀ t, pl.seq.val ≤ t → t < pl.seq.val + pl.text.val →
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ t = false) ∧
      ((∀ s, max c.send.una.val (min c.send_cold.rxt.val c.send.max.val) ≤ s →
          s < c.send.max.val →
          sacked board⟦lw.view c.sacked.rows, c.sacked.len⟧ s = true) →
        pl.seq = c.send.una)) := by
  unfold output.Conn.plan_first at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := min64_val hi
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  have hfrmv := max64_val hfrm
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := min64_val hi1
  obtain ⟨hseq, htext⟩ := plan_again_ok rB mB rE mE c start i1 pl h
  rw [runs_first_hole_eq rE mE lw] at hhole
  have hF := first_hole_rfc _ _ frm c.send.max hs he hhole hap
  rw [hseq, htext]
  split at hsa
  · -- The scoreboard has runs and a hole at or past `from`.
    rename_i hc
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hlen : 0 < c.sacked.len.val := hc1
    have hlt : hs.val < he.val := hc2
    obtain ⟨j1, hj1, hsa⟩ := bind_ok_inv hsa
    obtain ⟨j2, hj2, hsa⟩ := bind_ok_inv hsa
    obtain ⟨held, hheld, hsa⟩ := bind_ok_inv hsa
    obtain ⟨j3, hj3, hsa⟩ := bind_ok_inv hsa
    have hj3v := sub_ok he hs j3 hj3
    obtain ⟨j4, hj4, hsa⟩ := bind_ok_inv hsa
    have hj4v := min64_val hj4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
    rcases hF with ⟨_, e1, e2⟩ | ⟨f1, f2, f3, f4⟩
    · omega
    rcases f4 with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
    swap
    · omega
    refine ⟨by omega, by omega, ?_, fun _ => ⟨?_, ?_⟩⟩
    · intro hh
      rcases hh with h0 | ⟨hr, hu⟩
      · omega
      · have hsu : hs.val = c.send.una.val := by
          by_contra hne
          have hsk := f3 c.send.una.val (by omega) (by omega)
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
  · -- No runs, or no hole: from `SND.UNA`.
    rename_i hc
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    have hc' : ¬ (0 < c.sacked.len.val ∧ hs.val < he.val) := hc
    obtain ⟨k1, hk1, hsa⟩ := bind_ok_inv hsa
    have hk1v := sub0_val hk1
    obtain ⟨k2, hk2, hsa⟩ := bind_ok_inv hsa
    obtain ⟨k3, hk3, hsa⟩ := bind_ok_inv hsa
    have hk3v := min64_val hk3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
    refine ⟨by omega, by omega, fun _ => rfl, fun hlen => ⟨?_, fun _ => rfl⟩⟩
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
has none; otherwise it answers the segment of `plan_first`. -/
theorem plan_owed_rfc (c : conn.Conn B E) :
    (c.resend = conn.Resend.Lost →
      ∀ pl, output.Conn.plan_lost rB mB rE mE c = ok (some pl) →
        output.Conn.plan_owed rB mB rE mE c = ok (output.Planned.Segment pl)) ∧
    (c.resend = conn.Resend.Lost →
      output.Conn.plan_lost rB mB rE mE c = ok none →
        output.Conn.plan_owed rB mB rE mE c = output.Conn.plan_new rB mB rE mE c) ∧
    (c.resend ≠ conn.Resend.Lost →
      ∀ pl, output.Conn.plan_first rB mB rE mE c = ok pl →
        output.Conn.plan_owed rB mB rE mE c = ok (output.Planned.Segment pl)) := by
  refine ⟨fun hr pl hl => ?_, fun hr hl => ?_, fun hr pl hf => ?_⟩
  · have hc : ({ c with resend := conn.Resend.Lost } : conn.Conn B E) = c := by rw [← hr]
    unfold output.Conn.plan_owed output.Conn.plan_resend
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte, hc, hl]
  · have hc : ({ c with resend := conn.Resend.Lost } : conn.Conn B E) = c := by rw [← hr]
    unfold output.Conn.plan_owed output.Conn.plan_resend
    simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte, hc, hl]
  · rcases resend_cases c.resend with h1 | h1 | h1
    · have hc : ({ c with resend := conn.Resend.No } : conn.Conn B E) = c := by rw [← h1]
      unfold output.Conn.plan_owed output.Conn.plan_resend
      simp only [h1, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, hc, hf]
    · have hc : ({ c with resend := conn.Resend.First } : conn.Conn B E) = c := by rw [← h1]
      unfold output.Conn.plan_owed output.Conn.plan_resend
      simp only [h1, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, hc, hf]
    · exact absurd h1 hr

end TcpLayerSackRecovery

end
