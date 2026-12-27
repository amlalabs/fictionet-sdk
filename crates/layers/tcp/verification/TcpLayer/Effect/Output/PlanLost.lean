module

public import FictionetLayerTcp.Groups.output_Conn_data_mss
public import Library
public import FictionetLayerTcp.Groups.output_Conn_plan_lost
import all FictionetLayerTcp.Groups.output_Conn_plan_lost

@[expose] public section

/-! # `Conn::plan_lost`, the one place proofs read it

`plan_lost` plans the first lost segment from at or past `max(SND.UNA, rxt)` up
to `sacked.lost_edge(mss)`: if `first_hole` finds no hole (`h_start ≥ h_end`),
it returns `none`; otherwise it bounds the text by the hole width, data still
held in the send buffer, `data_mss`, and remaining send-window room, returns
`none` when `text = 0` or `h_start + text > SND.UNA + cwnd`, and otherwise
returns `some (plan_again h_start text)`.

`plan_lost_effect` states all three outcomes as `PlanLostRun`. This is the only
file that unfolds `output.Conn.plan_lost`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Guard for whether `plan_lost` suppresses a candidate hole segment: zero
text or ending past `SND.UNA + cwnd`. -/
def planLostBlocked (self : conn.Conn B E) (hStart text : U64) : Bool :=
  decide (text = 0#u64) ||
    decide (core.num.U64.saturating_add hStart text >
      core.num.U64.saturating_add self.incarnation.send.una self.incarnation.congestion.cwnd)

/-- What a run of `plan_lost` answers. -/
inductive PlanLostRun (self : conn.Conn B E) : Option output.Plan → Prop
  | no_hole {frm edge hStart hEnd : U64}
      (from_ok : seq.max64 self.incarnation.send.una self.incarnation.send_cold.rxt = ok frm)
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked frm edge = ok (hStart, hEnd))
      (no_hole : hStart ≥ hEnd) :
      PlanLostRun self none
  | blocked {frm edge hStart hEnd offset held room holeLen minHeld mss minMss text : U64}
      (from_ok : seq.max64 self.incarnation.send.una self.incarnation.send_cold.rxt = ok frm)
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked frm edge = ok (hStart, hEnd))
      (has_hole : ¬ (hStart ≥ hEnd))
      (offset_ok : seq.sub0 hStart self.incarnation.send.una = ok offset)
      (held_ok : seq.sub0 (UScalar.cast .U64 self.send_buffer.len) offset = ok held)
      (room_ok : seq.sub0
        (core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.window)
        hStart = ok room)
      (hole_len_ok : hEnd - hStart = ok holeLen)
      (min_held_ok : seq.min64 holeLen held = ok minHeld)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (min_mss_ok : seq.min64 minHeld mss = ok minMss)
      (text_ok : seq.min64 minMss room = ok text)
      (blocked : planLostBlocked self hStart text = true) :
      PlanLostRun self none
  | planned {frm edge hStart hEnd offset held room holeLen minHeld mss minMss text : U64}
      {p : output.Plan}
      (from_ok : seq.max64 self.incarnation.send.una self.incarnation.send_cold.rxt = ok frm)
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked frm edge = ok (hStart, hEnd))
      (has_hole : ¬ (hStart ≥ hEnd))
      (offset_ok : seq.sub0 hStart self.incarnation.send.una = ok offset)
      (held_ok : seq.sub0 (UScalar.cast .U64 self.send_buffer.len) offset = ok held)
      (room_ok : seq.sub0
        (core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.window)
        hStart = ok room)
      (hole_len_ok : hEnd - hStart = ok holeLen)
      (min_held_ok : seq.min64 holeLen held = ok minHeld)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (min_mss_ok : seq.min64 minHeld mss = ok minMss)
      (text_ok : seq.min64 minMss room = ok text)
      (not_blocked : planLostBlocked self hStart text = false)
      (plan_ok : output.Conn.plan_again iR iM eR eM self hStart text = ok p) :
      PlanLostRun self (some p)

/-- `PlanLostRun` is deterministic. -/
theorem PlanLostRun.det {self : conn.Conn B E} {r1 r2 : Option output.Plan}
    (h1 : PlanLostRun iR iM eR eM self r1)
    (h2 : PlanLostRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .no_hole .., .no_hole .. => rfl
  | .no_hole .., .blocked .. => rfl
  | .blocked .., .no_hole .. => rfl
  | .blocked .., .blocked .. => rfl
  | .no_hole (from_ok := hf1) (edge_ok := he1) (hole_ok := hh1) (no_hole := hge),
    .planned (from_ok := hf2) (edge_ok := he2) (hole_ok := hh2) (has_hole := hlt) ..
  | .planned (from_ok := hf2) (edge_ok := he2) (hole_ok := hh2) (has_hole := hlt) ..,
    .no_hole (from_ok := hf1) (edge_ok := he1) (hole_ok := hh1) (no_hole := hge) =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hh1, Result.ok.injEq, Prod.mk.injEq] at hh2
    obtain ⟨rfl, rfl⟩ := hh2
    exact absurd hge hlt
  | .blocked (from_ok := hf1) (edge_ok := he1) (hole_ok := hh1) (offset_ok := ho1)
      (held_ok := hhd1) (room_ok := hr1) (hole_len_ok := hl1) (min_held_ok := hmh1)
      (mss_ok := hm1) (min_mss_ok := hmm1) (text_ok := ht1) (blocked := hb) ..,
    .planned (from_ok := hf2) (edge_ok := he2) (hole_ok := hh2) (offset_ok := ho2)
      (held_ok := hhd2) (room_ok := hr2) (hole_len_ok := hl2) (min_held_ok := hmh2)
      (mss_ok := hm2) (min_mss_ok := hmm2) (text_ok := ht2) (not_blocked := hnb) ..
  | .planned (from_ok := hf2) (edge_ok := he2) (hole_ok := hh2) (offset_ok := ho2)
      (held_ok := hhd2) (room_ok := hr2) (hole_len_ok := hl2) (min_held_ok := hmh2)
      (mss_ok := hm2) (min_mss_ok := hmm2) (text_ok := ht2) (not_blocked := hnb) ..,
    .blocked (from_ok := hf1) (edge_ok := he1) (hole_ok := hh1) (offset_ok := ho1)
      (held_ok := hhd1) (room_ok := hr1) (hole_len_ok := hl1) (min_held_ok := hmh1)
      (mss_ok := hm1) (min_mss_ok := hmm1) (text_ok := ht1) (blocked := hb) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hh1, Result.ok.injEq, Prod.mk.injEq] at hh2
    obtain ⟨rfl, rfl⟩ := hh2
    rw [ho1, Result.ok.injEq] at ho2; subst ho2
    rw [hhd1, Result.ok.injEq] at hhd2; subst hhd2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hl1, Result.ok.injEq] at hl2; subst hl2
    rw [hmh1, Result.ok.injEq] at hmh2; subst hmh2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hmm1, Result.ok.injEq] at hmm2; subst hmm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [hb] at hnb; cases hnb
  | .planned (from_ok := hf1) (edge_ok := he1) (hole_ok := hh1) (offset_ok := ho1)
      (held_ok := hhd1) (room_ok := hr1) (hole_len_ok := hl1) (min_held_ok := hmh1)
      (mss_ok := hm1) (min_mss_ok := hmm1) (text_ok := ht1) (plan_ok := hp1) ..,
    .planned (from_ok := hf2) (edge_ok := he2) (hole_ok := hh2) (offset_ok := ho2)
      (held_ok := hhd2) (room_ok := hr2) (hole_len_ok := hl2) (min_held_ok := hmh2)
      (mss_ok := hm2) (min_mss_ok := hmm2) (text_ok := ht2) (plan_ok := hp2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hh1, Result.ok.injEq, Prod.mk.injEq] at hh2
    obtain ⟨rfl, rfl⟩ := hh2
    rw [ho1, Result.ok.injEq] at ho2; subst ho2
    rw [hhd1, Result.ok.injEq] at hhd2; subst hhd2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hl1, Result.ok.injEq] at hl2; subst hl2
    rw [hmh1, Result.ok.injEq] at hmh2; subst hmh2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hmm1, Result.ok.injEq] at hmm2; subst hmm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [hp1, Result.ok.injEq] at hp2; subst hp2
    rfl

theorem plan_lost_to_run {self : conn.Conn B E} {out : Option output.Plan}
    (h : output.Conn.plan_lost iR iM eR eM self = ok out) :
    PlanLostRun iR iM eR eM self out := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h1⟩ := Library.bind_ok_inv h
  obtain ⟨edge, hedge, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨hStart, hEnd⟩, hhole, h3⟩ := Library.bind_ok_inv h2
  simp only [uncurry_apply_pair] at h3
  by_cases hge : hStart ≥ hEnd
  · simp only [hge, ↓reduceIte, Result.ok.injEq] at h3
    subst h3
    exact .no_hole hfrm hedge hhole hge
  · simp only [hge, ↓reduceIte, lift, bind_ok] at h3
    obtain ⟨offset, hoffset, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨held, hheld, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨room, hroom, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨holeLen, hlen, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨minHeld, hmh, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨mss, hmss, h9⟩ := Library.bind_ok_inv h8
    obtain ⟨minMss, hmm, h10⟩ := Library.bind_ok_inv h9
    obtain ⟨text, htext, h11⟩ := Library.bind_ok_inv h10
    cases hblk : planLostBlocked self hStart text with
    | true =>
      have hblk' : (decide (text = 0#u64) ||
          decide (core.num.U64.saturating_add hStart text >
            core.num.U64.saturating_add self.incarnation.send.una
              self.incarnation.congestion.cwnd)) = true := hblk
      simp only [hblk', ↓reduceIte, Result.ok.injEq] at h11
      subst h11
      exact .blocked hfrm hedge hhole hge hoffset hheld hroom hlen hmh hmss hmm htext hblk
    | false =>
      have hblk' : (decide (text = 0#u64) ||
          decide (core.num.U64.saturating_add hStart text >
            core.num.U64.saturating_add self.incarnation.send.una
              self.incarnation.congestion.cwnd)) = false := hblk
      simp only [hblk', Bool.false_eq_true, ↓reduceIte] at h11
      obtain ⟨p, hp, hret⟩ := Library.bind_ok_inv h11
      have hout := Library.ok_inj hret
      subst hout
      exact .planned hfrm hedge hhole hge hoffset hheld hroom hlen hmh hmss hmm htext hblk hp

theorem plan_lost_of_run {self : conn.Conn B E} {out : Option output.Plan}
    (run : PlanLostRun iR iM eR eM self out) :
    output.Conn.plan_lost iR iM eR eM self = ok out := by
  unfold output.Conn.plan_lost
  match run with
  | .no_hole (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (no_hole := hge) =>
    rw [hfrm, bind_ok, hedge, bind_ok, hhole, bind_ok]
    simp only [uncurry_apply_pair, hge, ↓reduceIte]
  | .blocked (hStart := hStart) (text := text)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (has_hole := hlt)
      (offset_ok := hoffset) (held_ok := hheld) (room_ok := hroom) (hole_len_ok := hlen)
      (min_held_ok := hmh) (mss_ok := hmss) (min_mss_ok := hmm) (text_ok := htext)
      (blocked := hblk) =>
    rw [hfrm, bind_ok, hedge, bind_ok, hhole, bind_ok]
    simp only [uncurry_apply_pair, hlt, ↓reduceIte, lift, bind_ok]
    rw [hoffset, bind_ok, hheld, bind_ok, hroom, bind_ok, hlen, bind_ok,
      hmh, bind_ok, hmss, bind_ok, hmm, bind_ok, htext, bind_ok]
    have hblk' : (decide (text = 0#u64) ||
        decide (core.num.U64.saturating_add hStart text >
          core.num.U64.saturating_add self.incarnation.send.una
            self.incarnation.congestion.cwnd)) = true := hblk
    simp only [hblk', ↓reduceIte]
  | .planned (hStart := hStart) (text := text)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (has_hole := hlt)
      (offset_ok := hoffset) (held_ok := hheld) (room_ok := hroom) (hole_len_ok := hlen)
      (min_held_ok := hmh) (mss_ok := hmss) (min_mss_ok := hmm) (text_ok := htext)
      (not_blocked := hnb) (plan_ok := hp) =>
    rw [hfrm, bind_ok, hedge, bind_ok, hhole, bind_ok]
    simp only [uncurry_apply_pair, hlt, ↓reduceIte, lift, bind_ok]
    rw [hoffset, bind_ok, hheld, bind_ok, hroom, bind_ok, hlen, bind_ok,
      hmh, bind_ok, hmss, bind_ok, hmm, bind_ok, htext, bind_ok]
    have hnb' : (decide (text = 0#u64) ||
        decide (core.num.U64.saturating_add hStart text >
          core.num.U64.saturating_add self.incarnation.send.una
            self.incarnation.congestion.cwnd)) = false := hnb
    simp only [hnb', Bool.false_eq_true, ↓reduceIte, hp, bind_ok]

/-- The effect lemma of `plan_lost`, the only proof that unfolds it. -/
theorem plan_lost_effect (self : conn.Conn B E) (out : Option output.Plan) :
    output.Conn.plan_lost iR iM eR eM self = ok out ↔
      PlanLostRun iR iM eR eM self out :=
  ⟨plan_lost_to_run iR iM eR eM, plan_lost_of_run iR iM eR eM⟩

end TcpEffect
