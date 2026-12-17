import FictionetLayerTcp.Groups.output_Planned
import Library
import TcpLayer.Effect.Output.FinUnsent

/-! # `Conn::plan_ecn_hold`, the one place proofs read it

`plan_ecn_hold` plans what to emit while ECN timer hold restricts new
transmissions: it computes `data_mss_cold`, `ts_byte_room`, and
`retransmit_room = seq.sub0 send.max send.next`. When all of `retransmit_room`,
`unsent`, `mss`, and `ts_room` are positive and the clamped `sendable_unsent`
`text` is positive, it emits a data segment (carrying FIN when `fin_sent ∧
fin_goes`). Otherwise it falls through to `PlanEcnHoldTail`: a bare FIN when
`fin_sent ∧ fin_goes 0 unsent`, a keep-alive probe when owed with nothing in
flight and no ACK owed, a `plan_ack` segment, or `Held`/`Nothing`.

`plan_ecn_hold_effect` states all outcomes as `PlanEcnHoldRun`. This is the
only file that unfolds `output.Conn.plan_ecn_hold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether a FIN has already been sent (`conn.Fin.Sent _`). -/
def finAlreadySent (f : conn.Fin) : Bool :=
  match f with
  | .Sent _ => true
  | .None | .Queued => false

/-- Guard for trying to send retransmission data inside `plan_ecn_hold`. -/
def ecnHoldCanSend (retransmitRoom unsent mss tsRoom : U64) : Bool :=
  ((decide (retransmitRoom > 0#u64) && decide (unsent > 0#u64)) &&
    decide (mss > 0#u64)) && decide (tsRoom > 0#u64)

/-- Guard for emitting a keep-alive probe in the zero-text tail of `plan_ecn_hold`. -/
def ecnHoldKeepAliveGuard (self : conn.Conn B E) : Bool :=
  ((match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) &&
    decide (self.incarnation.send.max = self.incarnation.send.una)) &&
    !self.incarnation.ack_owed

/-- The shared zero-text tail of `plan_ecn_hold`. -/
inductive PlanEcnHoldTail (self : conn.Conn B E) (unsent : U64) : output.Planned → Prop
  | bare_fin {fg : Bool}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self 0#u64 unsent = ok fg)
      (send_fin : (finAlreadySent self.incarnation.send.fin && fg) = true) :
      PlanEcnHoldTail self unsent (.Segment
        { seq := self.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN })
  | keep_alive {fg : Bool} {kaSeq : U64}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self 0#u64 unsent = ok fg)
      (no_fin : (finAlreadySent self.incarnation.send.fin && fg) = false)
      (ka_guard : ecnHoldKeepAliveGuard self = true)
      (ka_seq : self.incarnation.send.next - 1#u64 = ok kaSeq) :
      PlanEcnHoldTail self unsent (.Segment { seq := kaSeq, text := 0#u64, flags := arrive.ACK })
  | ack {fg : Bool} {p : output.Plan}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self 0#u64 unsent = ok fg)
      (no_fin : (finAlreadySent self.incarnation.send.fin && fg) = false)
      (no_ka : ecnHoldKeepAliveGuard self = false)
      (ack_ok : output.Conn.plan_ack iR iM eR eM self = ok (some p)) :
      PlanEcnHoldTail self unsent (.Segment p)
  | no_ack {fg : Bool}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self 0#u64 unsent = ok fg)
      (no_fin : (finAlreadySent self.incarnation.send.fin && fg) = false)
      (no_ka : ecnHoldKeepAliveGuard self = false)
      (ack_none : output.Conn.plan_ack iR iM eR eM self = ok none) :
      PlanEcnHoldTail self unsent (if waitsWith self unsent then .Held else .Nothing)

/-- What a run of `plan_ecn_hold` answers. -/
inductive PlanEcnHoldRun (self : conn.Conn B E) (unsent : U64) : output.Planned → Prop
  | data {mss tsRoom retransmitRoom avail smin text : U64} {fg : Bool}
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (room_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.next = ok retransmitRoom)
      (can_send : ecnHoldCanSend retransmitRoom unsent mss tsRoom = true)
      (avail_ok : output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok avail)
      (min1_ok : seq.min64 avail retransmitRoom = ok smin)
      (min2_ok : seq.min64 smin tsRoom = ok text)
      (text_pos : text > 0#u64)
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok fg) :
      PlanEcnHoldRun self unsent (.Segment
        { seq := self.incarnation.send.next, text := text,
          flags := if finAlreadySent self.incarnation.send.fin && fg then
              (arrive.ACK ||| arrive.PSH) ||| arrive.FIN
            else arrive.ACK ||| arrive.PSH })
  | zero_text {mss tsRoom retransmitRoom avail smin text : U64} {out : output.Planned}
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (room_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.next = ok retransmitRoom)
      (can_send : ecnHoldCanSend retransmitRoom unsent mss tsRoom = true)
      (avail_ok : output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok avail)
      (min1_ok : seq.min64 avail retransmitRoom = ok smin)
      (min2_ok : seq.min64 smin tsRoom = ok text)
      (text_zero : ¬ text > 0#u64)
      (tail_run : PlanEcnHoldTail iR iM eR eM self unsent out) :
      PlanEcnHoldRun self unsent out
  | no_room {mss tsRoom retransmitRoom : U64} {out : output.Planned}
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (room_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.next = ok retransmitRoom)
      (cannot_send : ecnHoldCanSend retransmitRoom unsent mss tsRoom = false)
      (tail_run : PlanEcnHoldTail iR iM eR eM self unsent out) :
      PlanEcnHoldRun self unsent out

private theorem planEcnHoldTail_det {self : conn.Conn B E} {unsent : U64}
    {r1 r2 : output.Planned}
    (h1 : PlanEcnHoldTail iR iM eR eM self unsent r1)
    (h2 : PlanEcnHoldTail iR iM eR eM self unsent r2) : r1 = r2 := by
  match h1, h2 with
  | .bare_fin .., .bare_fin .. => rfl
  | .bare_fin (fin_ok := hf1) (send_fin := hs), .keep_alive (fin_ok := hf2) (no_fin := hn) ..
  | .bare_fin (fin_ok := hf1) (send_fin := hs), .ack (fin_ok := hf2) (no_fin := hn) ..
  | .bare_fin (fin_ok := hf1) (send_fin := hs), .no_ack (fin_ok := hf2) (no_fin := hn) ..
  | .keep_alive (fin_ok := hf2) (no_fin := hn) .., .bare_fin (fin_ok := hf1) (send_fin := hs)
  | .ack (fin_ok := hf2) (no_fin := hn) .., .bare_fin (fin_ok := hf1) (send_fin := hs)
  | .no_ack (fin_ok := hf2) (no_fin := hn) .., .bare_fin (fin_ok := hf1) (send_fin := hs) =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2; rw [hs] at hn; cases hn
  | .keep_alive (ka_seq := hk1) .., .keep_alive (ka_seq := hk2) .. =>
    rw [hk1, Result.ok.injEq] at hk2; subst hk2; rfl
  | .keep_alive (ka_guard := hg) .., .ack (no_ka := hnk) ..
  | .keep_alive (ka_guard := hg) .., .no_ack (no_ka := hnk) ..
  | .ack (no_ka := hnk) .., .keep_alive (ka_guard := hg) ..
  | .no_ack (no_ka := hnk) .., .keep_alive (ka_guard := hg) .. =>
    rw [hg] at hnk; cases hnk
  | .ack (ack_ok := ha1) .., .ack (ack_ok := ha2) .. =>
    rw [ha1, Result.ok.injEq, Option.some.injEq] at ha2; subst ha2; rfl
  | .ack (ack_ok := ha1) .., .no_ack (ack_none := ha2) ..
  | .no_ack (ack_none := ha2) .., .ack (ack_ok := ha1) .. =>
    rw [ha1, Result.ok.injEq] at ha2; cases ha2
  | .no_ack .., .no_ack .. => rfl

/-- `PlanEcnHoldRun` is deterministic. -/
theorem PlanEcnHoldRun.det {self : conn.Conn B E} {unsent : U64} {r1 r2 : output.Planned}
    (h1 : PlanEcnHoldRun iR iM eR eM self unsent r1)
    (h2 : PlanEcnHoldRun iR iM eR eM self unsent r2) : r1 = r2 := by
  match h1, h2 with
  | .data (mss_ok := hm1) (ts_ok := ht1) (room_ok := hr1) (avail_ok := ha1)
      (min1_ok := h1_1) (min2_ok := h2_1) (fin_ok := hf1) ..,
    .data (mss_ok := hm2) (ts_ok := ht2) (room_ok := hr2) (avail_ok := ha2)
      (min1_ok := h1_2) (min2_ok := h2_2) (fin_ok := hf2) .. =>
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [h1_1, Result.ok.injEq] at h1_2; subst h1_2
    rw [h2_1, Result.ok.injEq] at h2_2; subst h2_2
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rfl
  | .data (mss_ok := hm1) (ts_ok := ht1) (room_ok := hr1) (avail_ok := ha1)
      (min1_ok := h1_1) (min2_ok := h2_1) (text_pos := hp) ..,
    .zero_text (mss_ok := hm2) (ts_ok := ht2) (room_ok := hr2) (avail_ok := ha2)
      (min1_ok := h1_2) (min2_ok := h2_2) (text_zero := hz) ..
  | .zero_text (mss_ok := hm2) (ts_ok := ht2) (room_ok := hr2) (avail_ok := ha2)
      (min1_ok := h1_2) (min2_ok := h2_2) (text_zero := hz) ..,
    .data (mss_ok := hm1) (ts_ok := ht1) (room_ok := hr1) (avail_ok := ha1)
      (min1_ok := h1_1) (min2_ok := h2_1) (text_pos := hp) .. =>
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [h1_1, Result.ok.injEq] at h1_2; subst h1_2
    rw [h2_1, Result.ok.injEq] at h2_2; subst h2_2
    exact absurd hp hz
  | .data (mss_ok := hm1) (ts_ok := ht1) (room_ok := hr1) (can_send := hc) ..,
    .no_room (mss_ok := hm2) (ts_ok := ht2) (room_ok := hr2) (cannot_send := hnc) ..
  | .zero_text (mss_ok := hm1) (ts_ok := ht1) (room_ok := hr1) (can_send := hc) ..,
    .no_room (mss_ok := hm2) (ts_ok := ht2) (room_ok := hr2) (cannot_send := hnc) ..
  | .no_room (mss_ok := hm2) (ts_ok := ht2) (room_ok := hr2) (cannot_send := hnc) ..,
    .data (mss_ok := hm1) (ts_ok := ht1) (room_ok := hr1) (can_send := hc) ..
  | .no_room (mss_ok := hm2) (ts_ok := ht2) (room_ok := hr2) (cannot_send := hnc) ..,
    .zero_text (mss_ok := hm1) (ts_ok := ht1) (room_ok := hr1) (can_send := hc) .. =>
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hc] at hnc; cases hnc
  | .zero_text (tail_run := ht1) .., .zero_text (tail_run := ht2) ..
  | .no_room (tail_run := ht1) .., .no_room (tail_run := ht2) .. =>
    exact planEcnHoldTail_det iR iM eR eM ht1 ht2

private theorem with_fin_eq (c : conn.Conn B E) (f : conn.Fin)
    (hf : c.incarnation.send.fin = f) :
    { c with incarnation := { c.incarnation with
      send := { c.incarnation.send with fin := f } } } = c := by
  rw [← hf]

private theorem keepAliveGuard_eq (self : conn.Conn B E) :
    (((match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) &&
        (self.incarnation.send.max = self.incarnation.send.una)) &&
      (¬ self.incarnation.ack_owed)) = ecnHoldKeepAliveGuard self := by
  unfold ecnHoldKeepAliveGuard
  cases self.incarnation.ack_owed <;> rfl

private theorem tail_to_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (h : (do
      let b ← output.Conn.fin_goes iR iM eR eM self 0#u64 unsent
      if finAlreadySent self.incarnation.send.fin && b then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment { seq := self.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b1 ←
          match self.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => ok false
          | conn.KeepAlive.Owed => ok true
        if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) &&
            (¬ self.incarnation.ack_owed) then
          let i ← self.incarnation.send.next - 1#u64
          ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
        else
          let o ← output.Conn.plan_ack iR iM eR eM self
          match o with
          | none =>
            if unsent > 0#u64 then ok output.Planned.Held
            else do
              let b2 ← output.Conn.fin_unsent iR iM eR eM self
              if b2 then ok output.Planned.Held else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) = ok out) :
    PlanEcnHoldTail iR iM eR eM self unsent out := by
  obtain ⟨fg, hfg, h1⟩ := Library.bind_ok_inv h
  cases hsf : (finAlreadySent self.incarnation.send.fin && fg) with
  | true =>
    simp only [hsf, ↓reduceIte, lift, bind_ok, Result.ok.injEq] at h1
    subst h1
    exact .bare_fin hfg hsf
  | false =>
    simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h1
    have hka_step : (match self.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok false
        | conn.KeepAlive.Owed => ok true) =
        ok (match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
      cases self.incarnation.keep_alive_owed <;> rfl
    rw [hka_step, bind_ok, keepAliveGuard_eq self] at h1
    cases hka : ecnHoldKeepAliveGuard self with
    | true =>
      simp only [hka, ↓reduceIte] at h1
      obtain ⟨kaSeq, hks, hret⟩ := Library.bind_ok_inv h1
      have hout := Library.ok_inj hret
      subst hout
      exact .keep_alive hfg hsf hka hks
    | false =>
      simp only [hka, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨o, ho, hret⟩ := Library.bind_ok_inv h1
      cases o with
      | some p =>
        have hout := Library.ok_inj hret
        subst hout
        exact .ack hfg hsf hka ho
      | none =>
        rw [held_or_nothing_eq, Result.ok.injEq] at hret
        subst hret
        exact .no_ack hfg hsf hka ho

private theorem tail_of_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (run : PlanEcnHoldTail iR iM eR eM self unsent out) :
    (do
      let b ← output.Conn.fin_goes iR iM eR eM self 0#u64 unsent
      if finAlreadySent self.incarnation.send.fin && b then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment { seq := self.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b1 ←
          match self.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => ok false
          | conn.KeepAlive.Owed => ok true
        if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) &&
            (¬ self.incarnation.ack_owed) then
          let i ← self.incarnation.send.next - 1#u64
          ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
        else
          let o ← output.Conn.plan_ack iR iM eR eM self
          match o with
          | none =>
            if unsent > 0#u64 then ok output.Planned.Held
            else do
              let b2 ← output.Conn.fin_unsent iR iM eR eM self
              if b2 then ok output.Planned.Held else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) = ok out := by
  have hka_step : (match self.incarnation.keep_alive_owed with
      | conn.KeepAlive.No => ok false
      | conn.KeepAlive.Owed => ok true) =
      ok (match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
    cases self.incarnation.keep_alive_owed <;> rfl
  match run with
  | .bare_fin (fin_ok := hfg) (send_fin := hsf) =>
    rw [hfg, bind_ok]
    simp only [hsf, ↓reduceIte, lift, bind_ok]
  | .keep_alive (fin_ok := hfg) (no_fin := hsf) (ka_guard := hka) (ka_seq := hks) =>
    rw [hfg, bind_ok]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    rw [hka_step, bind_ok, keepAliveGuard_eq self]
    simp only [hka, ↓reduceIte]
    rw [hks, bind_ok]
  | .ack (fin_ok := hfg) (no_fin := hsf) (no_ka := hka) (ack_ok := ho) =>
    rw [hfg, bind_ok]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    rw [hka_step, bind_ok, keepAliveGuard_eq self]
    simp only [hka, Bool.false_eq_true, ↓reduceIte]
    rw [ho, bind_ok]
  | .no_ack (fin_ok := hfg) (no_fin := hsf) (no_ka := hka) (ack_none := ho) =>
    rw [hfg, bind_ok]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    rw [hka_step, bind_ok, keepAliveGuard_eq self]
    simp only [hka, Bool.false_eq_true, ↓reduceIte]
    rw [ho, bind_ok, held_or_nothing_eq]

theorem plan_ecn_hold_to_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (h : output.Conn.plan_ecn_hold iR iM eR eM self unsent = ok out) :
    PlanEcnHoldRun iR iM eR eM self unsent out := by
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨mss, hmss, h1⟩ := Library.bind_ok_inv h
  obtain ⟨tsRoom, hts, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨f, finSent⟩, hfin, h2⟩ := Library.bind_ok_inv h2
  simp only [uncurry_apply_pair] at h2
  have hfin_eq : f = self.incarnation.send.fin ∧
      finSent = finAlreadySent self.incarnation.send.fin := by
    cases hsf : self.incarnation.send.fin <;>
      (rw [hsf] at hfin; dsimp only at hfin
       obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hfin; exact ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := hfin_eq
  simp only [with_fin_eq self self.incarnation.send.fin rfl] at h2
  obtain ⟨retransmitRoom, hroom, h3⟩ := Library.bind_ok_inv h2
  cases hcan : ecnHoldCanSend retransmitRoom unsent mss tsRoom with
  | false =>
    have hcan' : (((decide (retransmitRoom > 0#u64) && decide (unsent > 0#u64)) &&
        decide (mss > 0#u64)) && decide (tsRoom > 0#u64)) = false := hcan
    simp only [hcan', Bool.false_eq_true, ↓reduceIte] at h3
    exact .no_room hmss hts hroom hcan (tail_to_run iR iM eR eM h3)
  | true =>
    have hcan' : (((decide (retransmitRoom > 0#u64) && decide (unsent > 0#u64)) &&
        decide (mss > 0#u64)) && decide (tsRoom > 0#u64)) = true := hcan
    simp only [hcan', ↓reduceIte] at h3
    obtain ⟨avail, havail, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨smin, hmin1, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨text, hmin2, h6⟩ := Library.bind_ok_inv h5
    by_cases htp : text > 0#u64
    · simp only [htp, ↓reduceIte] at h6
      obtain ⟨fg, hfg, h7⟩ := Library.bind_ok_inv h6
      cases hsf : finAlreadySent self.incarnation.send.fin && fg with
      | true =>
        simp only [hsf, ↓reduceIte, lift, bind_ok, Result.ok.injEq] at h7
        subst h7
        simpa [hsf] using PlanEcnHoldRun.data hmss hts hroom hcan havail hmin1 hmin2 htp hfg
      | false =>
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, Result.ok.injEq] at h7
        subst h7
        simpa [hsf] using PlanEcnHoldRun.data hmss hts hroom hcan havail hmin1 hmin2 htp hfg
    · simp only [htp, ↓reduceIte] at h6
      exact .zero_text hmss hts hroom hcan havail hmin1 hmin2 htp (tail_to_run iR iM eR eM h6)

theorem plan_ecn_hold_of_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (run : PlanEcnHoldRun iR iM eR eM self unsent out) :
    output.Conn.plan_ecn_hold iR iM eR eM self unsent = ok out := by
  unfold output.Conn.plan_ecn_hold
  match run with
  | .data (mss := mss) (tsRoom := tsRoom) (retransmitRoom := retransmitRoom)
      (fg := fg) (mss_ok := hmss) (ts_ok := hts) (room_ok := hroom) (can_send := hcan)
      (avail_ok := havail) (min1_ok := hmin1) (min2_ok := hmin2)
      (text_pos := htp) (fin_ok := hfg) =>
    rw [hmss, bind_ok, hts, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self.incarnation.send.fin, finAlreadySent self.incarnation.send.fin))).trans ?_
    · cases self.incarnation.send.fin <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    simp only [with_fin_eq self self.incarnation.send.fin rfl]
    rw [hroom, bind_ok]
    have hcan' : (((decide (retransmitRoom > 0#u64) && decide (unsent > 0#u64)) &&
        decide (mss > 0#u64)) && decide (tsRoom > 0#u64)) = true := hcan
    simp only [hcan', ↓reduceIte]
    rw [havail, bind_ok, hmin1, bind_ok, hmin2, bind_ok]
    simp only [htp, ↓reduceIte]
    rw [hfg, bind_ok]
    simp only [lift, bind_ok]
    cases finAlreadySent self.incarnation.send.fin && fg <;> simp
  | .zero_text (mss := mss) (tsRoom := tsRoom) (retransmitRoom := retransmitRoom)
      (mss_ok := hmss) (ts_ok := hts) (room_ok := hroom) (can_send := hcan)
      (avail_ok := havail) (min1_ok := hmin1) (min2_ok := hmin2)
      (text_zero := htp) (tail_run := htail) =>
    rw [hmss, bind_ok, hts, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self.incarnation.send.fin, finAlreadySent self.incarnation.send.fin))).trans ?_
    · cases self.incarnation.send.fin <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    simp only [with_fin_eq self self.incarnation.send.fin rfl]
    rw [hroom, bind_ok]
    have hcan' : (((decide (retransmitRoom > 0#u64) && decide (unsent > 0#u64)) &&
        decide (mss > 0#u64)) && decide (tsRoom > 0#u64)) = true := hcan
    simp only [hcan', ↓reduceIte]
    rw [havail, bind_ok, hmin1, bind_ok, hmin2, bind_ok]
    simp only [htp, ↓reduceIte]
    exact tail_of_run iR iM eR eM htail
  | .no_room (mss := mss) (tsRoom := tsRoom) (retransmitRoom := retransmitRoom)
      (mss_ok := hmss) (ts_ok := hts) (room_ok := hroom) (cannot_send := hcan)
      (tail_run := htail) =>
    rw [hmss, bind_ok, hts, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self.incarnation.send.fin, finAlreadySent self.incarnation.send.fin))).trans ?_
    · cases self.incarnation.send.fin <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    simp only [with_fin_eq self self.incarnation.send.fin rfl]
    rw [hroom, bind_ok]
    have hcan' : (((decide (retransmitRoom > 0#u64) && decide (unsent > 0#u64)) &&
        decide (mss > 0#u64)) && decide (tsRoom > 0#u64)) = false := hcan
    simp only [hcan', Bool.false_eq_true, ↓reduceIte]
    exact tail_of_run iR iM eR eM htail

/-- Equation of `plan_ecn_hold` with its `Fin` match folded into `finAlreadySent`. -/
theorem plan_ecn_hold_eq (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_ecn_hold iR iM eR eM self unsent = (do
      let mss ← output.Conn.data_mss_cold iR iM eR eM self
      let ts_room ← output.Conn.ts_byte_room iR iM eR eM self
      let retransmit_room ← seq.sub0 self.incarnation.send.max self.incarnation.send.next
      if (((retransmit_room > 0#u64) && (unsent > 0#u64)) && (mss > 0#u64)) &&
          (ts_room > 0#u64) then
        let i ← output.Conn.sendable_unsent iR iM eR eM self unsent mss
        let i1 ← seq.min64 i retransmit_room
        let text ← seq.min64 i1 ts_room
        if text > 0#u64 then
          let b ← output.Conn.fin_goes iR iM eR eM self text unsent
          let flags ← lift (arrive.ACK ||| arrive.PSH)
          if finAlreadySent self.incarnation.send.fin && b then
            let flags1 ← lift (flags ||| arrive.FIN)
            ok (output.Planned.Segment
              { seq := self.incarnation.send.next, text := text, flags := flags1 })
          else
            ok (output.Planned.Segment
              { seq := self.incarnation.send.next, text := text, flags := flags })
        else
          let b ← output.Conn.fin_goes iR iM eR eM self 0#u64 unsent
          if finAlreadySent self.incarnation.send.fin && b then
            let i2 ← lift (arrive.ACK ||| arrive.FIN)
            ok (output.Planned.Segment
              { seq := self.incarnation.send.next, text := 0#u64, flags := i2 })
          else
            let b1 ←
              match self.incarnation.keep_alive_owed with
              | conn.KeepAlive.No => ok false
              | conn.KeepAlive.Owed => ok true
            if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) &&
                (¬ self.incarnation.ack_owed) then
              let i2 ← self.incarnation.send.next - 1#u64
              ok (output.Planned.Segment
                { seq := i2, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM eR eM self
              match o with
              | none =>
                if unsent > 0#u64 then ok output.Planned.Held
                else do
                  let b2 ← output.Conn.fin_unsent iR iM eR eM self
                  if b2 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)
      else
        let b ← output.Conn.fin_goes iR iM eR eM self 0#u64 unsent
        if finAlreadySent self.incarnation.send.fin && b then
          let i ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text := 0#u64, flags := i })
        else
          let b1 ←
            match self.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) &&
              (¬ self.incarnation.ack_owed) then
            let i ← self.incarnation.send.next - 1#u64
            ok (output.Planned.Segment
              { seq := i, text := 0#u64, flags := arrive.ACK })
          else
            let o ← output.Conn.plan_ack iR iM eR eM self
            match o with
            | none =>
              if unsent > 0#u64 then ok output.Planned.Held
              else do
                let b2 ← output.Conn.fin_unsent iR iM eR eM self
                if b2 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) := by
  unfold output.Conn.plan_ecn_hold
  cases hf : self.incarnation.send.fin <;>
    simp only [finAlreadySent, bind_ok, uncurry_apply_pair, with_fin_eq self _ hf] <;> rfl

/-- The effect lemma of `plan_ecn_hold`, the only proof that unfolds it. -/
theorem plan_ecn_hold_effect (self : conn.Conn B E) (unsent : U64) (out : output.Planned) :
    output.Conn.plan_ecn_hold iR iM eR eM self unsent = ok out ↔
      PlanEcnHoldRun iR iM eR eM self unsent out :=
  ⟨plan_ecn_hold_to_run iR iM eR eM, plan_ecn_hold_of_run iR iM eR eM⟩

end TcpEffect
