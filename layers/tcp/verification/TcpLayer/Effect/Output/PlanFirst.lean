module

public import FictionetLayerTcp.Groups.output_Conn_data_mss
public import Library

@[expose] public section

/-! # `Conn::plan_first`, the one place proofs read it

`plan_first` plans the first retransmission segment: a 1-byte zero-window probe
when `send.window = 0`, `send.next = send.una < send.max`, recovery is
`Recovery.None`, and both `unsent` and `data_mss` are positive; otherwise it
finds the first SACK hole from `max(send.una, min(send_cold.rxt, send.max))`
to `send.max`, chooses `(start, avail)` from that hole (when `sacked.len > 0`
and `hStart < hEnd`) or from `send.una`, clamps `avail` by `data_mss` and
window `room`, calls `plan_again`, and drops the segment if both `p.text = 0`
and `FIN` is clear or if `start > send.una` and `start + p.text` exceeds
`send.una + cwnd`.

`plan_first_effect` states all outcomes as `PlanFirstRun`. This is the only
file that unfolds `output.Conn.plan_first`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `plan_first` sees no active congestion recovery (`Recovery.None`). -/
def planFirstNotRecovering (rec : congestion.Recovery) : Bool :=
  match rec with
  | .None => true
  | .Fast | .Timeout => false

/-- Guard for emitting a 1-byte zero-window probe in `plan_first`. -/
def planFirstZeroWinProbe (self : conn.Conn B E) (unsent mss : U64) : Bool :=
  (((((decide (self.incarnation.send.window = 0#u64) &&
      decide (self.incarnation.send.next = self.incarnation.send.una)) &&
      decide (self.incarnation.send.una < self.incarnation.send.max)) &&
      planFirstNotRecovering self.incarnation.congestion.recovery) &&
      decide (unsent > 0#u64)) &&
      decide (mss > 0#u64))

/-- Guard for whether a SACK hole `(hStart, hEnd)` supplies the segment span. -/
def planFirstHasHole (self : conn.Conn B E) (hStart hEnd : U64) : Bool :=
  decide (self.sacked.len > 0#usize) && decide (hStart < hEnd)

/-- Guard for dropping the fallback segment in `plan_first`. -/
def planFirstDropped (self : conn.Conn B E) (start : U64) (p : output.Plan) : Bool :=
  (decide (p.text = 0#u64) && decide ((p.flags &&& arrive.FIN) = 0#u8)) ||
    (decide (start > self.incarnation.send.una) &&
      decide (core.num.U64.saturating_add start p.text >
        core.num.U64.saturating_add self.incarnation.send.una self.incarnation.congestion.cwnd))

/-- How `plan_first` chooses `(start, avail)` from the first SACK hole `(hStart, hEnd)`. -/
inductive PlanFirstSpan (self : conn.Conn B E) (hStart hEnd : U64) : U64 → U64 → Prop
  /-- A SACK hole is open: start at `hStart` with up to `min (hEnd - hStart) held`. -/
  | hole {off held holeLen avail : U64}
      (has_hole : planFirstHasHole self hStart hEnd = true)
      (off_ok : seq.sub0 hStart self.incarnation.send.una = ok off)
      (held_ok : seq.sub0 (UScalar.cast .U64 self.send_buffer.len) off = ok held)
      (hole_len_ok : hEnd - hStart = ok holeLen)
      (avail_ok : seq.min64 holeLen held = ok avail) :
      PlanFirstSpan self hStart hEnd hStart avail
  /-- No usable SACK hole: start at `send.una` with up to `min (send.max - send.una) len`. -/
  | no_hole {sent avail : U64}
      (no_hole : planFirstHasHole self hStart hEnd = false)
      (sent_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.una = ok sent)
      (avail_ok : seq.min64 sent (UScalar.cast .U64 self.send_buffer.len) = ok avail) :
      PlanFirstSpan self hStart hEnd self.incarnation.send.una avail

/-- `PlanFirstSpan` is deterministic. -/
theorem PlanFirstSpan.det {self : conn.Conn B E} {hStart hEnd s1 a1 s2 a2 : U64}
    (h1 : PlanFirstSpan self hStart hEnd s1 a1)
    (h2 : PlanFirstSpan self hStart hEnd s2 a2) : s1 = s2 ∧ a1 = a2 := by
  match h1, h2 with
  | .hole (off_ok := ho1) (held_ok := hh1) (hole_len_ok := hl1) (avail_ok := ha1) ..,
    .hole (off_ok := ho2) (held_ok := hh2) (hole_len_ok := hl2) (avail_ok := ha2) .. =>
    rw [ho1, Result.ok.injEq] at ho2; subst ho2
    rw [hh1, Result.ok.injEq] at hh2; subst hh2
    rw [hl1, Result.ok.injEq] at hl2; subst hl2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    exact ⟨rfl, rfl⟩
  | .hole (has_hole := hh) .., .no_hole (no_hole := hn) ..
  | .no_hole (no_hole := hn) .., .hole (has_hole := hh) .. =>
    rw [hh] at hn; cases hn
  | .no_hole (sent_ok := hs1) (avail_ok := ha1) ..,
    .no_hole (sent_ok := hs2) (avail_ok := ha2) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    exact ⟨rfl, rfl⟩

/-- What a run of `plan_first` answers. -/
inductive PlanFirstRun (self : conn.Conn B E) : Option output.Plan → Prop
  /-- Zero-window probe: 1 byte at `send.una` with `ACK | PSH`. -/
  | probe {unsent mss : U64}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (probe : planFirstZeroWinProbe self unsent mss = true) :
      PlanFirstRun self (some
        { seq := self.incarnation.send.una,
          text := 1#u64,
          flags := arrive.ACK ||| arrive.PSH })
  /-- Fallback segment is empty (no text and no FIN) or exceeds `cwnd` past `send.una`. -/
  | dropped {unsent mss rxtClamped fromSeq hStart hEnd start avail room availMss text : U64}
      {p : output.Plan}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (not_probe : planFirstZeroWinProbe self unsent mss = false)
      (rxt_ok : seq.min64 self.incarnation.send_cold.rxt self.incarnation.send.max = ok rxtClamped)
      (from_ok : seq.max64 self.incarnation.send.una rxtClamped = ok fromSeq)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked fromSeq self.incarnation.send.max =
        ok (hStart, hEnd))
      (span : PlanFirstSpan self hStart hEnd start avail)
      (room_ok : seq.sub0
        (core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.window)
        start = ok room)
      (min1_ok : seq.min64 avail mss = ok availMss)
      (min2_ok : seq.min64 availMss room = ok text)
      (again_ok : output.Conn.plan_again iR iM eR eM self start text = ok p)
      (dropped : planFirstDropped self start p = true) :
      PlanFirstRun self none
  /-- Fallback segment from `plan_again` passes both guards and is emitted. -/
  | planned {unsent mss rxtClamped fromSeq hStart hEnd start avail room availMss text : U64}
      {p : output.Plan}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
      (mss_ok : output.Conn.data_mss iR iM eR eM self = ok mss)
      (not_probe : planFirstZeroWinProbe self unsent mss = false)
      (rxt_ok : seq.min64 self.incarnation.send_cold.rxt self.incarnation.send.max = ok rxtClamped)
      (from_ok : seq.max64 self.incarnation.send.una rxtClamped = ok fromSeq)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked fromSeq self.incarnation.send.max =
        ok (hStart, hEnd))
      (span : PlanFirstSpan self hStart hEnd start avail)
      (room_ok : seq.sub0
        (core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.window)
        start = ok room)
      (min1_ok : seq.min64 avail mss = ok availMss)
      (min2_ok : seq.min64 availMss room = ok text)
      (again_ok : output.Conn.plan_again iR iM eR eM self start text = ok p)
      (keep : planFirstDropped self start p = false) :
      PlanFirstRun self (some p)

/-- `PlanFirstRun` is deterministic. -/
theorem PlanFirstRun.det {self : conn.Conn B E} {r1 r2 : Option output.Plan}
    (h1 : PlanFirstRun iR iM eR eM self r1)
    (h2 : PlanFirstRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .probe .., .probe .. => rfl
  | .probe (unsent_ok := hu1) (mss_ok := hm1) (probe := hp) ..,
    .dropped (unsent_ok := hu2) (mss_ok := hm2) (not_probe := hnp) ..
  | .probe (unsent_ok := hu1) (mss_ok := hm1) (probe := hp) ..,
    .planned (unsent_ok := hu2) (mss_ok := hm2) (not_probe := hnp) ..
  | .dropped (unsent_ok := hu2) (mss_ok := hm2) (not_probe := hnp) ..,
    .probe (unsent_ok := hu1) (mss_ok := hm1) (probe := hp) ..
  | .planned (unsent_ok := hu2) (mss_ok := hm2) (not_probe := hnp) ..,
    .probe (unsent_ok := hu1) (mss_ok := hm1) (probe := hp) .. =>
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hp] at hnp; cases hnp
  | .dropped .., .dropped .. => rfl
  | .dropped (unsent_ok := hu1) (mss_ok := hm1) (rxt_ok := hr1) (from_ok := hf1)
      (hole_ok := hh1) (span := hs1) (room_ok := hrm1) (min1_ok := h1_1)
      (min2_ok := h2_1) (again_ok := ha1) (dropped := hd) ..,
    .planned (unsent_ok := hu2) (mss_ok := hm2) (rxt_ok := hr2) (from_ok := hf2)
      (hole_ok := hh2) (span := hs2) (room_ok := hrm2) (min1_ok := h1_2)
      (min2_ok := h2_2) (again_ok := ha2) (keep := hk) ..
  | .planned (unsent_ok := hu2) (mss_ok := hm2) (rxt_ok := hr2) (from_ok := hf2)
      (hole_ok := hh2) (span := hs2) (room_ok := hrm2) (min1_ok := h1_2)
      (min2_ok := h2_2) (again_ok := ha2) (keep := hk) ..,
    .dropped (unsent_ok := hu1) (mss_ok := hm1) (rxt_ok := hr1) (from_ok := hf1)
      (hole_ok := hh1) (span := hs1) (room_ok := hrm1) (min1_ok := h1_1)
      (min2_ok := h2_1) (again_ok := ha1) (dropped := hd) .. =>
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hh1, Result.ok.injEq, Prod.mk.injEq] at hh2
    obtain ⟨rfl, rfl⟩ := hh2
    obtain ⟨rfl, rfl⟩ := PlanFirstSpan.det hs1 hs2
    rw [hrm1, Result.ok.injEq] at hrm2; subst hrm2
    rw [h1_1, Result.ok.injEq] at h1_2; subst h1_2
    rw [h2_1, Result.ok.injEq] at h2_2; subst h2_2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hd] at hk; cases hk
  | .planned (unsent_ok := hu1) (mss_ok := hm1) (rxt_ok := hr1) (from_ok := hf1)
      (hole_ok := hh1) (span := hs1) (room_ok := hrm1) (min1_ok := h1_1)
      (min2_ok := h2_1) (again_ok := ha1) ..,
    .planned (unsent_ok := hu2) (mss_ok := hm2) (rxt_ok := hr2) (from_ok := hf2)
      (hole_ok := hh2) (span := hs2) (room_ok := hrm2) (min1_ok := h1_2)
      (min2_ok := h2_2) (again_ok := ha2) .. =>
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hh1, Result.ok.injEq, Prod.mk.injEq] at hh2
    obtain ⟨rfl, rfl⟩ := hh2
    obtain ⟨rfl, rfl⟩ := PlanFirstSpan.det hs1 hs2
    rw [hrm1, Result.ok.injEq] at hrm2; subst hrm2
    rw [h1_1, Result.ok.injEq] at h1_2; subst h1_2
    rw [h2_1, Result.ok.injEq] at h2_2; subst h2_2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rfl

private theorem with_recovery_eq (c : conn.Conn B E) (r : congestion.Recovery)
    (hr : c.incarnation.congestion.recovery = r) :
    { c with incarnation := { c.incarnation with
      congestion := { c.incarnation.congestion with recovery := r } } } = c := by
  rw [← hr]

private def spanChoice (self : conn.Conn B E) (hStart hEnd : U64) : Result (U64 × U64) :=
  if (self.sacked.len > 0#usize) && (hStart < hEnd) then do
    let i3 ← lift (UScalar.cast .U64 self.send_buffer.len)
    let i4 ← seq.sub0 hStart self.incarnation.send.una
    let held ← seq.sub0 i3 i4
    let i5 ← hEnd - hStart
    let i6 ← seq.min64 i5 held
    ok (hStart, i6)
  else do
    let i3 ← seq.sub0 self.incarnation.send.max self.incarnation.send.una
    let i4 ← lift (UScalar.cast .U64 self.send_buffer.len)
    let i5 ← seq.min64 i3 i4
    ok (self.incarnation.send.una, i5)

private theorem spanChoice_to_span {self : conn.Conn B E} {hStart hEnd start avail : U64}
    (h : spanChoice self hStart hEnd = ok (start, avail)) :
    PlanFirstSpan self hStart hEnd start avail := by
  unfold spanChoice at h
  cases hhole : planFirstHasHole self hStart hEnd with
  | true =>
    have hhole' : (decide (self.sacked.len > 0#usize) && decide (hStart < hEnd)) = true := hhole
    simp only [hhole', ↓reduceIte, lift, bind_ok] at h
    obtain ⟨off, hoff, h1⟩ := Library.bind_ok_inv h
    obtain ⟨held, hheld, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨holeLen, hlen, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨av, hav, hret⟩ := Library.bind_ok_inv h3
    obtain ⟨hs, ha⟩ := Library.ok_pair_inj hret
    rw [← hs, ← ha]
    exact .hole hhole hoff hheld hlen hav
  | false =>
    have hhole' : (decide (self.sacked.len > 0#usize) && decide (hStart < hEnd)) = false := hhole
    simp only [hhole', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨sent, hsent, h1⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h1
    obtain ⟨av, hav, hret⟩ := Library.bind_ok_inv h1
    obtain ⟨hs, ha⟩ := Library.ok_pair_inj hret
    rw [← hs, ← ha]
    exact .no_hole hhole hsent hav

private theorem spanChoice_of_span {self : conn.Conn B E} {hStart hEnd start avail : U64}
    (h : PlanFirstSpan self hStart hEnd start avail) :
    spanChoice self hStart hEnd = ok (start, avail) := by
  unfold spanChoice
  match h with
  | .hole (has_hole := hh) (off_ok := hoff) (held_ok := hheld)
      (hole_len_ok := hlen) (avail_ok := hav) =>
    have hh' : (decide (self.sacked.len > 0#usize) && decide (hStart < hEnd)) = true := hh
    simp only [hh', ↓reduceIte, lift, bind_ok, hoff, hheld, hlen, hav]
  | .no_hole (no_hole := hn) (sent_ok := hsent) (avail_ok := hav) =>
    have hn' : (decide (self.sacked.len > 0#usize) && decide (hStart < hEnd)) = false := hn
    simp only [hn', Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hsent, hav]

private def fallbackBody (self : conn.Conn B E) : Result (Option output.Plan) := do
  let i2 ← seq.min64 self.incarnation.send_cold.rxt self.incarnation.send.max
  let «from» ← seq.max64 self.incarnation.send.una i2
  let (h_start, h_end) ←
    assemble.Runs.first_hole eR eM self.sacked «from» self.incarnation.send.max
  let (start, avail) ← spanChoice self h_start h_end
  let i3 ←
    lift (core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.window)
  let room ← seq.sub0 i3 start
  let i4 ← output.Conn.data_mss iR iM eR eM self
  let i5 ← seq.min64 avail i4
  let i6 ← seq.min64 i5 room
  let p ← output.Conn.plan_again iR iM eR eM self start i6
  let i7 ← lift (p.flags &&& arrive.FIN)
  let i8 ← lift (core.num.U64.saturating_add start p.text)
  let i9 ←
    lift (core.num.U64.saturating_add self.incarnation.send.una self.incarnation.congestion.cwnd)
  if ((p.text = 0#u64) && (i7 = 0#u8)) ||
      ((start > self.incarnation.send.una) && (i8 > i9)) then
    ok none
  else ok (some p)

private theorem fallbackBody_to_run {self : conn.Conn B E} {unsent mss : U64}
    {out : Option output.Plan}
    (hunsent : conn.Conn.unsent iR iM eR eM self = ok unsent)
    (hmss : output.Conn.data_mss iR iM eR eM self = ok mss)
    (hnot_probe : planFirstZeroWinProbe self unsent mss = false)
    (h : fallbackBody iR iM eR eM self = ok out) :
    PlanFirstRun iR iM eR eM self out := by
  unfold fallbackBody at h
  obtain ⟨rxtClamped, hrxt, h⟩ := Library.bind_ok_inv h
  obtain ⟨fromSeq, hfrom, h⟩ := Library.bind_ok_inv h
  obtain ⟨hStart, hEnd, hhole, h⟩ := Library.bind_pair_ok_inv h
  obtain ⟨start, avail, hspan_raw, h⟩ := Library.bind_pair_ok_inv h
  have hspan : PlanFirstSpan self hStart hEnd start avail := spanChoice_to_span hspan_raw
  simp only [lift, bind_ok] at h
  obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
  obtain ⟨mss', hmss', h⟩ := Library.bind_ok_inv h
  rw [hmss, Result.ok.injEq] at hmss'
  subst hmss'
  obtain ⟨availMss, hmin1, h⟩ := Library.bind_ok_inv h
  obtain ⟨text, hmin2, h⟩ := Library.bind_ok_inv h
  obtain ⟨p, hagain, h⟩ := Library.bind_ok_inv h
  cases hdrop : planFirstDropped self start p with
  | true =>
    have hdrop' : ((decide (p.text = 0#u64) && decide ((p.flags &&& arrive.FIN) = 0#u8)) ||
        (decide (start > self.incarnation.send.una) &&
          decide (core.num.U64.saturating_add start p.text >
            core.num.U64.saturating_add self.incarnation.send.una
              self.incarnation.congestion.cwnd))) = true := hdrop
    simp only [hdrop', ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .dropped hunsent hmss hnot_probe hrxt hfrom hhole hspan hroom hmin1 hmin2 hagain hdrop
  | false =>
    have hdrop' : ((decide (p.text = 0#u64) && decide ((p.flags &&& arrive.FIN) = 0#u8)) ||
        (decide (start > self.incarnation.send.una) &&
          decide (core.num.U64.saturating_add start p.text >
            core.num.U64.saturating_add self.incarnation.send.una
              self.incarnation.congestion.cwnd))) = false := hdrop
    simp only [hdrop', Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .planned hunsent hmss hnot_probe hrxt hfrom hhole hspan hroom hmin1 hmin2 hagain hdrop

private theorem fallbackBody_of_run {self : conn.Conn B E}
    {mss rxtClamped fromSeq hStart hEnd start avail room availMss text : U64}
    {p : output.Plan}
    (hmss : output.Conn.data_mss iR iM eR eM self = ok mss)
    (hrxt : seq.min64 self.incarnation.send_cold.rxt self.incarnation.send.max = ok rxtClamped)
    (hfrom : seq.max64 self.incarnation.send.una rxtClamped = ok fromSeq)
    (hhole : assemble.Runs.first_hole eR eM self.sacked fromSeq self.incarnation.send.max =
      ok (hStart, hEnd))
    (hspan : PlanFirstSpan self hStart hEnd start avail)
    (hroom : seq.sub0
      (core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.window)
      start = ok room)
    (hmin1 : seq.min64 avail mss = ok availMss)
    (hmin2 : seq.min64 availMss room = ok text)
    (hagain : output.Conn.plan_again iR iM eR eM self start text = ok p) :
    fallbackBody iR iM eR eM self =
      ok (if planFirstDropped self start p then none else some p) := by
  unfold fallbackBody
  rw [hrxt, bind_ok, hfrom, bind_ok, hhole, bind_ok]
  simp only [uncurry_apply_pair]
  rw [spanChoice_of_span hspan, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  rw [hroom, bind_ok, hmss, bind_ok, hmin1, bind_ok, hmin2, bind_ok, hagain, bind_ok]
  cases hdrop : planFirstDropped self start p with
  | true =>
    have hdrop' : ((decide (p.text = 0#u64) && decide ((p.flags &&& arrive.FIN) = 0#u8)) ||
        (decide (start > self.incarnation.send.una) &&
          decide (core.num.U64.saturating_add start p.text >
            core.num.U64.saturating_add self.incarnation.send.una
              self.incarnation.congestion.cwnd))) = true := hdrop
    simp only [hdrop', ↓reduceIte]
  | false =>
    have hdrop' : ((decide (p.text = 0#u64) && decide ((p.flags &&& arrive.FIN) = 0#u8)) ||
        (decide (start > self.incarnation.send.una) &&
          decide (core.num.U64.saturating_add start p.text >
            core.num.U64.saturating_add self.incarnation.send.una
              self.incarnation.congestion.cwnd))) = false := hdrop
    simp only [hdrop', Bool.false_eq_true, ↓reduceIte]

private theorem plan_first_body_eq (self : conn.Conn B E) :
    output.Conn.plan_first iR iM eR eM self = (do
      let unsent ← conn.Conn.unsent iR iM eR eM self
      let mss ← output.Conn.data_mss iR iM eR eM self
      if planFirstZeroWinProbe self unsent mss then
        let flags ← lift (arrive.ACK ||| arrive.PSH)
        ok (some { seq := self.incarnation.send.una, text := 1#u64, flags := flags })
      else
        fallbackBody iR iM eR eM self) := by
  unfold output.Conn.plan_first fallbackBody spanChoice planFirstZeroWinProbe
    planFirstNotRecovering
  cases hrec : self.incarnation.congestion.recovery <;>
    simp only [bind_ok, uncurry_apply_pair, with_recovery_eq self _ hrec]

theorem plan_first_to_run {self : conn.Conn B E} {out : Option output.Plan}
    (h : output.Conn.plan_first iR iM eR eM self = ok out) :
    PlanFirstRun iR iM eR eM self out := by
  rw [plan_first_body_eq] at h
  obtain ⟨unsent, hunsent, h⟩ := Library.bind_ok_inv h
  obtain ⟨mss, hmss, h⟩ := Library.bind_ok_inv h
  cases hprobe : planFirstZeroWinProbe self unsent mss with
  | true =>
    simp only [hprobe, ↓reduceIte, lift, bind_ok, Result.ok.injEq] at h
    subst h
    exact .probe hunsent hmss hprobe
  | false =>
    simp only [hprobe, Bool.false_eq_true, ↓reduceIte] at h
    exact fallbackBody_to_run iR iM eR eM hunsent hmss hprobe h

theorem plan_first_of_run {self : conn.Conn B E} {out : Option output.Plan}
    (run : PlanFirstRun iR iM eR eM self out) :
    output.Conn.plan_first iR iM eR eM self = ok out := by
  rw [plan_first_body_eq]
  match run with
  | .probe (unsent_ok := hunsent) (mss_ok := hmss) (probe := hprobe) =>
    rw [hunsent, bind_ok, hmss, bind_ok]
    simp only [hprobe, ↓reduceIte, lift, bind_ok]
  | .dropped (unsent_ok := hunsent) (mss_ok := hmss) (not_probe := hprobe) (rxt_ok := hrxt)
      (from_ok := hfrom) (hole_ok := hhole) (span := hspan) (room_ok := hroom)
      (min1_ok := hmin1) (min2_ok := hmin2) (again_ok := hagain) (dropped := hdrop) =>
    rw [hunsent, bind_ok, hmss, bind_ok]
    simp only [hprobe, Bool.false_eq_true, ↓reduceIte]
    rw [fallbackBody_of_run iR iM eR eM hmss hrxt hfrom hhole hspan hroom hmin1 hmin2 hagain]
    simp only [hdrop, ↓reduceIte]
  | .planned (unsent_ok := hunsent) (mss_ok := hmss) (not_probe := hprobe) (rxt_ok := hrxt)
      (from_ok := hfrom) (hole_ok := hhole) (span := hspan) (room_ok := hroom)
      (min1_ok := hmin1) (min2_ok := hmin2) (again_ok := hagain) (keep := hdrop) =>
    rw [hunsent, bind_ok, hmss, bind_ok]
    simp only [hprobe, Bool.false_eq_true, ↓reduceIte]
    rw [fallbackBody_of_run iR iM eR eM hmss hrxt hfrom hhole hspan hroom hmin1 hmin2 hagain]
    simp only [hdrop, Bool.false_eq_true, ↓reduceIte]

/-- The effect lemma of `plan_first`, the only proof that unfolds it. -/
theorem plan_first_effect (self : conn.Conn B E) (out : Option output.Plan) :
    output.Conn.plan_first iR iM eR eM self = ok out ↔ PlanFirstRun iR iM eR eM self out :=
  ⟨plan_first_to_run iR iM eR eM, plan_first_of_run iR iM eR eM⟩

end TcpEffect
