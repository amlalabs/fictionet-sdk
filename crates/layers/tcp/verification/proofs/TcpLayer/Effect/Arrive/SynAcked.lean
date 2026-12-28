import FictionetLayerTcp
import Library

/-! # `Conn::syn_acked`, the one place proofs read it

`Conn::syn_acked self seg` runs when the connection's SYN is acknowledged:

1. Moves the RTT estimator into its data phase via
   `fictionet_core.rtt.Tcp.begin_data` and takes an ACK RTT sample via
   `arrive.Conn.sample_from_ack` from `seg.stamps`, over `SND.ISS` up to `SND.UNA`.
2. Sets `conn.COLD_IW` in `cold_mask`, sets `retrans.probe_since` to `seq.FAR`,
   clears `retrans.retransmissions` and `retrans.r1_advised`, records
   `una_since` as `now`, and refreshes the cold mask via
   `conn.Conn.refresh_cold_mask`.
3. Updates the retransmission timer:
   - `drained`: when `SND.MAX ≤ SND.UNA`, disarms retransmission at `seq.FAR`.
   - `armed`: when `SND.UNA < SND.MAX`, records `retry_since`
     as `now`, reads `conn.Conn.rto_ms`, and arms retransmission at
     `now.saturating_add rto`.
4. Updates the idle timer (`SynAckedIdle`): runs `alive.Conn.arm_idle` when
   `alive.Conn.idle_on` answers `true`, or keeps the row unchanged when it
   answers `false`.

`syn_acked_effect` states a run as `SynAckedRun`. This is the only file that
unfolds `arrive.Conn.syn_acked`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row passed to `conn.Conn.refresh_cold_mask`: sets `conn.COLD_IW` in
`cold_mask`, sets `probe_since` to `seq.FAR`, clears `retransmissions` and
`r1_advised`, and records `una_since` as `now`. -/
def synAckedPreRefresh (self1 : conn.Conn B E) : conn.Conn B E :=
  { self1 with
    incarnation :=
      { self1.incarnation with
        cold_mask := self1.incarnation.cold_mask ||| conn.COLD_IW,
        retrans :=
          { self1.incarnation.retrans with
            probe_since := seq.FAR,
            una_since := self1.now,
            retransmissions := 0#u8,
            r1_advised := false } } }

/-- The row passed to `rto_ms` and `set_retransmit` when data remains
outstanding past `SND.UNA`: records `retry_since` as `now`. -/
def synAckedWithRetrySince (self2 : conn.Conn B E) : conn.Conn B E :=
  { self2 with
    incarnation :=
      { self2.incarnation with
        retrans :=
          { self2.incarnation.retrans with
            retry_since := self2.now } } }

/-- Idle timer tail after `set_retransmit`: runs `arm_idle` when `idle_on`
answers `true`, or keeps `self3` when it answers `false`. -/
inductive SynAckedIdle (self3 : conn.Conn B E) : conn.Conn B E → Prop
  /-- Keep-alives or the user timeout enabled: arms the idle timer. -/
  | on {out : conn.Conn B E}
      (idle_ok : alive.Conn.idle_on iR iM eR eM self3 = ok true)
      (arm_ok : alive.Conn.arm_idle iR iM eR eM self3 = ok out) :
      SynAckedIdle self3 out
  /-- Neither keep-alives nor the user timeout enabled: leaves `self3` unchanged. -/
  | off
      (idle_ok : alive.Conn.idle_on iR iM eR eM self3 = ok false) :
      SynAckedIdle self3 self3

/-- Every run of the idle timer tail produces the same row. -/
theorem SynAckedIdle.det {self3 out1 out2 : conn.Conn B E}
    (h1 : SynAckedIdle iR iM eR eM self3 out1)
    (h2 : SynAckedIdle iR iM eR eM self3 out2) : out1 = out2 := by
  match h1 with
  | .on (idle_ok := hi1) (arm_ok := ha1) =>
    match h2 with
    | .on (arm_ok := ha2) .. => exact Library.ok_inj (ha1.symm.trans ha2)
    | .off (idle_ok := hi2) => cases Library.ok_inj (hi1.symm.trans hi2)
  | .off (idle_ok := hi1) =>
    match h2 with
    | .on (idle_ok := hi2) .. => cases Library.ok_inj (hi1.symm.trans hi2)
    | .off .. => rfl

/-- What a run of `arrive.Conn.syn_acked` produces. -/
inductive SynAckedRun (self : conn.Conn B E) (seg : arrive.Seg) :
    conn.Conn B E → Prop
  /-- Nothing outstanding past `SND.UNA` (`SND.MAX ≤ SND.UNA`): stops the
  retransmission timer at `seq.FAR` and updates the idle timer. -/
  | drained {t : fictionet_core.rtt.Tcp} {self1 self2 self3 out : conn.Conn B E}
      (begin_ok : fictionet_core.rtt.Tcp.begin_data self.incarnation.rtt = ok t)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
        { self with incarnation := { self.incarnation with rtt := t } }
        seg.stamps self.incarnation.send.iss self.incarnation.send.una = ok self1)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (synAckedPreRefresh self1) = ok self2)
      (drained : self2.incarnation.send.max ≤ self2.incarnation.send.una)
      (retransmit_ok : conn.Conn.set_retransmit iR iM eR eM self2 seq.FAR = ok self3)
      (idle : SynAckedIdle iR iM eR eM self3 out) :
      SynAckedRun self seg out
  /-- Data remains outstanding past `SND.UNA` (`SND.UNA < SND.MAX`): records
  `retry_since` as `now`, arms the retransmission timer for
  `now.saturating_add rto`, and updates the idle timer. -/
  | armed {t : fictionet_core.rtt.Tcp} {self1 self2 self3 out : conn.Conn B E} {rto : U64}
      (begin_ok : fictionet_core.rtt.Tcp.begin_data self.incarnation.rtt = ok t)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
        { self with incarnation := { self.incarnation with rtt := t } }
        seg.stamps self.incarnation.send.iss self.incarnation.send.una = ok self1)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (synAckedPreRefresh self1) = ok self2)
      (outstanding : self2.incarnation.send.una < self2.incarnation.send.max)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (synAckedWithRetrySince self2) = ok rto)
      (retransmit_ok : conn.Conn.set_retransmit iR iM eR eM
        (synAckedWithRetrySince self2)
        (core.num.U64.saturating_add self2.now rto) = ok self3)
      (idle : SynAckedIdle iR iM eR eM self3 out) :
      SynAckedRun self seg out

/-- Every run of `arrive.Conn.syn_acked` produces the same row. -/
theorem SynAckedRun.det {self : conn.Conn B E} {seg : arrive.Seg} {out1 out2 : conn.Conn B E}
    (h1 : SynAckedRun iR iM eR eM self seg out1)
    (h2 : SynAckedRun iR iM eR eM self seg out2) : out1 = out2 := by
  match h1 with
  | .drained (begin_ok := hb1) (sample_ok := hs1) (refresh_ok := hr1)
      (drained := hd1) (retransmit_ok := hrt1) (idle := hi1) =>
    match h2 with
    | .drained (begin_ok := hb2) (sample_ok := hs2) (refresh_ok := hr2)
        (retransmit_ok := hrt2) (idle := hi2) .. =>
      cases Library.ok_inj (hb1.symm.trans hb2)
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hrt1.symm.trans hrt2)
      exact SynAckedIdle.det iR iM eR eM hi1 hi2
    | .armed (begin_ok := hb2) (sample_ok := hs2) (refresh_ok := hr2)
        (outstanding := ho2) .. =>
      cases Library.ok_inj (hb1.symm.trans hb2)
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hr1.symm.trans hr2)
      exact absurd ho2 (Nat.not_lt_of_le hd1)
  | .armed (begin_ok := hb1) (sample_ok := hs1) (refresh_ok := hr1)
      (outstanding := ho1) (rto_ok := hrto1) (retransmit_ok := hrt1) (idle := hi1) =>
    match h2 with
    | .drained (begin_ok := hb2) (sample_ok := hs2) (refresh_ok := hr2)
        (drained := hd2) .. =>
      cases Library.ok_inj (hb1.symm.trans hb2)
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hr1.symm.trans hr2)
      exact absurd ho1 (Nat.not_lt_of_le hd2)
    | .armed (begin_ok := hb2) (sample_ok := hs2) (refresh_ok := hr2)
        (rto_ok := hrto2) (retransmit_ok := hrt2) (idle := hi2) .. =>
      cases Library.ok_inj (hb1.symm.trans hb2)
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hrto1.symm.trans hrto2)
      cases Library.ok_inj (hrt1.symm.trans hrt2)
      exact SynAckedIdle.det iR iM eR eM hi1 hi2

theorem syn_acked_to_run {self out : conn.Conn B E} {seg : arrive.Seg}
    (h : arrive.Conn.syn_acked iR iM eR eM self seg = ok out) :
    SynAckedRun iR iM eR eM self seg out := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
  obtain ⟨self1, hs1, h⟩ := Library.bind_ok_inv h
  obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj hi
  obtain ⟨self2, hs2, h⟩ := Library.bind_ok_inv h
  obtain ⟨self3, hs3, h⟩ := Library.bind_ok_inv h
  have hidle : SynAckedIdle iR iM eR eM self3 out := by
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .off hb
    · simp only [↓reduceIte] at h
      exact .on hb h
  by_cases hge : self2.incarnation.send.una >= self2.incarnation.send.max
  · simp only [hge, ↓reduceIte] at hs3
    exact .drained ht hs1 hs2 hge hs3 hidle
  · simp only [hge, ↓reduceIte] at hs3
    obtain ⟨rto, hrto, hs3⟩ := Library.bind_ok_inv hs3
    obtain ⟨retransAt, hat, hs3⟩ := Library.bind_ok_inv hs3
    cases Library.ok_inj hat
    exact .armed ht hs1 hs2 (Nat.lt_of_not_le hge) hrto hs3 hidle

theorem syn_acked_of_run {self out : conn.Conn B E} {seg : arrive.Seg}
    (run : SynAckedRun iR iM eR eM self seg out) :
    arrive.Conn.syn_acked iR iM eR eM self seg = ok out := by
  have idle_tail : ∀ {self3 out : conn.Conn B E},
      SynAckedIdle iR iM eR eM self3 out →
      (do
        let b ← alive.Conn.idle_on iR iM eR eM self3
        if b then alive.Conn.arm_idle iR iM eR eM self3 else ok self3) = ok out := by
    intro self3 out hidle
    cases hidle with
    | on idle_ok arm_ok =>
      simp only [idle_ok, bind_ok, ↓reduceIte, arm_ok]
    | off idle_ok =>
      simp only [idle_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]
  unfold arrive.Conn.syn_acked
  match run with
  | .drained (self2 := self2) (begin_ok := begin_ok) (sample_ok := sample_ok)
      (refresh_ok := refresh_ok) (drained := drained) (retransmit_ok := retransmit_ok)
      (idle := idle) =>
    have hge : self2.incarnation.send.una >= self2.incarnation.send.max := drained
    simp only [synAckedPreRefresh] at refresh_ok
    simp only [begin_ok, sample_ok, lift, refresh_ok, hge, retransmit_ok, bind_ok, ↓reduceIte]
    exact idle_tail idle
  | .armed (self2 := self2) (begin_ok := begin_ok) (sample_ok := sample_ok)
      (refresh_ok := refresh_ok) (outstanding := outstanding) (rto_ok := rto_ok)
      (retransmit_ok := retransmit_ok) (idle := idle) =>
    have hnot : ¬ (self2.incarnation.send.una >= self2.incarnation.send.max) :=
      Nat.not_le_of_gt outstanding
    simp only [synAckedPreRefresh] at refresh_ok
    simp only [synAckedWithRetrySince] at rto_ok retransmit_ok
    simp only [begin_ok, sample_ok, lift, refresh_ok, hnot, rto_ok, retransmit_ok, bind_ok,
      ↓reduceIte]
    exact idle_tail idle

/-- `arrive.Conn.syn_acked` succeeds with `out` iff `SynAckedRun` holds. -/
theorem syn_acked_effect (self : conn.Conn B E) (seg : arrive.Seg) (out : conn.Conn B E) :
    arrive.Conn.syn_acked iR iM eR eM self seg = ok out ↔
      SynAckedRun iR iM eR eM self seg out :=
  ⟨syn_acked_to_run iR iM eR eM, syn_acked_of_run iR iM eR eM⟩

/-- When nothing is outstanding past `SND.UNA`, `arrive.Conn.syn_acked` disarms
the retransmission timer at `seq.FAR` and runs the idle timer tail. -/
theorem syn_acked_drained_eq {self self1 self2 self3 out : conn.Conn B E}
    {seg : arrive.Seg} {t : fictionet_core.rtt.Tcp}
    (begin_ok : fictionet_core.rtt.Tcp.begin_data self.incarnation.rtt = ok t)
    (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
      { self with incarnation := { self.incarnation with rtt := t } }
      seg.stamps self.incarnation.send.iss self.incarnation.send.una = ok self1)
    (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
      (synAckedPreRefresh self1) = ok self2)
    (drained : self2.incarnation.send.max ≤ self2.incarnation.send.una)
    (retransmit_ok : conn.Conn.set_retransmit iR iM eR eM self2 seq.FAR = ok self3)
    (idle : SynAckedIdle iR iM eR eM self3 out) :
    arrive.Conn.syn_acked iR iM eR eM self seg = ok out :=
  syn_acked_of_run iR iM eR eM (.drained begin_ok sample_ok refresh_ok drained retransmit_ok idle)

/-- When data remains outstanding past `SND.UNA`, `arrive.Conn.syn_acked` arms
the retransmission timer at `now.saturating_add rto` and runs the idle timer tail. -/
theorem syn_acked_armed_eq {self self1 self2 self3 out : conn.Conn B E}
    {seg : arrive.Seg} {t : fictionet_core.rtt.Tcp} {rto : U64}
    (begin_ok : fictionet_core.rtt.Tcp.begin_data self.incarnation.rtt = ok t)
    (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
      { self with incarnation := { self.incarnation with rtt := t } }
      seg.stamps self.incarnation.send.iss self.incarnation.send.una = ok self1)
    (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
      (synAckedPreRefresh self1) = ok self2)
    (outstanding : self2.incarnation.send.una < self2.incarnation.send.max)
    (rto_ok : conn.Conn.rto_ms iR iM eR eM (synAckedWithRetrySince self2) = ok rto)
    (retransmit_ok : conn.Conn.set_retransmit iR iM eR eM
      (synAckedWithRetrySince self2)
      (core.num.U64.saturating_add self2.now rto) = ok self3)
    (idle : SynAckedIdle iR iM eR eM self3 out) :
    arrive.Conn.syn_acked iR iM eR eM self seg = ok out :=
  syn_acked_of_run iR iM eR eM
    (.armed begin_ok sample_ok refresh_ok outstanding rto_ok retransmit_ok idle)

end TcpEffect
