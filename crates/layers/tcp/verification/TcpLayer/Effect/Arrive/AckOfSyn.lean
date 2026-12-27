import FictionetLayerTcp.Groups.arrive_Conn_ack_of_syn
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `Conn::ack_of_syn`, the one place proofs read it

`arrive.Conn.ack_of_syn` handles the ACK that acknowledges our SYN (RFC 9293
section 3.10.7.4, SYN-RECEIVED):

- In `SYN-RECEIVED` with no FIN queued or sent, the row moves to `ESTABLISHED`
  and sets `changed` to `true`.
- In `SYN-RECEIVED` with a FIN queued or sent, the row moves to `FIN-WAIT-1`
  and sets `changed` to `true`.
- In any other state, the state and `changed` remain unchanged.

In all cases it sets `ssthresh` to its initial value, `LARGEST_WINDOW` (RFC 5681
section 3.1: "The initial value of ssthresh SHOULD be set arbitrarily high"),
whatever the loss of our SYN left there, updates `SND.WND` (to `offered`, the
window the ACK offers, see `offered_by`), `SND.WL1` (lifted from `RCV.NXT` via
`seq.lift_seq`), `SND.WL2`, and
`MAX.SND.WND` (raised to the new `SND.WND`), and refreshes the cold mask via
`conn.Conn.refresh_cold_mask`.

`ack_of_syn_effect` states a run as `AckOfSynRun`. This is the only file that
unfolds `arrive.Conn.ack_of_syn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The updated send state after `ack_of_syn`: `SND.WND`, `SND.WL1`, `SND.WL2`,
and `MAX.SND.WND` and the highest edge offered raised to `wnd` and to `wl2 + wnd`. -/
def ackOfSynSend (send : conn.Sending) (wnd wl1 wl2 : U64) : conn.Sending :=
  { send with
    window := wnd
    wl1 := wl1
    wl2 := wl2
    max_window := if wnd > send.max_window then wnd else send.max_window
    taken := wnd
    edge := if core.num.U64.saturating_add wl2 wnd > send.edge then core.num.U64.saturating_add wl2 wnd
      else send.edge }

/-- The congestion state with `ssthresh` at its initial value, `LARGEST_WINDOW`. -/
def initialThreshold (c : congestion.Congestion) : congestion.Congestion :=
  { c with ssthresh := 1073725440#u64 }

/-- The congestion state an in-range ACK `ack` is processed on: `ssthresh` at its
initial value when the ACK is the first of our SYN (`ack_of_syn` ran), the row's
own state otherwise. -/
abbrev ackCongestion {B E : Type} (c : conn.Conn B E) (ack : U64) : congestion.Congestion :=
  { c.incarnation.congestion with
    ssthresh := if c.incarnation.send.una = c.incarnation.send.iss ∧
        c.incarnation.send.una.val < ack.val then 1073725440#u64
      else c.incarnation.congestion.ssthresh }

theorem ackCongestion_of_syn {B E : Type} {c : conn.Conn B E} {ack : U64}
    (h : c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val) :
    ackCongestion c ack = initialThreshold c.incarnation.congestion := by
  unfold ackCongestion initialThreshold; rw [ite_eq_left h]

theorem ackCongestion_of_not_syn {B E : Type} {c : conn.Conn B E} {ack : U64}
    (h : ¬ (c.incarnation.send.una = c.incarnation.send.iss ∧
      c.incarnation.send.una.val < ack.val)) :
    ackCongestion c ack = c.incarnation.congestion := by
  unfold ackCongestion; rw [ite_eq_right h]

/-- SND.UNA past ISS: our SYN was acknowledged before. -/
theorem ackCongestion_of_past_iss {B E : Type} {c : conn.Conn B E} {ack : U64}
    (h : c.incarnation.send.iss.val < c.incarnation.send.una.val) :
    ackCongestion c ack = c.incarnation.congestion :=
  ackCongestion_of_not_syn fun syn => absurd (congrArg UScalar.val syn.1) (Nat.ne_of_gt h)

/-- The initial value is the largest window, so a row's `ssthresh` within it stays within it. -/
theorem ackCongestion_ssthresh_le {B E : Type} {c : conn.Conn B E} {ack : U64}
    (h : c.incarnation.congestion.ssthresh.val ≤ 1073725440) :
    (ackCongestion c ack).ssthresh.val ≤ 1073725440 := by
  by_cases syn : c.incarnation.send.una = c.incarnation.send.iss ∧
      c.incarnation.send.una.val < ack.val
  · rw [ackCongestion_of_syn syn]; exact Nat.le_refl _
  · rw [ackCongestion_of_not_syn syn]; exact h

theorem le_ackCongestion_ssthresh {B E : Type} {c : conn.Conn B E} {ack : U64} {floor : Nat}
    (old : floor ≤ c.incarnation.congestion.ssthresh.val) (initial : floor ≤ 1073725440) :
    floor ≤ (ackCongestion c ack).ssthresh.val := by
  by_cases syn : c.incarnation.send.una = c.incarnation.send.iss ∧
      c.incarnation.send.una.val < ack.val
  · rw [ackCongestion_of_syn syn]; exact initial
  · rw [ackCongestion_of_not_syn syn]; exact old

/-- What a run of `arrive.Conn.ack_of_syn` produces. -/
inductive AckOfSynRun (self : conn.Conn B E) (seg_seq : U32) (offered : U64) (ack : U64) :
    conn.Conn B E → Prop
  /-- SYN-RECEIVED with no FIN queued or sent: moves to ESTABLISHED, marks
  `changed`, updates the send window and `WL1`/`WL2`, and refreshes the cold mask. -/
  | established {pos : U64} {out : conn.Conn B E}
      (is_syn_recv : self.incarnation.state = conn.State.SynReceived)
      (no_fin : self.incarnation.send.fin = conn.Fin.None)
      (lift_ok : seq.lift_seq self.incarnation.recv.next seg_seq = ok pos)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.Established
              congestion := initialThreshold self.incarnation.congestion
              send := ackOfSynSend self.incarnation.send offered pos ack }
          changed := true } = ok out) :
      AckOfSynRun self seg_seq offered ack out
  /-- SYN-RECEIVED with a FIN queued or sent: moves to FIN-WAIT-1, marks
  `changed`, updates the send window and `WL1`/`WL2`, and refreshes the cold mask. -/
  | finWait1 {pos : U64} {out : conn.Conn B E}
      (is_syn_recv : self.incarnation.state = conn.State.SynReceived)
      (has_fin : self.incarnation.send.fin ≠ conn.Fin.None)
      (lift_ok : seq.lift_seq self.incarnation.recv.next seg_seq = ok pos)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.FinWait1
              congestion := initialThreshold self.incarnation.congestion
              send := ackOfSynSend self.incarnation.send offered pos ack }
          changed := true } = ok out) :
      AckOfSynRun self seg_seq offered ack out
  /-- Any other state: keeps the state and `changed`, updates the send window
  and `WL1`/`WL2`, and refreshes the cold mask. -/
  | other {pos : U64} {out : conn.Conn B E}
      (not_syn_recv : self.incarnation.state ≠ conn.State.SynReceived)
      (lift_ok : seq.lift_seq self.incarnation.recv.next seg_seq = ok pos)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              congestion := initialThreshold self.incarnation.congestion
              send := ackOfSynSend self.incarnation.send offered pos ack } } = ok out) :
      AckOfSynRun self seg_seq offered ack out

/-- Every run of `arrive.Conn.ack_of_syn` produces the same connection. -/
theorem AckOfSynRun.det {self : conn.Conn B E} {seg_seq : U32} {offered : U64}
    {ack : U64} {out1 out2 : conn.Conn B E}
    (h1 : AckOfSynRun iR iM eR eM self seg_seq offered ack out1)
    (h2 : AckOfSynRun iR iM eR eM self seg_seq offered ack out2) :
    out1 = out2 := by
  match h1 with
  | .established (is_syn_recv := hsr1) (no_fin := hnf1)
      (lift_ok := hl1) (refresh_ok := hr1) =>
    match h2 with
    | .established (lift_ok := hl2) (refresh_ok := hr2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      exact Library.ok_inj (hr1.symm.trans hr2)
    | .finWait1 (has_fin := hhf2) .. => exact absurd hnf1 hhf2
    | .other (not_syn_recv := hns2) .. => exact absurd hsr1 hns2
  | .finWait1 (is_syn_recv := hsr1) (has_fin := hhf1)
      (lift_ok := hl1) (refresh_ok := hr1) =>
    match h2 with
    | .established (no_fin := hnf2) .. => exact absurd hnf2 hhf1
    | .finWait1 (lift_ok := hl2) (refresh_ok := hr2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      exact Library.ok_inj (hr1.symm.trans hr2)
    | .other (not_syn_recv := hns2) .. => exact absurd hsr1 hns2
  | .other (not_syn_recv := hns1)
      (lift_ok := hl1) (refresh_ok := hr1) =>
    match h2 with
    | .established (is_syn_recv := hsr2) .. => exact absurd hsr2 hns1
    | .finWait1 (is_syn_recv := hsr2) .. => exact absurd hsr2 hns1
    | .other (lift_ok := hl2) (refresh_ok := hr2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      exact Library.ok_inj (hr1.symm.trans hr2)

private def stateFlag : conn.State → Bool
  | .SynReceived => true
  | _ => false

private def finNoneFlag : conn.Fin → Bool
  | .None => true
  | _ => false

private theorem stateFlag_true_iff (state : conn.State) :
    stateFlag state = true ↔ state = conn.State.SynReceived := by
  cases state <;> simp [stateFlag]

private theorem finNoneFlag_true_iff (fin : conn.Fin) :
    finNoneFlag fin = true ↔ fin = conn.Fin.None := by
  cases fin <;> simp [finNoneFlag]

private theorem if_ok_eq {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b) = ok (if c then a else b) := by
  split <;> rfl

private def body (self : conn.Conn B E) (seg_seq : U32) (offered : U64) (ack : U64) :
    Result (conn.Conn B E) := do
  let pos ← seq.lift_seq self.incarnation.recv.next seg_seq
  if stateFlag self.incarnation.state then
    if finNoneFlag self.incarnation.send.fin then
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.Established
              congestion := initialThreshold self.incarnation.congestion
              send := ackOfSynSend self.incarnation.send offered pos ack }
          changed := true }
    else
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.FinWait1
              congestion := initialThreshold self.incarnation.congestion
              send := ackOfSynSend self.incarnation.send offered pos ack }
          changed := true }
  else
    conn.Conn.refresh_cold_mask iR iM eR eM
      { self with
        incarnation :=
          { self.incarnation with
            congestion := initialThreshold self.incarnation.congestion
            send := ackOfSynSend self.incarnation.send offered pos ack } }

private theorem ack_of_syn_body (self : conn.Conn B E) (seg_seq : U32) (offered : U64)
    (ack : U64) :
    arrive.Conn.ack_of_syn iR iM eR eM self seg_seq offered ack =
      body iR iM eR eM self seg_seq offered ack := by
  unfold arrive.Conn.ack_of_syn body ackOfSynSend initialThreshold
  cases hstate : self.incarnation.state <;>
    simp only [hstate, stateFlag, lift, bind_ok, congestion.LARGEST_WINDOW_eq, uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte, if_ok_eq]
  cases self.incarnation.send.fin <;>
    simp only [finNoneFlag, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

theorem ack_of_syn_to_run {self : conn.Conn B E} {seg_seq : U32} {offered : U64}
    {ack : U64} {out : conn.Conn B E}
    (h : arrive.Conn.ack_of_syn iR iM eR eM self seg_seq offered ack = ok out) :
    AckOfSynRun iR iM eR eM self seg_seq offered ack out := by
  rw [ack_of_syn_body] at h
  unfold body at h
  obtain ⟨pos, hpos, h⟩ := Library.bind_ok_inv h
  cases hst : stateFlag self.incarnation.state
  · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
    have hnot : self.incarnation.state ≠ conn.State.SynReceived := by
      intro eq
      rw [← stateFlag_true_iff, hst] at eq
      cases eq
    exact .other hnot hpos h
  · simp only [hst, ↓reduceIte] at h
    have hsr : self.incarnation.state = conn.State.SynReceived :=
      (stateFlag_true_iff _).mp hst
    cases hfin : finNoneFlag self.incarnation.send.fin
    · simp only [hfin, Bool.false_eq_true, ↓reduceIte] at h
      have hne : self.incarnation.send.fin ≠ conn.Fin.None := by
        intro eq
        rw [← finNoneFlag_true_iff, hfin] at eq
        cases eq
      exact .finWait1 hsr hne hpos h
    · simp only [hfin, ↓reduceIte] at h
      have hnone : self.incarnation.send.fin = conn.Fin.None :=
        (finNoneFlag_true_iff _).mp hfin
      exact .established hsr hnone hpos h

theorem ack_of_syn_of_run {self : conn.Conn B E} {seg_seq : U32} {offered : U64}
    {ack : U64} {out : conn.Conn B E}
    (run : AckOfSynRun iR iM eR eM self seg_seq offered ack out) :
    arrive.Conn.ack_of_syn iR iM eR eM self seg_seq offered ack = ok out := by
  rw [ack_of_syn_body]
  unfold body
  cases run with
  | established is_syn_recv no_fin lift_ok refresh_ok =>
    have hst : stateFlag self.incarnation.state = true := (stateFlag_true_iff _).mpr is_syn_recv
    have hfin : finNoneFlag self.incarnation.send.fin = true := (finNoneFlag_true_iff _).mpr no_fin
    simp only [lift_ok, hst, hfin, bind_ok, ↓reduceIte, refresh_ok]
  | finWait1 is_syn_recv has_fin lift_ok refresh_ok =>
    have hst : stateFlag self.incarnation.state = true := (stateFlag_true_iff _).mpr is_syn_recv
    have hfin : finNoneFlag self.incarnation.send.fin = false := by
      cases hf : finNoneFlag self.incarnation.send.fin
      · rfl
      · exact absurd ((finNoneFlag_true_iff _).mp hf) has_fin
    simp only [lift_ok, hst, hfin, bind_ok, Bool.false_eq_true, ↓reduceIte, refresh_ok]
  | other not_syn_recv lift_ok refresh_ok =>
    have hst : stateFlag self.incarnation.state = false := by
      cases hs : stateFlag self.incarnation.state
      · rfl
      · exact absurd ((stateFlag_true_iff _).mp hs) not_syn_recv
    simp only [lift_ok, hst, bind_ok, Bool.false_eq_true, ↓reduceIte, refresh_ok]

/-- The effect lemma of `Conn::ack_of_syn`. -/
theorem ack_of_syn_effect (self : conn.Conn B E) (seg_seq : U32) (offered : U64)
    (ack : U64) (out : conn.Conn B E) :
    arrive.Conn.ack_of_syn iR iM eR eM self seg_seq offered ack = ok out ↔
      AckOfSynRun iR iM eR eM self seg_seq offered ack out :=
  ⟨ack_of_syn_to_run iR iM eR eM, ack_of_syn_of_run iR iM eR eM⟩

end TcpEffect
