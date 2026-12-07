import FictionetLayerTcp.Groups.arrive_Conn_ack_of_syn
import Library

/-! # `Conn::ack_of_syn`, the one place proofs read it

`arrive.Conn.ack_of_syn` handles the ACK that acknowledges our SYN (RFC 9293
section 3.10.7.4, SYN-RECEIVED):

- In `SYN-RECEIVED` with no FIN queued or sent, the row moves to `ESTABLISHED`
  and sets `changed` to `true`.
- In `SYN-RECEIVED` with a FIN queued or sent, the row moves to `FIN-WAIT-1`
  and sets `changed` to `true`.
- In any other state, the state and `changed` remain unchanged.

In all cases it shifts the advertised `window` by `agreed.send_shift`, updates
`SND.WND`, `SND.WL1` (lifted from `RCV.NXT` via `seq.lift_seq`), `SND.WL2`, and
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
and `MAX.SND.WND` raised to `wnd`. -/
def ackOfSynSend (send : conn.Sending) (wnd wl1 wl2 : U64) : conn.Sending :=
  { send with
    window := wnd
    wl1 := wl1
    wl2 := wl2
    max_window := if wnd > send.max_window then wnd else send.max_window }

/-- What a run of `arrive.Conn.ack_of_syn` produces. -/
inductive AckOfSynRun (self : conn.Conn B E) (seg_seq : U32) (window : U16) (ack : U64) :
    conn.Conn B E → Prop
  /-- SYN-RECEIVED with no FIN queued or sent: moves to ESTABLISHED, marks
  `changed`, updates the send window and `WL1`/`WL2`, and refreshes the cold mask. -/
  | established {wnd pos : U64} {out : conn.Conn B E}
      (is_syn_recv : self.incarnation.state = conn.State.SynReceived)
      (no_fin : self.incarnation.send.fin = conn.Fin.None)
      (shift_ok : UScalar.cast .U64 window <<< self.incarnation.agreed.send_shift = ok wnd)
      (lift_ok : seq.lift_seq self.incarnation.recv.next seg_seq = ok pos)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.Established
              send := ackOfSynSend self.incarnation.send wnd pos ack }
          changed := true } = ok out) :
      AckOfSynRun self seg_seq window ack out
  /-- SYN-RECEIVED with a FIN queued or sent: moves to FIN-WAIT-1, marks
  `changed`, updates the send window and `WL1`/`WL2`, and refreshes the cold mask. -/
  | finWait1 {wnd pos : U64} {out : conn.Conn B E}
      (is_syn_recv : self.incarnation.state = conn.State.SynReceived)
      (has_fin : self.incarnation.send.fin ≠ conn.Fin.None)
      (shift_ok : UScalar.cast .U64 window <<< self.incarnation.agreed.send_shift = ok wnd)
      (lift_ok : seq.lift_seq self.incarnation.recv.next seg_seq = ok pos)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.FinWait1
              send := ackOfSynSend self.incarnation.send wnd pos ack }
          changed := true } = ok out) :
      AckOfSynRun self seg_seq window ack out
  /-- Any other state: keeps the state and `changed`, updates the send window
  and `WL1`/`WL2`, and refreshes the cold mask. -/
  | other {wnd pos : U64} {out : conn.Conn B E}
      (not_syn_recv : self.incarnation.state ≠ conn.State.SynReceived)
      (shift_ok : UScalar.cast .U64 window <<< self.incarnation.agreed.send_shift = ok wnd)
      (lift_ok : seq.lift_seq self.incarnation.recv.next seg_seq = ok pos)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              send := ackOfSynSend self.incarnation.send wnd pos ack } } = ok out) :
      AckOfSynRun self seg_seq window ack out

/-- Every run of `arrive.Conn.ack_of_syn` produces the same connection. -/
theorem AckOfSynRun.det {self : conn.Conn B E} {seg_seq : U32} {window : U16}
    {ack : U64} {out1 out2 : conn.Conn B E}
    (h1 : AckOfSynRun iR iM eR eM self seg_seq window ack out1)
    (h2 : AckOfSynRun iR iM eR eM self seg_seq window ack out2) :
    out1 = out2 := by
  match h1 with
  | .established (is_syn_recv := hsr1) (no_fin := hnf1)
      (shift_ok := hs1) (lift_ok := hl1) (refresh_ok := hr1) =>
    match h2 with
    | .established (shift_ok := hs2) (lift_ok := hl2) (refresh_ok := hr2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      exact Library.ok_inj (hr1.symm.trans hr2)
    | .finWait1 (has_fin := hhf2) .. => exact absurd hnf1 hhf2
    | .other (not_syn_recv := hns2) .. => exact absurd hsr1 hns2
  | .finWait1 (is_syn_recv := hsr1) (has_fin := hhf1)
      (shift_ok := hs1) (lift_ok := hl1) (refresh_ok := hr1) =>
    match h2 with
    | .established (no_fin := hnf2) .. => exact absurd hnf2 hhf1
    | .finWait1 (shift_ok := hs2) (lift_ok := hl2) (refresh_ok := hr2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      exact Library.ok_inj (hr1.symm.trans hr2)
    | .other (not_syn_recv := hns2) .. => exact absurd hsr1 hns2
  | .other (not_syn_recv := hns1)
      (shift_ok := hs1) (lift_ok := hl1) (refresh_ok := hr1) =>
    match h2 with
    | .established (is_syn_recv := hsr2) .. => exact absurd hsr2 hns1
    | .finWait1 (is_syn_recv := hsr2) .. => exact absurd hsr2 hns1
    | .other (shift_ok := hs2) (lift_ok := hl2) (refresh_ok := hr2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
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

private def body (self : conn.Conn B E) (seg_seq : U32) (window : U16) (ack : U64) :
    Result (conn.Conn B E) := do
  let wnd ← UScalar.cast .U64 window <<< self.incarnation.agreed.send_shift
  let pos ← seq.lift_seq self.incarnation.recv.next seg_seq
  if stateFlag self.incarnation.state then
    if finNoneFlag self.incarnation.send.fin then
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.Established
              send := ackOfSynSend self.incarnation.send wnd pos ack }
          changed := true }
    else
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.FinWait1
              send := ackOfSynSend self.incarnation.send wnd pos ack }
          changed := true }
  else
    conn.Conn.refresh_cold_mask iR iM eR eM
      { self with
        incarnation :=
          { self.incarnation with
            send := ackOfSynSend self.incarnation.send wnd pos ack } }

private theorem ack_of_syn_body (self : conn.Conn B E) (seg_seq : U32) (window : U16)
    (ack : U64) :
    arrive.Conn.ack_of_syn iR iM eR eM self seg_seq window ack =
      body iR iM eR eM self seg_seq window ack := by
  unfold arrive.Conn.ack_of_syn body ackOfSynSend
  cases hstate : self.incarnation.state <;>
    simp only [hstate, stateFlag, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte, if_ok_eq]
  cases self.incarnation.send.fin <;>
    simp only [finNoneFlag, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

theorem ack_of_syn_to_run {self : conn.Conn B E} {seg_seq : U32} {window : U16}
    {ack : U64} {out : conn.Conn B E}
    (h : arrive.Conn.ack_of_syn iR iM eR eM self seg_seq window ack = ok out) :
    AckOfSynRun iR iM eR eM self seg_seq window ack out := by
  rw [ack_of_syn_body] at h
  unfold body at h
  obtain ⟨wnd, hshift, h⟩ := Library.bind_ok_inv h
  obtain ⟨pos, hpos, h⟩ := Library.bind_ok_inv h
  cases hst : stateFlag self.incarnation.state
  · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
    have hnot : self.incarnation.state ≠ conn.State.SynReceived := by
      intro eq
      rw [← stateFlag_true_iff, hst] at eq
      cases eq
    exact .other hnot hshift hpos h
  · simp only [hst, ↓reduceIte] at h
    have hsr : self.incarnation.state = conn.State.SynReceived :=
      (stateFlag_true_iff _).mp hst
    cases hfin : finNoneFlag self.incarnation.send.fin
    · simp only [hfin, Bool.false_eq_true, ↓reduceIte] at h
      have hne : self.incarnation.send.fin ≠ conn.Fin.None := by
        intro eq
        rw [← finNoneFlag_true_iff, hfin] at eq
        cases eq
      exact .finWait1 hsr hne hshift hpos h
    · simp only [hfin, ↓reduceIte] at h
      have hnone : self.incarnation.send.fin = conn.Fin.None :=
        (finNoneFlag_true_iff _).mp hfin
      exact .established hsr hnone hshift hpos h

theorem ack_of_syn_of_run {self : conn.Conn B E} {seg_seq : U32} {window : U16}
    {ack : U64} {out : conn.Conn B E}
    (run : AckOfSynRun iR iM eR eM self seg_seq window ack out) :
    arrive.Conn.ack_of_syn iR iM eR eM self seg_seq window ack = ok out := by
  rw [ack_of_syn_body]
  unfold body
  cases run with
  | established is_syn_recv no_fin shift_ok lift_ok refresh_ok =>
    have hst : stateFlag self.incarnation.state = true := (stateFlag_true_iff _).mpr is_syn_recv
    have hfin : finNoneFlag self.incarnation.send.fin = true := (finNoneFlag_true_iff _).mpr no_fin
    simp only [shift_ok, lift_ok, hst, hfin, bind_ok, ↓reduceIte, refresh_ok]
  | finWait1 is_syn_recv has_fin shift_ok lift_ok refresh_ok =>
    have hst : stateFlag self.incarnation.state = true := (stateFlag_true_iff _).mpr is_syn_recv
    have hfin : finNoneFlag self.incarnation.send.fin = false := by
      cases hf : finNoneFlag self.incarnation.send.fin
      · rfl
      · exact absurd ((finNoneFlag_true_iff _).mp hf) has_fin
    simp only [shift_ok, lift_ok, hst, hfin, bind_ok, Bool.false_eq_true, ↓reduceIte, refresh_ok]
  | other not_syn_recv shift_ok lift_ok refresh_ok =>
    have hst : stateFlag self.incarnation.state = false := by
      cases hs : stateFlag self.incarnation.state
      · rfl
      · exact absurd ((stateFlag_true_iff _).mp hs) not_syn_recv
    simp only [shift_ok, lift_ok, hst, bind_ok, Bool.false_eq_true, ↓reduceIte, refresh_ok]

/-- The effect lemma of `Conn::ack_of_syn`. -/
theorem ack_of_syn_effect (self : conn.Conn B E) (seg_seq : U32) (window : U16)
    (ack : U64) (out : conn.Conn B E) :
    arrive.Conn.ack_of_syn iR iM eR eM self seg_seq window ack = ok out ↔
      AckOfSynRun iR iM eR eM self seg_seq window ack out :=
  ⟨ack_of_syn_to_run iR iM eR eM, ack_of_syn_of_run iR iM eR eM⟩

end TcpEffect
