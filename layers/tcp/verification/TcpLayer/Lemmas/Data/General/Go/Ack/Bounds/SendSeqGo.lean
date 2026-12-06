import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopDataGeneralGoAckBuf

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace TcpLayerTopDataGeneralGoAckBounds

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- Our FIN's place after the ACK, in numbers: `T` and `T'` the first
buffered position before and after, `len` the buffer's length before. -/
private theorem finpos_arith (U A iss len at' T T' : Nat)
    (hT3 : T = U ∨ T = iss + 1) (hiu : iss ≤ U)
    (hp1 : U ≤ at' → at' = T + len) (hp2 : at' < U → len = 0)
    (hT' : U < A → A ≤ T' ∧ iss + 1 ≤ T' ∧ (T' = A ∨ T' = iss + 1))
    (hT'n : ¬ U < A → T' = T) :
    ((if U < A then A else U) ≤ at' →
      at' = T' + (if U < A then len - min (min A at' - T) len else len)) ∧
    (at' < (if U < A then A else U) →
      (if U < A then len - min (min A at' - T) len else len) = 0) := by
  by_cases h1 : U < A
  · obtain ⟨a1, a2, a3⟩ := hT' h1
    simp only [h1, ↓reduceIte]
    by_cases h4 : U ≤ at'
    · have := hp1 h4
      exact ⟨fun h => by omega, fun h => by omega⟩
    · have := hp2 (by omega)
      exact ⟨fun h => by omega, fun h => by omega⟩
  · have e := hT'n h1
    simp only [h1, ↓reduceIte]
    by_cases h4 : U ≤ at'
    · have := hp1 h4
      exact ⟨fun h => by omega, fun h => by omega⟩
    · have := hp2 (by omega)
      exact ⟨fun h => by omega, fun h => by omega⟩

/-- An ACK does not move the end of the send sequence space (`sendEnd`) up: SND.UNA rises to the
lifted ACK `A` and the acknowledged octets leave the queue. -/
theorem sendEnd_ack_le {c c' : conn.Conn Bf Rn} {A : Nat}
    (hiss_una : c.send.iss.val ≤ c.send.una.val) (hmax_lim : c.send.max.val < seq.LIMIT.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hA : A ≤ c.send.max.val)
    (hiss' : c'.send.iss = c.send.iss) (hfin' : c'.send.fin = c.send.fin)
    (huna' : c'.send.una.val = if c.send.una.val < A then A else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < A then
        c.send_buffer.len.val - min (min A (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val) :
    sendEnd c' ≤ sendEnd c := by
  have hlimfar : seq.LIMIT.val < seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
  have hAF : A ≤ seq.FAR.val := by omega
  have e1 : textStart c' =
      max (if c.send.una.val < A then A else c.send.una.val) (c.send.iss.val + 1) := by
    unfold textStart; rw [huna', hiss']
  unfold sendEnd
  rw [hfin', e1, huna', hlen']
  simp only [textStart, finAt] at hsmb hfinpos ⊢
  cases hf : c.send.fin with
  | None =>
    rw [hf] at hsmb
    by_cases h1 : c.send.una.val < A <;>
      simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
  | Queued =>
    rw [hf] at hsmb
    by_cases h1 : c.send.una.val < A <;>
      simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
  | Sent at' =>
    rw [hf] at hsmb
    obtain ⟨hp1, hp2⟩ := hfinpos at' hf
    by_cases h1 : c.send.una.val < A <;> by_cases h2 : c.send.una.val ≤ at'.val <;>
      by_cases h3 : A ≤ at'.val <;>
      simp only [h1, h2, h3, ↓reduceIte] at hsmb ⊢ <;> omega

/-- The send half of `slot_wf`'s four-tuple clause and `send_max_le_buf` for
the row `c'` an ACK left from `c`. -/
theorem send_seq_go {c c' : conn.Conn Bf Rn} {A wv : Nat}
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_una : c.send.iss.val ≤ c.send.una.val)
    (huna_nxt : c.send.una.val ≤ c.send.next.val) (hnxt_max : c.send.next.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val < seq.LIMIT.val)
    (hspan : c.send.max.val - c.send.una.val + finRoom c.send.fin ≤ 1073741826 ∧
      sendEnd c + 3 + isnRoom c ≤ seq.LIMIT.val)
    (hwnd : c.send.window.val ≤ 1073741824) (hmw : c.send.max_window.val ≤ 1073725440)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hA : A ≤ c.send.max.val) (hwv : wv < 65536)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (hfin' : c'.send.fin = c.send.fin) (hag' : c'.agreed = c.agreed)
    (hisn' : c'.incarnation.isn = c.incarnation.isn)
    (huna' : c'.send.una.val = if c.send.una.val < A then A else c.send.una.val)
    (hnxt' : c'.send.next.val =
      if c.send.una.val < A then max c.send.next.val A else c.send.next.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < A then
        c.send_buffer.len.val - min (min A (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val)
    (hwnd' : c'.send.window = c.send.window ∨
      c'.send.window.val = wv * 2 ^ c.agreed.send_shift.val)
    (hmw' : c'.send.max_window.val = max c.send.max_window.val (wv * 2 ^ c.agreed.send_shift.val)) :
    (seq.CYCLE.val ≤ c'.send.iss.val ∧
      c'.send.iss.val ≤ c'.send.una.val ∧
      c'.send.una.val ≤ c'.send.next.val ∧
      c'.send.next.val ≤ c'.send.max.val ∧
      c'.send.max.val < seq.LIMIT.val ∧
      (c'.send.max.val - c'.send.una.val + finRoom c'.send.fin ≤ 1073741826 ∧ sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val) ∧
      c'.send.window.val ≤ 1073741824 ∧
      c'.send.max_window.val ≤ 1073725440 ∧
      c'.agreed.send_shift.val ≤ 14 ∧
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
        (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0))) ∧
    c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with
       | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
  have hpow : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
  have hwin_le : wv * 2 ^ c.agreed.send_shift.val ≤ 1073725440 := by
    have : wv * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
      Nat.mul_le_mul (by omega) hpow
    omega
  have hlimfar : seq.LIMIT.val < seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
  have hAF : A ≤ seq.FAR.val := by omega
  have e1 : textStart c' =
      max (if c.send.una.val < A then A else c.send.una.val) (c.send.iss.val + 1) := by
    unfold textStart; rw [huna', hiss']
  refine ⟨⟨by rw [hiss']; exact hiss_lo, ?_, ?_, ?_, by rw [hmax']; exact hmax_lim, ?_, ?_, ?_,
    by rw [hag']; exact hsh, ?_⟩, ?_⟩
  · rw [hiss', huna']; split <;> omega
  · rw [huna', hnxt']; split <;> omega
  · rw [hnxt', hmax']; split <;> omega
  · refine ⟨by rw [hmax', huna', hfin']; have := hspan.1; split <;> omega, ?_⟩
    -- An ACK only moves SND.UNA up: the end of the send space stays where it was.
    have hse := hspan.2
    rw [isnRoom_congr hisn']
    unfold sendEnd at hse ⊢
    rw [hfin', e1, huna', hlen']
    simp only [textStart, finAt] at hse hsmb hfinpos ⊢
    cases hf : c.send.fin with
    | None =>
      rw [hf] at hse hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hse hsmb ⊢ <;> omega
    | Queued =>
      rw [hf] at hse hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hse hsmb ⊢ <;> omega
    | Sent at' =>
      rw [hf] at hse hsmb
      obtain ⟨hp1, hp2⟩ := hfinpos at' hf
      by_cases h1 : c.send.una.val < A <;> by_cases h2 : c.send.una.val ≤ at'.val <;>
        by_cases h3 : A ≤ at'.val <;>
        simp only [h1, h2, h3, ↓reduceIte] at hse hsmb ⊢ <;> omega
  · rcases hwnd' with h | h
    · rw [h]; exact hwnd
    · rw [h]; omega
  · rw [hmw']; omega
  · intro at' hf'
    rw [hfin'] at hf'
    obtain ⟨hp1, hp2⟩ := hfinpos at' hf'
    rw [hf'] at hsmb
    have hfa : finAt c = at'.val := by unfold finAt; rw [hf']
    rw [huna', hlen', hfa]
    dsimp only at hsmb
    have hT : textStart c = c.send.una.val ∨ textStart c = c.send.iss.val + 1 := by
      unfold textStart
      rcases Nat.le_total c.send.una.val (c.send.iss.val + 1) with h | h
      · right; exact Nat.max_eq_right h
      · left; exact Nat.max_eq_left h
    exact finpos_arith _ _ _ _ _ _ _ hT hiss_una hp1 hp2
      (fun h1 => by
        refine ⟨?_, ?_, ?_⟩
        · rw [e1]; simp only [h1, ↓reduceIte]; exact Nat.le_max_left _ _
        · rw [e1]; exact Nat.le_max_right _ _
        · rw [e1]; simp only [h1, ↓reduceIte]
          rcases Nat.le_total A (c.send.iss.val + 1) with h | h
          · right; exact Nat.max_eq_right h
          · left; exact Nat.max_eq_left h)
      (fun h1 => by
        rw [e1]; simp only [h1, ↓reduceIte]; rfl)
  · rw [hfin', e1, huna', hlen', hmax']
    simp only [textStart, finAt] at hsmb hfinpos ⊢
    cases hf : c.send.fin with
    | None =>
      rw [hf] at hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
    | Queued =>
      rw [hf] at hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
    | Sent at' =>
      rw [hf] at hsmb
      obtain ⟨hp1, hp2⟩ := hfinpos at' hf
      by_cases h1 : c.send.una.val < A <;> by_cases h2 : c.send.una.val ≤ at'.val <;>
        by_cases h3 : A ≤ at'.val <;>
        simp only [h1, h2, h3, ↓reduceIte] at hsmb ⊢ <;> omega

end TcpLayerTopDataGeneralGoAckBounds
