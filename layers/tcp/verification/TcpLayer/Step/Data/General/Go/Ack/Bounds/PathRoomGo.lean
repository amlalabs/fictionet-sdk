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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Scoreboard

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

/-! # The send-side bounds of an open row after an ACK (`TcpLayerTopDataGeneralGoAckBounds`)

The per-slot clauses of `TcpTopRel` (`ProcRowOk`) that bound the send
sequence space, for the row `c'` an ACK left from `c` (`arrive_ack_with`
answered `Go`): SND.UNA moves to the lifted ACK `A` when `U < A`, SND.NXT
moves up to it, the buffer drops the acknowledged octets, SND.WND takes
SEG.WND scaled or stays, MAX.SND.WND takes the larger.

* `send_seq_go`: the send half of `slot_wf`'s four-tuple clause (ISS, SND.UNA,
  SND.NXT, SND.MAX, the windows, our FIN's place) and `send_max_le_buf`.
* `syn_una_iss_go`: `syn_una_iss_sync`.
* `syn_unacked_no_text_go`, `path_room_go`: the two `RowMatchesInc` fields of
  TCP v2.2 that concern sending.
-/

/-- Whether the ACK acknowledged our FIN (`after_ack`'s `fin_acked`). -/
def FinAcked (c : conn.Conn Bf Rn) (una' : Nat) : Prop :=
  ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ at'.val < una'

/-- `syn_una_iss_sync` for the row `c'` an ACK left from `c`: SND.UNA only
grows, and the state changes only when the ACK acknowledged our FIN, which
our SYN precedes. -/
theorem syn_una_iss_go {c c' : conn.Conn Bf Rn} {A : Nat}
    (hold2 :c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hiss_una : c.send.iss.val ≤ c.send.una.val)
    (hfin_iss : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → c.send.iss.val < at'.val)
    (hns' : c'.state ≠ .SynSent) (hnr' : c'.state ≠ .SynReceived)
    (hiss' : c'.send.iss = c.send.iss)
    (huna' : c'.send.una.val = if c.send.una.val < A then A else c.send.una.val)
    (hstate' : ¬ FinAcked c c'.send.una.val → c'.state = c.state) :
    ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
    (c'.send.una = c'.send.iss →
      c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨ c'.state = .Closing) := by
  refine ⟨fun h => by rcases h with h | h <;> contradiction, fun h => ?_⟩
  have hv : c'.send.una.val = c'.send.iss.val := by rw [h]
  rw [huna', hiss'] at hv
  have hu : c.send.una.val = c.send.iss.val := by split at hv <;> omega
  have hna : ¬ FinAcked c c'.send.una.val := by
    rintro ⟨at', hf, hlt⟩
    have := hfin_iss at' hf
    have h' : c'.send.una.val = c.send.iss.val := by rw [h, hiss']
    omega
  rw [hstate' hna]
  exact hold2 (by
    apply UScalar.eq_of_val_eq
    exact hu)

/-- `syn_unacked_no_text` for the row `c'` an ACK left from `c`. -/
theorem syn_unacked_no_text_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {A : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hiss_una : c.send.iss.val ≤ c.send.una.val)
    (hfin_iss : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → c.send.iss.val < at'.val)
    (hiss' : c'.send.iss = c.send.iss)
    (huna' : c'.send.una.val = if c.send.una.val < A then A else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < A then
        c.send_buffer.len.val - min (min A (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val)
    (hstate' : ¬ FinAcked c c'.send.una.val → c'.state = c.state) :
    HasFourTuple c'.state → c'.send.una = c'.send.iss →
      c'.state = .FinWait1 → c'.send_buffer.len = 0#usize := by
  intro _ h hfw
  have hv : c'.send.una.val = c'.send.iss.val := by rw [h]
  rw [huna', hiss'] at hv
  have hnadv : ¬ c.send.una.val < A := by
    intro hl; simp only [hl, ↓reduceIte] at hv; omega
  have hu : c.send.una = c.send.iss := by
    apply UScalar.eq_of_val_eq
    simp only [hnadv, ↓reduceIte] at hv; exact hv
  have hna : ¬ FinAcked c c'.send.una.val := by
    rintro ⟨at', hf, hlt⟩
    have := hfin_iss at' hf
    have h' : c'.send.una.val = c.send.iss.val := by rw [h, hiss']
    omega
  have hst : c.state = .FinWait1 := by rw [← hstate' hna]; exact hfw
  have h0 := hm.syn_unacked_no_text hft hu hst
  apply UScalar.eq_of_val_eq
  rw [hlen']
  simp only [hnadv, ↓reduceIte]
  rw [h0]

/-- `path_room` for the record's new last log: the burst adds no path MTU
event. -/
theorem path_room_go {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hes : ∀ e ∈ es, ReactEntry e) :
    ∀ e ∈ (procInc inc (.received x m :: es)).proto, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n := by
  intro e he t n hpm
  rw [proto_procInc] at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact hm.path_room e he t n hpm
    · rcases List.mem_singleton.mp he with rfl
      rcases hpm with h | h <;> cases h
  · obtain ⟨t', rfl⟩ := cwndOnly_proj hes e he
    rcases hpm with h | h <;> cases h

end TcpLayerTopDataGeneralGoAckBounds
