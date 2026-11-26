import TcpLayerTopHandshakeSynSentSpecs
import TcpLayerTopHandshakeSynRecvClassifyEnv

/-! # A bad ACK on a SYN-RECEIVED row is a row that would owe a reset

`Tcp.take_general` checks `row_would_owe_reset` before the row takes the
segment: with the reset ring full and the answer `true` the segment is not
taken (`Untaken`). For a SYN-RECEIVED row the check is the RFC 9293
§3.10.7.4 fifth-check range for a reset (<ACK> on, <RST> off, SEG.ACK lifted
in `[SND.UNA - MAX.SND.WND, SND.UNA]`), the same range the classifier's
`replyRst` outcome carries (`Outcome.replyRst`'s `hrange`). So when the row
answers `replyRst`, the check answered `true`, and a taken segment found room
in the ring:

* `flag_ne_zero_iff`: a control bit is set in the raw flags exactly when the
  decoded flags have it.
* `row_would_owe_reset_synRecv_true`: `row_would_owe_reset` answers `true`
  for a SYN-RECEIVED row and a segment in the reset range
  (`TcpLayerTopHandshakeSynSentSpecs.row_would_owe_reset_spec`).
* `room_of_replyRst`: in `take_spec`'s taken branch, a `replyRst` segment
  leaves the reset ring with room.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvArmRstRoom

/-- A control bit is set in the raw flags exactly when `arrive.has` reads it. -/
theorem flag_ne_zero_iff (f b : U8) (v : Bool) (h : arrive.has f b = ok v) :
    (f &&& b) ≠ 0#u8 ↔ v = true := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (TcpLayerArrive.has_spec f b)
  rw [h] at hr
  obtain rfl := TcpLayerArrive.ok_inj hr
  rw [hp]
  constructor
  · intro hne
    have hv : (f &&& b).val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    rw [UScalar.val_and] at hv
    simpa using hv
  · intro hd heq
    have hv : (f &&& b).val = 0 := by rw [heq]; rfl
    rw [UScalar.val_and] at hv
    simp [hv] at hd

/-- `row_would_owe_reset` answers `true` for a SYN-RECEIVED row and a
segment with <ACK> on, <RST> off and SEG.ACK in `[SND.UNA - MAX.SND.WND, SND.UNA]`. -/
theorem row_would_owe_reset_synRecv_true {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (c : conn.Conn Bf Rn) (sg : arrive.Seg)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some c))
    (hst : c.state = .SynReceived) (huna : c.send.una.val < 2 ^ 62)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hrange : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.una.val) :
    Tcp.row_would_owe_reset mem s at_ sg = ok true := by
  obtain ⟨b, hb, -, hf⟩ := TcpLayerTopHandshakeSynSentSpecs.row_would_owe_reset_spec mem s at_ sg
    (fun r h => by rw [hrow] at h; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj h); exact huna)
    ⟨_, hrow⟩
  cases b with
  | true => exact hb
  | false =>
    exfalso
    have hrst0 : (sg.flags &&& arrive.RST) = 0#u8 := by
      by_contra hne
      have := (flag_ne_zero_iff _ _ _ (TcpLayerArrive.has_rst sg.flags)).mp hne
      rw [hrst] at this; cases this
    have hack0 : (sg.flags &&& arrive.ACK) ≠ 0#u8 :=
      (flag_ne_zero_iff _ _ _ (TcpLayerArrive.has_ack sg.flags)).mpr hack
    rcases hf c hrow rfl with h | ⟨-, -, -, hsr⟩
    · exact h hrst0
    · obtain ⟨ack', hl', hout⟩ := hsr hst hack0
      obtain ⟨ack, hl, hlo, hhi⟩ := hrange
      rw [hl] at hl'
      obtain rfl := TcpLayerArrive.ok_inj hl'
      exact hout ⟨hlo, hhi⟩

/-- In `take_spec`'s taken branch (not: ring full and the row would owe a
reset), a segment the SYN-RECEIVED row answers with a reset finds room in the
reset ring. -/
theorem room_of_replyRst {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s2 : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (c : conn.Conn Bf Rn) (sg : arrive.Seg) (wr : Bool)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some c))
    (hst : c.state = .SynReceived) (huna : c.send.una.val < 2 ^ 62)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hrange : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.una.val)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (hle : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length) :
    s2.owed_len.val < ((owedLaw laws).view s2.owed).length := by
  rcases Nat.lt_or_ge s2.owed_len.val ((owedLaw laws).view s2.owed).length with hlt | hge
  · exact hlt
  · exfalso
    have hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val]
      omega
    have htrue := row_would_owe_reset_synRecv_true mem s2 at_ c sg hrow hst huna hrst hack hrange
    rw [hrw hfull] at htrue
    exact hnot ⟨hfull, TcpLayerArrive.ok_inj htrue⟩

end TcpLayerTopHandshakeSynRecvArmRstRoom
