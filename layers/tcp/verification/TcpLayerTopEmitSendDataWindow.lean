import TcpLayerTopEmitSendHeader
import TcpLayerTopTimersRtoRfc

/-! # Row emit: the data-window clause `DataWindowOk` of `SendRules` for the segment a row emits

`DataWindowOk a p s` judges each data octet of `s` against the literal window `peerAckWindow`
(SND.UNA, SND.WND). An octet that is new (at or past SND.NXT) and lies inside the effective
window (`effWnd`, which never exceeds the literal window: `sndState_effWnd_le_wnd`) is inside the
literal window, and so is the zero-window probe octet at SND.UNA. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

namespace TcpLayerTopEmitSendDataWindow

/-- An octet inside the effective width from SND.UNA is inside the literal window
`peerAckWindow` (SND.UNA, SND.WND), since `effWnd` never exceeds SND.WND. -/
theorem off_lt_of_effWnd (a : Agreed) (p : List Event) {ak : UInt32} {w : Nat}
    (hpw : peerAckWindow a p = some (ak, w)) (y : UInt32)
    (hoff : (y - ak).toNat < (sndState a p).effWnd) : (y - ak).toNat < w := by
  unfold peerAckWindow at hpw
  cases hwd : (sndState a p).wnd with
  | none => rw [hwd] at hpw; cases hpw
  | some q =>
    rw [hwd] at hpw
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpw
    have hle := TcpLayerTopTimersRtoRfc.sndState_effWnd_le_wnd a p q hwd
    have hw : w = q.2.2 := hpw.2.symm
    have hak : ak = (sndState a p).una := hpw.1.symm
    subst hw
    omega

/-- The data-window clause of `SendRules` for an emitted segment. Its keep-alive and RST cases
are closed here. The new-octet case is `hnew`, the data window the emit's plan allows (new text
inside the effective window, or the one-octet probe at SND.UNA). Still open, and marked `sorry`:
the case where no window has been adopted, and the retransmitted octets (SND.NXT above them),
whose original transmission must have been in window (`OrigInWindow`, RFC 7323 §2.4 rule 4). -/
theorem dataWindowOk_emit (a : Agreed) (p : List Event) (seg : Segment)
    (hno_rst : seg.header.flags.rst = false)
    (hnew : ∀ i < seg.data.length,
      le32 (sndState a p).nxt (seg.firstDataSeq + UInt32.ofNat i) = true →
        ((seg.firstDataSeq + UInt32.ofNat i) - (sndState a p).una).toNat < (sndState a p).effWnd ∨
        seg.firstDataSeq + UInt32.ofNat i = (sndState a p).una) :
    DataWindowOk a p seg := by
  unfold DataWindowOk
  split
  · trivial
  · intro _ i hi
    dsimp only
    cases hpw : peerAckWindow a p with
    | none => sorry
    | some aw =>
      obtain ⟨ak, w⟩ := aw
      dsimp only
      have hak : ak = (sndState a p).una := by
        unfold peerAckWindow at hpw
        cases hwd : (sndState a p).wnd with
        | none => rw [hwd] at hpw; cases hpw
        | some q =>
          rw [hwd] at hpw
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpw
          exact hpw.1.symm
      by_cases hnx : le32 (sndState a p).nxt (seg.firstDataSeq + UInt32.ofNat i) = true
      · rcases hnew i hi hnx with hlt | heq
        · left
          exact off_lt_of_effWnd a p hpw _ (by rw [hak]; exact hlt)
        · have h0 : (seg.firstDataSeq + UInt32.ofNat i - ak).toNat = 0 := by
            rw [hak, heq]; simp
          rcases Nat.eq_zero_or_pos w with hw | hw
          · right; left; exact ⟨hw, h0⟩
          · left; rw [h0]; exact hw
      · sorry

end TcpLayerTopEmitSendDataWindow
