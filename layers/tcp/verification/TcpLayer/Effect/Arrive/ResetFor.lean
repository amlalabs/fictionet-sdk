import FictionetLayerTcp.Groups.seq_wire
import TcpLayer.Effect.Arrive.Has
import Library

/-! # `arrive::reset_for`, the one place proofs read it

`arrive::reset_for seg` chooses the reset reply to an unacceptable segment
(RFC 9293 section 3.10.7.1):

- `rst`: RST is set -> `Reply.None`.
- `ack`: RST is clear and ACK is set -> `Reply.Reset seg.ack`.
- `no_ack`: RST and ACK are both clear -> `Reply.ResetAck (wire (seg.seq + segment_length seg))`.

`reset_for_effect` states a run as `ResetForRun`. This is the only file that
unfolds `arrive.reset_for`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `arrive.reset_for` answers. -/
inductive ResetForRun (seg : arrive.Seg) : arrive.Reply → Prop
  /-- RST is set: no reply. -/
  | rst (is_rst : (seg.flags &&& arrive.RST) ≠ 0#u8) :
      ResetForRun seg arrive.Reply.None
  /-- RST is clear and ACK is set: `<SEQ=SEG.ACK><CTL=RST>`. -/
  | ack (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (is_ack : (seg.flags &&& arrive.ACK) ≠ 0#u8) :
      ResetForRun seg (arrive.Reply.Reset seg.ack)
  /-- RST and ACK are clear: `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`. -/
  | no_ack {len sum : U64} {w : U32}
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (no_ack : (seg.flags &&& arrive.ACK) = 0#u8)
      (len_ok : arrive.segment_length seg = ok len)
      (add_ok : UScalar.cast .U64 seg.seq + len = ok sum)
      (wire_ok : seq.wire sum = ok w) :
      ResetForRun seg (arrive.Reply.ResetAck w)

/-- Every run of `arrive.reset_for` produces the same reply. -/
theorem ResetForRun.det {seg : arrive.Seg} {r1 r2 : arrive.Reply}
    (h1 : ResetForRun seg r1) (h2 : ResetForRun seg r2) : r1 = r2 := by
  match h1 with
  | .rst (is_rst := hr1) =>
    match h2 with
    | .rst .. => rfl
    | .ack (no_rst := hnr) .. => exact absurd hnr hr1
    | .no_ack (no_rst := hnr) .. => exact absurd hnr hr1
  | .ack (no_rst := hnr1) (is_ack := ha1) =>
    match h2 with
    | .rst (is_rst := hr2) => exact absurd hnr1 hr2
    | .ack .. => rfl
    | .no_ack (no_ack := hna) .. => exact absurd hna ha1
  | .no_ack (no_rst := hnr1) (no_ack := hna1) (len_ok := hl1) (add_ok := had1) (wire_ok := hw1) =>
    match h2 with
    | .rst (is_rst := hr2) => exact absurd hnr1 hr2
    | .ack (is_ack := ha2) .. => exact absurd hna1 ha2
    | .no_ack (len_ok := hl2) (add_ok := had2) (wire_ok := hw2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (had1.symm.trans had2)
      cases Library.ok_inj (hw1.symm.trans hw2)
      rfl

/-- `arrive.reset_for` succeeds with `out` iff `ResetForRun` holds. -/
theorem reset_for_effect (seg : arrive.Seg) (out : arrive.Reply) :
    arrive.reset_for seg = ok out ↔ ResetForRun seg out := by
  constructor
  · intro h
    unfold arrive.reset_for at h
    rw [TcpLayerHas.has_eq, bind_ok] at h
    by_cases hrst : (seg.flags &&& arrive.RST) = 0#u8
    · simp only [hrst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [TcpLayerHas.has_eq, bind_ok] at h
      by_cases hack : (seg.flags &&& arrive.ACK) = 0#u8
      · simp only [hack, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
        obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
        obtain ⟨sum, hsum, h⟩ := Library.bind_ok_inv h
        obtain ⟨w, hw, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        exact .no_ack hrst hack hlen hsum hw
      · have hack' : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
        simp only [hack', ↓reduceIte] at h
        cases Library.ok_inj h
        exact .ack hrst hack
    · have hrst' : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr hrst
      simp only [hrst', ↓reduceIte] at h
      cases Library.ok_inj h
      exact .rst hrst
  · intro h
    unfold arrive.reset_for
    rw [TcpLayerHas.has_eq, bind_ok]
    match h with
    | .rst (is_rst := hrst) =>
      have hrst' : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr hrst
      simp only [hrst', ↓reduceIte]
    | .ack (no_rst := hnr) (is_ack := hack) =>
      have hack' : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
      simp only [hnr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq,
        bind_ok, hack']
    | .no_ack (no_rst := hnr) (no_ack := hna) (len_ok := hlen) (add_ok := hsum) (wire_ok := hw) =>
      simp only [hnr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq,
        bind_ok, hna, lift, hlen, hsum, hw]

/-- `arrive.reset_for` never answers `Advise`. -/
theorem reset_for_not_advise {seg : arrive.Seg} {out : arrive.Reply}
    (run : arrive.reset_for seg = ok out) : out ≠ .Advise := by
  intro advised
  subst advised
  cases (reset_for_effect seg _).mp run

/-- On a segment with RST set, `arrive.reset_for` answers `Reply.None`. -/
theorem reset_for_rst {seg : arrive.Seg} (hrst : (seg.flags &&& arrive.RST) ≠ 0#u8) :
    arrive.reset_for seg = ok arrive.Reply.None :=
  (reset_for_effect seg arrive.Reply.None).mpr (.rst hrst)

/-- On a segment with RST clear and ACK set, `arrive.reset_for` answers `Reply.Reset seg.ack`. -/
theorem reset_for_ack {seg : arrive.Seg} (hnr : (seg.flags &&& arrive.RST) = 0#u8)
    (hack : (seg.flags &&& arrive.ACK) ≠ 0#u8) :
    arrive.reset_for seg = ok (arrive.Reply.Reset seg.ack) :=
  (reset_for_effect seg (arrive.Reply.Reset seg.ack)).mpr (.ack hnr hack)

/-- An ACK is answered with a reset unless the incoming segment is a reset. -/
theorem reset_for_with_ack {seg : arrive.Seg} (ack : (seg.flags &&& arrive.ACK) ≠ 0#u8) :
    arrive.reset_for seg =
      ok (if ((seg.flags &&& arrive.RST) != 0#u8) = true then arrive.Reply.None
          else arrive.Reply.Reset seg.ack) := by
  by_cases resetFlag : (seg.flags &&& arrive.RST) = 0#u8
  · simpa [resetFlag] using reset_for_ack resetFlag ack
  · simpa [bne_iff_ne.mpr resetFlag] using reset_for_rst resetFlag

end TcpEffect
