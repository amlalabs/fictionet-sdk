import TcpEngineRefines.Events
import TcpEngineRefines.TcbReads

/-! # Cloning a segment and trimming its SYN -/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type}

theorem segment_clone_spec (W : World B S) (p : types.Segment B) (clip : Clipped W.view p) :
    ∃ q, types.Segment.Insts.CoreCloneClone.clone W.clone p = ok q ∧
      q.seq = p.seq ∧ q.ack = p.ack ∧ q.flags = p.flags ∧ q.window = p.window ∧
      q.urgent = p.urgent ∧ options q.options = options p.options ∧
      payload W.view q.payload = payload W.view p.payload ∧ Clipped W.view q := by
  have clone_payload (pl : types.Payload B) (formed : Formed W.view (payloadOctets pl)) :
      ∃ q, types.Payload.Insts.CoreCloneClone.clone W.clone pl = ok q ∧
        payload W.view q = payload W.view pl ∧
        OctetsProofs.length (payloadOctets q) = OctetsProofs.length (payloadOctets pl) ∧
        Formed W.view (payloadOctets q) := by
    obtain ⟨range⟩ := pl
    cases range with
    | none => exact ⟨{ range := none }, rfl, rfl, rfl, formed⟩
    | some r =>
      obtain ⟨b, hb, hv⟩ := W.cloned r.bytes
      refine ⟨{ range := some { r with bytes := b } }, ?_, ?_, rfl, ?_⟩
      · simp [types.Payload.Insts.CoreCloneClone.clone, piece.Piece.Insts.CoreCloneClone.clone,
          hb, lift]
      · simp only [payload, payloadOctets, octets, hv]
      · simpa only [payloadOctets, Formed, hv] using formed
  obtain ⟨pl, hpl, hplv, hpll, hplf⟩ := clone_payload p.payload clip.1
  refine ⟨{ p with payload := pl }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hplv, ?_⟩
  · simp [types.Segment.Insts.CoreCloneClone.clone, types.Options.Insts.CoreCloneClone.clone,
      lift, hpl]
  refine ⟨hplf, ?_⟩
  · have e : (OctetsProofs.length (payloadOctets p.payload)).val =
        (payload W.view p.payload).length := clip.2
    show (OctetsProofs.length (payloadOctets pl)).val = (payload W.view pl).length
    rw [hpll, hplv]
    exact e

theorem trim_syn_spec {X : Type} (W : World B S) (t : TcpSpec.Tcb) (p : types.Segment B)
    (clip : Clipped W.view p) (position : U64)
    (hpos : rpos position (TcpSpec.liftSeq t.rcvNext (seq p.seq)))
    (room : position.val + 1 < 2 ^ 64) (syn : (segment W.view p).syn = true)
    (k : types.Segment B → Result X) :
    ∃ g, (do
        let trimmed ← types.Segment.Insts.CoreCloneClone.clone W.clone p
        let i3 ← lift (~~~ fictionet_proto_tcp.tcp.flags.SYN)
        let i4 ← lift (trimmed.flags &&& i3)
        let i5 ← lift (UScalar.cast .U64 p.urgent)
        let i6 ← control.sub0 i5 1#u64
        let i7 ← lift (UScalar.cast .U16 i6)
        let i8 ← position + 1#u64
        let i9 ← control.wire i8
        k { trimmed with seq := i9, flags := i4, urgent := i7 }) = k g ∧
      segment W.view g = TcpSpec.trimSyn t (segment W.view p) ∧ Clipped W.view g := by
  obtain ⟨q, hq, -, hack, hflags, hwindow, -, hoptions, hpayload, hclip⟩ :=
    segment_clone_spec W p clip
  have cast_up : (UScalar.cast .U64 p.urgent).val = p.urgent.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by
      have := p.urgent.hBounds
      simp only [UScalarTy.numBits] at *
      omega)
  obtain ⟨u, hu, huv⟩ := TableProofs.ok_of_spec
    (sub0_spec (UScalar.cast .U64 p.urgent) 1#u64)
  have one : (1#u64 : U64).val = 1 := by scalar_tac
  have uv : u.val = p.urgent.val - 1 := by simpa only [cast_up, one] using huv
  obtain ⟨next, hn, hnv⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := position) (y := 1#u64) (by scalar_tac))
  have next_pos : rpos next (TcpSpec.liftSeq t.rcvNext (seq p.seq) + 1) := by
    unfold rpos at *
    rw [hnv, one]
    push_cast
    omega
  obtain ⟨wire, hw, hwv⟩ := wire_rpos next _ next_pos
  have not_syn : (~~~ fictionet_proto_tcp.tcp.flags.SYN) = (253#u8 : U8) := by
    decide +kernel
  have trimmed_flags : flags (q.flags &&& 253#u8) = { flags p.flags with syn := false } := by
    rw [hflags]
    simp [flags, UScalar.val_and, Nat.testBit_and]
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
  have urgent_nat : (half p.urgent).toNat = p.urgent.val := by
    unfold half
    rw [UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by
      have := p.urgent.hBounds
      simp only [UScalarTy.numBits] at *
      omega)
  have trimmed_urgent : half (UScalar.cast .U16 u) =
      UInt16.ofNat ((half p.urgent).toNat - 1) := by
    rw [urgent_nat]
    unfold half
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    rw [UInt16.ofNat_mod_size, uv]
  refine ⟨{ q with
    seq := wire
    flags := q.flags &&& 253#u8
    urgent := UScalar.cast .U16 u }, ?_, ?_, hclip⟩
  · simp only [hq, bind_ok, not_syn, lift, hu, hn, hw]
  · unfold TcpSpec.trimSyn
    rw [syn]
    simp only [↓reduceIte, segment, TcpSpec.Segment.seq, trimmed_flags, trimmed_urgent,
      hwv, hack, hwindow, hoptions, hpayload]

#print axioms segment_clone_spec
#print axioms trim_syn_spec

end TcpEngineRefines
