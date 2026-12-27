import TlsProofs.Lemmas.Bodies

/-! # The client's `status_request` data (RFC 6066 section 8)

The reader of `StatusRequest` in `crates/protocols/tls/src/tls.rs` against the TLS
framing of `Tls.statusRequestCH`: the status type octet, then for OCSP
`ResponderID responder_id_list<0..2^16-1>` (each `opaque
ResponderID<1..2^16-1>`) and `opaque Extensions<0..2^16-1>`, and for any
other type the rest of the data. The reader keeps the responder IDs and the
request extensions as spans; the DER content RFC 6066 asks of them
(`Tls.OcspResponderId`, `Tls.OcspRequestExtensions`) is not read here.
Every theorem is about the Aeneas translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord TlsWireRead TlsBodies

namespace TlsStatusRequest

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The responder list grammar of `OCSPStatusRequest`. -/
abbrev respondersG : Tls.Grammar (List Tls.Bytes) :=
  Tls.listVec ⟨0, 2 ^ 16 - 1⟩ (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩)

/-- The TLS framing of `OCSPStatusRequest`: the responder list, then the
request extensions as `opaque Extensions<0..2^16-1>`. -/
def ocspFrame : Tls.Grammar (List Tls.Bytes × Tls.Bytes) where
  enc p := respondersG.enc p.1 ++ Tls.vec ⟨0, 2 ^ 16 - 1⟩ p.2
  syn p := respondersG.syn p.1 ∧ (Tls.Bound.mk 0 (2 ^ 16 - 1)).Holds p.2

/-- What a translated OCSP request carries of a spec one. -/
def ocspIs (b : List U8) (v : tls.OcspRequest) (p : List Tls.Bytes × Tls.Bytes) : Prop :=
  listIs (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) b v.responders p.1 ∧ spanIs b v.request_extensions p.2

theorem responderId_sound :
    Sound tls.ResponderId.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.id x) := by
  intro r hw
  unfold tls.ResponderId.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound nonempty2_sound r hw

theorem responderId_complete :
    Complete tls.ResponderId.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.id x) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.ResponderId.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete nonempty2_complete r hw pre tail x hwin hx trivial

theorem ocspRequest_sound :
    Sound tls.OcspRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from ocspFrame
      (fun _ => True) ocspIs := by
  intro r hw
  unfold tls.OcspRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := list_sound tls.ResponderId.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    responderId_sound 2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide)
    (by rw [v2]; decide) r hw
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    have h0 := vector2_sound r1 hw1
    beta_reduce at h0
    step with h0 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨⟨hx1.1, hx2.1⟩, ?_⟩, trivial, hr1, by rw [← hm1.1]; exact hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem ocspRequest_complete :
    Complete tls.OcspRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from ocspFrame
      (fun _ => True) ocspIs := by
  intro r hw pre tail x hwin hx _
  obtain ⟨⟨hsyn1, hsyn2⟩, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (respondersG.enc x.1)
    (Tls.vec ⟨0, 2 ^ 16 - 1⟩ x.2) henc.symm
  subst hp
  unfold tls.OcspRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := list_complete tls.ResponderId.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    responderId_complete (opaque_ne 1 (2 ^ 16 - 1)) 2#usize (by rw [v2]; omega) (2 ^ 16 - 1)
    (by rw [v2]; decide) (by rw [v2]; decide) r hw p1 (p2 ++ tail) x.1
    (by rw [hwin, List.append_assoc]) ⟨hsyn1, h1.symm⟩ (fun _ _ => trivial)
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  have h0 := vector2_complete r1 hw1 p2 tail x.2 hwin1 ⟨hsyn2, h2.symm⟩ trivial
  beta_reduce at h0
  step with h0 as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

/-- The TLS framing of `Tls.statusRequestCH`: its encoder, the framing
conditions of an OCSP request, and a type other than OCSP otherwise. -/
def statusFrame : Tls.Grammar Tls.StatusRequest where
  enc := Tls.statusRequestCH.enc
  syn
    | .ocsp ids exts => ocspFrame.syn (ids, exts)
    | .other t _ => t ≠ Tls.statusTypeOcsp

/-- What a translated status request carries of a spec one. -/
def statusIs (b : List U8) : tls.StatusRequest → Tls.StatusRequest → Prop
  | .Ocsp o, .ocsp ids exts => ocspIs b o (ids, exts)
  | .Other t s, .other t' d => t'.toNat = t.val ∧ spanIs b s d
  | _, _ => False

/-- The status request reader is sound against the framing. -/
theorem statusRequest_sound :
    Sound tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from statusFrame
      (fun _ => True) statusIs := by
  intro r hw
  unfold tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with byte_sound r hw as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    split
    next =>
      step with ocspRequest_sound r1 hw1 as ⟨out2, r2, h2⟩
      obtain ⟨k2, hk2, hm2, hv2⟩ := h2
      cases out2 with
      | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
      | Ok s =>
        obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok,
          WP.uncurry'_pair]
        refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
        cases hv
        have hx10 : x1 = Tls.statusTypeOcsp := by
          apply UInt8.toNat_inj.mp; rw [hr1]; rfl
        refine ⟨.ocsp x2.1 x2.2, ⟨hx2.1, ?_⟩, trivial, ?_⟩
        · rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2, hx10]; rfl
        · rw [← hm1.1]; exact hr2
    next hne =>
      step with rest_spec r1 hw1 as ⟨s, r2, hs, hm2⟩
      refine ⟨k1 + (win r1).length, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨.other x1 (octs (win r1)), ⟨?_, ?_⟩, trivial, hr1, ?_⟩
      · intro h1
        apply hne
        apply UScalar.eq_of_val_eq
        rw [← hr1, h1]; rfl
      · show Tls.u8 x1 ++ octs (win r1) = _
        rw [take_moved hm1 hk1, octs_append, ← hx1.2, List.take_length]; rfl
      · rw [hs]
        show octs (seg r.bytes.val r1.at.val r1.end.val) = octs (win r1)
        rw [← hm1.1]; rfl

/-- The position a reader started on a whole slice is at after moving over
two parts of it. -/
theorem at_whole (b : Slice U8) (p1 p2 : List U8) (hp : b.val = p1 ++ p2) (r1 r2 : Rd)
    (hm1 : Moved { bytes := b, «at» := 0#usize, «end» := Slice.len b } r1 p1.length)
    (hm2 : Moved r1 r2 p2.length) : r2.at.val = b.length := by
  have hm := moved_trans hm1 hm2
  rw [hm.2.2]
  have := congrArg List.length hp
  simp only [List.length_append] at this
  simp [Slice.length]; omega

/-- The whole data of a valid status request is read back, and the reader
ends at its end. -/
theorem statusRequest_top_complete (x : Tls.StatusRequest) (hx : statusFrame.syn x)
    (b : Slice U8) (hb : octs b.val = Tls.statusRequestCH.enc x) :
    tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r' =>
      ∃ v, out = .Ok v ∧ statusIs b.val v x ∧ r'.at.val = b.length ⦄ := by
  have hw := wf_start b
  unfold tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  cases x with
  | ocsp ids exts =>
    obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split b.val (Tls.u8 Tls.statusTypeOcsp)
      (ocspFrame.enc (ids, exts)) (by rw [hb]; rfl)
    step with byte_complete _ hw p1 p2 Tls.statusTypeOcsp (by rw [win_start, hp])
      ⟨trivial, h1.symm⟩ trivial as ⟨out, r1, h⟩
    obtain ⟨a, ha, hm1, hr1⟩ := h
    subst ha
    have ha1 : a = 1#u8 := UScalar.eq_of_val_eq (by rw [← hr1]; rfl)
    subst ha1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    case h_2 hne => exact absurd rfl hne
    have hk1 : p1.length ≤ (win { bytes := b, «at» := 0#usize, «end» := Slice.len b }).length := by
      rw [win_start, hp]; simp
    have hw1 := wf_moved hw hm1 hk1
    have hwin1 : win r1 = p2 ++ [] := by
      rw [win_moved hm1, win_start, hp, List.drop_left, List.append_nil]
    step with ocspRequest_complete r1 hw1 p2 [] (ids, exts) hwin1 ⟨hx, h2.symm⟩ trivial
      as ⟨out2, r2, h2'⟩
    obtain ⟨s, hs, hm2, hr2⟩ := h2'
    subst hs
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨_, rfl, ?_, at_whole b p1 p2 hp r1 r2 hm1 hm2⟩
    rw [hm1.1] at hr2; exact hr2
  | other t d =>
    obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split b.val (Tls.u8 t) d hb
    step with byte_complete _ hw p1 p2 t (by rw [win_start, hp]) ⟨trivial, h1.symm⟩ trivial
      as ⟨out, r1, h⟩
    obtain ⟨a, ha, hm1, hr1⟩ := h
    subst ha
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hk1 : p1.length ≤ (win { bytes := b, «at» := 0#usize, «end» := Slice.len b }).length := by
      rw [win_start, hp]; simp
    have hw1 := wf_moved hw hm1 hk1
    have hwin1 : win r1 = p2 := by
      rw [win_moved hm1, win_start, hp, List.drop_left]
    split
    next =>
      exfalso; apply hx; apply UInt8.toNat_inj.mp; rw [hr1]; rfl
    next hne =>
      step with rest_spec r1 hw1 as ⟨s, r2, hs, hm2⟩
      rw [hwin1] at hm2
      refine ⟨_, rfl, ⟨hr1, ?_⟩, at_whole b p1 p2 hp r1 r2 hm1 hm2⟩
      have hb1 : r1.bytes = b := hm1.1
      rw [hs]
      show octs (seg b.val r1.at.val r1.end.val) = d
      rw [← h2, ← hwin1]
      unfold win
      rw [hb1]

end TlsStatusRequest
