import ProtoTlsAcceptanceRecords

open Aeneas Aeneas.Std Result fictionet_proto_tls

namespace TlsAcceptance

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => (UInt8.ofBitVec b.bv)) $l)


/-- The spec's octets at a translated span of `b`. -/
local macro "spanOf(" b:term ", " s:term ")" : term =>
  `(wire((($b).val.drop ($s).start.val).take (($s).end.val - ($s).start.val)))

/-- Soundness from the start of a slice, with the relation spelled out. -/
local macro "decode_from " t:term : tactic => `(tactic| (
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound $t b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, hp, hr⟩ := h v hv
  first | exact ⟨x, hx, hr⟩ | exact ⟨x, hx, hp, hr⟩))


/-! ### RFC 8446 section 4.2.8, a HelloRetryRequest’s `key_share`: `NamedGroup selected_group`. -/

def keyShareRetryS : Slice U8 := sl [0#u8, 29#u8] (by simp; scalar_tac)

theorem keyShareRetry_syn : Tls.keyShareHRR.syn (0x001d : UInt16) := trivial

theorem keyShareRetry_enc : wire(keyShareRetryS.val) = Tls.keyShareHRR.enc (0x001d : UInt16) ++ wire(([] : List U8)) := by
  simp only [keyShareRetryS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareRetry_decode : ∀ (b : Slice U8),
    tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareHRR.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.u16 x = wire(v.selected_group.val) ⦄ := by
  decode_from TlsFixed.retryKeyShare_sound

#rfc_acceptance keyShareRetry_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ selected_group := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.keyShareHRR, Tls.u16G, Tls.u16, TlsWireRead.be_length]))
  (pin := 8098519440785308480)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareRetry_complete : ∀ (x : UInt16), Tls.keyShareHRR.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareHRR.enc x ++ wire(tail) →
    tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u16 x = wire(v.selected_group.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsFixed.retryKeyShare_complete b x tail hx trivial hb

#rfc_acceptance keyShareRetry_complete
  (witness := ⟨(0x001d : UInt16), keyShareRetry_syn, keyShareRetryS, [], keyShareRetry_enc, trivial⟩)
  (mutant tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0x001d : UInt16) keyShareRetry_syn keyShareRetryS [] keyShareRetry_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 12269068761124982301)

/-! ### RFC 8446 section 4.2.11, a ServerHello’s `pre_shared_key`: `uint16 selected_identity`. -/

def preSharedKeyServerS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem preSharedKeyServer_syn : Tls.preSharedKeySH.syn (0 : UInt16) := trivial

theorem preSharedKeyServer_enc : wire(preSharedKeyServerS.val) = Tls.preSharedKeySH.enc (0 : UInt16) ++ wire(([] : List U8)) := by
  simp only [preSharedKeyServerS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem preSharedKeyServer_decode : ∀ (b : Slice U8),
    tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.preSharedKeySH.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.u16 x = wire(v.identity.val) ⦄ := by
  decode_from TlsFixed.selectedPsk_sound

#rfc_acceptance preSharedKeyServer_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.preSharedKeySH, Tls.u16G, Tls.u16, TlsWireRead.be_length]))
  (pin := 3750115553994996222)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem preSharedKeyServer_complete : ∀ (x : UInt16), Tls.preSharedKeySH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.preSharedKeySH.enc x ++ wire(tail) →
    tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u16 x = wire(v.identity.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsFixed.selectedPsk_complete b x tail hx trivial hb

#rfc_acceptance preSharedKeyServer_complete
  (witness := ⟨(0 : UInt16), preSharedKeyServer_syn, preSharedKeyServerS, [], preSharedKeyServer_enc, trivial⟩)
  (mutant tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0 : UInt16) preSharedKeyServer_syn preSharedKeyServerS [] preSharedKeyServer_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 12837247690927217759)

/-! ### RFC 8446 section 4.2.10, a NewSessionTicket’s `early_data`: `uint32 max_early_data_size`. -/

def earlyDataTicketS : Slice U8 := sl [0#u8, 0#u8, 64#u8, 0#u8] (by simp; scalar_tac)

theorem earlyDataTicket_syn : Tls.earlyDataNST.syn (16384 : UInt32) := trivial

theorem earlyDataTicket_enc : wire(earlyDataTicketS.val) = Tls.earlyDataNST.enc (16384 : UInt32) ++ wire(([] : List U8)) := by
  simp only [earlyDataTicketS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem earlyDataTicket_decode : ∀ (b : Slice U8),
    tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.earlyDataNST.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.u32 x = wire(v.max_early_data_size.val) ⦄ := by
  decode_from TlsFixed.earlyDataLimit_sound

#rfc_acceptance earlyDataTicket_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ max_early_data_size := Std.Array.repeat 4#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.earlyDataNST, Tls.u32G, Tls.u32, TlsWireRead.be_length]))
  (pin := 10204133099057705678)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem earlyDataTicket_complete : ∀ (x : UInt32), Tls.earlyDataNST.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.earlyDataNST.enc x ++ wire(tail) →
    tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u32 x = wire(v.max_early_data_size.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsFixed.earlyDataLimit_complete b x tail hx trivial hb

#rfc_acceptance earlyDataTicket_complete
  (witness := ⟨(16384 : UInt32), earlyDataTicket_syn, earlyDataTicketS, [], earlyDataTicket_enc, trivial⟩)
  (mutant tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (16384 : UInt32) earlyDataTicket_syn earlyDataTicketS [] earlyDataTicket_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 12435676274546207172)

/-! ### RFC 8446 section 4.2.1, a ServerHello’s `supported_versions`: `ProtocolVersion selected_version`, which in TLS 1.3 is 0x0304. -/

def supportedVersionServerS : Slice U8 := sl [3#u8, 4#u8] (by simp; scalar_tac)

theorem supportedVersionServer_syn : Tls.supportedVersionsSH.syn (0x0304 : UInt16) := trivial

theorem supportedVersionServer_enc : wire(supportedVersionServerS.val) = Tls.supportedVersionsSH.enc (0x0304 : UInt16) ++ wire(([] : List U8)) := by
  simp only [supportedVersionServerS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem supportedVersionServer_decode : ∀ (b : Slice U8),
    tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.supportedVersionsSH.Parses (wire(b.val.take r.at.val)) x ∧
        x = Tls.Version.tls13 ∧ Tls.u16 x = wire(v.version.val) ⦄ := by
  decode_from TlsFixed.selectedVersion_sound

#rfc_acceptance supportedVersionServer_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ version := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.supportedVersionsSH, Tls.u16G, Tls.u16, TlsWireRead.be_length]))
  (pin := 8840892264622091595)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem supportedVersionServer_complete : ∀ (x : UInt16), Tls.supportedVersionsSH.syn x → x = Tls.Version.tls13 → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.supportedVersionsSH.enc x ++ wire(tail) →
    tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u16 x = wire(v.version.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsFixed.selectedVersion_complete b x tail hx hq hb

#rfc_acceptance supportedVersionServer_complete
  (witness := ⟨(0x0304 : UInt16), supportedVersionServer_syn, (rfl), supportedVersionServerS, [], supportedVersionServer_enc, trivial⟩)
  (mutant tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0x0304 : UInt16) supportedVersionServer_syn (rfl) supportedVersionServerS [] supportedVersionServer_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 984669234650227745)

/-! ### RFC 8446 section 6, `Alert`: `AlertLevel level; AlertDescription description`, with level warning(1) or fatal(2). -/

def alertS : Slice U8 := sl [2#u8, 40#u8] (by simp; scalar_tac)

theorem alert_syn : Tls.alertG.syn ({ level := 2, description := 40 } : Tls.AlertMsg) := trivial

theorem alert_enc : wire(alertS.val) = Tls.alertG.enc ({ level := 2, description := 40 } : Tls.AlertMsg) ++ wire(([] : List U8)) := by
  simp only [alertS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem alert_decode : ∀ (b : Slice U8),
    tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.alertG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.level = Tls.AlertLevel.warning ∨ x.level = Tls.AlertLevel.fatal) ∧ x.level.toNat = v.level.val ∧ x.description.toNat = v.description.val ⦄ := by
  decode_from TlsFixed.alert_sound

#rfc_acceptance alert_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ level := 1#u8, description := 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact List.cons_ne_nil _ _ he)
  (pin := 16982862302834455868)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem alert_complete : ∀ (x : Tls.AlertMsg), Tls.alertG.syn x → (x.level = Tls.AlertLevel.warning ∨ x.level = Tls.AlertLevel.fatal) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.alertG.enc x ++ wire(tail) →
    tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.level.toNat = v.level.val ∧ x.description.toNat = v.description.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsFixed.alert_complete b x tail hx hq hb

#rfc_acceptance alert_complete
  (witness := ⟨({ level := 2, description := 40 } : Tls.AlertMsg), alert_syn, (Or.inr rfl), alertS, [], alert_enc, trivial⟩)
  (mutant tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ level := 2, description := 40 } : Tls.AlertMsg) alert_syn (Or.inr rfl) alertS [] alert_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 15239167174133737102)

/-! ### RFC 8446 section 4.4.4, `Finished`: `opaque verify_data[Hash.length]`. The reader takes every
octet of the body (read from its handshake envelope); the length is checked against the negotiated hash
by the engine. -/

/-- Decode: `Finished` takes every octet as `verify_data`; when that is a hash's length, it is the
`finishedG` encoding. -/
theorem finished_decode : ∀ (b : Slice U8),
    tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → r.at.val = b.length ∧ spanOf(b, v.verify_data) = wire(b.val) ∧
        ∀ (h : Tls.HashAlg), (wire(b.val)).length = h.length →
          (Tls.finishedG h).Parses (wire(b.val.take r.at.val)) (spanOf(b, v.verify_data)) ⦄ := by
  intro b
  refine WP.spec_mono (TlsMessages.finished_spec _ (TlsWireRead.wf_start b)) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨v', hv', hspan, hm⟩ := h
  rw [hv] at hv'
  cases hv'
  have hat : r.at.val = b.length := by
    rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]
  have hsp : spanOf(b, v.verify_data) = wire(b.val) := by
    rw [hspan]; simp
  refine ⟨hat, hsp, fun h hl => ⟨?_, ?_⟩⟩
  · show (spanOf(b, v.verify_data)).length = h.length
    rw [hsp]; exact hl
  · show spanOf(b, v.verify_data) = wire(b.val.take r.at.val)
    rw [hsp, hat]; simp [Slice.length]

def oneS2 : Slice U8 := sl [0#u8] (by simp; scalar_tac)

#rfc_acceptance finished_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { verify_data := { start := 0#usize, «end» := 0#usize } }, rd))
  (refutes := fun claim => by
    have h := claim oneS2
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have := (h _ rfl).1
    simp [oneS2, Slice.length] at this)
  (pin := 17866203625259382670)

def thirtyTwoS : Slice U8 := sl (List.replicate 32 0#u8) (by simp; scalar_tac)

theorem thirtyTwo_syn : (Tls.finishedG .sha256).syn (List.replicate 32 0) := by
  simp [Tls.finishedG, Tls.HashAlg.length]

theorem thirtyTwo_enc : wire(thirtyTwoS.val) = (Tls.finishedG .sha256).enc (List.replicate 32 0) := by
  simp only [thirtyTwoS, sl_val]; decide

/-- Decode, the other way: the `finishedG` encoding of every `verify_data` of a hash's length, as the whole
body, is read as it. -/
theorem finished_complete : ∀ (h : Tls.HashAlg) (vd : Tls.Bytes), (Tls.finishedG h).syn vd →
    ∀ (b : Slice U8), wire(b.val) = (Tls.finishedG h).enc vd →
    tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ spanOf(b, v.verify_data) = vd ∧ r.at.val = b.length ⦄ := by
  intro h vd _ b hb
  refine WP.spec_mono (TlsMessages.finished_spec _ (TlsWireRead.wf_start b)) ?_
  rintro ⟨out, r⟩ hh
  rw [WP.uncurry'_pair] at hh ⊢
  obtain ⟨v, hv, hspan, hm⟩ := hh
  refine ⟨v, hv, ?_, ?_⟩
  · rw [hspan]; simp only [Slice.len_val]
    show wire((b.val.drop 0).take (b.val.length - 0)) = vd
    simp only [List.drop_zero, Nat.sub_zero, List.take_length]
    exact hb
  · rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]

#rfc_acceptance finished_complete
  (witness := ⟨.sha256, List.replicate 32 0, thirtyTwo_syn, thirtyTwoS, thirtyTwo_enc, trivial⟩)
  (mutant tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim .sha256 (List.replicate 32 0) thirtyTwo_syn thirtyTwoS thirtyTwo_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 15873366039006176546)

/-! ### RFC 7685 section 3, `padding`: "The client MUST fill the padding extension completely with zero bytes". The
reader takes every octet of the extension data. -/

/-- Decode: padding `read_from` gives is all zero octets, the whole data. -/
theorem padding_decode : ∀ (b : Slice U8),
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.PaddingBody (wire(b.val)) ∧ spanOf(b, v.zeros.span) = wire(b.val) ∧
        r.at.val = b.length ⦄ := by
  intro b
  refine WP.spec_mono (TlsHellos.padding_sound _ (TlsWireRead.wf_start b)) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨hm, hv⟩ := h
  intro v hv'
  obtain ⟨hp, hs⟩ := hv v hv'
  rw [TlsWireRead.win_start] at hp hs
  refine ⟨hp, hs, ?_⟩
  rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]

def oneOneS : Slice U8 := sl [1#u8] (by simp; scalar_tac)

theorem oneOne_not : ¬ Tls.PaddingBody (wire(oneOneS.val)) := by
  intro h
  have h1 := h (UInt8.ofBitVec (1#u8).bv) (by simp [oneOneS])
  exact absurd h1 (by decide)

#rfc_acceptance padding_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { zeros := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }, rd))
  (refutes := fun claim => by
    have h := claim oneOneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    exact oneOne_not (h _ rfl).1)
  (pin := 9491743053458997144)

/-- Decode, the other way: zero octets are read whole as padding. -/
theorem padding_complete : ∀ (b : Slice U8), Tls.PaddingBody (wire(b.val)) →
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ spanOf(b, v.zeros.span) = wire(b.val) ∧ r.at.val = b.length ⦄ := by
  intro b hb
  refine WP.spec_mono (TlsHellos.padding_complete _ (TlsWireRead.wf_start b)
    (by rw [TlsWireRead.win_start]; exact hb)) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, hm, hs⟩ := h
  rw [TlsWireRead.win_start] at hs
  refine ⟨v, hv, hs, ?_⟩
  rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]

theorem none0_padding : Tls.PaddingBody (wire(none0.val)) := by simp [Tls.PaddingBody, none0]

#rfc_acceptance padding_complete
  (witness := ⟨none0, none0_padding, trivial⟩)
  (mutant tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 none0_padding
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 15343064602052247716)

/-- Rejection: padding with an octet other than zero is refused. -/
theorem padding_refuses : ∀ (b : Slice U8), ¬ Tls.PaddingBody (wire(b.val)) →
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ := by
  intro b hb
  refine WP.spec_mono (padding_decode b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  cases out with
  | Ok v => exact absurd (h v rfl).1 hb
  | Err e => exact ⟨e, rfl⟩

#rfc_acceptance padding_refuses
  (witness := ⟨oneOneS, oneOne_not, trivial⟩)
  (mutant tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { zeros := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }, rd))
  (refutes := fun claim => by
    have h := claim oneOneS oneOne_not
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 16619896223971999511)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem cookie_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.cookieG.Parses (wire(b.val.take n)) x) →
    tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.cookie_sound b h

theorem cookie_none0 : ∀ n x, ¬ Tls.cookieG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance cookie_unparsed
  (witness := ⟨none0, cookie_none0, trivial⟩)
  (mutant tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ cookie := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 cookie_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 16166800334731179867)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem supportedVersions_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.supportedVersionsCH.Parses (wire(b.val.take n)) x) →
    tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.supportedVersions_sound b h

theorem supportedVersions_none0 : ∀ n x, ¬ Tls.supportedVersionsCH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance supportedVersions_unparsed
  (witness := ⟨none0, supportedVersions_none0, trivial⟩)
  (mutant tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ versions := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 supportedVersions_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 11454502686271303321)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem signatureSchemes_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.signatureSchemeListG.Parses (wire(b.val.take n)) x) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.algorithms_sound b h

theorem signatureSchemes_none0 : ∀ n x, ¬ Tls.signatureSchemeListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance signatureSchemes_unparsed
  (witness := ⟨none0, signatureSchemes_none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 signatureSchemes_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 17122823819064147413)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem namedGroups_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.namedGroupListG.Parses (wire(b.val.take n)) x) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.namedGroups_sound b h

theorem namedGroups_none0 : ∀ n x, ¬ Tls.namedGroupListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance namedGroups_unparsed
  (witness := ⟨none0, namedGroups_none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 namedGroups_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 15462611137264105799)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateTypes_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateTypesG.Parses (wire(b.val.take n)) x) →
    tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.certificateTypes_sound b h

theorem certificateTypes_none0 : ∀ n x, ¬ Tls.certificateTypesG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance certificateTypes_unparsed
  (witness := ⟨none0, certificateTypes_none0, trivial⟩)
  (mutant tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ types := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateTypes_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 18209697848295770281)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem pskModes_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.pskModesG.Parses (wire(b.val.take n)) x) →
    tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.pskModes_sound b h

theorem pskModes_none0 : ∀ n x, ¬ Tls.pskModesG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance pskModes_unparsed
  (witness := ⟨none0, pskModes_none0, trivial⟩)
  (mutant tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ modes := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 pskModes_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 14062851858840295829)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateType_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateTypeG.Parses (wire(b.val.take n)) x) →
    tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.selectedCertificateType_sound b h

theorem certificateType_none0 : ∀ n x, ¬ Tls.certificateTypeG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact List.cons_ne_nil _ _ he

#rfc_acceptance certificateType_unparsed
  (witness := ⟨none0, certificateType_none0, trivial⟩)
  (mutant tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ certificate_type := 9#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateType_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 9125256882431383992)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyUpdate_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyUpdateG.Parses (wire(b.val.take n)) x) →
    tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyUpdate_sound b h

theorem keyUpdate_none0 : ∀ n x, ¬ Tls.keyUpdateG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact List.cons_ne_nil _ _ he

#rfc_acceptance keyUpdate_unparsed
  (witness := ⟨none0, keyUpdate_none0, trivial⟩)
  (mutant tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_update := 9#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyUpdate_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 2659364507292190649)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateVerify_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateVerifyG.Parses (wire(b.val.take n)) x) →
    tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.certificateVerify_sound b h

theorem certificateVerify_none0 : ∀ n x, ¬ Tls.certificateVerifyG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance certificateVerify_unparsed
  (witness := ⟨none0, certificateVerify_none0, trivial⟩)
  (mutant tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithm := 0#u16, signature := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateVerify_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 11886404482384200096)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem extension_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.extensionG.Parses (wire(b.val.take n)) x) →
    tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.extension_sound b h

theorem extension_none0 : ∀ n x, ¬ Tls.extensionG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance extension_unparsed
  (witness := ⟨none0, extension_none0, trivial⟩)
  (mutant tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ kind := 0#u16, data := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 extension_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 5383179603292381141)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareEntry_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareEntryG.Parses (wire(b.val.take n)) x) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyShare_sound b h

theorem keyShareEntry_none0 : ∀ n x, ¬ Tls.keyShareEntryG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance keyShareEntry_unparsed
  (witness := ⟨none0, keyShareEntry_none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareEntry_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 11901895589444052029)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareServer_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareSH.Parses (wire(b.val.take n)) x) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyShare_sound b h

theorem keyShareServer_none0 : ∀ n x, ¬ Tls.keyShareSH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance keyShareServer_unparsed
  (witness := ⟨none0, keyShareServer_none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareServer_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 17064085386311235696)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareClient_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareCH.Parses (wire(b.val.take n)) x) →
    tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyShares_sound b h

theorem keyShareClient_none0 : ∀ n x, ¬ Tls.keyShareCH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance keyShareClient_unparsed
  (witness := ⟨none0, keyShareClient_none0, trivial⟩)
  (mutant tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ shares := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareClient_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4546250126122079208)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem oidFilter_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.oidFilterG.Parses (wire(b.val.take n)) x) →
    tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.oidFilter_sound b h

theorem oidFilter_none0 : ∀ n x, ¬ Tls.oidFilterG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance oidFilter_unparsed
  (witness := ⟨none0, oidFilter_none0, trivial⟩)
  (mutant tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ oid := { start := 0#usize, «end» := 0#usize }, values := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 oidFilter_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 10943806196810920356)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem oidFilters_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.oidFiltersG.Parses (wire(b.val.take n)) x) →
    tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.oidFilters_sound b h

theorem oidFilters_none0 : ∀ n x, ¬ Tls.oidFiltersG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance oidFilters_unparsed
  (witness := ⟨none0, oidFilters_none0, trivial⟩)
  (mutant tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ filters := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 oidFilters_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 9955531313625359859)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateAuthorities_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateAuthoritiesG.Parses (wire(b.val.take n)) x) →
    tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.certificateAuthorities_sound b h

theorem certificateAuthorities_none0 : ∀ n x, ¬ Tls.certificateAuthoritiesG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance certificateAuthorities_unparsed
  (witness := ⟨none0, certificateAuthorities_none0, trivial⟩)
  (mutant tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ authorities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateAuthorities_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 15995932735741570528)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem protocolNames_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.protocolNameListG.Parses (wire(b.val.take n)) x) →
    tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.protocolNames_sound b h

theorem protocolNames_none0 : ∀ n x, ¬ Tls.protocolNameListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance protocolNames_unparsed
  (witness := ⟨none0, protocolNames_none0, trivial⟩)
  (mutant tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ protocols := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 protocolNames_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 14650543178606352750)


end TlsAcceptance
