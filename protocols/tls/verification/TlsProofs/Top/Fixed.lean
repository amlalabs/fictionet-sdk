import FictionetProtoTlsPz
import PzBe
import TlsProofs.Lemmas.WireRead

/-! # Fixed-size TLS extension data and the alert

The `fictionet-pz` structs of `protocols/tls/src/tls.rs` that `Reader::read`
reads whole: `RetryKeyShare` (a HelloRetryRequest's `key_share`),
`SelectedPsk` (a ServerHello's `pre_shared_key`), `EarlyDataLimit` (a
NewSessionTicket's `early_data`), `SelectedVersion` (a ServerHello's
`supported_versions`, which must be 0x0304) and `Alert` (a level of warning
or fatal, then the description), each sound and complete
(`TlsWireRead.Sound`, `TlsWireRead.Complete`) against its grammar in
`TlsProtoSpec`. Every theorem is about the Aeneas translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord TlsWireRead

namespace TlsFixed

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- `Reader::read` of a `fictionet-pz` struct of `N` octets. -/
theorem read_pz_spec {T : Type} (inst : fictionet_pz.FromBytes T) (N : Usize)
    (ofB : Std.Array U8 N → T) (hsize : inst.SIZE = ok N)
    (hpre : ∀ s, inst.read_from_prefix s = ok (Pz.readOf N ofB s)) (r : Rd) (hw : Wf r) :
    tls.wire.Reader.read inst r ⦃ out r' =>
      if (win r).length < N.val then out = .Err .Cut ∧ r' = r
      else (∃ a : Std.Array U8 N, a.val = (win r).take N.val ∧ out = .Ok (ofB a)) ∧
        Moved r r' N.val ⦄ := by
  have hl := win_length r hw
  have hw1 := hw.1; have hw2 := hw.2
  unfold tls.wire.Reader.read
  rw [hsize]
  simp only [bind_ok]
  step with span_spec r N hw as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    simp [hc]
  · obtain ⟨rfl, hm⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hsl : r.at.val ≤ r1.at.val ∧ r1.at.val ≤ r1.bytes.length := by
      obtain ⟨hb, -, ha⟩ := hm
      refine ⟨by omega, ?_⟩
      rw [hb]; simp only [Slice.length]; omega
    step as ⟨s, hs, hsl'⟩
    rw [hpre]
    simp only [bind_ok]
    unfold Pz.readOf
    have hlen : ¬ s.length < N.val := by rw [hsl']; obtain ⟨-, -, ha⟩ := hm; omega
    simp only [hlen, ↓reduceDIte]
    refine (WP.spec_ok _).mpr ?_
    simp only [WP.uncurry'_pair, hc, ↓reduceIte]
    refine ⟨⟨_, ?_, rfl⟩, hm⟩
    rw [Pz.headOf_val, hs, take_win r N.val (by omega), hm.1]
    simp only [List.slice, seg]
    obtain ⟨-, -, ha⟩ := hm
    rw [ha]
    simp

/-- The spec's `uint16` whose encoding is two translated octets. -/
theorem u16_of (l : List U8) (h : l.length = 2) :
    Tls.u16 (UInt16.ofNat (beOf 0 l)) = octs l := by
  have hlt := beOf_lt l
  rw [h] at hlt
  show Tls.be 2 (UInt16.ofNat (beOf 0 l)).toNat = _
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using hlt)]
  have := be_beOf l
  rw [h] at this
  exact this

theorem u32_of (l : List U8) (h : l.length = 4) :
    Tls.u32 (UInt32.ofNat (beOf 0 l)) = octs l := by
  have hlt := beOf_lt l
  rw [h] at hlt
  show Tls.be 4 (UInt32.ofNat (beOf 0 l)).toNat = _
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using hlt)]
  have := be_beOf l
  rw [h] at this
  exact this

/-- A struct of one big-endian field, read with `Reader::read`. -/
theorem fixed_sound {T α : Type} (inst : fictionet_pz.FromBytes T) (N : Usize)
    (ofB : Std.Array U8 N → T) (hsize : inst.SIZE = ok N)
    (hpre : ∀ s, inst.read_from_prefix s = ok (Pz.readOf N ofB s))
    (g : Tls.Grammar α) (field : T → List U8) (hfield : ∀ a, field (ofB a) = a.val)
    (mk : List U8 → α) (hmk : ∀ l, l.length = N.val → g.enc (mk l) = octs l) (hsyn : ∀ x, g.syn x) :
    Sound (fun r => tls.wire.Reader.read inst r) g (fun _ => True)
      (fun _ v x => g.enc x = octs (field v)) := by
  intro r hw
  refine WP.spec_mono (read_pz_spec inst N ofB hsize hpre r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨a, ha, rfl⟩, hm⟩ := h
    refine ⟨N.val, by omega, hm, fun v hv => ?_⟩
    cases hv
    have hal : a.val.length = N.val := by rw [ha, take_len r _ (by omega)]
    refine ⟨mk a.val, ⟨hsyn _, ?_⟩, trivial, ?_⟩
    · rw [hmk _ hal, ha]
    · show g.enc (mk a.val) = octs (field (ofB a))
      rw [hmk _ hal, hfield]

theorem fixed_complete {T α : Type} (inst : fictionet_pz.FromBytes T) (N : Usize)
    (ofB : Std.Array U8 N → T) (hsize : inst.SIZE = ok N)
    (hpre : ∀ s, inst.read_from_prefix s = ok (Pz.readOf N ofB s))
    (g : Tls.Grammar α) (field : T → List U8) (hfield : ∀ a, field (ofB a) = a.val)
    (hlen : ∀ x, (g.enc x).length = N.val) :
    Complete (fun r => tls.wire.Reader.read inst r) g (fun _ => True)
      (fun _ v x => g.enc x = octs (field v)) := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, he⟩ := hx
  have hpl : pre.length = N.val := by rw [← octs_length, ← he, hlen]
  refine WP.spec_mono (read_pz_spec inst N ofB hsize hpre r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hc : ¬ (win r).length < N.val := by rw [hwin, List.length_append]; omega
  simp only [hc, ↓reduceIte] at h
  obtain ⟨⟨a, ha, rfl⟩, hm⟩ := h
  refine ⟨_, rfl, by rw [hpl]; exact hm, ?_⟩
  show g.enc x = octs (field (ofB a))
  rw [hfield, ha, hwin, List.take_left' hpl, he]

theorem v2 : (2#usize).val = 2 := by simp
theorem v4 : (4#usize).val = 4 := by simp

theorem u16_len (x : UInt16) : (Tls.u16G.enc x).length = 2 := by
  simp [Tls.u16G, Tls.u16, be_length]

theorem u32_len (x : UInt32) : (Tls.u32G.enc x).length = 4 := by
  simp [Tls.u32G, Tls.u32, be_length]

/-! ## `RetryKeyShare`, `SelectedPsk`, `EarlyDataLimit` -/

theorem retryKeyShare_sound :
    Sound tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyShareHRR
      (fun _ => True) (fun _ v x => Tls.u16 x = octs v.selected_group.val) := by
  intro r hw
  unfold tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  exact fixed_sound tls.RetryKeyShare.Insts.Fictionet_pzFromBytes 2#usize tls.RetryKeyShare.ofBytes (by simp [tls.RetryKeyShare.Insts.Fictionet_pzFromBytes.SIZE]) tls.RetryKeyShare.read_from_prefix_eq Tls.u16G
    (fun v => v.selected_group.val) (fun a => tls.RetryKeyShare.read_write a)
    (fun l => UInt16.ofNat (beOf 0 l)) (fun l hl => u16_of l (by rw [hl, v2])) (fun _ => trivial) r hw

theorem retryKeyShare_complete :
    Complete tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyShareHRR
      (fun _ => True) (fun _ v x => Tls.u16 x = octs v.selected_group.val) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  exact fixed_complete tls.RetryKeyShare.Insts.Fictionet_pzFromBytes 2#usize tls.RetryKeyShare.ofBytes (by simp [tls.RetryKeyShare.Insts.Fictionet_pzFromBytes.SIZE]) tls.RetryKeyShare.read_from_prefix_eq Tls.u16G
    (fun v => v.selected_group.val) (fun a => tls.RetryKeyShare.read_write a)
    (fun x => by rw [u16_len, v2]) r hw pre tail x hwin hx hq

theorem selectedPsk_sound :
    Sound tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.preSharedKeySH
      (fun _ => True) (fun _ v x => Tls.u16 x = octs v.identity.val) := by
  intro r hw
  unfold tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  exact fixed_sound tls.SelectedPsk.Insts.Fictionet_pzFromBytes 2#usize tls.SelectedPsk.ofBytes (by simp [tls.SelectedPsk.Insts.Fictionet_pzFromBytes.SIZE]) tls.SelectedPsk.read_from_prefix_eq Tls.u16G
    (fun v => v.identity.val) (fun a => tls.SelectedPsk.read_write a)
    (fun l => UInt16.ofNat (beOf 0 l)) (fun l hl => u16_of l (by rw [hl, v2])) (fun _ => trivial) r hw

theorem selectedPsk_complete :
    Complete tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.preSharedKeySH
      (fun _ => True) (fun _ v x => Tls.u16 x = octs v.identity.val) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  exact fixed_complete tls.SelectedPsk.Insts.Fictionet_pzFromBytes 2#usize tls.SelectedPsk.ofBytes (by simp [tls.SelectedPsk.Insts.Fictionet_pzFromBytes.SIZE]) tls.SelectedPsk.read_from_prefix_eq Tls.u16G
    (fun v => v.identity.val) (fun a => tls.SelectedPsk.read_write a)
    (fun x => by rw [u16_len, v2]) r hw pre tail x hwin hx hq

theorem earlyDataLimit_sound :
    Sound tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.earlyDataNST
      (fun _ => True) (fun _ v x => Tls.u32 x = octs v.max_early_data_size.val) := by
  intro r hw
  unfold tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  exact fixed_sound tls.EarlyDataLimit.Insts.Fictionet_pzFromBytes 4#usize tls.EarlyDataLimit.ofBytes (by simp [tls.EarlyDataLimit.Insts.Fictionet_pzFromBytes.SIZE]) tls.EarlyDataLimit.read_from_prefix_eq Tls.u32G
    (fun v => v.max_early_data_size.val) (fun a => tls.EarlyDataLimit.read_write a)
    (fun l => UInt32.ofNat (beOf 0 l)) (fun l hl => u32_of l (by rw [hl, v4])) (fun _ => trivial) r hw

theorem earlyDataLimit_complete :
    Complete tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.earlyDataNST
      (fun _ => True) (fun _ v x => Tls.u32 x = octs v.max_early_data_size.val) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  exact fixed_complete tls.EarlyDataLimit.Insts.Fictionet_pzFromBytes 4#usize tls.EarlyDataLimit.ofBytes (by simp [tls.EarlyDataLimit.Insts.Fictionet_pzFromBytes.SIZE]) tls.EarlyDataLimit.read_from_prefix_eq Tls.u32G
    (fun v => v.max_early_data_size.val) (fun a => tls.EarlyDataLimit.read_write a)
    (fun x => by rw [u32_len, v4]) r hw pre tail x hwin hx hq

/-! ## `SelectedVersion` (section 4.2.1) -/

theorem two_octets (l : List U8) (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem selectedVersion_val (a : Std.Array U8 2#usize) :
    (core.num.U16.from_be_bytes (tls.SelectedVersion.ofBytes a).version).val = beOf 0 a.val := by
  have hl : a.val.length = 2 := by simp
  obtain ⟨x, y, hxy⟩ := two_octets a.val hl
  have : (tls.SelectedVersion.ofBytes a).version = Std.Array.make 2#usize [x, y] := by
    simp only [tls.SelectedVersion.ofBytes, hxy]; rfl
  rw [this, Pz.be16_val, hxy]
  simp [beOf]

theorem selectedVersion_sound :
    Sound tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.supportedVersionsSH
      (fun x => x = Tls.Version.tls13) (fun _ v x => Tls.u16 x = octs v.version.val) := by
  intro r hw
  have h772 : (772#u16).val = 772 := by simp
  unfold tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_pz_spec tls.SelectedVersion.Insts.Fictionet_pzFromBytes 2#usize
    tls.SelectedVersion.ofBytes (by simp [tls.SelectedVersion.Insts.Fictionet_pzFromBytes.SIZE])
    tls.SelectedVersion.read_from_prefix_eq r hw as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  obtain ⟨⟨a, ha, rfl⟩, hm⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hv2 : (2#usize).val = 2 := by simp
  have hal : a.val.length = 2 := by simp
  have hval := selectedVersion_val a
  unfold tls.SelectedVersion.validate
  simp only [Pz.u16_get, bind_ok]
  by_cases h1 : beOf 0 a.val < 772
  · have : core.num.U16.from_be_bytes (tls.SelectedVersion.ofBytes a).version < 772#u16 := by
      show (core.num.U16.from_be_bytes _).val < (772#u16).val; rw [hval, h772]; exact h1
    simp only [this, ↓reduceIte]
    err_simp
    exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
  have h1' : ¬ core.num.U16.from_be_bytes (tls.SelectedVersion.ofBytes a).version < 772#u16 := by
    show ¬ (core.num.U16.from_be_bytes _).val < (772#u16).val; rw [hval, h772]; exact h1
  simp only [h1', ↓reduceIte]
  by_cases h2 : 772 < beOf 0 a.val
  · have : core.num.U16.from_be_bytes (tls.SelectedVersion.ofBytes a).version > 772#u16 := by
      show (772#u16).val < (core.num.U16.from_be_bytes _).val; rw [hval, h772]; exact h2
    simp only [this, ↓reduceIte]
    err_simp
    exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
  have h2' : ¬ core.num.U16.from_be_bytes (tls.SelectedVersion.ofBytes a).version > 772#u16 := by
    show ¬ (772#u16).val < (core.num.U16.from_be_bytes _).val; rw [hval, h772]; exact h2
  simp only [h2', ↓reduceIte]
  err_simp
  refine ⟨_, by omega, hm, fun v hv => ?_⟩
  cases hv
  have hfield : (tls.SelectedVersion.ofBytes a).version.val = a.val := tls.SelectedVersion.read_write a
  refine ⟨UInt16.ofNat (beOf 0 a.val), ⟨trivial, ?_⟩, ?_, ?_⟩
  · show Tls.u16 _ = _
    rw [u16_of _ hal, ha]
  · apply UInt16.toNat_inj.mp
    rw [UInt16.toNat_ofNat']
    show beOf 0 a.val % 2 ^ 16 = 772
    omega
  · show Tls.u16 _ = _
    rw [u16_of _ hal, hfield]

theorem selectedVersion_complete :
    Complete tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.supportedVersionsSH
      (fun x => x = Tls.Version.tls13) (fun _ v x => Tls.u16 x = octs v.version.val) := by
  intro r hw pre tail x hwin hx hq
  have h772 : (772#u16).val = 772 := by simp
  have hv2 : (2#usize).val = 2 := by simp
  obtain ⟨-, he⟩ := hx
  have hpl : pre.length = 2 := by rw [← octs_length, ← he]; exact u16_len x
  unfold tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_pz_spec tls.SelectedVersion.Insts.Fictionet_pzFromBytes 2#usize
    tls.SelectedVersion.ofBytes (by simp [tls.SelectedVersion.Insts.Fictionet_pzFromBytes.SIZE])
    tls.SelectedVersion.read_from_prefix_eq r hw as ⟨out, r1, h⟩
  have hc : ¬ (win r).length < 2 := by rw [hwin, List.length_append]; omega
  simp only [hc, ↓reduceIte] at h
  obtain ⟨⟨a, ha, rfl⟩, hm⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hap : a.val = pre := by rw [ha, hwin, List.take_left' hpl]
  have hval := selectedVersion_val a
  have hb : beOf 0 a.val = 772 := by
    rw [hap]
    apply beOf_of_be pre 772 _ (by rw [hpl]; norm_num)
    rw [hpl, ← he, hq]; rfl
  unfold tls.SelectedVersion.validate
  simp only [Pz.u16_get, bind_ok]
  have h1' : ¬ core.num.U16.from_be_bytes (tls.SelectedVersion.ofBytes a).version < 772#u16 := by
    show ¬ (core.num.U16.from_be_bytes _).val < (772#u16).val; rw [hval, h772]; omega
  have h2' : ¬ core.num.U16.from_be_bytes (tls.SelectedVersion.ofBytes a).version > 772#u16 := by
    show ¬ (772#u16).val < (core.num.U16.from_be_bytes _).val; rw [hval, h772]; omega
  simp only [h1', h2', ↓reduceIte]
  err_simp
  refine ⟨_, rfl, by rw [hpl]; exact hm, ?_⟩
  show Tls.u16 x = octs (tls.SelectedVersion.ofBytes a).version.val
  have hf : (tls.SelectedVersion.ofBytes a).version.val = a.val := tls.SelectedVersion.read_write a
  rw [hf, hap]
  exact he

/-! ## `Alert` (section 6) -/

/-- An alert as the spec's. -/
def alertIs (_ : List U8) (v : tls.Alert) (x : Tls.AlertMsg) : Prop :=
  x.level.toNat = v.level.val ∧ x.description.toNat = v.description.val

theorem alert_sound :
    Sound tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.alertG
      (fun x => x.level = Tls.AlertLevel.warning ∨ x.level = Tls.AlertLevel.fatal) alertIs := by
  intro r hw
  unfold tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_pz_spec tls.Alert.Insts.Fictionet_pzFromBytes 2#usize
    tls.Alert.ofBytes (by simp [tls.Alert.Insts.Fictionet_pzFromBytes.SIZE])
    tls.Alert.read_from_prefix_eq r hw as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  obtain ⟨⟨a, ha, rfl⟩, hm⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.Alert.validate_eq,
    tls.Alert.check]
  have hv2 : (2#usize).val = 2 := by simp
  have hal : a.val.length = 2 := by simp
  obtain ⟨x, y, hxy⟩ := two_octets a.val hal
  have hlev : (tls.Alert.ofBytes a).level = x := by simp [tls.Alert.ofBytes, hxy]
  have hdes : (tls.Alert.ofBytes a).description = y := by simp [tls.Alert.ofBytes, hxy]
  rw [hlev]
  by_cases h1 : x.val < 1
  · have : x < 1#u8 := by show x.val < (1#u8).val; simpa using h1
    simp only [this, ↓reduceIte]
    err_simp
    exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
  have h1' : ¬ x < 1#u8 := by show ¬ x.val < (1#u8).val; simpa using h1
  simp only [h1', ↓reduceIte]
  by_cases h2 : 2 < x.val
  · have : x > 2#u8 := by show (2#u8).val < x.val; simpa using h2
    simp only [this, ↓reduceIte]
    err_simp
    exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
  have h2' : ¬ x > 2#u8 := by show ¬ (2#u8).val < x.val; simpa using h2
  simp only [h2', ↓reduceIte]
  err_simp
  refine ⟨_, by omega, hm, fun v hv => ?_⟩
  cases hv
  refine ⟨⟨oct x, oct y⟩, ⟨trivial, ?_⟩, ?_, ?_⟩
  · show [oct x, oct y] = octs ((win r).take 2)
    rw [← ha, hxy]; rfl
  · have : x.val = 1 ∨ x.val = 2 := by omega
    rcases this with h | h
    · left; apply UInt8.toNat_inj.mp; simp [h, Tls.AlertLevel.warning]
    · right; apply UInt8.toNat_inj.mp; simp [h, Tls.AlertLevel.fatal]
  · exact ⟨by rw [hlev]; rfl, by rw [hdes]; rfl⟩

theorem alert_complete :
    Complete tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.alertG
      (fun x => x.level = Tls.AlertLevel.warning ∨ x.level = Tls.AlertLevel.fatal) alertIs := by
  intro r hw pre tail x hwin hx hq
  have hv2 : (2#usize).val = 2 := by simp
  obtain ⟨-, he⟩ := hx
  have he' : octs pre = [x.level, x.description] := he.symm
  have hpl : pre.length = 2 := by rw [← octs_length, he']; rfl
  obtain ⟨p0, p1, hp⟩ := two_octets pre hpl
  subst hp
  have h0 : oct p0 = x.level := by simp [octs] at he'; exact he'.1
  have h1 : oct p1 = x.description := by simp [octs] at he'; exact he'.2
  unfold tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_pz_spec tls.Alert.Insts.Fictionet_pzFromBytes 2#usize
    tls.Alert.ofBytes (by simp [tls.Alert.Insts.Fictionet_pzFromBytes.SIZE])
    tls.Alert.read_from_prefix_eq r hw as ⟨out, r1, h⟩
  have hc : ¬ (win r).length < 2 := by
    rw [hwin, List.length_append]; simp only [List.length_cons, List.length_nil]; omega
  simp only [hc, ↓reduceIte] at h
  obtain ⟨⟨a, ha, rfl⟩, hm⟩ := h
  have hap : a.val = [p0, p1] := by rw [ha, hwin]; rfl
  have hlev : (tls.Alert.ofBytes a).level = p0 := by simp [tls.Alert.ofBytes, hap]
  have hdes : (tls.Alert.ofBytes a).description = p1 := by simp [tls.Alert.ofBytes, hap]
  have hp0 : p0.val = 1 ∨ p0.val = 2 := by
    rcases hq with h | h
    · left; rw [← oct_toNat, h0, h]; rfl
    · right; rw [← oct_toNat, h0, h]; rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.Alert.validate_eq,
    tls.Alert.check, hlev]
  have h1' : ¬ p0 < 1#u8 := by show ¬ p0.val < (1#u8).val; simp; omega
  have h2' : ¬ p0 > 2#u8 := by show ¬ (2#u8).val < p0.val; simp; omega
  simp only [h1', h2', ↓reduceIte]
  err_simp
  refine ⟨_, rfl, hm, ?_, ?_⟩
  · show x.level.toNat = (tls.Alert.ofBytes a).level.val
    rw [hlev, ← h0]; rfl
  · show x.description.toNat = (tls.Alert.ofBytes a).description.val
    rw [hdes, ← h1]; rfl


end TlsFixed
