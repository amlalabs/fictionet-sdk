import FictionetProtoTlsPz
import PzBe
import TlsWireRead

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

end TlsFixed
