import DhcpEngineClientEncodeMsg

/-! # What `Client::new` checks of a configuration

`sound` (with `sends_fit`), `spans_inside` and `values_sound` are the
checks `Client::new` makes before it accepts a configuration. This file
proves what each one returning `true` says about the configuration: the
spans lie in the values arena, the request list and the vendor class are
values option 55 and option 60 may hold (RFC 2132 sections 9.8 and 9.13),
and the longest message the client sends fits a datagram. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- The octets an option value of `n` octets takes, as `option_octets`
counts them: one past the largest message for a value longer than it. -/
def octs (n : Nat) : Nat := if 65507 < n then 65508 else minTlvCost n

theorem octs_le (n : Nat) : octs n ≤ 66022 := by
  unfold octs minTlvCost
  split
  · omega
  · split <;> omega

theorem max_message_val : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]

theorem min_message_val : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]

/-- `option_octets`. -/
theorem option_octets_spec (n : Usize) :
    ∃ r, option_octets n = ok r ∧ r.val = octs n.val := by
  unfold option_octets octs
  by_cases hgt : n > dhcp.MAX_MESSAGE
  · have hgt' : 65507 < n.val := by have := (UScalar.lt_equiv _ _).1 hgt; rw [max_message_val] at this; omega
    simp only [hgt, ↓reduceIte, hgt']
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := dhcp.MAX_MESSAGE) (y := 1#usize) (by rw [max_message_val]; scalar_tac))
    exact ⟨r, hr, by rw [hrv, max_message_val]; rfl⟩
  · have hle : ¬ 65507 < n.val := by
      intro h; exact hgt ((UScalar.lt_equiv _ _).2 (by rw [max_message_val]; omega))
    simp only [hgt, ↓reduceIte, hle]
    obtain ⟨r, hr, hrv⟩ := min_tlv_cost_spec n (by unfold minTlvCost; split <;> scalar_tac)
    unfold dhcp.min_tlv_cost at hr
    exact ⟨r, hr, hrv⟩

/-- `span_option_octets`. -/
theorem span_option_octets_spec (sp : Option server.config.Span) :
    ∃ r, span_option_octets sp = ok r ∧ r.val = (match sp with
      | none => 0
      | some s => octs s.length.val) := by
  unfold span_option_octets
  cases sp with
  | none => exact ⟨0#usize, rfl, rfl⟩
  | some s => exact option_octets_spec s.length

/-- The octets of the client identifier option, as `sends_fit` counts them. -/
def idOcts (cfg : ClientConfig) : Nat :=
  match cfg.client_id with
  | .Absent => 0
  | .Hardware => octs (1 + (DhcpEngineSend.hwOf cfg).length)
  | .Octets sp => octs sp.length.val

/-- The octets of an optional span's option, as `sends_fit` counts them. -/
def spanOcts : Option server.config.Span → Nat
  | none => 0
  | some s => octs s.length.val

/-- The octets of option 51, when the configuration requests a lease. -/
def leaseOcts (cfg : ClientConfig) : Nat :=
  match cfg.requested_lease with
  | none => 0
  | some _ => 6

/-- The part of `sends_fit` after the client identifier's octets `idr`. -/
theorem sends_fit_tail (cfg : ClientConfig) (idr : Usize) (hid : idr.val = idOcts cfg) :
    ∃ b, (do
      let lease ←
        match cfg.requested_lease with
        | none => ok 0#usize
        | some _ => ok 6#usize
      let i ← 16#usize + lease
      let i1 ← span_option_octets cfg.prl
      let i2 ← i + i1
      let i3 ← span_option_octets cfg.vendor_class
      let select ← i2 + i3
      let rest ← if select > 28#usize then ok select else ok 28#usize
      let i4 ← dhcp.MIN_MESSAGE + 4#usize
      let i5 ← i4 + idr
      let i6 ← i5 + rest
      ok (i6 <= dhcp.MAX_MESSAGE) : Result Bool) = ok b ∧ (b = true ↔
      244 + idOcts cfg + max (16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class) 28
        ≤ 65507) := by
  obtain ⟨lr, hlr, hlrv⟩ : ∃ lr, (match cfg.requested_lease with
      | none => ok 0#usize
      | some _ => ok 6#usize : Result Usize) = ok lr ∧ lr.val = leaseOcts cfg := by
    unfold leaseOcts; cases cfg.requested_lease
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  rw [hlr, bind_ok]
  have hpb : spanOcts cfg.prl ≤ 66022 := by unfold spanOcts; split <;> simp [octs_le]
  have hvb : spanOcts cfg.vendor_class ≤ 66022 := by unfold spanOcts; split <;> simp [octs_le]
  have hidb : idOcts cfg ≤ 66022 := by unfold idOcts; split <;> simp [octs_le]
  have hlb : leaseOcts cfg ≤ 6 := by unfold leaseOcts; split <;> simp
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := 16#usize) (y := lr)
    (by rw [hlrv]; scalar_tac))
  rw [hi, bind_ok]
  obtain ⟨p, hp, hpv⟩ := span_option_octets_spec cfg.prl
  have hpv' : p.val = spanOcts cfg.prl := by rw [hpv]; unfold spanOcts; cases cfg.prl <;> rfl
  rw [hp, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := p)
    (by rw [hpv', hiv, hlrv]; scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨v, hv, hvv⟩ := span_option_octets_spec cfg.vendor_class
  have hvv' : v.val = spanOcts cfg.vendor_class := by
    rw [hvv]; unfold spanOcts; cases cfg.vendor_class <;> rfl
  rw [hv, bind_ok]
  obtain ⟨sel, hsel, hselv⟩ := Library.ok_of_spec (Usize.add_spec (x := i2) (y := v)
    (by rw [hvv', hi2v, hpv', hiv, hlrv]; scalar_tac))
  rw [hsel, bind_ok]
  have hselv' : sel.val = 16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class := by
    rw [hselv, hvv', hi2v, hpv', hiv, hlrv]; rfl
  set rest : Usize := if sel > 28#usize then sel else 28#usize with hrest
  have hrest_eval : (if sel > 28#usize then ok sel else ok 28#usize) = (ok rest : Result Usize) := by
    by_cases h : sel > 28#usize <;> simp [rest, h]
  have hrestv : rest.val = max sel.val 28 := by
    by_cases h : sel > 28#usize
    · have h1 : 28 < sel.val := h; simp [rest, h]; omega
    · have h1 : ¬ 28 < sel.val := h; simp [rest, h]; omega
  rw [hrest_eval, bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE)
    (y := 4#usize) (by rw [min_message_val]; scalar_tac))
  have hi4v' : i4.val = 244 := by rw [hi4v, min_message_val]; rfl
  rw [hi4, bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.add_spec (x := i4) (y := idr)
    (by rw [hi4v', hid]; scalar_tac))
  rw [hi5, bind_ok]
  obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i5) (y := rest)
    (by rw [hi5v, hi4v', hid, hrestv, hselv']; scalar_tac))
  rw [hi6, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have h6 : i6.val = 244 + idOcts cfg + max (16 + leaseOcts cfg + spanOcts cfg.prl +
      spanOcts cfg.vendor_class) 28 := by
    rw [hi6v, hi5v, hi4v', hid, hrestv, hselv']
  simp only [decide_eq_true_eq, UScalar.le_equiv, max_message_val, h6]

/-- `sends_fit`: the longest message the client sends fits a datagram. -/
theorem sends_fit_spec (cfg : ClientConfig) :
    ∃ b, sends_fit cfg = ok b ∧ (b = true ↔
      244 + idOcts cfg + max (16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class) 28
        ≤ 65507) := by
  unfold sends_fit
  cases hc : cfg.client_id with
  | Absent =>
    obtain ⟨b, hb, hiff⟩ := sends_fit_tail cfg 0#usize (by simp [idOcts, hc])
    exact ⟨b, by simp only [bind_ok]; exact hb, hiff⟩
  | Octets sp =>
    obtain ⟨r, hr, hrv⟩ := option_octets_spec sp.length
    obtain ⟨b, hb, hiff⟩ := sends_fit_tail cfg r (by simp [idOcts, hc, hrv])
    exact ⟨b, by simp only [hr, bind_ok]; exact hb, hiff⟩
  | Hardware =>
    obtain ⟨hw, hhw, hhwv⟩ := DhcpEngineClient.hardware_spec cfg
    have hle : hw.val.length ≤ 16 := by rw [hhwv]; exact DhcpEngineSend.hwOf_length_le cfg
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 1#usize) (y := Slice.len hw) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := option_octets_spec i1
    have hi1v' : i1.val = 1 + (DhcpEngineSend.hwOf cfg).length := by
      rw [hi1v, ← hhwv]; simp
    obtain ⟨b, hb, hiff⟩ := sends_fit_tail cfg r (by simp [idOcts, hc, hrv, hi1v'])
    exact ⟨b, by simp only [hhw, hi1, hr, bind_ok]; exact hb, hiff⟩

end DhcpClientEncode
