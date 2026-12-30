import DhcpEngine.Effect.Returns.Locate
import DhcpEngine.Effect.Client.Word
import DhcpEngine.Effect.Client.Facts
import DhcpEngine.Effect.Client.Mask
import DhcpEngine.Effect.Client.ClientInput

/-! # Packet identifiers and the option words used to form a lease -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open DhcpEngineClient

theorem identified_returns (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B) :
    ReadResult n (Client.identified read cl inst c m) := by
  obtain ⟨⟨l, s⟩, located, hs⟩ := locate_client ops h m 61#u8
  obtain ⟨vals, values⟩ := ops.values s.values
  obtain ⟨sl, view⟩ := ops.payload m.payload
  obtain ⟨sc, scratch⟩ := ops.scratch s.scratch
  simp only [Client.identified, located, values, view, scratch, lift, bind_ok, uncurry_apply_pair]
  cases l with
  | At pos k =>
    obtain ⟨o, sub⟩ := option_bytes_returns sl pos k
    cases o <;> simp only [sub, bind_ok, identifier_is_eq] <;> exact ⟨_, rfl, hs⟩
  | Held k =>
    obtain ⟨o, sub⟩ := option_bytes_returns sc 0#usize k
    cases o <;> simp only [sub, bind_ok, identifier_is_eq] <;> exact ⟨_, rfl, hs⟩
  | Absent | NoRoom =>
    dsimp only
    iterate 3
      split
      · exact ⟨_, rfl, hs⟩
    have room : 240 ≤ sl.val.length := by have := DhcpRead.min_val; scalar_tac
    obtain ⟨hw, ch, val⟩ := DhcpValues.chaddr_spec sl (by omega)
    have len : hw.val.length = 16 := by
      have eq := congrArg List.length val
      simp only [List.length_map, Dhcp.slice, List.length_take, List.length_drop] at eq
      omega
    obtain ⟨part, sub, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := UScalar.cast .Usize m.reading.header.hlen } hw
        (by change (UScalar.cast .Usize m.reading.header.hlen).val ≤ hw.val.length
            rw [DhcpArea.cast_val]
            scalar_tac))
    obtain ⟨addr, mac, -⟩ := hardware_spec s.config
    simp only [ch, core.slice.index.Slice.index, sub, mac, bind_ok, same_u8_eq]
    exact ⟨_, rfl, hs⟩

theorem word_returns (ops : Supplied read cl inst) (h : Bounds c n)
    (m : Received B) (code : U8) : ReadResult n (Client.word read cl inst c m code) := by
  obtain ⟨⟨l, s⟩, located, hs⟩ := locate_client ops h m code
  obtain ⟨sl, view⟩ := ops.payload m.payload
  obtain ⟨sc, scratch⟩ := ops.scratch s.scratch
  have effect := word_effect read cl inst c m code
  cases l with
  | Absent => exact ⟨_, (effect _).mpr (.absent located), hs⟩
  | NoRoom => exact ⟨_, (effect _).mpr (.no_room located), hs⟩
  | At pos k =>
    by_cases four : k.val = 4
    · obtain ⟨o, run⟩ := word_at_returns sl pos
      exact ⟨_, (effect _).mpr (.at_word located four view run), hs⟩
    exact ⟨_, (effect _).mpr (.at_other located four), hs⟩
  | Held k =>
    by_cases four : k.val = 4
    · obtain ⟨o, run⟩ := word_at_returns sc 0#usize
      exact ⟨_, (effect _).mpr (.held_word located four scratch run), hs⟩
    exact ⟨_, (effect _).mpr (.held_other located four), hs⟩

theorem duration_returns (ops : Supplied read cl inst) (h : Bounds c n)
    (m : Received B) (code : U8) :
    ReadResult n (Client.duration_option read cl inst c m code) := by
  obtain ⟨⟨o, s⟩, word, hs⟩ := word_returns ops h m code
  cases o <;> simp only [Client.duration_option, word, bind_ok, uncurry_apply_pair,
    duration_of_eq] <;> exact ⟨_, rfl, hs⟩

theorem mask_returns (ops : Supplied read cl inst) (h : Bounds c n)
    (m : Received B) : ReadResult n (Client.mask read cl inst c m) ∧
    ReadResult n (Client.received_mask read cl inst c m) := by
  obtain ⟨⟨b, s⟩, test, hs⟩ := parameter_returns ops h m 1#u8
  have run := word_returns ops (c := s) hs m 1#u8
  cases b <;> simp only [Client.mask, Client.received_mask, test, bind_ok, uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte]
  · constructor <;> exact ⟨_, rfl, hs⟩
  · exact ⟨run, run⟩

theorem facts_returns (ops : Supplied read cl inst) (h : Bounds c n)
    (m : Received B) : ReadResult n (Client.facts read cl inst c m) := by
  obtain ⟨⟨server, a⟩, w, ha⟩ := word_returns ops h m 54#u8
  obtain ⟨⟨lease, b⟩, l, hb⟩ := duration_returns ops (c := a) ha m 51#u8
  obtain ⟨⟨renew, d⟩, r, hd⟩ := duration_returns ops (c := b) hb m 58#u8
  obtain ⟨⟨rebind, s⟩, t, hs⟩ := duration_returns ops (c := d) hd m 59#u8
  obtain ⟨⟨mask, u⟩, f, hu⟩ := (mask_returns ops (c := s) hs m).2
  simp only [Client.facts, w, l, r, t, f, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl, hu⟩

end DhcpReturns
