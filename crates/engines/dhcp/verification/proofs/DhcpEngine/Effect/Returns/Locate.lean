import DhcpEngine.Effect.Values.Valid
import DhcpEngine.Effect.Returns.Gather
import DhcpEngine.Effect.Returns.Bounds
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Client.ParameterIn
import DhcpEngine.Effect.Client.Parameter

/-! # Reading single and joined options in unrelated arenas -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open fictionet_proto_dhcp DhcpIndex

def ReadResult {T : Type} (n : Nat) (call : Result (T × State)) : Prop :=
  ∃ r, call = ok r ∧ Bounds r.2 n

def FitsLocation (l : dhcp.Located) (bytes : Slice U8) : Prop :=
  match l with
  | .At _ n => n.val ≤ 255
  | .Held n => n.val ≤ bytes.val.length ∧ n.val + 35 ≤ Usize.max
  | _ => True

theorem locate_returns (idx : dhcp.Index) (bytes : Slice U8) (ov : dhcp.Overload)
    (code : U8) (out : Slice U8) :
    ∃ r, dhcp.locate bytes ov idx code out = ok r ∧ FitsLocation r.1 r.2 := by
  have hc := DhcpArea.u8_lt code
  have hi := DhcpArea.cast_val code
  simp only [dhcp.locate, lift, bind_ok]
  rw [index_get idx.count _ (by rw [hi, len256]; exact hc), bind_ok]
  split
  · exact ⟨_, rfl, True.intro⟩
  split
  · rw [index_get idx.at _ (by rw [hi, len256]; exact hc), bind_ok,
        index_get idx.len _ (by rw [hi, len256]; exact hc), bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [FitsLocation, DhcpArea.cast_val]
    scalar_tac
  obtain ⟨⟨o, data⟩, run, fits⟩ := option_bound bytes ov code out
  simp only [run, bind_ok, uncurry_apply_pair]
  cases o with
  | Absent | NoRoom => exact ⟨_, rfl, True.intro⟩
  | Held k => exact ⟨_, rfl, fits k rfl⟩

theorem locate_client (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B)
    (code : U8) : ReadResult n (Client.locate read cl inst c m code) := by
  obtain ⟨sl, view⟩ := ops.payload m.payload
  obtain ⟨⟨sc, back⟩, borrow⟩ := ops.writeScratch c.scratch
  obtain ⟨⟨l, bytes⟩, call, -⟩ := locate_returns c.index sl m.reading.overload code sc
  simp only [Client.locate, has_spec, view, borrow, call, bind_ok, uncurry_apply_pair]
  split <;> exact ⟨_, rfl, h⟩

theorem parameter_in_returns (payload : Total read.as_ref) (idx : dhcp.Index)
    (out : Slice U8) (m : Received B) (code : U8) :
    Returns (parameter_in read idx out m code) := by
  obtain ⟨sl, view⟩ := payload m.payload
  obtain ⟨⟨l, bytes⟩, call, fits⟩ := locate_returns idx sl m.reading.overload code out
  simp only [parameter_in, DhcpEngineValues.configuration_code_spec, has_spec,
    view, call, bind_ok, uncurry_apply_pair]
  split
  swap
  · exact ⟨_, rfl⟩
  split
  swap
  · exact ⟨_, rfl⟩
  cases l with
  | Absent | NoRoom => exact ⟨_, rfl⟩
  | At pos k =>
    have small : k.val ≤ 255 := fits
    by_cases room : pos.val + k.val ≤ sl.val.length
    · obtain ⟨s, sub, val⟩ := option_bytes_inside sl pos k room
      have len : s.val.length ≤ 65507 := by
        rw [val, DhcpValues.slice_length _ _ _ room]
        omega
      simp only [sub, DhcpEngineValues.values_valid_spec_dhcp code s len, bind_ok]
      exact ⟨_, rfl⟩
    · simp [option_bytes, DhcpEngineClient.inside_eq, room, Returns]
  | Held k =>
    have size : k.val ≤ bytes.val.length ∧ k.val + 35 ≤ Usize.max := fits
    obtain ⟨s, sub, -, len⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k } bytes size.1)
    have size' : s.val.length = k.val := len
    have oklen : s.val.length + 35 ≤ Usize.max := by omega
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, sub, bind_ok,
      DhcpEngineValues.values_valid_spec code s oklen]
    exact ⟨_, rfl⟩

theorem parameter_returns (ops : Supplied read cl inst) (h : Bounds c n)
    (m : Received B) (code : U8) : ReadResult n (Client.parameter read cl inst c m code) := by
  obtain ⟨⟨sc, back⟩, borrow⟩ := ops.writeScratch c.scratch
  obtain ⟨⟨b, bytes⟩, run⟩ := parameter_in_returns ops.payload c.index sc m code
  simp only [Client.parameter, run, borrow, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl, h⟩

end DhcpReturns
