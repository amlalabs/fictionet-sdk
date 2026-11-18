import SshRefines.Steps

/-! # The constant names the engine compares with

`names.is_userauth`, `is_connection` and `is_none` compare a slice with one
constant byte array. Each returns whether the slice's bytes are the spec's
name (`SshSpec.«name»`). `slice_eq_spec` is the comparison itself: slice
equality on `u8` is equality of the byte lists. `active_is_none_spec` and
`connection_active_spec` are the service tests built on them
(`SshSpec.activeService`, `SshSpec.connectionActive`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-- The bytes a slice holds, as the spec's byte list. -/
def sliceBytes (sl : Slice Std.U8) : Ssh.Bytes := sl.val.map u8

theorem u8_injective : Function.Injective u8 := by
  intro x y h
  have : x.bv = y.bv := by
    have := congrArg UInt8.toBitVec h
    simpa [u8] using this
  exact UScalar.eq_of_val_eq (by
    have hx : x.val = x.bv.toNat := rfl
    have hy : y.val = y.bv.toNat := rfl
    rw [hx, hy, this])

theorem u8_ne_spec (x y : Std.U8) :
    core.cmp.PartialEqU8.ne x y ⦃ b => b ↔ ¬ x = y ⦄ := by
  simp

/-- Slice equality on bytes is equality of the byte lists. -/
theorem slice_eq_spec (x y : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y =
      ok (decide (sliceBytes x = sliceBytes y)) := by
  obtain ⟨b, hb, hbv⟩ := ok_of_spec
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y u8_ne_spec)
  rw [hb]
  have same : (x = y) ↔ sliceBytes x = sliceBytes y := by
    constructor
    · rintro rfl; rfl
    · intro h
      apply Slice.ext
      exact (List.map_injective_iff.mpr u8_injective) h
  cases b <;> simp_all

/-- A constant array read whole, as the comparison uses it. -/
theorem index_full {n : Usize} (a : Array Std.U8 n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a () = ok a.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice]

theorem userauth_bytes :
    sliceBytes names.SSH_USERAUTH.to_slice = SshSpec.«name» "ssh-userauth" := by
  unfold names.SSH_USERAUTH
  decide

theorem connection_bytes :
    sliceBytes names.SSH_CONNECTION.to_slice = SshSpec.«name» "ssh-connection" := by
  unfold names.SSH_CONNECTION
  decide

theorem none_bytes : sliceBytes names.NONE.to_slice = SshSpec.«name» "none" := by
  unfold names.NONE
  decide

theorem is_userauth_spec (sl : Slice Std.U8) :
    names.is_userauth sl = ok (decide (sliceBytes sl = SshSpec.«name» "ssh-userauth")) := by
  simp only [names.is_userauth, index_full, bind_ok, slice_eq_spec, userauth_bytes]

theorem is_connection_spec (sl : Slice Std.U8) :
    names.is_connection sl = ok (decide (sliceBytes sl = SshSpec.«name» "ssh-connection")) := by
  simp only [names.is_connection, index_full, bind_ok, slice_eq_spec, connection_bytes]

theorem is_none_spec (sl : Slice Std.U8) :
    names.is_none sl = ok (decide (sliceBytes sl = SshSpec.«name» "none")) := by
  simp only [names.is_none, index_full, bind_ok, slice_eq_spec, none_bytes]

/-- The service names the state holds fit in memory: the machine bridge of
reading them as slices. -/
structure NamesFit (a : SshSpec.State) : Prop where
  service : ∀ x, a.service = some x → x.length ≤ Usize.max
  authService : a.auth.service.length ≤ Usize.max

/-- `active_is_none` is `SshSpec.activeService` being none. -/
theorem active_is_none_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi m c s.world)
    (names : NamesFit (view m c s)) :
    engine.Ssh.active_is_none bi wi ai s =
      ok (SshSpec.activeService (view m c s)).isNone := by
  unfold engine.Ssh.active_is_none SshSpec.activeService
  by_cases ha : s.auth.accepted
  · simp [ha, view, authentication]
  · cases hs : s.service with
    | none => simp [ha, hs, view, authentication]
    | some x =>
      obtain ⟨sl, hsl, hv⟩ := laws.asRef x (names.service _ (by simp [view, hs]))
      have : sliceBytes sl = m.bytes x := hv
      by_cases hu : m.bytes x = SshSpec.«name» "ssh-userauth"
      · simp [ha, hs, view, authentication, hsl, is_userauth_spec, this, hu]
      · simp [ha, hs, view, authentication, hsl, is_userauth_spec, this, hu]

theorem decide_eq_beq (x y : Ssh.Bytes) : decide (x = y) = (x == y) := by
  cases h : (x == y) <;> simp_all

/-- `connection_active` is `SshSpec.connectionActive`. -/
theorem connection_active_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi m c s.world)
    (names : NamesFit (view m c s)) :
    engine.Ssh.connection_active bi wi ai s =
      ok (SshSpec.connectionActive (view m c s)) := by
  unfold engine.Ssh.connection_active SshSpec.connectionActive SshSpec.activeService
  by_cases ha : s.auth.accepted
  · obtain ⟨sl, hsl, hv⟩ := laws.asRef s.auth.service (by simpa [view, authentication] using
      names.authService)
    have : sliceBytes sl = m.bytes s.auth.service := hv
    simp [ha, view, authentication, hsl, is_connection_spec, this]
    exact decide_eq_beq _ _
  · cases hs : s.service with
    | none => simp [ha, hs, view, authentication]
    | some x =>
      obtain ⟨sl, hsl, hv⟩ := laws.asRef x (names.service _ (by simp [view, hs]))
      have : sliceBytes sl = m.bytes x := hv
      by_cases hu : m.bytes x = SshSpec.«name» "ssh-userauth"
      · simp [ha, hs, view, authentication, hsl, is_userauth_spec, this, hu]
      · simp [ha, hs, view, authentication, hsl, is_userauth_spec, is_connection_spec, this, hu]
        exact decide_eq_beq _ _

end SshRefines
