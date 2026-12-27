module

public import FictionetLayerTcp.Groups.output_Conn_ts_byte_room
import all FictionetLayerTcp.Groups.output_Conn_ts_byte_room

@[expose] public section

/-! # `Conn::ts_byte_room`, the one place proofs read it

`ts_byte_room` computes how many bytes may still be sent in the current
millisecond under TCP timestamps: `FAR` when timestamps are off, and otherwise
`seq.sub0 2147483647 used` where `used` is `0` once `now > ts_bytes_at` and
`ts_bytes` otherwise.

`ts_byte_room_effect` states both outcomes as `TsByteRoomRun`. This is the only
file that unfolds `output.Conn.ts_byte_room`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Bytes already counted toward the per-millisecond timestamp budget. -/
def tsByteUsed (self : conn.Conn B E) : U64 :=
  if self.now > self.incarnation.send_cold.ts_bytes_at then 0#u64
  else UScalar.cast .U64 self.incarnation.send_cold.ts_bytes

/-- What a run of `ts_byte_room` answers. -/
inductive TsByteRoomRun (self : conn.Conn B E) : U64 → Prop
  | stamps_off
      (off : self.incarnation.agreed.stamps = .Off) :
      TsByteRoomRun self seq.FAR
  | stamps_on {out : U64}
      (on : self.incarnation.agreed.stamps = .On)
      (sub_ok : seq.sub0 2147483647#u64 (tsByteUsed self) = ok out) :
      TsByteRoomRun self out

/-- `TsByteRoomRun` is deterministic. -/
theorem TsByteRoomRun.det {self : conn.Conn B E} {r1 r2 : U64}
    (h1 : TsByteRoomRun self r1) (h2 : TsByteRoomRun self r2) : r1 = r2 := by
  match h1, h2 with
  | .stamps_off (off := _), .stamps_off (off := _) => rfl
  | .stamps_off (off := ho), .stamps_on (on := hn) .. => rw [ho] at hn; cases hn
  | .stamps_on (on := hn) .., .stamps_off (off := ho) => rw [ho] at hn; cases hn
  | .stamps_on (sub_ok := hs1) .., .stamps_on (sub_ok := hs2) .. =>
    rw [hs1, Result.ok.injEq] at hs2
    exact hs2

theorem ts_byte_room_to_run {self : conn.Conn B E} {out : U64}
    (h : output.Conn.ts_byte_room iR iM eR eM self = ok out) :
    TsByteRoomRun self out := by
  unfold output.Conn.ts_byte_room at h
  cases hst : self.incarnation.agreed.stamps with
  | Off =>
    rw [hst] at h
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .stamps_off hst
  | On =>
    rw [hst] at h
    simp only [bind_ok, ↓reduceIte] at h
    by_cases hgt : self.now > self.incarnation.send_cold.ts_bytes_at
    · simp only [hgt, ↓reduceIte, bind_ok] at h
      exact .stamps_on hst (by simpa [tsByteUsed, hgt] using h)
    · simp only [hgt, ↓reduceIte, bind_ok] at h
      exact .stamps_on hst (by simpa [tsByteUsed, hgt] using h)

theorem ts_byte_room_of_run {self : conn.Conn B E} {out : U64}
    (run : TsByteRoomRun self out) :
    output.Conn.ts_byte_room iR iM eR eM self = ok out := by
  unfold output.Conn.ts_byte_room
  match run with
  | .stamps_off (off := hoff) =>
    rw [hoff]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  | .stamps_on (on := hon) (sub_ok := hsub) =>
    rw [hon]
    simp only [bind_ok, ↓reduceIte]
    by_cases hgt : self.now > self.incarnation.send_cold.ts_bytes_at
    · simp only [hgt, ↓reduceIte, bind_ok]
      simpa [tsByteUsed, hgt] using hsub
    · simp only [hgt, ↓reduceIte, bind_ok]
      simpa [tsByteUsed, hgt] using hsub

/-- The effect lemma of `ts_byte_room`, the only proof that unfolds it. -/
theorem ts_byte_room_effect (self : conn.Conn B E) (out : U64) :
    output.Conn.ts_byte_room iR iM eR eM self = ok out ↔ TsByteRoomRun self out :=
  ⟨ts_byte_room_to_run iR iM eR eM, ts_byte_room_of_run iR iM eR eM⟩

end TcpEffect
