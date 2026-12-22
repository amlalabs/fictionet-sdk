module

public import FictionetLayerTcp.Groups.output_Conn_stamp_held
public import Library
import all FictionetLayerTcp.Groups.output_Conn_stamp_held

@[expose] public section

/-! # `Conn::stamp_held`, the one place proofs read it

`stamp_held` queries `ts_byte_room` and answers `true` when `p.text > 0` and
`p.text > room`.

`stamp_held_effect` states a run as `StampHeldRun`. This is the only file that
unfolds `output.Conn.stamp_held`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `stamp_held` answers. -/
inductive StampHeldRun (self : conn.Conn B E) (p : output.Plan) : Bool → Prop
  | mk {room : U64}
      (room_ok : output.Conn.ts_byte_room iR iM eR eM self = ok room) :
      StampHeldRun self p (decide (p.text > 0#u64) && decide (p.text > room))

/-- `StampHeldRun` is deterministic. -/
theorem StampHeldRun.det {self : conn.Conn B E} {p : output.Plan} {r1 r2 : Bool}
    (h1 : StampHeldRun iR iM eR eM self p r1)
    (h2 : StampHeldRun iR iM eR eM self p r2) : r1 = r2 := by
  match h1, h2 with
  | .mk (room_ok := hr1), .mk (room_ok := hr2) =>
    rw [hr1, Result.ok.injEq] at hr2
    subst hr2
    rfl

theorem stamp_held_to_run {self : conn.Conn B E} {p : output.Plan} {out : Bool}
    (h : output.Conn.stamp_held iR iM eR eM self p = ok out) :
    StampHeldRun iR iM eR eM self p out := by
  unfold output.Conn.stamp_held at h
  obtain ⟨room, hroom, hret⟩ := Library.bind_ok_inv h
  have hout := Library.ok_inj hret
  subst hout
  exact .mk hroom

theorem stamp_held_of_run {self : conn.Conn B E} {p : output.Plan} {out : Bool}
    (run : StampHeldRun iR iM eR eM self p out) :
    output.Conn.stamp_held iR iM eR eM self p = ok out := by
  unfold output.Conn.stamp_held
  match run with
  | .mk (room_ok := hroom) =>
    rw [hroom, bind_ok]

/-- The effect lemma of `stamp_held`, the only proof that unfolds it. -/
theorem stamp_held_effect (self : conn.Conn B E) (p : output.Plan) (out : Bool) :
    output.Conn.stamp_held iR iM eR eM self p = ok out ↔
      StampHeldRun iR iM eR eM self p out :=
  ⟨stamp_held_to_run iR iM eR eM, stamp_held_of_run iR iM eR eM⟩

/-- A held stamp carries positive payload. -/
theorem stamp_held_text_positive {self : conn.Conn B E} {p : output.Plan}
    (held : output.Conn.stamp_held iR iM eR eM self p = ok true) : 0 < p.text.val := by
  have observed : ∃ flag, StampHeldRun iR iM eR eM self p flag ∧ flag = true :=
    ⟨true, stamp_held_to_run iR iM eR eM held, rfl⟩
  obtain ⟨_, ⟨_⟩, both⟩ := observed
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  obtain ⟨positive, _⟩ := both
  exact positive

end TcpEffect
