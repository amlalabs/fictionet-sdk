import FictionetLayerTcp.Groups.output_Conn_begin_syn
import Library

/-! # `Conn::begin_syn`, the one place proofs read it

`begin_syn` builds the `outgoing` header for `(built.plan, built.window)` and
calls `segment::begin` with an empty option slice, `header`, and `text`.

`begin_syn_effect` states a run as `BeginSynRun`. This is the only file that
unfolds `output.Conn.begin_syn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `begin_syn` answers. -/
inductive BeginSynRun (self : conn.Conn B E) (built : output.Built)
    (header : Slice U8) (text : Usize) :
    Option fictionet_codec.checksum.Internet × Slice U8 → Prop
  | mk {outgoing : fictionet_proto_tcp.segment.Outgoing}
      {res : Option fictionet_codec.checksum.Internet × Slice U8}
      (outgoing_ok : output.Conn.outgoing iR iM eR eM self built.plan built.window = ok outgoing)
      (begin_ok : fictionet_proto_tcp.segment.begin self.incarnation.ends.network outgoing
        (Std.Array.to_slice (Std.Array.empty U8)) header text = ok res) :
      BeginSynRun self built header text res

/-- `BeginSynRun` is deterministic. -/
theorem BeginSynRun.det {self : conn.Conn B E} {built : output.Built}
    {header : Slice U8} {text : Usize}
    {r1 r2 : Option fictionet_codec.checksum.Internet × Slice U8}
    (h1 : BeginSynRun iR iM eR eM self built header text r1)
    (h2 : BeginSynRun iR iM eR eM self built header text r2) : r1 = r2 := by
  match h1, h2 with
  | .mk (outgoing_ok := ho1) (begin_ok := hb1),
    .mk (outgoing_ok := ho2) (begin_ok := hb2) =>
    rw [ho1, Result.ok.injEq] at ho2
    subst ho2
    rw [hb1, Result.ok.injEq] at hb2
    exact hb2

theorem begin_syn_to_run {self : conn.Conn B E} {built : output.Built}
    {header : Slice U8} {text : Usize}
    {res : Option fictionet_codec.checksum.Internet × Slice U8}
    (h : output.Conn.begin_syn iR iM eR eM self built header text = ok res) :
    BeginSynRun iR iM eR eM self built header text res := by
  unfold output.Conn.begin_syn at h
  obtain ⟨outgoing, hout, h1⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok] at h1
  exact .mk hout h1

theorem begin_syn_of_run {self : conn.Conn B E} {built : output.Built}
    {header : Slice U8} {text : Usize}
    {res : Option fictionet_codec.checksum.Internet × Slice U8}
    (run : BeginSynRun iR iM eR eM self built header text res) :
    output.Conn.begin_syn iR iM eR eM self built header text = ok res := by
  unfold output.Conn.begin_syn
  match run with
  | .mk (outgoing_ok := hout) (begin_ok := hbeg) =>
    rw [hout, bind_ok]
    simp only [lift, bind_ok]
    exact hbeg

/-- The effect lemma of `begin_syn`, the only proof that unfolds it. -/
theorem begin_syn_effect (self : conn.Conn B E) (built : output.Built)
    (header : Slice U8) (text : Usize)
    (res : Option fictionet_codec.checksum.Internet × Slice U8) :
    output.Conn.begin_syn iR iM eR eM self built header text = ok res ↔
      BeginSynRun iR iM eR eM self built header text res :=
  ⟨begin_syn_to_run iR iM eR eM, begin_syn_of_run iR iM eR eM⟩

end TcpEffect
