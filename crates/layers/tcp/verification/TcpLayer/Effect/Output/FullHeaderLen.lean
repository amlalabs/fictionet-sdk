import FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
import Library
import FictionetLayerTcp.Groups.output_Conn_full_header_len
import FictionetLayerTcp.Groups.output_Conn_options
import FictionetLayerTcp.Groups.output_Conn_outgoing

/-! # `Conn::full_header_len`, the one place proofs read it

`full_header_len` builds the `outgoing` header record for `(plan, window)` and
queries `segment::header_len` for the network with zero option bytes beyond the
outgoing options and `text` payload bytes.

`full_header_len_effect` states a run as `FullHeaderLenRun`. This is the only
file that unfolds `output.Conn.full_header_len`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `full_header_len` answers. -/
inductive FullHeaderLenRun (self : conn.Conn B E) (plan : output.Plan) (window : U16)
    (text : Usize) : Option Usize → Prop
  | mk {outgoing : fictionet_proto_tcp.segment.Outgoing} {res : Option Usize}
      (outgoing_ok : output.Conn.outgoing iR iM eR eM self plan window = ok outgoing)
      (header_ok : fictionet_proto_tcp.segment.header_len
        self.incarnation.ends.network outgoing 0#usize text = ok res) :
      FullHeaderLenRun self plan window text res

/-- `FullHeaderLenRun` is deterministic. -/
theorem FullHeaderLenRun.det {self : conn.Conn B E} {plan : output.Plan} {window : U16}
    {text : Usize} {r1 r2 : Option Usize}
    (h1 : FullHeaderLenRun iR iM eR eM self plan window text r1)
    (h2 : FullHeaderLenRun iR iM eR eM self plan window text r2) : r1 = r2 := by
  match h1, h2 with
  | .mk (outgoing_ok := ho1) (header_ok := hh1),
    .mk (outgoing_ok := ho2) (header_ok := hh2) =>
    rw [ho1, Result.ok.injEq] at ho2
    subst ho2
    rw [hh1, Result.ok.injEq] at hh2
    exact hh2

theorem full_header_len_to_run {self : conn.Conn B E} {plan : output.Plan} {window : U16}
    {text : Usize} {res : Option Usize}
    (h : output.Conn.full_header_len iR iM eR eM self plan window text = ok res) :
    FullHeaderLenRun iR iM eR eM self plan window text res := by
  unfold output.Conn.full_header_len at h
  obtain ⟨outgoing, hout, hhdr⟩ := Library.bind_ok_inv h
  exact .mk hout hhdr

theorem full_header_len_of_run {self : conn.Conn B E} {plan : output.Plan} {window : U16}
    {text : Usize} {res : Option Usize}
    (run : FullHeaderLenRun iR iM eR eM self plan window text res) :
    output.Conn.full_header_len iR iM eR eM self plan window text = ok res := by
  unfold output.Conn.full_header_len
  match run with
  | .mk (outgoing_ok := hout) (header_ok := hhdr) =>
    rw [hout, bind_ok]
    exact hhdr

/-- The effect lemma of `full_header_len`, the only proof that unfolds it. -/
theorem full_header_len_effect (self : conn.Conn B E) (plan : output.Plan) (window : U16)
    (text : Usize) (res : Option Usize) :
    output.Conn.full_header_len iR iM eR eM self plan window text = ok res ↔
      FullHeaderLenRun iR iM eR eM self plan window text res :=
  ⟨full_header_len_to_run iR iM eR eM, full_header_len_of_run iR iM eR eM⟩

end TcpEffect
