import FictionetLayerTcp.Groups.output_Conn_skip_sacked
import Library

/-! # `Conn::skip_sacked`, the one place proofs read it

`skip_sacked` moves SND.NXT to the first octet from it on that the scoreboard
does not hold, at most SND.MAX (RFC 2018 section 5), and changes nothing else.

`skip_sacked_effect` states a run as `SkipSackedRun`. This is the only file
that unfolds `output.Conn.skip_sacked`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `output::Conn::skip_sacked` answers. -/
inductive SkipSackedRun (self : conn.Conn B E) : conn.Conn B E → Prop
  | mk {next holeEnd : U64}
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked self.incarnation.send.next
        self.incarnation.send.max = ok (next, holeEnd)) :
      SkipSackedRun self { self with incarnation.send.next := next }

/-- The effect lemma of `Conn::skip_sacked`, the only proof that unfolds it. -/
theorem skip_sacked_effect (self out : conn.Conn B E) :
    output.Conn.skip_sacked iR iM eR eM self = ok out ↔ SkipSackedRun eR eM self out := by
  unfold output.Conn.skip_sacked
  constructor
  · intro h
    obtain ⟨next, holeEnd, hole_ok, h⟩ := Library.bind_pair_ok_inv h
    cases Library.ok_inj h
    exact .mk hole_ok
  · rintro ⟨hole_ok⟩
    simp only [hole_ok, bind_ok, uncurry_apply_pair]

end TcpEffect
