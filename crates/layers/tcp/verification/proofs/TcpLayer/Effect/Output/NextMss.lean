import FictionetLayerTcp.Groups.output_Conn_next_mss
import Library
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::next_mss`, the one place proofs read it

`next_mss` is the size of one segment from SND.NXT: `data_mss_cold`, cut where
the next run of the scoreboard begins below SND.MAX (RFC 2018 section 5).

`next_mss_effect` states a run as `NextMssRun`. This is the only file that
unfolds `output.Conn.next_mss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `output::Conn::next_mss` answers. -/
inductive NextMssRun (self : conn.Conn B E) : U64 → Prop
  /-- No run of the scoreboard begins between SND.NXT and SND.MAX. -/
  | whole {mss start holeEnd : U64}
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked self.incarnation.send.next
        self.incarnation.send.max = ok (start, holeEnd))
      (no_run : ¬ holeEnd < self.incarnation.send.max) :
      NextMssRun self mss
  /-- A run begins at `holeEnd`: the segment ends there at the latest. -/
  | cut {mss start holeEnd room : U64}
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked self.incarnation.send.next
        self.incarnation.send.max = ok (start, holeEnd))
      (run_ahead : holeEnd < self.incarnation.send.max)
      (room_ok : seq.sub0 holeEnd self.incarnation.send.next = ok room) :
      NextMssRun self (lesser mss room)

/-- The effect lemma of `Conn::next_mss`, the only proof that unfolds it. -/
theorem next_mss_effect (self : conn.Conn B E) (out : U64) :
    output.Conn.next_mss iR iM eR eM self = ok out ↔ NextMssRun iR iM eR eM self out := by
  unfold output.Conn.next_mss
  constructor
  · intro h
    obtain ⟨mss, mss_ok, h⟩ := Library.bind_ok_inv h
    obtain ⟨start, holeEnd, hole_ok, h⟩ := Library.bind_pair_ok_inv h
    split at h
    · obtain ⟨room, room_ok, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj ((min64_eq _ _).symm.trans h)
      exact .cut mss_ok hole_ok ‹_› room_ok
    · cases Library.ok_inj h
      exact .whole mss_ok hole_ok ‹_›
  · intro run
    cases run with
    | whole mss_ok hole_ok no_run => simp only [mss_ok, hole_ok, bind_ok, uncurry_apply_pair, ite_eq_right no_run]
    | cut mss_ok hole_ok run_ahead room_ok =>
      simp only [mss_ok, hole_ok, bind_ok, uncurry_apply_pair, ite_eq_left run_ahead, room_ok, min64_eq]

end TcpEffect
