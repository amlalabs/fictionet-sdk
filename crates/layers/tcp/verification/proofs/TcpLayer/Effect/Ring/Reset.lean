import FictionetLayerTcp.Groups.ring_Ring_reset
import Library
import TcpLayer.Effect.Ring.Clear

/-! # `Ring::reset`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The ring holds nothing and is as long as its storage. -/
theorem ring_reset_eq {B : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    {r : ring.Ring B} {octets : Slice U8} (read : bR.as_ref r.storage = ok octets) :
    ring.Ring.reset bR bM r = ok { r with size := Slice.len octets, start := 0#usize, len := 0#usize } := by
  unfold ring.Ring.reset
  rw [read, bind_ok, ring_clear_eq]

/-- A run of `reset` read the storage. -/
theorem ring_reset_run {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {r r' : ring.Ring B} (run : ring.Ring.reset bR bM r = ok r') :
    ∃ octets, bR.as_ref r.storage = ok octets ∧ r' = { r with size := Slice.len octets, start := 0#usize, len := 0#usize } := by
  obtain ⟨octets, read, -⟩ := Library.bind_ok_inv run
  exact ⟨octets, read, Library.ok_inj (run.symm.trans (ring_reset_eq bR bM read))⟩

end TcpEffect
