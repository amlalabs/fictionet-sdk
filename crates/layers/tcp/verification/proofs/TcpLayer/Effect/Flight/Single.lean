import FictionetLayerTcp.Groups.flight_PacketRun_single
import Library

/-! # `PacketRun::single`, the one place proofs read it

Builds a single-packet group for `start..end`, or `PacketRun::EMPTY` when
`end - start ≤ SMALLEST_MSS`.

`packet_run_single_effect` states a run as `PacketRunSingleRun`. This is the
only file that unfolds `flight.PacketRun.single`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `PacketRun::single` answers. -/
inductive PacketRunSingleRun (start «end» : U64) : flight.PacketRun → Prop
  /-- Length fits within `SMALLEST_MSS`: returns `PacketRun.EMPTY`. -/
  | small {packet_len min_mss : U64}
      (sub_ok : «end» - start = ok packet_len)
      (min_ok : flight.SMALLEST_MSS = ok min_mss)
      (le : packet_len ≤ min_mss) :
      PacketRunSingleRun start «end» flight.PacketRun.EMPTY
  /-- Length exceeds `SMALLEST_MSS`: returns a single-packet group. -/
  | kept {packet_len min_mss : U64}
      (sub_ok : «end» - start = ok packet_len)
      (min_ok : flight.SMALLEST_MSS = ok min_mss)
      (gt : ¬ packet_len ≤ min_mss) :
      PacketRunSingleRun start «end» { start, «end», packet_len, sent_at := flight.RESENT }

/-- The effect lemma of `PacketRun::single`, the only proof that unfolds it. -/
theorem packet_run_single_effect (start «end» : U64) (out : flight.PacketRun) :
    flight.PacketRun.single start «end» = ok out ↔ PacketRunSingleRun start «end» out := by
  constructor
  · intro h
    unfold flight.PacketRun.single at h
    obtain ⟨plen, hsub, h⟩ := Library.bind_ok_inv h
    obtain ⟨mm, hmin, h⟩ := Library.bind_ok_inv h
    by_cases hle : plen ≤ mm
    · simp only [hle, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .small hsub hmin hle
    · simp only [hle, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .kept hsub hmin hle
  · intro run
    unfold flight.PacketRun.single
    match run with
    | .small (sub_ok := hsub) (min_ok := hmin) (le := hle) =>
      rw [hsub, bind_ok, hmin, bind_ok]
      simp only [hle, ↓reduceIte]
    | .kept (sub_ok := hsub) (min_ok := hmin) (gt := hgt) =>
      rw [hsub, bind_ok, hmin, bind_ok]
      simp only [hgt, ↓reduceIte]

end TcpEffect
