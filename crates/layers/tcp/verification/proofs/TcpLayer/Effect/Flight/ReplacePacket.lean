import FictionetLayerTcp.Groups.flight_Flight_replace_groups
import Library
import FictionetLayerTcp.Groups.flight_Flight_repaired
import FictionetLayerTcp.Groups.flight_Flight_replace_packet

/-! # `Flight::replace_packet`, the one place proofs read it

Replaces the single group at `offset` with
`[prefix, prefix_tail, sent, pending, suffix]` via `replace_groups`.

`flight_replace_packet_effect` states a run as `ReplacePacketRun`. This is the
only file that unfolds `flight.Flight.replace_packet`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Optional prefix tail kept before `repaired.start` inside `packet`. -/
inductive ReplacePrefixTail (kept_start repaired_start : U64) : flight.PacketRun → Prop
  | some {tail : flight.PacketRun}
      (lt : repaired_start > kept_start)
      (single_ok : flight.PacketRun.single kept_start repaired_start = ok tail) :
      ReplacePrefixTail kept_start repaired_start tail
  | empty (le : ¬ repaired_start > kept_start) :
      ReplacePrefixTail kept_start repaired_start flight.PacketRun.EMPTY

/-- What a run of `Flight::replace_packet` answers. -/
inductive ReplacePacketRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (offset : Usize) (group : flight.PacketRun)
    (packet repaired : assemble.Run) (una : U64) : flight.Flight E → Prop
  | mk {kept_start pend_len : U64} {prefix_tail sent : flight.PacketRun}
      {after_ : Usize} {out : flight.Flight E}
      (kept_ok : seq.max64 packet.start una = ok kept_start)
      (prefix_tail_step : ReplacePrefixTail kept_start repaired.start prefix_tail)
      (sent_ok : flight.PacketRun.single repaired.start repaired.end = ok sent)
      (pend_ok : packet.end - repaired.end = ok pend_len)
      (after_ok : offset + 1#usize = ok after_)
      (replace_ok : flight.Flight.replace_groups eR eM self offset after_
        (Array.to_slice (Array.make 5#usize [
          { group with «end» := packet.start },
          prefix_tail,
          sent,
          ({ start := repaired.end, «end» := packet.end, packet_len := pend_len,
             sent_at := flight.RESENT } :
            flight.PacketRun),
          { group with start := packet.end }
        ])) = ok out) :
      ReplacePacketRun eR eM self offset group packet repaired una out

/-- The effect lemma of `Flight::replace_packet`, the only proof that unfolds it. -/
theorem flight_replace_packet_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (offset : Usize) (group : flight.PacketRun)
    (packet repaired : assemble.Run) (una : U64) (out : flight.Flight E) :
    flight.Flight.replace_packet eR eM self offset group packet repaired una = ok out ↔
      ReplacePacketRun eR eM self offset group packet repaired una out := by
  constructor
  · intro h
    unfold flight.Flight.replace_packet at h
    obtain ⟨kept, hkept, h⟩ := Library.bind_ok_inv h
    obtain ⟨ptail, hpt, h⟩ := Library.bind_ok_inv h
    have hptStep : ReplacePrefixTail kept repaired.start ptail := by
      by_cases hgt : repaired.start > kept
      · simp only [hgt, ↓reduceIte] at hpt
        exact .some hgt hpt
      · simp only [hgt, ↓reduceIte] at hpt
        cases Library.ok_inj hpt
        exact .empty hgt
    obtain ⟨sent, hsent, h⟩ := Library.bind_ok_inv h
    obtain ⟨plen, hplen, h⟩ := Library.bind_ok_inv h
    obtain ⟨after_, hafter, h⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h
    exact .mk hkept hptStep hsent hplen hafter h
  · intro run
    unfold flight.Flight.replace_packet
    match run with
    | .mk (kept_start := kept) (prefix_tail := ptail)
        (kept_ok := hkept) (prefix_tail_step := hpt) (sent_ok := hsent)
        (pend_ok := hplen) (after_ok := hafter) (replace_ok := hrep) =>
      have evalPt :
          (if repaired.start > kept then flight.PacketRun.single kept repaired.start
           else ok flight.PacketRun.EMPTY) = ok ptail := by
        match hpt with
        | .some (lt := hgt) (single_ok := hs) => simp only [hgt, ↓reduceIte, hs]
        | .empty (le := hle) => simp only [hle, ↓reduceIte]
      simp only [hkept, bind_ok, evalPt, hsent, hplen, hafter, lift]
      exact hrep

end TcpEffect
