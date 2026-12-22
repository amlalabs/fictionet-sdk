import FictionetLayerTcp.Groups.flight_PacketRun_packet
import Library
import FictionetLayerTcp.Groups.flight_PacketRun_pack

/-! # `PacketRun::pack`, the one place proofs read it

Packs a uniform packet group into one `assemble.Run` slot by storing `start`
and `((end - start) << 32) | packet_len`, trimming the acknowledged prefix
when `end - start > u32::MAX`.

`packet_run_pack_effect` states a run as `PacketRunPackRun`. This is the only
file that unfolds `flight.PacketRun.pack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `PacketRun::pack` answers. -/
inductive PacketRunPackRun (self : flight.PacketRun) (una : U64) : assemble.Run → Prop
  /-- Group span fits in 32 bits: keeps `self.start`. -/
  | direct {span width shifted : U64}
      (span_ok : self.end - self.start = ok span)
      (le_max : ¬ span > UScalar.cast .U64 core.num.U32.MAX)
      (width_ok : self.end - self.start = ok width)
      (shift_ok : width <<< 32#i32 = ok shifted) :
      PacketRunPackRun self una { start := self.start, «end» := shifted ||| self.packet_len }
  /-- Group span exceeds 32 bits: trims to the packet at `min(una, end - 1)`. -/
  | trimmed {span end1 pos width shifted : U64} {pkt : assemble.Run}
      (span_ok : self.end - self.start = ok span)
      (gt_max : span > UScalar.cast .U64 core.num.U32.MAX)
      (end1_ok : self.end - 1#u64 = ok end1)
      (min_ok : seq.min64 una end1 = ok pos)
      (pkt_ok : flight.PacketRun.packet self pos = ok pkt)
      (width_ok : self.end - pkt.start = ok width)
      (shift_ok : width <<< 32#i32 = ok shifted) :
      PacketRunPackRun self una { start := pkt.start, «end» := shifted ||| self.packet_len }

/-- The effect lemma of `PacketRun::pack`, the only proof that unfolds it. -/
theorem packet_run_pack_effect (self : flight.PacketRun) (una : U64) (out : assemble.Run) :
    flight.PacketRun.pack self una = ok out ↔ PacketRunPackRun self una out := by
  constructor
  · intro h
    unfold flight.PacketRun.pack at h
    obtain ⟨span, hspan, h⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h
    by_cases hgt : span > UScalar.cast .U64 core.num.U32.MAX
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨start, hstart, h⟩ := Library.bind_ok_inv h
      obtain ⟨end1, hend1, hstart⟩ := Library.bind_ok_inv hstart
      obtain ⟨pos, hmin, hstart⟩ := Library.bind_ok_inv hstart
      obtain ⟨pkt, hpkt, hstart⟩ := Library.bind_ok_inv hstart
      cases Library.ok_inj hstart
      obtain ⟨width, hwidth, h⟩ := Library.bind_ok_inv h
      obtain ⟨shifted, hshift, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .trimmed hspan hgt hend1 hmin hpkt hwidth hshift
    · simp only [hgt, ↓reduceIte, bind_ok] at h
      obtain ⟨width, hwidth, h⟩ := Library.bind_ok_inv h
      obtain ⟨shifted, hshift, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .direct hspan hgt hwidth hshift
  · intro run
    unfold flight.PacketRun.pack
    match run with
    | .direct (span_ok := hspan) (le_max := hle) (width_ok := hwidth) (shift_ok := hshift) =>
      rw [hspan, bind_ok]
      simp only [lift, bind_ok, hle, ↓reduceIte, hwidth, hshift]
    | .trimmed (span_ok := hspan) (gt_max := hgt) (end1_ok := hend1) (min_ok := hmin)
        (pkt_ok := hpkt) (width_ok := hwidth) (shift_ok := hshift) =>
      rw [hspan, bind_ok]
      simp only [lift, bind_ok, hgt, ↓reduceIte, hend1, hmin, hpkt, hwidth, hshift]

end TcpEffect
