import TcpEngineRefines.Rel
import ReceiveBufferProofs

/-! # The clip at the engine's input points

The engine calls `Payload::normalize_bounds` on the payload of every
arrival from IP and of a `.request`'s SYN, and `Octets::normalize_bounds`
on a `.write`'s data, before it reads them (`command_core`, `below_core`).
Core's `OctetsProofs.normalize_bounds_spec` says a value keeps its octets
and backing buffer and comes out formed. So the clipped item means what the
item meant, and the payload's `len` is the count of its octets:
`PayloadExact`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type}

theorem octets_contents (view : B → Slice U8) (o : byte_stream.octets.Octets B) :
    octets view o = (OctetsProofs.contents view o).map octet := by
  cases o <;> rfl

/-- `Formed` here is core's `OctetsProofs.Formed`. -/
theorem formed_iff (view : B → Slice U8) (o : byte_stream.octets.Octets B) :
    Formed view o ↔ OctetsProofs.Formed view o := by
  cases o <;> rfl

/-- `Octets::normalize_bounds` on an input: the same octets and backing
buffer, formed, and `len` the count of the octets. -/
theorem octets_normalize_spec (W : World B S) (o : byte_stream.octets.Octets B) :
    ∃ o', byte_stream.octets.Octets.normalize_bounds W.asRef o = ok o' ∧
      octets W.view o' = octets W.view o ∧
      OctetsProofs.backing W.view o' = OctetsProofs.backing W.view o ∧
      Formed W.view o' ∧ (OctetsProofs.length o').val = (octets W.view o').length := by
  obtain ⟨o', h, hc, hb, hf, hl, -⟩ := OctetsProofs.normalize_bounds_spec W.asRef W.view W.viewed o
  refine ⟨o', h, ?_, hb, (formed_iff _ _).mpr hf, ?_⟩
  · rw [octets_contents, octets_contents, hc]
  · rw [octets_contents, List.length_map, hl]

/-- A formed value comes out of the clip as it went in. -/
theorem octets_normalize_formed (W : World B S) (o : byte_stream.octets.Octets B)
    (h : Formed W.view o) : byte_stream.octets.Octets.normalize_bounds W.asRef o = ok o := by
  obtain ⟨o', ho, -, -, -, -, same⟩ := OctetsProofs.normalize_bounds_spec W.asRef W.view W.viewed o
  rw [ho, same ((formed_iff _ _).mp h)]

/-- `Payload::normalize_bounds` on an input: the same octets, the range
formed, and the payload's `len` the count of its octets. -/
theorem payload_normalize_spec (W : World B S) (p : types.Payload B) :
    ∃ p', types.Payload.normalize_bounds W.asRef p = ok p' ∧
      payload W.view p' = payload W.view p ∧
      Formed W.view (payloadOctets p') ∧
      (OctetsProofs.length (payloadOctets p')).val = (payload W.view p').length := by
  obtain ⟨range⟩ := p
  cases range with
  | none =>
    refine ⟨{ range := none }, rfl, rfl, ?_, ?_⟩
    · simp [payloadOctets, Formed, emptyShort]
    · simp [payloadOctets, payload, octets, OctetsProofs.length, emptyShort]
  | some r =>
    obtain ⟨o', h, ho, -, hf, hl⟩ := octets_normalize_spec W (.Range r)
    simp only [byte_stream.octets.Octets.normalize_bounds] at h
    obtain ⟨r', hr, h'⟩ := ReceiveBufferProofs.bind_ok_inv h
    rw [ok.injEq] at h'
    subst h'
    exact ⟨{ range := some r' }, by simp [types.Payload.normalize_bounds, hr], ho, hf, hl⟩

/-- The clipped payload is `PayloadExact` and shows the same octets. -/
theorem payload_normalize_exact (W : World B S) (p : types.Payload B) :
    ∃ p', types.Payload.normalize_bounds W.asRef p = ok p' ∧
      payload W.view p' = payload W.view p ∧ PayloadExact W.view p' := by
  obtain ⟨p', hp, he, -, h1⟩ := payload_normalize_spec W p
  exact ⟨p', hp, he, h1⟩

#print axioms payload_normalize_spec
#print axioms payload_normalize_exact

end TcpEngineRefines
