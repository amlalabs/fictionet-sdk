module

public import QuicPacketSize
import Table

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicPacketSize

namespace QuicPacketSize.Witness

private theorem exactPayload (id offset length : U64) (numberBytes expected : Usize)
    (validNumber : numberBytes.val ≤ 4)
    (size : max (frameBytes id.val offset.val length.val) (4 - numberBytes.val) = expected.val) :
    stream_payload_bytes id offset length numberBytes = ok expected := by
  obtain ⟨n, ran, value⟩ := TableProofs.ok_of_spec
    (stream_payload_bytes_spec id offset length numberBytes validNumber (by scalar_tac))
  rw [ran, UScalar.eq_of_val_eq (value.trans size)]

/-- The translated STREAM header and charge calculations exercised by the
protected test. A 64-byte write at offset zero omits OFF and occupies 68
plaintext bytes. A separate FIN at offset 64 includes OFF, takes two
bytes for the offset, and occupies five plaintext bytes. -/
public theorem stream_header_boundary_run :
    stream_frame_type 0#u64 false = ok 10#u8 ∧
    stream_payload_bytes 0#u64 0#u64 64#u64 1#usize = ok 68#usize ∧
    stream_frame_type 64#u64 true = ok 15#u8 ∧
    stream_payload_bytes 0#u64 64#u64 0#u64 1#usize = ok 5#usize := by
  exact ⟨by simpa using stream_frame_type_spec 0#u64 false,
    exactPayload _ _ _ _ _ (by decide) (by decide),
    by simpa using stream_frame_type_spec 64#u64 true,
    exactPayload _ _ _ _ _ (by decide) (by decide)⟩

end QuicPacketSize.Witness

#print axioms QuicPacketSize.Witness.stream_header_boundary_run
