import StackProofs.Acceptance.Refused
import UdpLayer.Top.QueuesFit

/-! # Whether a UDP socket can have the buffers, as `bind_udp` asks it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackAccept

/-- The stack opens a socket on just the queues that the text says one can have. -/
theorem udpBuffersFit_iff {buffers : sockets.layout.UdpBuffers} :
    UdpBuffersFit buffers ↔ buffers.datagrams ≠ 0#usize ∧ UdpLayerTop.SizesFit ⟨buffers.datagrams, buffers.bytes⟩ := by
  constructor
  · rintro ⟨some_, entries, least, octets⟩
    exact ⟨fun zero => by simp [zero] at some_, .inr ⟨some_.ne', least⟩, entries, octets⟩
  · rintro ⟨some_, fit⟩
    have some_ : buffers.datagrams.val ≠ 0 := fun zero => some_ (UScalar.eq_of_val_eq zero)
    exact ⟨Nat.pos_of_ne_zero some_, fit.entries, (fit.size.resolve_left fun no => some_ no.1).2, fit.octets⟩

theorem udp_fits_spec (buffers : sockets.layout.UdpBuffers) :
    ∃ fits, (do let sizes ← sockets.layout.queue_sizes buffers; QueueSizes.fit sizes) = ok fits ∧
      (fits = true ↔ UdpBuffersFit buffers) := by
  obtain ⟨fits, run, whether⟩ := UdpLayerTop.sizes_fit_iff ⟨buffers.datagrams, buffers.bytes⟩
  exact ⟨fits, by simpa only [sockets.layout.queue_sizes, bind_ok] using run, whether.trans udpBuffersFit_iff.symm⟩

end StackAccept
