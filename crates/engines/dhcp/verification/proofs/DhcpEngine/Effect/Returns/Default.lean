import FictionetEngineDhcp.Groups.builder_ClientShared0SliceU8OwnedBorrowedBlockOptionOfferSharedSliceU8BorrowedBlockOptionOutputSharedSliceU8BorrowedBlockU8BorrowedBlockSpan_3e065a07f3e9bb7d
import FictionetEngineDhcp.Groups.Received_impl_payload
import FictionetEngineDhcp.Groups.Received_impl_reading
import DhcpEngine.PublicReturns

/-! # Default client settings and read access to a received packet -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

theorem client_builder_returns (hardware : Hardware) (limits : builder.Limits) :
    Returns
      (builder.ClientShared0SliceU8OwnedBorrowedBlockOptionOfferSharedSliceU8BorrowedBlockOptionOutputSharedSliceU8BorrowedBlockU8BorrowedBlockSpanBorrowedBlockU8Borrowed.builder
        hardware limits) := by
  simp only [builder.ClientShared0SliceU8OwnedBorrowedBlockOptionOfferSharedSliceU8BorrowedBlockOptionOutputSharedSliceU8BorrowedBlockU8BorrowedBlockSpanBorrowedBlockU8Borrowed.builder,
    lift, bind_ok, core.time.Duration.ZERO, fictionet_block.allocator.DEFAULT_ALLOCATOR]
  exact ⟨_, rfl⟩

theorem received_queries {B : Type} (m : Received B) :
    Returns (Received.impl.payload m) ∧ Returns (Received.impl.reading m) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

end DhcpReturns
