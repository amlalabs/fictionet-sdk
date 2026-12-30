import DnsEngine.Record.Resolver.Memory
import DnsEngine.Record.Responder.Owned

/-! # The memories a program gives a resolver are lawful

`MemoryLawful` is a premise of the theorems on calls. The memory of `Builder::build` meets
it, and so do arrays and slices of the program's own. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsBuild (sliceRef sliceMut)
open DnsResponderArena (Lawful slice_lawful block_lawful)

set_option autoImplicit false

namespace DnsResolver

/-- The resolver memory whose every table is a slice. -/
def sliceMemory : resolver.Memory Unit (Slice lookup.LookupRow) (Slice lookup.ServerRow)
    (Slice lookup.Attempt) (Slice connections.ConnectionRow) (Slice round_trips.RoundTrip)
    (Slice fictionet_core.addresses.Address) (Slice U16) :=
  ⟨sliceRef, sliceMut, sliceRef, sliceMut, sliceRef, sliceMut, sliceRef, sliceMut, sliceRef,
    sliceMut, sliceRef, sliceMut, sliceRef, sliceMut⟩

theorem sliceMemory_lawful : MemoryLawful sliceMemory :=
  ⟨slice_lawful, slice_lawful, slice_lawful, slice_lawful, slice_lawful, slice_lawful,
    slice_lawful⟩

theorem array_lawful (T : Type) (n : Usize) :
    Lawful (Array.Insts.CoreConvertAsRefSlice T n) (Array.Insts.CoreConvertAsMutSlice T n) := by
  intro x
  refine ⟨_, _, { as_mut := rfl, as_ref := rfl, write_back := fun s same => ?_ }⟩
  have full : s.length = n := by simpa using same
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref, full, ↓reduceDIte]
  exact congrArg ok (by simp)

/-- The resolver memory whose every table is an array, of these lengths. -/
def arrayMemory (l s a c t h p : Usize) : resolver.Memory Unit (Array lookup.LookupRow l)
    (Array lookup.ServerRow s) (Array lookup.Attempt a) (Array connections.ConnectionRow c)
    (Array round_trips.RoundTrip t) (Array fictionet_core.addresses.Address h) (Array U16 p) :=
  ⟨Array.Insts.CoreConvertAsRefSlice _ l, Array.Insts.CoreConvertAsMutSlice _ l,
    Array.Insts.CoreConvertAsRefSlice _ s, Array.Insts.CoreConvertAsMutSlice _ s,
    Array.Insts.CoreConvertAsRefSlice _ a, Array.Insts.CoreConvertAsMutSlice _ a,
    Array.Insts.CoreConvertAsRefSlice _ c, Array.Insts.CoreConvertAsMutSlice _ c,
    Array.Insts.CoreConvertAsRefSlice _ t, Array.Insts.CoreConvertAsMutSlice _ t,
    Array.Insts.CoreConvertAsRefSlice _ h, Array.Insts.CoreConvertAsMutSlice _ h,
    Array.Insts.CoreConvertAsRefSlice _ p, Array.Insts.CoreConvertAsMutSlice _ p⟩

theorem arrayMemory_lawful (l s a c t h p : Usize) :
    MemoryLawful (arrayMemory l s a c t h p) :=
  ⟨array_lawful _ l, array_lawful _ s, array_lawful _ a, array_lawful _ c, array_lawful _ t,
    array_lawful _ h, array_lawful _ p⟩

theorem owned_lawful (A : Type) : MemoryLawful
    (owned.Owned.Insts.Fictionet_engine_dnsResolverMemoryBlockLookupRowABlockServerRowABlockAttemptABlockConnectionRowABlockRoundTripABlockAddressABlockU16A A) :=
  ⟨block_lawful _ A, block_lawful _ A, block_lawful _ A, block_lawful _ A, block_lawful _ A,
    block_lawful _ A, block_lawful _ A⟩

end DnsResolver
