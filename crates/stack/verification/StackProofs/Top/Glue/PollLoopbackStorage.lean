import StackProofs.Top.Glue.PollDeviceGrantEmit

/-! # What the growable loopback device lends -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type}

/-- Backing-storage contract matching `Loopback::transmit` (`crates/net/src/phy.rs`):
the growable backing buffer holds at least `len` octets and `transmit` returns
its exact `len`-octet prefix (`self.out.get_mut(..len)`). -/
structure LoopbackStorageSpec (driver : device.Device D) : Type where
  backing : D → Usize → Slice U8
  backingFits : ∀ dev ts len buf back,
    driver.transmit dev ts len = ok (some buf, back) →
    len ≤ (backing dev len).len
  exactSlice : ∀ dev ts len buf back
    (h : driver.transmit dev ts len = ok (some buf, back)),
    buf = grantUsedPrefix (backing dev len) len (backingFits dev ts len buf back h)

end StackGlue.Poll
