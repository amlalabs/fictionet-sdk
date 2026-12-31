import DnsEngine.Lemmas.Lib.InRust
import DnsEngine.Top.Loaded.Calls

/-! # A slice of Rust leaves room for the counts -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace DnsLoaded

/-- No slice is so long that the counts that go past its end leave a `usize`. -/
theorem RustSlice.short {octets : Slice U8} (isSlice : RustSlice octets) : octets.length + 65600 ≤ Usize.max :=
  Library.room_after_isize isSlice

end DnsLoaded
