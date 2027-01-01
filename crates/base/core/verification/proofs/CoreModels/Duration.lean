module
public import Aeneas

/-! # `core::time::Duration`

Written by hand: Aeneas has no form for its count of nanoseconds, a `u32` below 1,000,000,000. The generated files
read these definitions in its place (`MODELED` in `tools/xtask/src/main.rs`). They say what `core/src/time.rs` does. -/

public section
open Aeneas.Std Result

namespace core.time

/-- `Duration`: whole seconds, and the nanoseconds of the last part of one. -/
structure Duration where
  secs : U64
  nanos : U32
  bounded : nanos.val < 1000000000

/-- `Duration::ZERO`. -/
@[expose] def Duration.ZERO : Result Duration := ok ⟨0#u64, 0#u32, by decide⟩

/-- `Duration::as_secs`. -/
@[expose] def Duration.as_secs (span : Duration) : Result U64 := ok span.secs

/-- `Duration::subsec_nanos`. -/
@[expose] def Duration.subsec_nanos (span : Duration) : Result U32 := ok span.nanos

/-- `Duration::from_micros`. -/
@[expose] def Duration.from_micros (micros : U64) : Result Duration :=
  ok ⟨UScalar.ofNat (micros.val / 1000000) (by scalar_tac),
    UScalar.ofNat (micros.val % 1000000 * 1000) (by scalar_tac), by simp; omega⟩

/-- `Duration::from_millis`. -/
@[expose] def Duration.from_millis (millis : U64) : Result Duration :=
  ok ⟨UScalar.ofNat (millis.val / 1000) (by scalar_tac),
    UScalar.ofNat (millis.val % 1000 * 1000000) (by scalar_tac), by simp; omega⟩

/-- `==` of two spans: both counts are equal. -/
@[expose] def Duration.Insts.CoreCmpPartialEqDuration.eq (a b : Duration) : Result Bool :=
  ok (a.secs = b.secs ∧ a.nanos = b.nanos)

end core.time
