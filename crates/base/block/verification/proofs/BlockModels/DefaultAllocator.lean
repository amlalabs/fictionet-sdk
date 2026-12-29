module
public import Aeneas

/-! # The global allocator, as the default of a builder

Written by hand: Aeneas writes the one value of `Global` as `()`, which is not of the type its own library has for
it. The generated files read this definition in its place (`MODELED` in `tools/xtask/src/main.rs`). -/

public section
open Aeneas.Std Result

namespace fictionet_block

/-- `allocator::DEFAULT_ALLOCATOR`. -/
def allocator.DEFAULT_ALLOCATOR : Result alloc.alloc.Global := ok .mk

end fictionet_block
