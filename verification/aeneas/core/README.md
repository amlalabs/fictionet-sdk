The allocator keeps accounts, holdings and slabs. It stores no pending
allocation requests and reserves no buffers for machines that wait.

`Refused::Wait` means to ask again when stepped. A machine reports that
state through `Next::wait`; its parent retries children reporting it.
The first subsequent request that fits gets the memory.

A boolean in `Mem` records memory being freed by returning a holding,
releasing a plain charge, closing an account, shrinking storage or moving
a holding to another account. `next_ready` consumes that signal. The
driver consumes it each round and sends `Input::Retry` when its root
reports waiting.

The checked-in allocator extraction was deleted because it described
pending requests and buffers reserved for them. No allocator preservation
theorem was proved by that extraction; its Lean elaboration had failed.
A fresh extraction and proofs of the actual allocator transitions remain
necessary. The retained Over extraction and its Lake target do not prove
the allocator.
