# Layer runtime: what was modeled, proved and found

On November 13, 2026 the TLA+ models of the two runners,
`StreamRunner.tla` and `DatagramRunner.tla` with their configurations,
were deleted, and explorations of the real runners took their place (the
two sections on the runners below). The dated records further down name
those models and their configurations as they were when each run was made.

This pass covers the code of branch `comp/b3-ports`: `layer::Framed`
(`src/stdlib/layer/framed.rs`), the runners `services::stack::stream` and
`services::stack::datagrams` (then `src/stdlib/services/stack.rs`) behind
`Host::tcp_stack` and `Host::udp_stack`, the Nuclear PLC stack
(`demos/nuclear/world/src/plc.rs`) and the Search NTP datagram layer
(`demos/search/world/src/ntp.rs`). How to run everything is in the
[README](README.md).

The pass was then merged into `comp/foundation` (commit `9e5ac4aa1`),
where the single-file runner had been split into `stack/live.rs` (the
stream runner, `Live`), `stack/open.rs` (`Opened`, the same runner for a
stack with a byte stream above it), `stack/job.rs` (the stack's work)
and `stack/mod.rs` (`stream`, `datagrams`). The split had lost the fixes
of Bugs 2 and 3, and the stream runner also no longer restarted its idle
clock on a read; they were ported to the new code, not copied from the
old (commits `33fd898e0` and `6aa68ae5f`), and both models were updated
to the new loops and rerun at code revision `6aa68ae5f`. The runner
tables below now record a subsequent rerun with explicit whole-layer
completion and bounded datagram input retention in `090aba987`. The historical
reproductions remain below. The buffer fix merged as it was.

Six bugs were found, each confirmed by a test that failed on the code
before its fix:

1. `Framed` charged its decoder buffer less than the buffer grows to.
2. `stream` ended idle input at once after a time it was not reading.
3. `datagrams` dropped what a stack still had to send when its socket
   closed, if the stack needed more than 64 rounds to send it.
4. `Jobs::poll` polled work whose region failed for ever (found later,
   below).
5. A cancel that landed while the stack ran lost to how it ended (found
   later, below).
6. `datagrams` returned on a closed socket while the stack waited for
   memory to send what it still had (found by the datagram exploration,
   below).

## Bug 1: `Framed` charged half its buffer

`Framed::charge` charged `max(limit, allocated) + held` before each push,
on the comment "the buffer never grows past its limit". The codec's
`Buffer` keeps a consumed prefix until it is at least as long as the
unread suffix, so its storage grows to twice its limit (proved in
`verification/codec/kani/buffer.rs`). And `Stream::push` raises the limit
to the decoder's capacity before it pushes, after `Framed` read the old
limit. In both cases the connection held bytes the budget was not charged
for, until its next read, and the limit could be passed.

It was found while writing the charge property for Kani, by reading
`Buffer`'s growth rule against `Framed::charge`; the first Kani harness for
it ran out of memory, so the tests below confirmed it, and the Kani charge
harnesses (which fail on the old code, see the mutations) came after.

Reproduction, in `src/stdlib/layer/framed.rs`:

- `the_budget_covers_everything_the_buffer_grows_to`: a 12-byte Modbus
  frame and the first 248 bytes of a 260-byte one fill the 260-byte limit;
  the small frame is answered; the last 12 bytes make the buffer grow.
  Before the fix: "the budget is charged 260 for a buffer of 520".
- `the_budget_covers_a_capacity_the_decoder_raised`: a decoder that widens
  from 4 to 16 bytes after its first item. Before the fix: "the budget is
  charged 4 for a buffer of 16".

Fix (commit `b006ab039`): charge twice the larger of the buffer's limit and
the decoder's capacity, or what is allocated if that is more, plus the
decoder's held state.

## Bug 2: the stream runner's idle clock ran while it did not read

`StreamLimits::idle` promises to end the input of a connection "that sends
nothing for this long while the runner waits for it with nothing to
write". The runner restarted `idle_from` only on bytes read or written.
While the stack refused input (it held input `Blocked`), or the runner held
output, or a shutdown was pending, the runner did not read, yet the clock
kept counting from the last read. Once the runner waited again the idle
limit could fire at once, with the peer given no time. This is the bug
`serve` had and fixed (`verification/lifecycle/VERIFICATION.md`, Bug 1).

TLC found it as a violation of `IdleNeedsQuiet` in
`StreamRunner_without_restartidleonwait.cfg` (the code as it was). The
shortest trace, 12 states: the stack ends its direction early; the
shutdown pends for two ticks while the runner holds the End; the shutdown
completes with no byte written; the next check finds the runner waiting
with `idle_from` still at zero, and ends the input at once.

Reproduction: `the_idle_clock_restarts_when_the_stack_takes_input_again`
in `src/stdlib/services/stack/tests.rs`, over the simulated TCP stack. A
stack takes its first byte, then refuses input for 1 s on its own timer;
the client's second byte waits with the runner; the idle limit is 300 ms.
Before the fix the stack heard `Ended` "0ns after the stack took input
again".

Fix (commit `1a183c83e`): the runner notes whether it waited at its last
check, and restarts `idle_from` when waiting resumes.

On the merged foundation. `Live::step` restarted `idle_from` at every
settled check where it was not waiting, but not on a read, and not when a
sleep for the stack's own timer woke it: progress goes straight to the
next round, so a check that saw the runner blocked could be the last one
before a long pause. The test above failed there ("input ended 0ns after
the stack took input again"), and so did a new one,
`the_idle_clock_restarts_when_the_client_speaks`: a client that writes a
byte, waits 250 ms and writes another, to a stack that writes nothing back,
under a 300 ms limit, had its input ended "300ms after the first bytes".
The port (commit `6aa68ae5f`) restarts the clock on bytes read
(now `live.rs:216`) and written (`live.rs:329`), and when waiting begins
(`was_waiting`, `live.rs:355-358`); both tests pass.

## Bug 3: a closed socket lost the stack's last datagrams

`datagrams` promises that when the socket closes "the stack hears
`DatagramEvent::Ended` and sends what it still has". The loop returned on
`socket_closed && input.is_none()` before looking at whether `settle` had
settled; `settle` gives up after `FAIR` (64) rounds that each moved
something, so a stack that sends its last datagrams one per step lost all
but the first 64 rounds' worth.

TLC found it as a violation of `CloseFlushes` in
`DatagramRunner_without_settlebeforeclose.cfg` (the code as it was), with
`Fair = 2` and a backlog of 3: Ended, two rounds that each send one, the
runner returns with one queued and one owed.

Reproduction: `a_closed_socket_gets_everything_the_stack_still_has` in
`src/stdlib/services/stack/tests.rs`: a stack that owes 200 goodbyes when
its socket closes, through one slot. Before the fix 63 were sent.

Fix (commit `1a183c83e`): return on a closed socket only once settled.

On the merged foundation, `run_datagrams` returned on
`socket_closed && input.is_none() && jobs.is_empty()` after its `FAIR`
rounds, settled or not, and the test failed again (64 sent, not 200).
The port (commit `33fd898e0`) adds `settled` to that condition
(now `stack/mod.rs:408`); the test passes.

## The stream runner, explored: `explore/src/stream.rs`

The stream runner was modeled in TLA+ (`StreamRunner.tla`) until November
13, 2026. The model is gone; this exploration checks its properties on the
real code. `cargo xtask explore stream` runs it.

A lab runs `stack::stream` in a region of its own over a connection the
explorer drives, with an echo stack on top. Whenever every task waits, the
explorer tries each thing that may happen next:

| The world | Choices |
| --- | --- |
| The peer | send one byte or both, end its direction, read one or two of the bytes waiting to be written, reset the connection |
| The stack | end its direction early, reset the connection, refuse input until a 3 ms timer of its own fires, ask for more than the budget's whole limit, start a child that waits for memory on a view of its own |
| The budget | other connections fill it, before the runner's first turn or later, and give it back |
| The run | its region is cancelled |
| Time | a millisecond passes, or nothing happens until the next deadline |

The connection refuses (a read or a write is `Pending`), splits (a read
returns what has arrived, a write takes what the peer has read), closes (a
read returns the end) and resets (every call fails, `poll_gone` is ready).
The stack has the shape of `Chain<Framed, PlcServer>`: it takes one byte
at a time and pays for it, writes it back when it runs, writes before it
resets or ends, and ends its direction once it heard the end of its input,
after its child has the memory it waits for.

Each property of the model is a check on every state:

| Model property | Rust check |
| --- | --- |
| `ReadOnlyWhenTaken` | a read that brings bytes or the end comes only while every byte read before is taken or refused by the stack, and its input is not over |
| `InputKept` | the stack takes the bytes in the order they were read, each once; when every task waits, the runner holds bytes only that the stack refused, and holds no end of input |
| `WrittenOnce` | the bytes reported to the stack as written never pass what the connection took, and equal it when every task waits |
| `EndAfterWrites` | once the connection is shut, it took every byte the stack wrote |
| `IdleNeedsQuiet` | when the idle limit ends the stack's input (an end the peer did not send, or a second one), the connection had been quiet for the whole limit at every point where every task waited: no byte moved and nothing was held either way; a wait for memory, the runner's, the stack's or its child's, is quiet |
| `StallNeedsNoProgress` | when the write limit gives up, output had been held for the whole limit with no byte of it taken |
| `ResetHeardOnBreak` | a run that ends because the connection broke offered the stack one reset; any other end offered none |
| `EndsAreEarned` | a finished or idle run has the connection shut, an idle end came from the idle limit, and a reset end from the stack's reset |
| `FinishNeedsInput` | a finished or idle run has the stack's input over |
| `Terminates` | `Model::eventually` requires an actual runner result on every fair execution, including cycles that repeatedly reach idle points while time advances |
| (new) `CancelEnds` | a run whose region is cancelled ends with `StackError::Cancelled` before every task waits again |

The configurations became three setups. The base: two bytes, idle and
write limits of 2 ms, a stack that may pause, reset and end early, a peer
that may reset, and cancellation. Memory: the same with a budget the
others may fill once, a stack that may ask for more than the whole limit
and a child that may wait for memory, and no resets or pause. Speaks: a stack that writes a byte of
its own when its 1 ms timer fires. `StreamRunner_halfclose.cfg` checked
`FinishNeedsInput` alone on the base configuration, which the base setup
checks with the rest.

The key is everything the stack, the connection, the peer and the budget
hold, the times the properties measure from, and the runner's own state,
which the production runner leaves in a `StreamProbe` after each poll
behind the `explore` feature: what it holds each way, its read buffer,
what it has not flushed or reported, its idle and write clocks, the ends
of both directions, its work, how it stopped and the
instant its timer wakes it, every time relative to now. A clock older
than the longest limit reads as that limit, since the runner only asks
whether a limit has run out. The key holds no move at a point where every
task waits. Which tasks the lab has woken cannot be read, so between two
such points the key holds the point the last move left, the move and the
turns since. `cargo xtask explore stream` runs the stream explorations
with `audit`: every state that merged with a kept one is replayed, must
offer the same choices, and must reach the same key and verdicts under
each of them. The audit found what the key lacked: whether the child holds
a view of the budget and a waiter, and, between idle points, which tasks
the lab had woken. The key holds them now.

## The datagram runner, explored: `explore/src/datagrams.rs`

The datagram runner was modeled in TLA+ (`DatagramRunner.tla`) until
November 13, 2026. `cargo xtask explore datagrams` now checks its
properties on the real `stack::datagrams`.

A lab runs the runner in a region of its own over a socket the explorer
drives. Whenever every task waits, a datagram may reach the socket (three
in all), the socket may close, other connections may fill the budget once
and give it back, so that a datagram received meanwhile is dropped, the
run's region may be cancelled, a millisecond may pass, or nothing happens
until the next deadline. The socket queues what arrives, hands it over in
order, and says it closed once its queue is empty. Each datagram carries a
plan for the stack, which has the shape of the Search time server: answer
it, say nothing, refuse datagrams until a 2 ms timer fires and then send
one of its own, or close the socket with one more datagram queued after
the close. When it hears the socket close it owes 65 replies, one more
than the rounds the runner makes before it lets the world run, and sends
them one per round through one slot. The runner's idle limit is 3 ms, a
millisecond past the stack's timer.

| Model property | Rust check |
| --- | --- |
| `InOrderOnce` | the stack takes the datagrams the socket handed over, less those dropped, in order, each once; a receive that brings a datagram or the close comes only while the runner holds no datagram the stack has not taken; when every task waits it holds one only that the stack refused, and has given the stack the close |
| `ReturnHasReason` | a finished run had the stack close the socket or hear it close; an idle run had earned it (`IdleNeedsQuiet`) |
| `SentInOrder` | what went out before the stack's close is exactly what the stack handed down, in order; when every task waits the stack has nothing left to hand down unless it waits for memory |
| `NothingAfterEnd` | nothing goes out after the stack handed down its close |
| `CloseFlushes` | a run that finished because the socket closed has the stack owing nothing and holding nothing |
| (new) `CloseEnds` | once the socket closed and the stack heard it and owes and holds nothing, the run has finished before every task waits again, and it never ends with the idle limit then |
| (new) `IdleNeedsQuiet` | the idle limit ends the run only once, at every point where every task waited for the whole limit, no datagram had come in or gone out and the runner held none; a wait for memory is quiet |
| `TimerFires`, closed socket ends | `Model::recurring` requires a runner result or an open socket with no armed timer; finite executions must end there too |
| (new) `CancelEnds` | a run whose region is cancelled ends with `StackError::Cancelled` before every task waits again |

The runner's only clock is its idle limit's. It leaves when that limit
started counting in a `DatagramProbe` before each wait, behind the
`explore` feature, and the key holds it, with what the stack, the socket,
the peer and the budget hold, the stack's timer and the quiet time
relative to now. What went out is left out of the key: a state in which
the socket's record and the stack's differ breaks `SentInOrder` and is
never merged, so what goes out later follows from the rest of the key.

## Bug 6: a closed socket returned while the stack waited for memory

`datagrams` promises that when the socket closes the stack hears it "and
sends what it still has". The loop returned once a round settled with the
socket closed and no input held. A stack whose copy of what it still had
to send was refused by the budget settles too, waiting for memory, and the
runner returned and dropped it.

The datagram exploration found it on its first run, as a violation of
`CloseFlushes` with twelve choices: three datagrams to answer, the others
fill the budget, the socket closes, and the run finishes with every reply
the stack owes unsent. The model never had it: its budget refused only
the receive.

Reproduction: `a_closed_socket_waits_for_memory_the_stack_needs_to_send`
in `src/stdlib/services/stack/tests.rs`: a stack that copies one goodbye
onto its budget when its socket closes, with the budget full until 1 ms.
Before the fix the run finished at once with nothing sent.

Fix (November 13, 2026): a closed socket ends the run only once the round
that settled had no refusal and the stack waits for no memory of a view of
its own (`Layer::waits_for_memory`); otherwise the runner waits for the
release, as it does on an open socket.

## Historical runner results, November 13, 2026

The counts below predate the eventuality check and standing production
mutations. They record the earlier runs, not validation of the current
implementation.

`cargo xtask explore stream datagrams`, release build, on the workstation
under load:

| Exploration | Expected | States | Transitions | Time |
| --- | --- | ---: | ---: | ---: |
| stream, base | holds | 254,144 | 293,061 | 5.0 s |
| stream, memory | holds | 172,595 | 216,978 | 3.5 s |
| stream, speaks | holds | 63,502 | 78,947 | 0.8 s |
| stream, the stack hands its End before its writes (control) | breaks `EndAfterWrites` | 12 | 12 | 0.2 ms |
| stream, the stack's child waits for memory and the stack does not say so (control) | breaks `IdleNeedsQuiet` | 2,310 | 2,676 | 13 ms |
| stream, the stack's child waits for memory with no waiter (control) | deadlock (`Terminates`) | 177,324 | 222,277 | 1.9 s |
| stream, no write limit (control) | deadlock (`Terminates`) | 616,861 | 711,638 | 8.0 s |
| stream, the stack says it is terminal once its End went out (control) | breaks `FinishNeedsInput` | 800 | 859 | 5 ms |
| datagrams | holds | 4,680 | 5,773 | 33 ms |

The first five controls are one wrong part outside the runner: in the stack, through
the `Layer` trait, or in the limits. The deadline rule's exploration
(`cargo xtask explore runners`) keeps the datagram model's
`_without_deadlineinwait` control: a layer that never declares its timer.
Under the stream runner, with no limits, it is a deadlock. The datagram
runner always has its idle limit to wake for, so the run ends idle with
the layer's timer overdue, and the exploration reports the lost wake as
`runners::Violation::TimerWakeLost`.

The following table records the earlier manual mutations inside
`live.rs`, `lifetime.rs` and `run_datagrams`. These rules now have standing
mutations behind the `explore` feature, run by the ordinary stream and
datagram exploration commands. The historical counts are retained as
historical measurements only.

| Model control | Rule turned off in the runner | Setup | Found | States | Path |
| --- | --- | --- | --- | ---: | ---: |
| `_without_readonlywhentaken` | read while input is held | stream base | `ReadOnlyWhenTaken` | 43,334 | 18 |
| `_without_reportonce` | `unreported` kept once reported | stream base | `WrittenOnce` | 10 | 10 |
| `_without_keeppartialrest` | the rest of a `Partial` dropped | stream base | `InputKept` | 142,855 | 4 |
| `_without_stallresetonprogress` | a byte written does not restart the write limit | stream base | `StallNeedsNoProgress` | 161 | 18 |
| `_without_idleresetonread` | a byte read does not restart the idle limit | stream base | `IdleNeedsQuiet` | 43,545 | 20 |
| `_without_idleresetonwrite` | a byte written does not restart the idle limit | stream speaks | `IdleNeedsQuiet` | 1,818 | 16 |
| `_without_restartidleonwait` | the idle limit keeps counting while the runner is busy | stream base | `IdleNeedsQuiet` | 1,229 | 22 |
| `_without_memorystopsidle` | the runner's own refusals do not stop the idle limit | stream memory | `IdleNeedsQuiet` | 163,337 | 14 |
| `_without_resetonbreak` | `broken` offers no reset | stream base | `ResetHeardOnBreak` | 20 | 14 |
| `_without_starvedends` | a need past the whole limit does not end the run | stream memory | deadlock (`Terminates`) | 488,451 | 21 |
| `_without_droponbudgetmiss` | a refused receive ends the run | datagrams | `ReturnHasReason` | 225 | 10 |
| `_without_endclosesoutput` | output after the stack's close still sent | datagrams | `NothingAfterEnd` | 216 | 8 |
| `_without_receiveonlywhentaken` | receive while a datagram is held | datagrams | `InOrderOnce` | 580 | 10 |
| `_without_returnonclose` | no return on a closed socket | datagrams | deadlock (`CloseEnds`) | 6,293 | 16 |
| `_without_sendeachdatagram` | a send taken without `send_to` | datagrams | `SentInOrder` | 4 | 4 |
| `_without_settlebeforeclose` | return on a closed socket before settling | datagrams | `CloseFlushes` | 10 | 10 |
| `_without_deadlineinwait` | the wait ignores the stack's deadline | datagrams | deadlock (`TimerFires`) | 4,874 | 13 |

Turning off the first rule alone also makes the runner count a read that
waits as movement while it holds input, so it never waits and the peer
never acts again; the run above turned off the rule and kept a waiting
read from counting, which is what the model's control did.

`_without_oneconversation` now uses `datagrams::Wrong::FreshConversation`:
the exploration entry point makes the production runner replace its
driver and stack on each receive. The recreated server loses its
conversation state, and `InOrderOnce` detects that loss.

The stream mutations, in table order, are `ReadWhileHeld`, `KeepReported`,
`DropPartial`, `KeepWriteClock`, `KeepIdleOnRead`, `KeepIdleOnWrite`,
`KeepIdleWhileBusy`, `IdleWhileMemory`, `OmitReset` and `IgnoreStarvation`.
The datagram mutations are `EndOnRefusal`, `SendAfterEnd`,
`ReceiveWhileHeld`, `KeepClosed`, `DropSend`, `EndBeforeSettled`,
`IgnoreDeadline` and `KeepIdleOnReceive`. Each command requires the
intended property or deadlock result, rather than accepting any failure.
`KeepClosed` was a deadlock while the datagram runner had no idle limit;
with one, its run ends idle after the close, so it breaks `CloseEnds`
instead. `KeepIdleOnReceive` breaks `IdleNeedsQuiet`. `IgnoreDeadline`
drops the idle deadline with the stack's, so it is still a deadlock.

`Wrong::RearmsForever` adds a separate termination control. It drives the
real stream runner through the public layer interface with a stack that
rearms its pause after every timer firing. A standing test replays the
reported cycle repeatedly, verifies that time advances and idle points
recur, and checks that the runner never returns. This is a control on the
termination statement's finite-pause assumption, not a claim that an
arbitrary layer must terminate.

The recurring target of the datagram runner and of the deadline rule's
exploration has a control of the same kind. `datagrams::Wrong::RearmsForever`
is a time server that arms its timer again each time it fires, and
`runners::Kind::RearmsForever` a layer that does the same under both
runners. Each sends a datagram or a write every time its timer fires, so
that the datagram runner's idle limit never ends its run. The runner
fires every one of those timers and time moves, but a timer is always
armed, so each must be reported as a recurrence failure.

The deleted configurations used two stream bytes, one byte of stack
capacity, idle and write limits of two ticks, and at most one pause. The
base pause lasted three ticks; memory disabled pauses and resets and
allowed a fill, starvation and a child waiting for memory; speaks used
a one-tick pause. The Rust setups retain those bounds in milliseconds.
The half-close configuration's property is checked by the base setup.
The datagram configuration used three datagrams, three queued closing
replies, two rounds per yield and a two-tick timer. Rust retains three
datagrams and the timer, but uses the production limit of 64 rounds and
65 closing replies to cross that boundary. Both deleted modules and all
their configurations were read from history; neither was restored.

Termination assumes that time advances and other connections eventually
release their memory. It does not assume that the peer sends, reads or
closes. Datagram recurrence is equivalent to the two historical response
properties within the finite datagram bound: after the last new timer,
an armed timer must clear or the runner must end, and a closed socket
cannot return to the open target. The timer-family exploration uses the
same recurring target. Idle points remain acceptable for deadlock
checking but cannot discharge these temporal obligations.

These are finite explorations, not proofs for arbitrary traffic or all
layer implementations. The model did not cover jobs; these explorations do
not establish arbitrary job scheduling correctness either.

The first runs found two gaps in the explorations, both fixed before the
table above. Without a move that lets a millisecond pass, the peer could
act only at deadlines, and the write limit's and the idle limit's rules
about bytes that move partway through went unchecked
(`_without_stallresetonprogress`, `_without_restartidleonwait` and
`_without_memorystopsidle` held). And without a budget already full
before the runner's first turn, the runner never lacked its read buffer
with everything else quiet.

What the explorations leave out: the stack's work (`Job`), the panic note,
and the `ROUNDS` and `FAIR` yields, which only let the world run.
Bytes are a few and the stack's room is one byte, so large reads and
writes are not explored; `Framed`'s Kani proofs cover its byte handling.
`Opened`, which runs `Live` under a `Connection`, is not explored here.

## Under pushed timers, November 13, 2026

Timers are now pushed: a layer arms its timer through its environment,
the stack's driver keeps it in its table, and the driver takes it out when
it fires. `Layer::deadline` is gone. So in the stream exploration the
stack arms its pause in the call after the explorer asks for it, and in
the datagram exploration the stack arms its timer when a datagram tells it
to. Each keeps a note of what it armed, which the key reads, as before.
A layer can no longer keep a timer due: the runners exploration
(`cargo xtask explore runners`) now has a layer that does nothing when its
timer fires, which finishes, and a layer that asks for a timer at the time
of its call, which its driver ends with `StackError::Timer`. Both hold
under both runners. Its control, a layer that never gives its timer to
its environment, is still a deadlock.

`cargo xtask explore stream datagrams runners`, release build, on the
workstation under load. The stream and datagram explorations meet the
same verdicts with the same state counts as before:

| Exploration | Expected | States | Transitions |
| --- | --- | ---: | ---: |
| stream, base | holds | 254,144 | 293,061 |
| stream, memory | holds | 172,595 | 216,978 |
| stream, speaks | holds | 63,502 | 78,947 |
| stream, End before writes (control) | breaks `EndAfterWrites` | 12 | 12 |
| stream, hidden child wait (control) | breaks `IdleNeedsQuiet` | 2,310 | 2,676 |
| stream, child with no waiter (control) | deadlock | 177,324 | 222,277 |
| stream, no write limit (control) | deadlock | 616,861 | 711,638 |
| stream, terminal while reading (control) | breaks `FinishNeedsInput` | 800 | 859 |
| datagrams | holds | 4,680 | 5,773 |
| runners, a layer that answers its timer, each runner | holds | 40 | 39 and 42 |
| runners, a layer that ticks twice, each runner | holds | 53 | 56 and 62 |
| runners, a layer that does nothing when its timer fires, each runner | holds | 36 | 37 and 40 |
| runners, the same, armed after an input, each runner | holds | 35 | 35 and 38 |
| runners, a layer that asks for a timer now, each runner | holds | 10 | 9 |
| runners, a layer that never arms its timer (control), each runner | deadlock | 19 | 18 |

## Bugs 4 and 5: found by porting the serving engine's tests

When the serving engine was deleted, its cancellation tests were ported to
these runners (`tests/it/stack_cancellation.rs`). Two of them failed on the
runners as they were, and both were fixed at the root:

4. **Work whose region failed was polled for ever.** A task that work
   spawned and that failed cancelled the work's own region, but
   `Jobs::poll` kept polling the work, which never finished, so the run
   never ended (`a_background_failure_ends_the_run_and_spares_the_caller`
   deadlocked the lab). `Jobs::poll` now treats work whose region is
   cancelled like work whose owner ended: it is never polled again, and its
   failure goes to the run's region as before, which ends the run without
   touching the caller's. The job region is made before that check, so work
   of a run that is already cancelled is never polled at all.
5. **A cancel that landed while the stack ran lost to how it ended.** The
   stream runner looked at its region's cancel only at the top of each
   poll. A connection whose read cancelled the region, then handed over all
   its bytes, let the stack reach a handover and the code after it run, and
   the run returned `Ok` (`a_cancelled_region_hands_no_connection_off`).
   This is the bug the serving engine had and fixed
   (`verification/lifecycle/VERIFICATION.md`, Bug 2). The stream and datagram
   runners now return `StackError::Cancelled` for a cancel that landed while
   the stack ran, unless the stack itself gave up.

The runner models of the time left region cancellation and the work's own
region out, so these were covered by the ported tests alone. The
explorations that replaced the models cancel the run's region at every
point where every task waits, and check that the run then ends cancelled
(`CancelEnds`); the work's own region is still covered by the tests only.

## Kani over the connection count: `kani/admission.rs`

`Counted` is the count a port server keeps of its open connections, held
with the socket so a closed connection counts until its socket is gone.
It moved here from the serving engine with its proof:

| Harness | Proves | Unwind | Checks | Result |
| --- | --- | ---: | ---: | --- |
| `connections_are_counted_up_to_the_maximum` | `Counted::enter` never counts past the maximum, and a dropped count makes room for one more, for maxima up to three | 5 | 451 | all pass, 2.1 s |

## Kani over the idle clock: `kani/lifetime.rs`

`Lifetime` keeps the idle and write limits for the stream runner and
`Session`. A stream is idle when nothing is outstanding: no output, no
input held and no work. A wait for memory with nothing else outstanding
is idle, so a charge that never fits ends with the idle limit
(`a_child_waiting_for_memory_leaves_its_connection_idle`,
`a_stream_stack_needing_more_than_the_limit_waits_until_the_idle_limit`):

| Harness | Proves | Unwind | Checks | Result |
| --- | --- | ---: | ---: | --- |
| `a_quiet_settle_leaves_the_idle_clock_running` | over three settles at symbolic `u8` times, with symbolic `u8` limits and flags: the idle deadline is never earlier than an idle limit after the first settle that found the stream quiet since its last busy one (busy: output, input or work); a settle that finds nothing outstanding leaves the idle clock running | 4 | | not run |

The random model test `a_quiet_settle_leaves_the_idle_deadline_running`
(`lifetime.rs`) checks the same over 256 seeds of 64 steps, with the
clock resets (`took_input`, `wrote`, `interrupt`) mixed in.

## Kani over `Framed`

[`kani/framed.rs`](kani/framed.rs), included from `framed.rs` under
`cfg(kani)`.

Two decoders run under it: `Units`, which keeps the `Decode` contract
with a capacity of three (the smallest at which the buffer can outgrow
its limit; an even first byte is a one-byte unit, an odd one starts a
three-byte unit), and `Steps`, whose every step (item consuming any part
of the input, end, need, failure) the solver chooses. Underneath are the
real `Stream`, `Buffer`, `Budget`, `Charge`, `Chunk` and `Driver`.

| Harness | Proves | Result |
| --- | --- | --- |
| `the_buffer_is_charged_before_bytes_are_taken_A_B`, 9 harnesses, `A`, `B` in 1..3 | two pushes of `A` and `B` bytes of any value, with up to two items taken between: after each, `Framed`'s charge covers the decoder's input storage and held state and is all the budget holds; what a push hands back (`Partial`, `Blocked`) is exactly the bytes it did not take | all 9 verified, 39 to 72 s each |
| `every_charge_comes_back_*`, 10 harnesses | under budgets of 0, 6, 8, 13 and 14 bytes: two bytes from the peer and a value from above, either of which the budget may refuse, then two steps in ten orders (end, reset, end from above, taken event, taken write, its delivery): a refusal takes no byte; the budget holds exactly what `Framed` and the chunk in flight are charged, never past its limit; a written value is charged at least its length; nothing is left once they are dropped | all 10 verified, 2 to 9 s each |
| `units_come_up_in_order_and_the_rest_is_handed_back_odd_first_cut_3` | a three-byte unit (payload any) and a one-byte one in two pushes, then the end: each comes up once, in order, then `Ended` | verified, 3 s |
| `a_decoder_failure_comes_up_once_then_ended_first_*`, 7 harnesses | against any steps of `Steps`, through any three of input, end, reset and taken events and three more taken events: no item after a failure; a failure comes up once with `Ended` right after; nothing after `Ended`; once either came up, input is over, and input offered after its end is refused as `Closed` and changes nothing | all 7 verified under 10 GiB; exact cases below |
| `encoding_is_not_called_without_its_reservation` | a value whose `write_bound` is 64, under any budget below 64: `Framed::on_command` hands the value back as `Blocked`, the writer (which panics if entered) never runs, and the budget holds nothing | verified before writes waited for memory, when the answer was an error; not yet run since |
| `a_refused_write_keeps_its_value_and_writes_once_after_release` | any two-byte value, under a budget the rest of which is held: the send comes back `Blocked` with the value unchanged and nothing more charged; once the hold is dropped the same value is taken, written once, its bytes charged at least their length, and every charge comes back on drop | not yet run |
| `a_refused_packet_keeps_its_value_and_writes_once_after_release` | the same for `network::packet::Framed`: any two-byte packet comes back unchanged while the budget is held, then is framed once after the release with a length that agrees with it, and every charge comes back on drop | not yet run |
| `a_decoded_allocation_keeps_its_charge_outside_the_layer` | a decoder whose item allocates one byte, under a budget of 8: the item comes up `Owned` with a charge of at least its capacity, the charge stays in the budget after the layer is dropped, and leaves with the item | verified (the readiness pass, 1 to 3 s) |

Before Bug 1's fix, the charge harnesses fail (see the mutations below).

On the merged foundation the first 21 were rerun in one `cargo kani -p fictionet
-Z stubbing` (the flag was for a shared run; no harness in this directory
stubs anything) under a 12 GB memory cap, and all verified: the nine charge
harnesses in 47 to 80 s each, the ten `every_charge_comes_back_*` in 4 to
16 s, the ordering harness in 5 s and the decoder-failure harness in
303 s.

On November 9, 2026 the combined decoder-failure harness exceeded the
10 GiB scope limit with both MiniSat and CaDiCaL; neither attempt produced
a proof result. Its input-first partition also exceeded that limit with
CaDiCaL. The current seven cases call one shared helper: first actions end,
reset and take, and first input followed by each possible second action.
Input, end and reset correspond to selector values zero, one and two;
the take case represents every other value, whose numeric value is never
otherwise used. Third actions, decoder steps and payloads remain unconstrained,
as does the second action whenever the first action is not input. The three
actions, three drains, every assertion and the unwind bound of seven are
unchanged. The seven cases together cover exactly the original harness.

All seven cases verified with CaDiCaL, one verifier per 10 GiB scope, no
swap and `-j 1`. Each row names the suffix after
`a_decoder_failure_comes_up_once_then_ended_first_`; the counts include
unreachable checks. Times are wall times on a machine shared with other
verification work.

| Suffix | Checks | Unreachable | Seconds |
| --- | ---: | ---: | ---: |
| `end` | 2,374 | 47 | 3.00 |
| `reset` | 2,377 | 39 | 18.25 |
| `take` | 2,382 | 25 | 414.20 |
| `input_then_input` | 2,379 | 27 | 149.92 |
| `input_then_end` | 2,379 | 25 | 115.85 |
| `input_then_reset` | 2,378 | 32 | 25.20 |
| `input_then_take` | 2,381 | 23 | 2,205.13 |

The decoder filter in the README selects exactly these seven cases. Each
case was run separately with this command, replacing the final harness name
with its full name:

```sh
systemd-run --user --scope -q --slice=fictionet-work.slice -p MemoryMax=10G -p MemorySwapMax=0 env CARGO_BUILD_JOBS=6 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/target-reviewfix cargo kani -p fictionet --output-format terse -Z stubbing -j 1 --harness a_decoder_failure_comes_up_once_then_ended_first_input_then_take
```

No case was omitted after a resource failure.

Each harness fails when the rule it checks is broken. These manual
mutations of `framed.rs` were applied one at a time, the named harness
run, and the file restored:

| Mutation of `framed.rs` | Harness | Result |
| --- | --- | --- |
| `Framed::charge` as before Bug 1's fix: the limit alone, once | `..._taken_3_1` | FAILED: "the decoder's storage is charged" (43 s) |
| a reset forgets the held write (`mem::forget(self.out.take())`) instead of dropping it | `every_charge_comes_back_14_reset_then_write` | FAILED: the budget no longer equals what is held (2 s) |
| a push advances its chunk one byte short (`chunk.advance(n - 1)`) | `..._taken_1_3` | FAILED: the bytes handed back are not the suffix not taken (35 s) |
| an item ends the input (`input_over = true` after each item) | `units_come_up_in_order_..._odd_first_cut_3` | FAILED: the second push is refused as closed (2 s) |
| a failure leaves the input open (no `input_over = true` on `Err`) | `a_decoder_failure_comes_up_once_then_ended` | FAILED: "after a failure or the end, input is over" (298 s) |

What the Framed proofs leave out. The bounds are small: chunks of one to
three bytes, two pushes, a capacity of three. Lengths are fixed per
harness (one harness per length), as are the budget limits and the order
of operations in the charge harnesses, because leaving those to the
solver ran out of
10 GiB; the byte values and the decoder's steps are the solver's, and so
are the third operations of the decoder-failure cases and the second ones
when the first is not input; the exhaustive partitions collectively cover
every original selector. The ordering harness
covers only cuts at which each push is
taken whole: offering the bytes a push handed back again ran out of
10 GiB. That a handed-back suffix is exact is proved above; that the
units after it come up in order is the test
`every_cut_of_the_input_gets_every_frame_back_in_order` (every cut of
three Modbus frames, by execution) and the byte counting of
the stream exploration (`InputKept`, `explore/src/stream.rs`), not a
proof. The capacity term of Bug
1's fix is shown by its unit test only: `Units` has a fixed capacity, and
`Steps` (whose capacity is fixed too) does not exercise the charge.
The framing adapter now requires `BoundedDecode`: decoding cannot grow
retained state or allocate errors, and the owned item's allocation has a
stated bound reserved before decoding. `Owned` carries that reservation
beyond the adapter. `BoundedWire` states an output-capacity bound without
temporary heap allocations, so the adapter reserves before invoking the
writer. These are implementer contracts, not inferred bounds for arbitrary
`Decode` or `Wire` implementations. The real Modbus implementation and the
small proof decoders implement these contracts; ordinary codec consumers
keep their existing interfaces.

The refusal harness (`encoding_is_not_called_without_its_reservation`)
makes its writer panic if entered and proves that no budget below its
output bound invokes it. The owned-allocation harness
(`a_decoded_allocation_keeps_its_charge_outside_the_layer`) decodes an
allocated byte vector, drops its layer while retaining the item, and
checks that the reservation remains until the item is dropped. Both are
in the table above.
The PLC proof setup now supplies and receives owned frames with reservations;
its request ordering and identity assertions are unchanged.

The readiness pass reran all 23 Framed harnesses after moving Chunk to
owned vector backing: all verified under the 12 GiB memory cap. The nine
buffer harnesses took 58 to 82 seconds each, the ten charge-release
harnesses 2 to 10 seconds, the ordering harness 4 seconds, and the two new
ownership/reservation harnesses 1 to 3 seconds. The symbolic decoder
failure harness verified in 277 seconds using MiniSat, with its original
three symbolic operations, unwind bound and assertions unchanged. Input
fixtures now use fixed-size symbolic arrays copied into the production
chunk rather than leaking an extra allocation for a static slice. Earlier
runs against the intermediate shared backing implementation did not
complete; only the completed vector-backed run is counted here.

## Kani over the PLC server and the time server

### The PLC server: `kani/plc.rs`

Included from `demos/nuclear/world/src/plc.rs`. The harnesses drive the
real `PlcServer` through a `Driver`, offering whole frames as `Framed`
hands them up. Its plant is `Untouched`, a `Process` that fails the
proof if it is read or written.
Two requests each, with any data byte, transaction and unit, and one
function code per harness: 0x00, 0x03 (a read the controller serves),
0x07 (one it does not), 0x10 (a write it serves), 0x2B (device
identification) and 0x83 (exception flag). No read or write fits in a
PDU of one or two bytes, so each request is answered from
`Request::parse`, an exception or the device identification, and none
reaches the plant.

| Harness | Proves | Result |
| --- | --- | --- |
| `each_request_gets_one_answer_in_order_<function>_pdu_<1,2>`, 12 harnesses | each request gets exactly one answer, in order, with its own transaction and unit and its function (or the exception of it); the server keeps its side open while frames may come, ends it once the client's frames are over, sends nothing after its end, and ends once | all 12 verified, 45 to 66 s each |
| `a_pipelined_request_waits_for_the_answer_before_it_<function>`, 6 harnesses | the same, with the second request offered before the first answer was taken: it is refused as `Blocked` and handed back unchanged | all 6 verified, 48 to 65 s each |

The results above are from when the harnesses built a real `Plant`.
Building one runs loops of up to 32 iterations, one per sensor, past
the harnesses' unwinding bound of 8, so those runs unwound them to 40
by an `--unwindset` of loop ids that carried the crate's hash. Once a
rebuild changed the hash, the harnesses failed their unwinding checks.
Building the plant alone took 27 s under Kani. So the server now takes
its plant as a parameter, and the harnesses give it `Untouched`.

On November 13, 2026, `each_request_gets_one_answer_in_order_zero_pdu_1`
ran this way (`cargo xtask kani --memory-gib 4`) and was stopped after
12 minutes, still unwinding, at 1.7 GB. Most of its unwinding is in the
budget: `Budget::release`'s retry loop, the futex lock under it, and
the drops of its `Arc<dyn Waits>`. The single-pass form the budget
takes under `cfg(kani)` replaces these. Until it lands, these harnesses
do not finish within 60 s, and the other 17 were not rerun.

What it leaves out: Modbus bytes. Driving `Chain<Framed, PlcServer>` from
bytes in one harness ran out of 10 GiB, as did one symbolic function code
over every branch of `Request::parse`; the composition rests on the
Framed proofs and the PLC tests (`pipelined_requests_cut_anywhere_get_the_same_answers_in_order`
and the others in `plc.rs`), by execution. Reads and writes the
controller serves, which read and change the plant, are not covered.

| Mutation of `plc.rs` | Harness | Result |
| --- | --- | --- |
| a frame that arrives while an answer waits is taken and dropped instead of refused | `a_pipelined_request_waits_for_the_answer_before_it_unserved` | FAILED: "the second request waits for the first answer" (26 s) |
| the end of the client's frames is ignored | `each_request_gets_one_answer_in_order_unserved_pdu_2` | FAILED: "the server ends its side once the client's frames are over" (31 s) |

The readiness pass also reran all 18 PLC harnesses with owned request and
response reservations and the existing plant unwind set. All verified in
44 to 82 seconds each under the 12 GiB cap. The one- and two-byte input
domains, function cases, pipeline choices and identity/order assertions
are unchanged. These proofs exercise the application and ownership API;
the real framed PLC stack additionally passed all 24 PLC unit tests.

### The time server: `kani/ntp.rs`

Included from `demos/search/world/src/ntp.rs`. The harnesses drive the
real `TimeServer` through a `Driver`, with the session clock of its
tests, and the real `Packet::parse`, `ntp::server_reply` and
`Packet::write`. What counts as a request is written in the harness from
RFC 5905 and RFC 4330 on the bytes, not taken from the code: at least the
48-byte header, a trailer of whole 4-byte words, version 1 to 4, and mode
3 (client) or 1 (symmetric active).

| Harness | Proves | Result |
| --- | --- | --- |
| `the_time_server_answers_nothing_of_<n>_bytes`, n = 0, 1, 47, 49, 50, 51 | a datagram of that length, every byte any, gets no answer | all 6 verified, 1 to 2 s each |
| `the_time_server_answers_version_<v>_mode_<m>`, v 1..4, m 1, 3; with a 4-byte trailer (v4, m 1 and 3); with the leap bits set | a request with any poll, transmit time and trailer (other fields zero) gets exactly one answer, to its sender, 48 bytes long, whose origin is the request's transmit time, mode 4 for a client and 2 for a symmetric peer, with the request's version and poll | all 11 verified, 12 to 15 s each |
| `the_time_server_refuses_version_0_mode_<m>`, every mode | a header of version 0, which `Packet::parse` refuses, gets no answer | all 8 verified, about 1 s each |
| `one_conversation_answers_each_request_in_turn` | two client requests from any two ports, any transmit times: the second is refused as `Blocked` and handed back whole while the first answer waits, each answer goes to its own sender with its own transmit time as origin, and the socket's end sends nothing | verified, 31 s |

On the merged foundation all 26 `TimeServer` harnesses were rerun under a
12 GB memory cap and verified, in 0.8 to 34 s each.

After the reply reservation change in `090aba987`, all 27 harnesses,
including the new reservation proof, passed under the requested 12 GiB
systemd cap, no swap, six build jobs and `target-int`. Verification took
1.65 to 28.88 seconds per harness; the new refusal proof took 2.51 seconds.
The command was `cargo kani -p web-world -Z stubbing --harness the_time_server
--harness one_conversation_answers_each_request_in_turn`. The four NTP tests
also passed, including the actual sandbox clock exchange over the network.

[`kani/ntp_reply.rs`](kani/ntp_reply.rs), included from
`src/stdlib/protocols/ntp.rs`, proves on `ntp::server_reply` itself, for
every mode, every version 0 to 7 and any other field: a reply comes only
for a request and for every request, with the request's transmit time as
origin, its version, and mode 4 to a client and 2 to a symmetric peer
(`a_reply_comes_only_for_a_request_and_carries_its_transmit_time`,
verified, under 1 s), and that a header whose mode bits are 0, 6 or 7
does not parse whatever its other bytes (`a_header_of_mode_0_6_or_7_does_not_parse`,
verified, 1 s); `TimeServer` answers nothing it cannot parse. Both
verified again on the merged foundation.

| Mutation | Harness | Result |
| --- | --- | --- |
| `reply_mode` answers mode 4 (server) as it does a client | `a_reply_comes_only_...` | FAILED: "only a request is answered" |
| `Mode::from_bits` reads mode 6 as broadcast | `a_header_of_mode_0_6_or_7_does_not_parse` | FAILED: the header parses (1 s) |
| the reply's origin taken from the request's receive time | `a_reply_comes_only_...` | FAILED: "the origin is the request's transmit time" |
| `TimeServer` sends its answer to 0.0.0.0:123 instead of the client | `the_time_server_answers_version_4_mode_3` | FAILED: "the answer goes to the sender" (11 s) |

What it leaves out. A 48-byte header that is not a request but has a
version of 1 to 7 (modes 0, 2 and 4 to 7, or modes 1 and 3 with versions 5
to 7) ran out of 10 GiB when driven through `TimeServer`, and so did a
whole header with every byte the solver's. Those refusals are proved on
`Packet::parse` and `server_reply` above, and `TimeServer` sends nothing
when its `answer` gives `None` (`demos/search/world/src/ntp.rs:104-111`), which the length and
version-0 harnesses exercise; that the two compose inside `TimeServer`
for those headers is shown by the test
`one_conversation_answers_each_request_and_nothing_else` (a server's
reply, an empty datagram, bytes that are not NTP), not by a proof. The
answered headers have their fields other than the first byte, the poll,
the transmit time and the trailer set to zero. The reply path now reserves the copied request trailer plus two reply
headers before parsing or consulting the clock: the transactional packet
writer temporarily holds one header alongside its destination. After
encoding, only the final header reservation travels with the reply. The
unit test `reply_memory_is_reserved_before_parsing_and_encoding` exercises
both sides of this peak bound and retention after the server is dropped.
`the_time_server_reserves_reply_memory_before_reading_the_clock` proves
that every budget below the header-only peak rejects before consulting
the clock and leaves no reply or reservation.


On November 9, 2026 the stream baseline completed with 27,865,057 generated
and 185,569 distinct states. All ten negative controls violated their intended
invariant or temporal property. The half-close configuration has the same
specification and constants and only a subset of the baseline's properties;
its obligations were checked by that baseline, without a duplicate run.
The model does not represent reports emitted during command extraction.
Seven Rust regressions failed with the old drain order and passed after both
runners drained those reports before returning. The final worker-storage
backpressure change passed its targeted Rust tests; formal reruns stopped at
the user's request before that change.

## Framed reservation harnesses on main `3db7a847e` (November 10, 2026)

Three harnesses in `kani/framed.rs` were run alone, as
`cargo kani -p fictionet -Z stubbing --exact --harness stdlib::layer::framed::proofs::framed::<name>`,
under an 8 GB memory cap without swap:

| Harness | Result |
| --- | --- |
| `encoding_is_not_called_without_its_reservation` | out of memory, 153 s |
| `a_refused_write_keeps_its_value_and_writes_once_after_release` | out of memory, 144 s |
| `a_refused_packet_keeps_its_value_and_writes_once_after_release` | out of memory, 145 s |

No check failed. Each charges a budget, and CBMC runs out of memory on
the budget's release and wake path, as recorded in
`verification/layer/VERIFICATION.md` under "Kani on main `3db7a847e`".

## The runner and memory (November 10, 2026, `comp/fv-layer`)

`StreamRunner.tla` described the runner before the budget redesign: a
read whose charge the budget refused ended the run with
`StreamEnd::Budget` after offering the stack a reset. The runner now
waits for memory instead, and a run ends for memory only when a charge
needs more than the budget's whole limit (`Starved`), without a reset. The
model was rewritten to `live.rs` and `lifetime.rs` at main `3db7a847e`:

- The budget is shared: `full` says it has no room now, `Fill` (at most
  `Fills` times) and `Free` (fair) are the other connections' charges and
  releases. A round's own refusals are those of the runner's view: the
  read buffer paid for before a read, the copy that pays for bytes read
  (refused, the buffer goes on with the bytes, which `InputKept` still
  counts), and a charge of the stack's, which then takes no input in that
  round. A refused round that settles registers the runner's wake, or
  wakes it at once if the room is already there, and stops the idle clock.
- The stack may ask for more than the whole limit: the run ends with
  `Budget` at the end of that round, the stack hearing no reset.
- A child of the stack may wait for memory on its own view; the release
  that makes room wakes the runner through the child's waiter, and
  `Layer::waits_for_memory` tells the runner the child waits.
- The idle clock follows `Lifetime::settle`: it counts from the first
  settle that finds nothing outstanding, and any byte read or written
  restarts it (see "One idle rule" below).

`IdleNeedsQuiet` now counts memory, the stack's or a child's, as not
waiting for the peer. `ResetHeardOnBreak` says a starved run hears no
reset; `EndsAreEarned` says a `Budget` end comes only from a need past the
limit. New switches, each with a control: `MemoryStopsIdle`,
`ChildWaitTold`, `WakeOnRelease`, `StarvedEnds`.

`StreamRunner_base.cfg` keeps the old configuration's sizes with the
budget never full, and `StreamRunner_memory.cfg` turns memory on (one
fill, a stack that may starve, a child that may wait) with the stack's
timer, resets and a stalled peer off, so the run finishes in reasonable
time on a shared machine. The old controls run on the base; the four new
ones on the memory configuration.

`StreamRunner_without_childwaittold.cfg` is the runner as it was: its
counterexample is a bug, fixed in this pass (see
`verification/layer/VERIFICATION.md`, "the runner's idle clock ran while
a child waited for memory"). Shortest trace: the run waits two ticks for
its peer, the budget fills, a round has the child begin to wait for
memory, and the settle that follows ends the input as idle while the
child waits.

TLC 2.19, two workers, a 2 GiB heap under a 3 GiB scope, November 10,
2026, on the code as fixed; each counterexample was read.

| Config | Generated | Distinct | Depth | Result |
| --- | ---: | ---: | ---: | --- |
| `StreamRunner_memory.cfg` | 16,735,332 | 163,658 | 50 | every invariant and `Terminates` pass |
| `StreamRunner_without_childwaittold.cfg` | 11,389,660 | 83,629 | | `IdleNeedsQuiet` violated, the trace above |
| `StreamRunner_without_memorystopsidle.cfg` | 1,279,234 | 15,482 | | `IdleNeedsQuiet` violated: a round refused for memory settles and the idle limit ends the input while the stack waits |
| `StreamRunner_without_wakeonrelease.cfg` | 1,165,027 | 13,866 | | `Terminates` violated: the runner waits for memory with no deadline, memory frees, and nothing wakes it |
| `StreamRunner_without_starvedends.cfg` | 689,976 | 8,806 | | `Terminates` violated: a starved stack is refused in every round and the runner sleeps with no deadline and no wake |

The nine older controls that stop at a violation were rerun on the
rewritten model (with memory never short), each violating the property
it names: `_without_finishinput` (`FinishNeedsInput`, 977 distinct),
`_idleresetonread` (`IdleNeedsQuiet`, 18,728), `_keeppartialrest`
(`InputKept`, 146), `_readonlywhentaken` (`ReadOnlyWhenTaken`, 746),
`_reportonce` (`WrittenOnce`, 346), `_resetonbreak`
(`ResetHeardOnBreak`, 20), `_restartidleonwait` (`IdleNeedsQuiet`,
13,302), `_stallresetonprogress` (`StallNeedsNoProgress`, 24,850) and
`_writebeforeend` (`EndAfterWrites`, 76). `StreamRunner_base.cfg`,
`_halfclose` and `_without_writetimeout`, which explore the whole state
space, were not finished on the shared machine in this pass: the base
had reached 30,702 distinct states when it was stopped. They are the
first to run next.

The model as it stood before this pass was also rerun unchanged:
`StreamRunner_base.cfg` passed with 27,865,057 generated and 185,569
distinct states (depth 45), as recorded before; `_halfclose` passed and
`_without_finishinput` violated `FinishNeedsInput`. The rest of its
controls were not rerun, the model being replaced.

`DatagramRunner.tla`, unchanged, rerun:

| Config | Generated | Distinct | Result |
| --- | ---: | ---: | --- |
| `DatagramRunner_base.cfg` | 56,180 | 9,828 | all pass |
| `DatagramRunner_without_deadlineinwait.cfg` | 46,426 | 8,650 | `TimerFires` violated |
| `DatagramRunner_without_droponbudgetmiss.cfg` | 31 | 14 | `ReturnHasReason` violated |
| `DatagramRunner_without_endclosesoutput.cfg` | 159 | 42 | `NothingAfterEnd` violated |
| `DatagramRunner_without_oneconversation.cfg` | 1,593 | 322 | `InOrderOnce` violated |

`DatagramRunner.tla` was not changed. Its one budget path, a received
datagram the budget cannot pay for being dropped and reported, is still
the code's (`run_datagrams`, `DatagramReport::Dropped`). It does not have
the stack's own refusals, the wait for memory or `DatagramEnd::Budget`;
those are the same `driver.refusals()`, `starved_since` and
`wake_when_freed` calls as the stream runner's, checked there and by
`a_datagram_stack_refused_memory_runs_again_when_it_frees` and
`a_datagram_stack_needing_more_than_the_limit_ends_starved_at_once`. Its
header's line numbers are those of `e2858ccc4`.

## One idle rule (November 10, 2026, `comp/fv-layer`)

A connection is idle only when no byte moved in either direction and
nothing is outstanding: no output held, no input held, no work, no wait
for memory. Any byte read or written restarts the idle clock. Before
this, `Lifetime::wrote` restarted only the write limit, so a stack that
kept sending to a peer that said nothing had its input ended as idle
while it sent. `Lifetime::wrote` now restarts both clocks; `Live` and
`Session` already call it for every byte that goes out, so both follow
the rule. `StreamLimits::idle` and `Lifetime` say so.

- Test: `a_connection_that_only_sends_is_never_idle`
  (`services/stack/tests.rs`). A stack writes one byte every 200 ms, five
  times, to a client that only reads, under an idle limit of 300 ms. Under
  the old rule its input ended at 300 ms, while it was still sending (last
  byte at 1 s); under the new one the run finishes when the client closes,
  after the last byte.
- `lifetime.rs`'s random model test and the Kani harness
  `the_idle_clock_stops_while_memory_waits` now count a byte read or
  written as busy: the idle deadline is never earlier than an idle limit
  after the first settle that found the stream quiet since its last byte
  or outstanding work. The harness reads or writes before each of its
  three settles, symbolically.
- `StreamRunner.tla`: `IdleResetOnWrite` restarts the idle clock on bytes
  the transport took, and `IdleNeedsQuiet` counts them as activity. The
  model's stack only echoed, so a byte never went out without input or
  held output just before it; `StackMaySpeak` lets it write a byte of its
  own when its timer fires, and `StreamRunner_speaks.cfg` turns it on.
  `StreamRunner_without_idleresetonwrite.cfg` is the old rule.

Results, November 10, 2026, one heavy job at a time (Cargo and Kani
under 8 GiB, TLC under 3 GiB with two workers and a 2 GiB heap):

- `a_connection_that_only_sends_is_never_idle`: fails under the old rule
  ("input ended at 300ms, while the stack was still sending (last byte at
  1s)"), passes under the new; all 63 `services::stack` tests pass.
- `the_idle_clock_stops_while_memory_waits` (Kani): 269 checks (3
  unreachable), all pass, 4.6 s.

| Config | Generated | Distinct | Depth | Result |
| --- | ---: | ---: | ---: | --- |
| `StreamRunner_speaks.cfg` | 5,605,390 | 44,224 | 51 | every invariant and `Terminates` pass |
| `StreamRunner_without_idleresetonwrite.cfg` | 2,323,600 | 16,446 | 13 | `IdleNeedsQuiet` violated: the stack's own byte goes out at 1, quiet starts then, and the idle limit counted from 0 ends the input at 2 |
| `StreamRunner_memory.cfg` | 16,735,332 | 163,658 | 50 | all pass (before `StackMaySpeak` was added; with it off the model is the same) |
| `StreamRunner_without_idleresetonread.cfg` | 1,401,753 | 18,780 | 9 | `IdleNeedsQuiet` violated |
| `StreamRunner_without_restartidleonwait.cfg` | 949,474 | 13,287 | 8 | `IdleNeedsQuiet` violated |
| `StreamRunner_without_childwaittold.cfg` | 1,242,266 | 14,784 | 8 | `IdleNeedsQuiet` violated |
| `StreamRunner_without_memorystopsidle.cfg` | 1,280,202 | 15,499 | 7 | `IdleNeedsQuiet` violated |

## Kani after the buffers round (November 10, 2026, `comp/fv-fixup`)

`kani/framed.rs` compiles again at 2aafab0c8 (`network::packet::Framed`
sends a `Packet`, made with `Packet::from_chunk`). Run alone under a
14 GiB scope with swap off and a 25-minute limit:

| Harness | Result |
| --- | --- |
| `a_bounded_writer_refuses_every_encoding_past_its_capacity` | all pass, 0.3 s |
| `a_decoded_allocation_keeps_its_charge_outside_the_layer` | out of memory at 14 GiB; with `-Z restrict-vtable`, not finished in 25 minutes (1 to 3 s before the buffers round) |
| `a_decoder_failure_comes_up_once_then_ended_first_input_then_input` | with `-Z restrict-vtable`, not finished in 25 minutes |

Both that did not finish drive a `Driver`, which keeps a `Waiter` made
from a `std::task::Waker`; CBMC lets the waker's plain function pointers
call every function of their type, the likely reason
(`verification/layer/VERIFICATION.md`, "Kani after the buffers round").
The rest drive a `Driver` too and were not run: the `charged!`,
`charges!` and `in_order!` families, the other six `a_decoder_failure_*`,
`encoding_is_not_called_without_its_reservation` and the two
`a_refused_*_after_release`. `admission.rs`, `lifetime.rs`, `ntp.rs`,
`ntp_reply.rs` and `plc.rs` compiled throughout and were not rerun.

## The idle clock runs while a stack waits for memory (November 14, 2026)

A stack that waits for memory with nothing else outstanding is idle.
`Outstanding::memory`, `Layer::waits_for_memory` and the memory flags of
the runners, `Session` and `Children` are gone. So is the separate end for
a charge larger than the whole limit: `StreamEnd::Budget`,
`DatagramEnd::Budget`, `Starved` and `Budget::starved_since`. Such a
charge is refused as any other is, notes its need, and waits; no release
meets that need, and the connection's idle limit ends it. A new stream or
channel that finds no room is still refused at once with its protocol's
reason.

- `lifetime.rs`: the Kani harness is now
  `a_quiet_settle_leaves_the_idle_clock_running`, and the random model
  test `a_quiet_settle_leaves_the_idle_deadline_running`.
- The stream exploration counts a wait for memory as quiet. Output the
  stack queued and has not paid a copy of is a wait for memory, not held
  output. The stack's request past the limit is now a run that must end
  on its idle limit. The controls `HidesChildWait`, `IdleWhileMemory` and
  `IgnoreStarvation` checked rules that no longer exist and are gone.
- The datagram runner has no idle limit. A datagram stack whose charge
  never fits waits, and only its own timers or the socket end it.
- `verification/layer/tla/ChildMemory.tla` still models a child
  closed for a need past its limit and the wait told to the runner
  (`StarvedClosesAlone`, `WaitTold`). No Rust test or xtask reads it.
