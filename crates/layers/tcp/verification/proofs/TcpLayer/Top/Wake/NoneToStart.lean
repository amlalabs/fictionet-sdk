import TcpLayer.Top.Join.TimersRun
import TcpLayer.Top.Wake.SettledRunTimers

/-! # What is put off after `run_timers` starts no retransmission timer

"Every time a packet containing data is sent (including a retransmission), if the timer is not running, start it running
so that it will expire after RTO seconds" (RFC 6298 section 5.1). TCP also starts the timer for a segment that the layer
below puts off. A full device takes nothing, so its driver calls `run_timers` and may ask TCP again at the same time.
What it then puts off doesn't start a timer any more. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpProtoSpec.HostForm TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlusPrepare (deferredSteps)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- At `now`, any number of times, TCP is asked for what it has to send and the layer below puts it off. The list is what
the put-offs log (`TcpRel.deferred_steps`). -/
inductive PutsOff (mem : memory.Memory M Bf Rn Rw Ow) (now : U64) :
    Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Tcp M Bf Rn Rw Ow → Prop
  | none {s} : PutsOff mem now s [] s
  | again {s logged before chosen next hd} (earlier : PutsOff mem now s logged before)
      (prepared : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, chosen))
      (deferred : (tcpTakes mem).LayerInst.deferred chosen now = ok next) :
      PutsOff mem now s (logged ++ deferredSteps mem chosen now) next

/-- **After `run_timers`, no segment put off at the same time starts a retransmission timer.** Any number of them may be
put off, and `now` may be earlier than the host's clock. The entry `lowerDeferred` is the one that starts the timer.

Two things are not said here. The device takes none of the segments, so a segment put off after one that it took at `now`
is not covered. And the theorem does not say that `run_timers` started the timers that were owed. -/
theorem TcpRel.run_timers_leaves_none_to_start {s polled next : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
    {h : List LayerEvSettle} {now : U64} {logged : List (CallsEv Msg)}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (run : Tcp.run_timers mem s now = ok polled)
    (puts : PutsOff mem now polled logged next) :
    ∀ nm x t seq syn, .host (.conn nm x) ∈ logged → x.ev ≠ .entry (.lowerDeferred t seq syn) := by
  obtain ⟨_, _, ran, after, -⟩ := run_timers_keeps_settle now rel
  cases Library.ok_inj (run.symm.trans ran)
  obtain ⟨at_, places, settled⟩ := rel.run_timers_settles run
  suffices all : (∃ l h, TcpRel mem laws config key cookieKey deviceMtu next l h) ∧
      SettledUpTo mem now at_ places places.val next ∧
      ∀ nm x t seq syn, .host (.conn nm x) ∈ logged → x.ev ≠ .entry (.lowerDeferred t seq syn) from all.2.2
  induction puts with
  | none => exact ⟨⟨_, _, after⟩, settled, by simp⟩
  | again _ prepared deferred earlier =>
    obtain ⟨⟨_, _, rel⟩, settled, none_⟩ := earlier
    refine ⟨⟨_, _, (rel.prepare_deferred_steps prepared deferred).choose_spec.2.1⟩,
      settled.put_off rel prepared deferred, fun nm x t seq syn logged => ?_⟩
    exact (List.mem_append.mp logged).elim (none_ nm x t seq syn) (settled.starts_none rel prepared nm x t seq syn)

end TcpTop
