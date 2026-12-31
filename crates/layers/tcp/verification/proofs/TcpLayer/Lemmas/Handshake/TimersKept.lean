import TcpLayer.Inv.TopInv.TimersKept
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers

/-! # The kept timers across an arrival

Before a SYN of the peer is taken no timer reads the agreed values, so the SYN may settle them
(`TimerRunsWhileKept.of_arrival`, and `TimerRunsWhileKept.of_listen` for a listener). What the host logs of itself in an arrival keeps no segment (`internal_keeps_none`). -/

open TcpProtoSpec.HostForm TcpLayerTopInv
open TcpLayerTopDataHostBurst (IsInternalConnEv)

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)} {nm t : Nat} {a a' : Agreed}
  {log : List (Entry Msg)}

private theorem retryRuns_same (same : TcpLayerTopAgreedSameBase.Same a a' (proj log)) :
    retryRuns a' log = retryRuns a log := by
  rw [retryRuns, retryRuns, TcpLayerTopAgreedSameUserTimers.earliestRtoPosition_same a a' same,
    TcpLayerTopAgreedSameUserTimers.windowWaits_same a a' same,
    TcpLayerTopAgreedSameUserTimers.windowProbesAnswer_same a a' same]

private theorem retryRuns_noProc (none_ : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj log)) :
    retryRuns a' log = retryRuns a log := by
  rw [retryRuns, retryRuns, TcpLayerTopHandshakeSynSentAgreedUserTimers.earliestRtoPosition_noProc a a' none_,
    TcpLayerTopHandshakeSynSentAgreedUserTimers.windowWaits_noProc a none_,
    TcpLayerTopHandshakeSynSentAgreedUserTimers.windowWaits_noProc a' none_, Bool.false_and, Bool.false_and]

/-- The record an arrival reaches goes on. Once a SYN of the peer is taken its agreed values stay, and before that no
timer reads them. -/
theorem TimerRunsWhileKept.of_arrival {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag} (kept : TimerRunsWhileKept cs l)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies) (named : nm ∈ names (toHostLog l))
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {more : List (Ev Msg)} (before : cs nm = init ++ [inc])
    (after : cs' nm = init ++ [inc'])
    (agreed : (peerSyn inc.proto).isSome = true → TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto)
    (carried : inc'.carried = inc.carried) (own : inc'.own = inc.own ++ more)
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n) : TimerRunsWhileKept cs' l := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc (by rw [before]; simp)
  refine kept.last before after (TcpLayerTopRecoverable.subLog_length_last reads named before) carried own
    (fun evs ⟨rest, same⟩ => ?_) other
  have head : entries evs <+: entries inc.log := ⟨entries rest, by rw [← same, TcpLayerTopDataRfc.entries_append]⟩
  cases syn : peerSyn inc.proto with
  | some => exact retryRuns_same (TcpLayerTopAgreedSameRttFns.same_proj_prefix head (agreed (by rw [syn]; rfl)))
  | none =>
    exact retryRuns_noProc
      (TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_proj_prefix head
        (TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none trace.events_ok syn))

/-- The record of a listener goes on, with the agreed values its SYN settles. -/
theorem TimerRunsWhileKept.of_listen (kept : TimerRunsWhileKept cs l) {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {more : List (Ev Msg)} (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (length : (subLog nm (toHostLog l)).length = TcpLayerTopRecoverable.total init + inc.own.length)
    (silent : inc.proto = []) (carried : inc'.carried = inc.carried) (own : inc'.own = inc.own ++ more)
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n) : TimerRunsWhileKept cs' l :=
  kept.last before after length carried own (fun evs ⟨rest, same⟩ =>
    retryRuns_noProc
      (TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_proj_prefix
        ⟨entries rest, by rw [← same, TcpLayerTopDataRfc.entries_append]⟩
        (show TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto by rw [silent]; exact fun _ inside => nomatch inside))) other

/-- What the host logs of itself keeps no segment. -/
theorem internal_keeps_none (internal : ∀ e ∈ es, IsInternalConnEv nm t e) (nm' : Nat) (pair : Lookup.Pair Address)
    (tx : Tx) (more : SendMore) (reason : IpRefusal) : .unsentSeg nm' pair tx more reason false ∉ es := by
  intro member
  rcases internal _ member with ⟨_, same, -⟩ | ⟨_, same⟩ | ⟨_, same⟩ <;> cases same

end TcpProtoSpec.HostCalls
