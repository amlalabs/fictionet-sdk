import TcpLayer.Lemmas.NoHangs.MssLeft
import TcpLayer.Lemmas.Timers.Burst.Host.ChooseLenRetryBurstLe
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # `prepare` does not raise `mssLeft`

`prepare_mssLeft_le`: `Tcp::prepare` (lib.rs) writes the rows only through
`choose_len`, whose walk (`offer`: tick, idle restart, plan, reset moved to
the owed ring; the deferral marks cleared) keeps every row's send MSS and
moves no row into a state with its four-tuple (`choose_len_retryBurst_le`,
its `mssBudget` part). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `prepare` leaves the rows `choose_len` left. -/
theorem prepare_rows {s s₁ : Tcp M Bf Rn Rw Ow} {now : U64} {o}
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (o, s₁)) :
    ∃ o' s1, Tcp.choose_len mem s now = ok (o', s1) ∧ s₁.rows = s1.rows := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
    ok (o, s₁) at hprep
  obtain ⟨o', chosen⟩ := ((TcpEffect.Tcp.prepare_effect mem s now _ _).mp hprep).chosen_len
  exact ⟨o', s₁, chosen, rfl⟩

/-- `prepare` keeps every connected row's send MSS, or lowers it, and connects no row. -/
theorem prepare_mssLeft_le {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) {o}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (o, s₁)) :
    mssLeft mem s₁ ≤ mssLeft mem s := by
  obtain ⟨o', s1, hcl, hrows⟩ := prepare_rows hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  obtain ⟨_, _, hm, _⟩ := TcpLayerTopTimersBurstHost.choose_len_retryBurst_le mem laws s s1 now n o'
    hcnt rel.clock_inv.deferred_clock
    (fun _ _ hi hr => TcpLayerTopTimersQuiet.quietRowWf_of_rel rel.toRel ⟨n, hcnt, hi, hr⟩)
    rel.clock_inv.clock_lt_far hcl
  rw [mssLeft_eq, mssLeft_eq]
  unfold mssBudget at hm ⊢
  rw [hrows]
  exact hm

end TcpLayerNoHangs
