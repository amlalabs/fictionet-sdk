import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Lemmas.LetGo.NoneLate
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.SettleSpec

/-! # When the layer below lets go

RFC 9293 3.8.6.3 (MUST-40), for the time after `Layer::unblocked`: the host wakes at once or before an ACK
it owes is 500 ms late, and once `prepare` has no segment left none is. Both under every reading of the
log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' free : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle}

/-- The host the layer below let go of wakes at once, or before an ACK it owes is 500 ms late. -/
theorem let_go_wakes (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok free) {w : U64}
    (wakes : (tcpTakes mem).LayerInst.wake free = ok w) :
    w = 0#u64 ∨ ∀ cs, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey) → NoneLateIn (project l) cs w.val := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨_, run', after⟩ := TcpLayerTopTimersDeferred.unblocked_step inv.toRel
  obtain rfl := Library.ok_inj (run.symm.trans run')
  exact wakes_in_time after (TcpEffect.Tcp.layer_unblocked_free run) wakes

/-- Asked for its segments until it has none, it owes no ACK of 500 ms or more. -/
theorem let_go_sends (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok free) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare free now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h) (cs : Nat → List (Inc Msg))
    (reads : HostReads (tcpNamedConfigOf (config.after (l ++ es)).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey)) :
    NoneLateIn (project (l ++ es)) cs ((tcpForm config key cookieKey deviceMtu).clock l now) := by
  have sizes := rel.sizes_kept rel'
  obtain ⟨kept, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨_, run', after⟩ := TcpLayerTopTimersDeferred.unblocked_step inv.toRel
  obtain rfl := Library.ok_inj (run.symm.trans run')
  have clock : (tcpForm config key cookieKey deviceMtu).clock l now = max free.clock.val (callTime now) := by
    rw [tcpForm, settle_clock_host kept.allowed.2, Rfc.clock, after.clock_inv.clock_eq, max_comm]
  rw [clock]
  rw [sizes, project_append] at inv' reads
  rw [project_append]
  exact prepare_leaves_none_late after (TcpEffect.Tcp.layer_unblocked_free run) none_ inv'.toRel cs reads

end TcpTop
