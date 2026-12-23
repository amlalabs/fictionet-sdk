import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.Quiet

/-! # An ACK owed for 500 ms waits for the layer below

RFC 9293 3.8.6.3 (MUST-40). After a `prepare` that has no segment, at any time and under every reading of
the log: what came 500 ms ago or more and is not acknowledged was put off by the layer below at this same
time. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle}

theorem late_ack_waits_below
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project (l ++ es)))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    {i : Nat} {x : Rx} {more : RecvMore} (came : (entries log)[i]? = some (.received x more))
    (owes : needsAck c.agreed (proj ((entries log).take i)) x = true)
    (over : x.t + ackDelayMs ≤ (tcpForm config key cookieKey deviceMtu).clock l now)
    (none_after : ∀ j t more, i < j → (entries log)[j]? = some (.sent t more) →
      acksRx c.agreed (proj ((entries log).take i)) x t = false) :
    Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es) := by
  rw [clock_of_rel rel] at over ⊢
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨member, rfl⟩ := open_now reads named now_
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  obtain ⟨at_, before⟩ := proj_at came (x := .received x) rfl
  refine late_ack_waits inv.toRel none_ inv'.toRel reads named member live ⟨at_, ?_, fun k t later sent => ?_⟩ over
  · exact (congrArg (needsAck c.agreed · x) before).trans owes
  · obtain ⟨j, e, from_, there, event⟩ := of_proj_at (i := i) sent (Nat.le_of_lt later)
    obtain ⟨more', rfl⟩ : ∃ more', e = .sent t more' := by
      have shape := trace.1 e (List.mem_of_getElem? there)
      cases e with
      | sent t' more' => cases event; exact ⟨_, rfl⟩
      | wire e' => cases event; exact shape.elim
      | user _ call => cases call <;> cases event
      | _ => cases event
    have ne : i ≠ j := by rintro rfl; rw [came] at there; cases there
    exact (congrArg (acksRx c.agreed · x t) before).trans (none_after j t more' (by omega) there)

end TcpTop
