import TcpLayer.Top.Wake.RowWakes
import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.LastMoved
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.Override

/-! # At rest, text whose override timeout ran out was put off

The arm `TcpLate.override`, in a stack that stood between two calls and rests at `t`. Text has waited for a larger window for
more than a second (RFC 9293 3.8.6.2.1), and no ECN-Echo holds the connection (RFC 3168 6.1.2). TCP's wake is then by `t`
(`TcpTop.wake_by_override`), unless the layer below put the connection off (`TcpTop.PutOff`). The wait runs from

* a segment that came and left the text waiting (`TcpTop.text_since_of_arrival`), or
* a time not before the stack's clock, as that of a question for the next poll is (`TcpTop.text_since_now`), or
* a poll of the program that left the text waiting (`TextSincePolls`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

theorem late_override_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ ∃ since k, k ≤ (entries log).length ∧
        (∀ j, k ≤ j → j ≤ (entries log).length → Waits c.agreed ((entries log).take j) ∧
          0 < queued c.agreed ((entries log).take j) ∧
          zeroWindowRegime c.agreed (proj ((entries log).take j)) = false) ∧
        (state.ifaceState.stack.last_now.val ≤ since ∨
          (∃ before, (since, before) ∈ g.polledAt ∧
            ConnectionNow codeOffsets s before nm fun _ then_ => entries then_ = (entries log).take k) ∨
          ∃ x more, 0 < k ∧ (entries log)[k - 1]? = some (.received x more) ∧ x.t ≤ since) ∧
        since + 1000 + 2 ≤ t ∧ ¬ EcnHeld c.agreed (entries log) t) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  refine not_due_at_rest stood rest late fun {w _ _ _} run named reads now_ took ⟨live, since, k, long, stands, from_, over, free⟩ => ?_
  have rel := stood.with_.reached.tcp.1
  have scale := fun syn others came => (took syn others came).2
  have stood_ := And.intro long fun j low high => (stands j low high).imp_left waits_in_tcp
  have waits := stood_.2 _ long le_rfl
  rw [List.take_length] at waits
  have clock := stood.tcp_clock
  have early := stood.clock_early
  obtain ⟨start, by_, seen, text⟩ | soon | put :
      (∃ start, start ≤ since ∧ start ≤ state.ifaceState.stack.last_now.val ∧
        TcpTop.TextSince p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
          (tcpNameId nm) start) ∨ w.val ≤ state.sockets.tcp.host.clock.val ∨
        TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
          (tcpNameId nm) := by
    rcases from_ with later | ⟨before, polled, _, _, _, named₀, reads₀, then_, -, same⟩ | ⟨x, more, some_, came, by_⟩
    · exact (TcpTop.text_since_now rel (TcpTop.row_wakes rel run) reads named now_ live (option := codeOffsets.option) (fun _ _ => rfl) scale
        waits).imp_left fun text => ⟨_, clock.trans later, clock, text⟩
    · obtain ⟨clock, ⟨_, _, rel₀⟩, es, grown, texts⟩ := stood.texts.polls since before polled
      rw [tcpHost_code, codeOffsets_cookie, stood.with_.holds.tcp, stood.with_.holds.mtu, stood.with_.holds.tcpKey,
        stood.with_.holds.cookieKey] at reads₀
      rw [grown] at rel reads named now_
      exact .inl ⟨since, le_rfl, clock, texts _ (.of_seen rel₀ rel reads named now_ live (option := codeOffsets.option)
        (fun _ _ => rfl) scale reads₀ named₀ then_ same stood_)⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
      exact .inl ⟨x.t, by_, ((TcpTop.log_by_clock rel reads named now_).2.1 x more (List.mem_of_getElem? came)).trans clock,
        TcpTop.text_since_of_arrival rel reads named now_ live (option := codeOffsets.option) (fun _ _ => rfl) scale
          stood_ came⟩
  · obtain ⟨before, middle⟩ := stood.tcp_form_clock rest
    have := U64.max_eq
    rcases TcpTop.wake_by_override rel (TcpTop.row_wakes rel run) reads named now_ live (option := codeOffsets.option) (fun _ _ => rfl) scale waits
      text (t := t) (by omega) fun hold => free (ecnHeld_of_hold hold (by linarith)) with soon | put
    · exact (TcpTop.wake_set_by_override rel (TcpTop.row_wakes rel run) middle reads named now_ live (option := codeOffsets.option)
        (fun _ _ => rfl) scale waits text (by omega)).imp_left fun set_ => ⟨soon.trans (max_le before le_rfl), set_⟩
    · exact .inr put
  · have := rest.clock
    exact .inl (by omega)
  · exact .inr put

end StackAccept
