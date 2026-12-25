import CallTime
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollReach

/-! Replay the two steps of poll's own schedule: the transport selected before a joined prepare,
and the end of the reassemblies past their deadline when the device is full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- A transport selection changes the scheduling control alone. -/
def chooseTransport (s : Layers) (turn : layer.Turn) : Layers :=
  { s with upper := { s.upper with turn } }

/-- Use the same selected transport in the proof's concrete view. -/
def EgressState.chooseTransport (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    (turn : layer.Turn) : EgressState R MB D TM UM TE UE B G C O U P Rows Addr :=
  { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with turn } } }

/-- The selected point keeps the two views related, including the actual TCP row table. -/
def EgressPoint.chooseTransport (p : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr)
    (turn : layer.Turn) : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr :=
  { p with concrete := p.concrete.chooseTransport turn, joined := StackGlue.Poll.chooseTransport p.joined turn }

theorem RelatedByRows.chooseTransport
    {p : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {rowOps : layer.Rows C (fictionet_layer_tcp.conn.Conn B G)}
    (related : RelatedByRows rowOps p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (turn : layer.Turn) :
    RelatedByRows rowOps (p.chooseTransport turn).concrete.ifaceState
      (p.chooseTransport turn).concrete.sockets (p.chooseTransport turn).control
      (p.chooseTransport turn).joined := by
  refine ⟨related.1, ?_⟩
  exact congrArg (fun point => StackGlue.Poll.chooseTransport point turn) related.2

/-- The joined layers with IP's part replaced. -/
def joinedWithIp (s : Layers) (ip : StackEffect.StackIp R MB) : Layers :=
  { s with lower := { s.lower with upper := ip } }

/-- The point with IP's part replaced in both views. -/
def EgressPoint.withIp (p : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr)
    (ip : StackEffect.StackIp R MB) : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr :=
  { p with concrete := p.concrete.withIp ip, joined := joinedWithIp p.joined ip }

theorem RelatedByRows.withIp
    {p : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {rowOps : layer.Rows C (fictionet_layer_tcp.conn.Conn B G)}
    (related : RelatedByRows rowOps p.concrete.ifaceState p.concrete.sockets p.control p.joined)
    (ip : StackEffect.StackIp R MB) :
    RelatedByRows rowOps (p.withIp ip).concrete.ifaceState
      (p.withIp ip).concrete.sockets (p.withIp ip).control (p.withIp ip).joined :=
  ⟨related.1, congrArg (fun point => joinedWithIp point ip) related.2⟩

/-- IP's part of the joined layers is the stack's own. -/
theorem RelatedByRows.ip_eq
    {p : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {rowOps : layer.Rows C (fictionet_layer_tcp.conn.Conn B G)}
    (related : RelatedByRows rowOps p.concrete.ifaceState p.concrete.sockets p.control p.joined) :
    p.joined.lower.upper = p.concrete.ifaceState.stack.ip :=
  congrArg (fun point : Layers => point.lower.upper) related.2

/-- What poll itself asks of the joined layers between two layer calls. -/
inductive PollScheduleCall where
  /-- The transport whose turn it is. -/
  | turn (turn : layer.Turn)
  /-- The end of the reassemblies past their deadline at `tick`. -/
  | expire (tick : U64)

/-- Address the transport chosen by native poll before replaying an ordinary prepare. -/
def pollTransportChoiceApi {Q A : Type} (api : Api Layers Q A) :
    Api Layers (Sum Q PollScheduleCall) (Sum A Unit) where
  admits s request := match request with
    | .inl q => api.admits s q
    | .inr (.turn _) => True
    | .inr (.expire tick) => s.lower.upper.host.now.val ≤ callTime tick
  call s now request := match request with
    | .inl q => do
      let (answer, next) ← api.call s now q
      ok (Sum.inl (β := Unit) answer, next)
    | .inr (.turn turn) => ok (.inr (), chooseTransport s turn)
    | .inr (.expire tick) =>
      if tick = now then do
        let ip ← fictionet_layer_ip.Ip.expire (ipMem R MB) s.lower.upper tick
        ok (.inr (), joinedWithIp s ip)
      else ok (.inr (), s)

theorem choose_transport_reaches {Q A : Type} {api : Api Layers Q A}
    {initial s : Layers} (run : PollReach tcp udp (pollTransportChoiceApi api) initial s)
    (tick : U64) (turn : layer.Turn) :
    PollReach tcp udp (pollTransportChoiceApi api) initial (chooseTransport s turn) :=
  Reach.call (now := tick) (q := .inr (.turn turn)) run trivial rfl

/-- The API can end the reassemblies past their deadline from every state whose IP clock the
call does not set back. -/
def ReplaysExpire (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) : Prop :=
  ∀ {s : Layers} {ip : StackEffect.StackIp R MB} {tick : U64},
    s.lower.upper.host.now.val ≤ callTime tick →
    fictionet_layer_ip.Ip.expire (ipMem R MB) s.lower.upper tick = ok ip →
    PollReach tcp udp api s (joinedWithIp s ip)

theorem transport_choice_replays_expire {Q A : Type} (api : Api Layers Q A) :
    ReplaysExpire tcp udp (pollTransportChoiceApi api) := by
  intro s ip tick clock ended
  refine Reach.call (now := tick) (q := .inr (.expire tick)) (x := .inr ()) .start clock ?_
  simp [pollTransportChoiceApi, ended]

/-- The end of the overdue reassemblies in the stack is a step of the joined layers. -/
theorem lower_expire_history {Q A : Type} {api : Api Layers Q A}
    {point : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {rowOps : layer.Rows C (fictionet_layer_tcp.conn.Conn B G)} {ip : StackEffect.StackIp R MB}
    (replays : ReplaysExpire tcp udp api)
    (related : RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (clock : point.concrete.ifaceState.stack.ip.host.now.val ≤ callTime point.concrete.ifaceState.stack.last_now)
    (ended : fictionet_layer_ip.Ip.expire (ipMem R MB) point.concrete.ifaceState.stack.ip
      point.concrete.ifaceState.stack.last_now = ok ip) :
    PollReach tcp udp api point.joined (point.withIp ip).joined := by
  rw [← related.ip_eq] at clock ended
  exact replays clock ended

/-- Existing call witnesses still replay in the API that also records selection. -/
theorem with_transport_choice {Q A : Type} {api : Api Layers Q A}
    {initial s : Layers} (run : PollReach tcp udp api initial s) :
    PollReach tcp udp (pollTransportChoiceApi api) initial s := by
  refine run.oneCall (P := PollReach tcp udp (pollTransportChoiceApi api) initial) .start ?_
  intro _ _ tick _ reached step
  cases step with
  | arrive arrived fresh => exact .arrive reached arrived fresh
  | refused arrived back refused => exact .refused reached arrived back refused
  | release arrived released => exact .release reached arrived released
  | heldRefused arrived held back refused released =>
    exact .heldRefused reached arrived held back refused released
  | @call _ request answer admitted called =>
    refine .call (now := tick) (q := .inl request) (x := .inl answer) reached admitted ?_
    simp [pollTransportChoiceApi, called]
  | pull pulled => exact .pull reached pulled
  | pulledRefused pulled back refused => exact .pulledRefused reached pulled back refused
  | want wanted => exact .want reached wanted
  | prepare prepared => exact .prepare reached prepared
  | emit prepared sized emitted => exact .emit reached prepared sized emitted
  | unsent prepared refused => exact .unsent reached prepared refused
  | deferred prepared deferred => exact .deferred reached prepared deferred
  | wrap header fits sized wrapped => exact .wrap reached header fits sized wrapped

/-- A proof on old runs extends to the steps of the schedule that preserve the same property. -/
theorem poll_transport_choice_invariant {Q A : Type} {api : Api Layers Q A}
    {initial s : Layers} {Invariant : Layers → Prop}
    (run : PollReach tcp udp (pollTransportChoiceApi api) initial s)
    (start : Invariant initial)
    (keeps : ∀ {pre post}, PollReach tcp udp api pre post → Invariant pre → Invariant post)
    (choose : ∀ pre turn, Invariant pre → Invariant (chooseTransport pre turn))
    (expire : ∀ {pre ip tick}, pre.lower.upper.host.now.val ≤ callTime tick →
      fictionet_layer_ip.Ip.expire (ipMem R MB) pre.lower.upper tick = ok ip →
      Invariant pre → Invariant (joinedWithIp pre ip)) :
    Invariant s := by
  refine run.oneCall start ?_
  intro pre post tick kind live step
  cases step with
  | arrive arrived fresh => exact keeps (.arrive .start arrived fresh) live
  | refused arrived back refused => exact keeps (.refused .start arrived back refused) live
  | release arrived released => exact keeps (.release .start arrived released) live
  | heldRefused arrived held back refused released =>
    exact keeps (.heldRefused .start arrived held back refused released) live
  | @call _ request answer admitted called =>
    cases request with
    | inl q =>
      change (do
        let (answer, next) ← api.call pre tick q
        ok (Sum.inl (β := Unit) answer, next)) = _ at called
      obtain ⟨⟨answer', post'⟩, replayed, returned⟩ := Library.bind_ok_inv called
      have same : post' = post := congrArg Prod.snd (Library.ok_inj returned)
      exact same ▸ keeps (.call .start admitted replayed) live
    | inr request =>
      cases request with
      | turn turn =>
        simp [pollTransportChoiceApi] at called
        obtain ⟨_, rfl⟩ := called
        exact choose pre turn live
      | expire tick' =>
        simp only [pollTransportChoiceApi] at called
        split at called
        · obtain ⟨ip, ended, returned⟩ := Library.bind_ok_inv called
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj returned
          exact expire admitted ended live
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj called
          exact live
  | pull pulled => exact keeps (.pull .start pulled) live
  | pulledRefused pulled back refused => exact keeps (.pulledRefused .start pulled back refused) live
  | want wanted => exact keeps (.want .start wanted) live
  | prepare prepared => exact keeps (.prepare .start prepared) live
  | emit prepared sized emitted => exact keeps (.emit .start prepared sized emitted) live
  | unsent prepared refused => exact keeps (.unsent .start prepared refused) live
  | deferred prepared deferred => exact keeps (.deferred .start prepared deferred) live
  | wrap header fits sized wrapped => exact keeps (.wrap .start header fits sized wrapped) live

#print axioms choose_transport_reaches
#print axioms transport_choice_replays_expire
#print axioms with_transport_choice
#print axioms poll_transport_choice_invariant

end StackGlue.Poll
