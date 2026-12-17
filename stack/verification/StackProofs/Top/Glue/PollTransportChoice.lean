import StackProofs.Top.Glue.PollReach

/-! Replay the scheduler's transport selection before a joined prepare. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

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

/-- Address the transport chosen by native poll before replaying an ordinary prepare. -/
def pollTransportChoiceApi {Q A : Type} (api : Api Layers Q A) :
    Api Layers (Sum Q layer.Turn) (Sum A Unit) where
  admits s request := match request with
    | .inl q => api.admits s q
    | .inr _ => True
  call s now request := match request with
    | .inl q => do
      let (answer, next) ← api.call s now q
      ok (Sum.inl (β := Unit) answer, next)
    | .inr turn => ok (.inr (), chooseTransport s turn)

theorem choose_transport_reaches {Q A : Type} {api : Api Layers Q A}
    {initial s : Layers} (run : PollReach tcp udp (pollTransportChoiceApi api) initial s)
    (tick : U64) (turn : layer.Turn) :
    PollReach tcp udp (pollTransportChoiceApi api) initial (chooseTransport s turn) :=
  Reach.call (now := tick) (q := .inr turn) run trivial rfl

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

/-- A proof on old runs extends to selections that preserve the same property. -/
theorem poll_transport_choice_invariant {Q A : Type} {api : Api Layers Q A}
    {initial s : Layers} {Invariant : Layers → Prop}
    (run : PollReach tcp udp (pollTransportChoiceApi api) initial s)
    (start : Invariant initial)
    (keeps : ∀ {pre post}, PollReach tcp udp api pre post → Invariant pre → Invariant post)
    (choose : ∀ pre turn, Invariant pre → Invariant (chooseTransport pre turn)) :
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
    | inr turn =>
      simp [pollTransportChoiceApi] at called
      obtain ⟨_, rfl⟩ := called
      exact choose pre turn live
  | pull pulled => exact keeps (.pull .start pulled) live
  | pulledRefused pulled back refused => exact keeps (.pulledRefused .start pulled back refused) live
  | want wanted => exact keeps (.want .start wanted) live
  | prepare prepared => exact keeps (.prepare .start prepared) live
  | emit prepared sized emitted => exact keeps (.emit .start prepared sized emitted) live
  | unsent prepared refused => exact keeps (.unsent .start prepared refused) live
  | deferred prepared deferred => exact keeps (.deferred .start prepared deferred) live
  | wrap header fits sized wrapped => exact keeps (.wrap .start header fits sized wrapped) live

#print axioms choose_transport_reaches
#print axioms with_transport_choice
#print axioms poll_transport_choice_invariant

end StackGlue.Poll
