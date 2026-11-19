import TcpIpAgreement

/-!
# The UDP face of the IP/transport seam, over the seam's state

Unit A3 of the full-stack plan
(`crm/ideas/full-stack-proof-plan-fable-20261119.md`, "UDP at the IP
boundary"). `UdpIpAgreement` (package `specs/agreement/udp-ip`) holds what
the face does to one item and what that means against `IpSpec` and
`UdpSpec`. The seam's spec (`TcpIpAgreement.Seam`, unit A1) is built on
those functions. This file reads the seam's state and says what the UDP
face means in every state the seam reaches.

1. **What a step does to the handle rule** (`Effect`): every step of the
   seam, from IP, from the TCP host, from UDP, and every pull, is one of six
   cases.
2. **The handles** (`Hold`, `held_passed`, `held_given`): the deliveries the
   seam freed that it had passed to UDP, then the ones it still holds, are
   in arrival order the deliveries it passed to UDP. It holds a handle only
   for a datagram it gave UDP or holds for it.
3. **The sends** (`Sends`, `sent`): the UDP sends the seam gave IP or holds
   for it are, one for one and in order, `UdpIpAgreement.ipSend` of the
   sends UDP gave it.
4. **`released`**: when UDP gives a verdict only for a datagram it has taken
   (`Ordered`), no verdict is lost: the deliveries freed, their freeing
   messages and UDP's verdicts line up (`Log`). A delivery not passed to UDP
   is released; the delivery at each verdict's position is freed by that
   verdict, with Port Unreachable for a Port Unreachable request and a
   release for a release; and the seam holds exactly the passed deliveries
   after the last verdict.
5. **`free`**: the seam's UDP face and any machine above it never wait on
   each other (`Machines.Spec.Free`).
-/
open Aeneas.Std
open Machines

namespace UdpIpAgreement.Face

open TcpIpAgreement (portUnreachable Frees initializingOf)
open TcpIpAgreement.Seam (State Input deliveryOf freeing deliver fromBelow FromTcp verdictOn
  udpSend respond fromUdp transition tick udpOut tcpOut downOut udpSpec UdpUp SpecInv)

/-! ## What the handle rule reads -/

/-- The deliveries the seam took from IP, in order. -/
def taken (a : State) : List Delivery := a.below.filterMap deliveryOf

/-- The seam passes this delivery to UDP as a datagram. -/
def isPassed (cfg : IpSpec.Config) (d : Delivery) : Bool := (datagramOf cfg d).isSome

/-- UDP's verdict on a datagram: a Port Unreachable request or a release. -/
def isVerdict : UdpSpec.IpOutput → Bool
  | .portUnreachable _ => true
  | .release => true
  | _ => false

/-- The message a verdict frees a delivery with (RFC 1122 4.1.3.1 for the
Port Unreachable request). -/
def verdictMsg : UdpSpec.IpOutput → Delivery → IpSpec.Message
  | .portUnreachable _ => portUnreachable
  | _ => IpSpec.Message.releaseDelivery

/-- The verdicts UDP gave the seam, in order. -/
def verdicts (a : State) : List UdpSpec.IpOutput := a.udpAbove.filter isVerdict

/-- A UDP send among IP's messages. -/
def udpSendOf : IpSpec.Message → Option IpSpec.Send
  | .send r => if r.protocol = 17 then some r else none
  | _ => none

/-- A send among UDP's requests. -/
def outgoingOf : UdpSpec.IpOutput → Option UdpSpec.Outgoing
  | .send o => some o
  | _ => none

/-- The seam's send request for UDP's datagram. -/
def seamSend (o : UdpSpec.Outgoing) : IpSpec.Send := ipSend o (initializingOf o)

/-- A datagram among UDP's inputs. -/
def datagramUp : UdpSpec.IpInput → Option UdpSpec.Datagram
  | .datagram p => some p
  | .icmp _ => none

/-- The handles: the deliveries passed to UDP and since freed, then the ones
still held, are in arrival order the deliveries passed to UDP. -/
def Hold (cfg : IpSpec.Config) (a : State) : Prop :=
  a.freed.filter (isPassed cfg) ++ a.held = (taken a).filter (isPassed cfg)

/-- The sends: the UDP sends given to IP or held for it are, one for one and
in order, the seam's requests for the sends UDP gave. -/
def Sends (a : State) : Prop :=
  a.allDown.filterMap udpSendOf = (a.udpAbove.filterMap outgoingOf).map seamSend

/-- The deliveries freed, the messages that freed them and UDP's verdicts,
lined up. A delivery not passed to UDP is released, with no verdict. A
delivery passed to UDP is freed by the next verdict, with that verdict's
message. -/
inductive Log (cfg : IpSpec.Config) :
    List Delivery → List IpSpec.Message → List UdpSpec.IpOutput → Prop
  | nil : Log cfg [] [] []
  | released {d : Delivery} {fs : List Delivery} {ms : List IpSpec.Message} {vs : List UdpSpec.IpOutput} :
      isPassed cfg d = false → Log cfg fs ms vs →
      Log cfg (d :: fs) (IpSpec.Message.releaseDelivery d :: ms) vs
  | judged {d : Delivery} {w : UdpSpec.IpOutput} {fs : List Delivery} {ms : List IpSpec.Message}
      {vs : List UdpSpec.IpOutput} :
      isPassed cfg d = true → isVerdict w = true → Log cfg fs ms vs →
      Log cfg (d :: fs) (verdictMsg w d :: ms) (w :: vs)

/-- No verdict was lost: the freeing log pairs every verdict UDP gave. -/
def Tight (cfg : IpSpec.Config) (a : State) : Prop :=
  Log cfg a.freed (a.allDown.filter freeing) (verdicts a)

/-- UDP has given a verdict only for a datagram the seam gave it. In a
stack this is UDP's side: it gives one verdict for each datagram it takes
(unit U1, `UdpSpec.run_one_verdict_each`), and what it takes is what the
seam gave. -/
def Ordered (a : State) : Prop :=
  (verdicts a).length ≤ (a.udpUp.filterMap datagramUp).length

/-! ## The log -/

theorem frees_verdictMsg (w : UdpSpec.IpOutput) (d : Delivery) : Frees d (verdictMsg w d) := by
  cases w with
  | release => exact .inl rfl
  | portUnreachable _ => exact .inr rfl
  | advise _ => exact .inl rfl
  | send _ => exact .inl rfl

theorem freeing_verdictMsg (w : UdpSpec.IpOutput) (d : Delivery) : freeing (verdictMsg w d) = true :=
  (TcpIpAgreement.Seam.frees_freeing (frees_verdictMsg w d)).1

theorem udpSendOf_verdictMsg (w : UdpSpec.IpOutput) (d : Delivery) : udpSendOf (verdictMsg w d) = none := by
  rcases frees_verdictMsg w d with h | h
  · rw [h]
    rfl
  · rw [h]
    unfold portUnreachable
    split <;> rfl

theorem outgoingOf_verdict {w : UdpSpec.IpOutput} (v : isVerdict w = true) : outgoingOf w = none := by
  cases w with
  | release => rfl
  | portUnreachable _ => rfl
  | advise _ => rfl
  | send _ => cases v

theorem Log.append {cfg : IpSpec.Config} {f₁ f₂ : List Delivery} {m₁ m₂ : List IpSpec.Message}
    {v₁ v₂ : List UdpSpec.IpOutput} (h₁ : Log cfg f₁ m₁ v₁) (h₂ : Log cfg f₂ m₂ v₂) :
    Log cfg (f₁ ++ f₂) (m₁ ++ m₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil => exact h₂
  | released hp _ ih => exact .released hp ih
  | judged hp v _ ih => exact .judged hp v ih

/-- Each freed delivery has its own freeing message, as the seam's own
invariant says (`TcpIpAgreement.Seam.released`). -/
theorem Log.frees {cfg : IpSpec.Config} {fs : List Delivery} {ms : List IpSpec.Message}
    {vs : List UdpSpec.IpOutput} (h : Log cfg fs ms vs) : List.Forall₂ Frees fs ms := by
  induction h with
  | nil => exact .nil
  | released _ _ ih => exact .cons (.inl rfl) ih
  | judged _ _ _ ih => exact .cons (frees_verdictMsg _ _) ih

/-- The freed deliveries that were passed to UDP are as many as the
verdicts. -/
theorem Log.judged_length {cfg : IpSpec.Config} {fs : List Delivery} {ms : List IpSpec.Message}
    {vs : List UdpSpec.IpOutput} (h : Log cfg fs ms vs) :
    (fs.filter (isPassed cfg)).length = vs.length := by
  induction h with
  | nil => rfl
  | released hp _ ih =>
    rw [List.filter_cons_of_neg (by simp [hp])]
    exact ih
  | judged hp _ _ ih =>
    rw [List.filter_cons_of_pos hp]
    exact congrArg (· + 1) ih

/-- Every entry of the log's third list is a verdict. -/
theorem Log.all_verdicts {cfg : IpSpec.Config} {fs : List Delivery} {ms : List IpSpec.Message}
    {vs : List UdpSpec.IpOutput} (h : Log cfg fs ms vs) : ∀ w ∈ vs, isVerdict w = true := by
  induction h with
  | nil => intro w hw; cases hw
  | released _ _ ih => exact ih
  | judged _ v _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact v
    · exact ih w hw

/-! ## What one step does -/

/-- What a step of the seam, or a pull of one of its outlets, does to what
the handle rule and the sends read. -/
inductive Effect (cfg : IpSpec.Config) (a a' : State) : Prop
  /-- Nothing of UDP's: no delivery taken, none freed or held, no request of
  UDP's; the messages queued for IP free nothing and are no UDP send. -/
  | other (ms : List IpSpec.Message) (hb : taken a' = taken a) (hf : a'.freed = a.freed)
      (hh : a'.held = a.held) (hd : a'.allDown = a.allDown ++ ms)
      (hw : a'.udpAbove = a.udpAbove)
      (hm : ∀ m ∈ ms, freeing m = false ∧ udpSendOf m = none)
  /-- A delivery taken, passed to UDP and held. -/
  | passedUp (d : Delivery) (hp : isPassed cfg d = true) (hb : taken a' = taken a ++ [d])
      (hf : a'.freed = a.freed) (hh : a'.held = a.held ++ [d]) (hd : a'.allDown = a.allDown)
      (hw : a'.udpAbove = a.udpAbove)
  /-- A delivery taken that is not passed to UDP, released in the same step. -/
  | releasedNow (d : Delivery) (hp : isPassed cfg d = false) (hb : taken a' = taken a ++ [d])
      (hf : a'.freed = a.freed ++ [d]) (hh : a'.held = a.held)
      (hd : a'.allDown = a.allDown ++ [IpSpec.Message.releaseDelivery d])
      (hw : a'.udpAbove = a.udpAbove)
  /-- A request of UDP's that is no verdict: a send or advice. -/
  | request (w : UdpSpec.IpOutput) (m : IpSpec.Message) (nv : isVerdict w = false)
      (hb : taken a' = taken a) (hf : a'.freed = a.freed) (hh : a'.held = a.held)
      (hd : a'.allDown = a.allDown ++ [m]) (hw : a'.udpAbove = a.udpAbove ++ [w])
      (hm : freeing m = false)
      (hs : (udpSendOf m).toList = (outgoingOf w).toList.map seamSend)
  /-- A verdict: the oldest held delivery is freed with the verdict's message. -/
  | verdict (w : UdpSpec.IpOutput) (d : Delivery) (v : isVerdict w = true) (hb : taken a' = taken a)
      (hf : a'.freed = a.freed ++ [d]) (hh : a.held = d :: a'.held)
      (hd : a'.allDown = a.allDown ++ [verdictMsg w d]) (hw : a'.udpAbove = a.udpAbove ++ [w])
  /-- A verdict while the seam holds nothing: it frees nothing. -/
  | ignored (w : UdpSpec.IpOutput) (v : isVerdict w = true) (hb : taken a' = taken a)
      (hf : a'.freed = a.freed) (hh : a.held = [] ∧ a'.held = []) (hd : a'.allDown = a.allDown)
      (hw : a'.udpAbove = a.udpAbove ++ [w])

theorem verdictOn_nil {b : State} (m : Delivery → IpSpec.Message) (h : b.held = []) :
    verdictOn b m = b := by
  simp only [verdictOn, h]

theorem verdictOn_cons {b : State} (m : Delivery → IpSpec.Message) {d : Delivery}
    {rest : List Delivery} (h : b.held = d :: rest) :
    verdictOn b m =
      { b with downs := b.downs ++ [m d], freed := b.freed ++ [d], held := rest } := by
  simp only [verdictOn, h]

theorem effect_fromBelow (cfg : IpSpec.Config) (addresses : List UdpSpec.Address) (a : State)
    (o : IpSpec.Output) : Effect cfg a (fromBelow cfg addresses a o) := by
  cases o
  case deliver d =>
    show Effect cfg a (deliver cfg { a with below := a.below ++ [IpSpec.Output.deliver d] } d)
    have tk : ∀ b : State, b.below = a.below ++ [IpSpec.Output.deliver d] →
        taken b = taken a ++ [d] := by
      intro b hb
      unfold taken
      rw [hb, TcpIpAgreement.Seam.filterMap_snoc]
      rfl
    unfold deliver
    split
    · split
      · rename_i p hp
        exact .passedUp d (by simp [isPassed, hp]) (tk _ rfl) rfl rfl rfl rfl
      · rename_i hp
        exact .releasedNow d (by simp [isPassed, hp]) (tk _ rfl) rfl rfl
          (List.append_assoc _ _ _).symm rfl
    · rename_i h17
      exact .releasedNow d (by simp [isPassed, TcpIpAgreement.Seam.datagramOf_other h17])
        (tk _ rfl) rfl rfl (List.append_assoc _ _ _).symm rfl
  all_goals
    exact .other []
      ((TcpIpAgreement.Seam.filterMap_snoc deliveryOf a.below _).trans (List.append_nil _))
      rfl rfl (List.append_nil _).symm rfl (fun _ h => nomatch h)

theorem effect_fromTcp {cfg : IpSpec.Config} {a a' : State} {w : TcpSpec.IpOutput}
    (step : FromTcp a w a') : Effect cfg a a' := by
  cases step with
  | send o bytes _ =>
    refine .other [IpSpec.Message.send (TcpIpAgreement.ipSend o bytes)] rfl rfl rfl
      (List.append_assoc _ _ _).symm rfl ?_
    intro m hm
    rw [List.mem_singleton.mp hm]
    exact ⟨rfl, rfl⟩
  | negativeAdvice pair =>
    refine .other [_] rfl rfl rfl (List.append_assoc _ _ _).symm rfl ?_
    intro m hm
    rw [List.mem_singleton.mp hm]
    exact ⟨rfl, rfl⟩
  | discoverPath pair =>
    exact .other [] rfl rfl rfl (List.append_nil _).symm rfl (fun _ h => nomatch h)
  | pathAck pair ack =>
    exact .other [] rfl rfl rfl (List.append_nil _).symm rfl (fun _ h => nomatch h)

theorem effect_verdict (cfg : IpSpec.Config) (a : State) (w : UdpSpec.IpOutput)
    (v : isVerdict w = true)
    (e : fromUdp a w = verdictOn { a with udpAbove := a.udpAbove ++ [w] } (verdictMsg w)) :
    Effect cfg a (fromUdp a w) := by
  rw [e]
  have split : a.held = [] ∨ ∃ d rest, a.held = d :: rest := by
    cases a.held with
    | nil => exact .inl rfl
    | cons d rest => exact .inr ⟨d, rest, rfl⟩
  rcases split with h | ⟨d, rest, h⟩
  · rw [verdictOn_nil (b := { a with udpAbove := a.udpAbove ++ [w] }) _ h]
    exact .ignored w v rfl rfl ⟨h, h⟩ rfl rfl
  · rw [verdictOn_cons (b := { a with udpAbove := a.udpAbove ++ [w] }) _ h]
    exact .verdict w d v rfl rfl h (List.append_assoc _ _ _).symm rfl

theorem effect_fromUdp (cfg : IpSpec.Config) (a : State) (w : UdpSpec.IpOutput) :
    Effect cfg a (fromUdp a w) := by
  cases w with
  | release => exact effect_verdict cfg a .release rfl rfl
  | portUnreachable p => exact effect_verdict cfg a (.portUnreachable p) rfl rfl
  | advise adv =>
    exact .request (.advise adv) (TcpIpAgreement.udpAdvice adv) rfl rfl rfl rfl
      (List.append_assoc _ _ _).symm rfl rfl rfl
  | send o =>
    exact .request (.send o) (IpSpec.Message.send (seamSend o)) rfl rfl rfl rfl
      (List.append_assoc _ _ _).symm rfl rfl rfl

theorem effect_transition {cfg : IpSpec.Config} {addresses : List UdpSpec.Address}
    {a a' : State} {x : Input} {out : List Unit} (h : transition cfg addresses a x out a') :
    Effect cfg a a' := by
  obtain ⟨-, h⟩ := h
  cases x with
  | inl o => subst h; exact effect_fromBelow cfg addresses a o
  | inr x =>
    cases x with
    | inl w => exact effect_fromTcp h
    | inr w => subst h; exact effect_fromUdp cfg a w

theorem effect_giveUdp {cfg : IpSpec.Config} {a a' : State} {o : Option UdpSpec.IpInput}
    (h : udpOut.give a o a') : Effect cfg a a' := by
  obtain ⟨-, rfl⟩ := h
  exact .other [] rfl rfl rfl (List.append_nil _).symm rfl (fun _ h => nomatch h)

theorem effect_giveTcp {cfg : IpSpec.Config} {a a' : State} {o : Option TcpIpAgreement.Up}
    (h : tcpOut.give a o a') : Effect cfg a a' := by
  obtain ⟨-, rfl⟩ := h
  exact .other [] rfl rfl rfl (List.append_nil _).symm rfl (fun _ h => nomatch h)

theorem effect_giveDown {cfg : IpSpec.Config} {a a' : State} {o : Option IpSpec.Message}
    (h : downOut.give a o a') : Effect cfg a a' := by
  obtain ⟨-, rfl⟩ := h
  refine .other [] rfl rfl rfl ?_ rfl (fun _ h => nomatch h)
  show a.down ++ a.downs.head?.toList ++ a.downs.drop 1 = a.down ++ a.downs ++ []
  cases a.downs <;> simp

/-! ## The handles and the sends, in every state -/

theorem Hold.effect {cfg : IpSpec.Config} {a a' : State} (h : Hold cfg a)
    (e : Effect cfg a a') : Hold cfg a' := by
  unfold Hold at *
  cases e with
  | other ms hb hf hh hd hw hm => rw [hf, hh, hb]; exact h
  | passedUp d hp hb hf hh hd hw =>
    have e1 : [d].filter (isPassed cfg) = [d] := by simp [hp]
    rw [hf, hh, hb, List.filter_append, e1, ← List.append_assoc, h]
  | releasedNow d hp hb hf hh hd hw =>
    have e1 : [d].filter (isPassed cfg) = [] := by simp [hp]
    rw [hf, hh, hb, List.filter_append, List.filter_append, e1, List.append_nil,
      List.append_nil]
    exact h
  | request w m nv hb hf hh hd hw hm hs => rw [hf, hh, hb]; exact h
  | verdict w d v hb hf hh hd hw =>
    have hp : isPassed cfg d = true := by
      have m : d ∈ (taken a).filter (isPassed cfg) := by
        rw [← h, hh]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      exact (List.mem_filter.mp m).2
    have e1 : [d].filter (isPassed cfg) = [d] := by simp [hp]
    rw [hf, hb, List.filter_append, e1, List.append_assoc, ← h, hh]
    rfl
  | ignored w v hb hf hh hd hw =>
    rw [hb, hf, hh.2, ← h, hh.1]

theorem Sends.effect {cfg : IpSpec.Config} {a a' : State} (s : Sends a)
    (e : Effect cfg a a') : Sends a' := by
  unfold Sends at *
  cases e with
  | other ms hb hf hh hd hw hm =>
    rw [hd, hw, List.filterMap_append,
      TcpIpAgreement.Seam.filterMap_none_of udpSendOf ms (fun m hm' => (hm m hm').2),
      List.append_nil]
    exact s
  | passedUp d hp hb hf hh hd hw => rw [hd, hw]; exact s
  | releasedNow d hp hb hf hh hd hw =>
    rw [hd, hw, TcpIpAgreement.Seam.filterMap_snoc]
    exact (List.append_nil _).trans s
  | request w m nv hb hf hh hd hw hm hs =>
    rw [hd, hw, TcpIpAgreement.Seam.filterMap_snoc, TcpIpAgreement.Seam.filterMap_snoc,
      List.map_append, hs, s]
  | verdict w d v hb hf hh hd hw =>
    rw [hd, hw, TcpIpAgreement.Seam.filterMap_snoc, TcpIpAgreement.Seam.filterMap_snoc,
      udpSendOf_verdictMsg, outgoingOf_verdict v, List.map_append, s]
    rfl
  | ignored w v hb hf hh hd hw =>
    rw [hd, hw, TcpIpAgreement.Seam.filterMap_snoc, outgoingOf_verdict v, List.map_append, s]
    exact (List.append_nil _).symm

/-- The UDP face's invariant over the seam's state, beside the seam's own
(`TcpIpAgreement.Seam.SpecInv`). -/
structure Inv (cfg : IpSpec.Config) (a : State) : Prop where
  hold : Hold cfg a
  sends : Sends a

theorem Inv.effect {cfg : IpSpec.Config} {a a' : State} (i : Inv cfg a)
    (e : Effect cfg a a') : Inv cfg a' :=
  ⟨i.hold.effect e, i.sends.effect e⟩

theorem empty_inv (cfg : IpSpec.Config) : Inv cfg TcpIpAgreement.Seam.empty := ⟨rfl, rfl⟩

theorem takes_inv {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {In : Type}
    {input : U64 → In → Input} {room : State → Prop} {now : U64} {a a' : State}
    {xs : List In} {did : Bool}
    (h : Spec.Takes (transition cfg addresses) input room tick now a xs did a')
    (i : Inv cfg a) : Inv cfg a' := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact i
  | take _ step _ ih => exact ih (i.effect (effect_transition step))

/-- Every state the UDP face reaches keeps the handles and the sends. -/
theorem run_inv {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    (start : (udpSpec cfg addresses).init a) (run : (udpSpec cfg addresses).Run a a') :
    Inv cfg a' := by
  induction run with
  | start =>
    have s : a = TcpIpAgreement.Seam.empty := start
    rw [s]
    exact empty_inv cfg
  | fromBelow _ h ih => exact takes_inv h ih
  | fromAbove _ h ih => exact takes_inv h ih
  | giveUp _ h ih => exact ih.effect (effect_giveUdp h)
  | giveDown _ h ih => exact ih.effect (effect_giveDown h)

/-- `held_passed`: in every state the UDP face reaches, the deliveries the
seam passed to UDP and has since freed, then the ones it still holds, are in
arrival order the deliveries it passed to UDP. So it holds only handles of
datagrams it passed up, each once, oldest first. -/
theorem held_passed {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    (start : (udpSpec cfg addresses).init a) (run : (udpSpec cfg addresses).Run a a') :
    a'.freed.filter (isPassed cfg) ++ a'.held = (taken a').filter (isPassed cfg) :=
  (run_inv start run).hold

/-- `sent`, over the seam's state: the UDP sends the seam gave IP or holds
for it are, one for one and in order, `UdpIpAgreement.ipSend` of the sends
UDP gave it, with the initialization bit read from the source. What each
carries is `UdpIpAgreement.sent`. -/
theorem sent {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    (start : (udpSpec cfg addresses).init a) (run : (udpSpec cfg addresses).Run a a') :
    a'.allDown.filterMap udpSendOf =
      (a'.udpAbove.filterMap outgoingOf).map (fun o => ipSend o (initializingOf o)) :=
  (run_inv start run).sends

theorem deliveryOf_some {o : IpSpec.Output} {d : Delivery} (h : deliveryOf o = some d) :
    o = .deliver d := by
  cases o <;> cases h
  rfl

/-- `held_given`: the seam holds a handle only for a datagram it gave UDP or
holds for it: each held delivery is one it took from IP, and its datagram
(`UdpIpAgreement.datagramOf`, so `UdpIpAgreement.passed`) is among UDP's
inputs. -/
theorem held_given {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a : State}
    (i : Inv cfg a) (u : UdpUp cfg addresses a) {d : Delivery} (held : d ∈ a.held) :
    IpSpec.Output.deliver d ∈ a.below ∧
    ∃ p, datagramOf cfg d = some p ∧ UdpSpec.IpInput.datagram p ∈ a.udpUp ++ a.udpUps := by
  have m : d ∈ (taken a).filter (isPassed cfg) := by
    rw [← i.hold]
    exact List.mem_append_right _ held
  obtain ⟨mt, hp⟩ := List.mem_filter.mp m
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp mt
  rw [deliveryOf_some e] at ho
  refine ⟨ho, ?_⟩
  cases hd : datagramOf cfg d with
  | none => simp [isPassed, hd] at hp
  | some p =>
    refine ⟨p, rfl, ?_⟩
    rw [u]
    exact List.mem_filterMap.mpr ⟨_, ho, by simp [upOf, hd]⟩

/-! ## No verdict is lost -/

theorem Tight.effect {cfg : IpSpec.Config} {a a' : State} (t : Tight cfg a) (h : Hold cfg a)
    (e : Effect cfg a a')
    (ok : a'.udpAbove = a.udpAbove ∨
      (verdicts a').length ≤ ((taken a').filter (isPassed cfg)).length) : Tight cfg a' := by
  unfold Tight at *
  cases e with
  | other ms hb hf hh hd hw hm =>
    have ev : verdicts a' = verdicts a := by unfold verdicts; rw [hw]
    have em : ms.filter freeing = [] :=
      List.filter_eq_nil_iff.mpr (fun m hm' => by simp [(hm m hm').1])
    rw [hf, hd, List.filter_append, em, List.append_nil, ev]
    exact t
  | passedUp d hp hb hf hh hd hw =>
    have ev : verdicts a' = verdicts a := by unfold verdicts; rw [hw]
    rw [hf, hd, ev]
    exact t
  | releasedNow d hp hb hf hh hd hw =>
    have ev : verdicts a' = verdicts a ++ [] := by unfold verdicts; rw [hw, List.append_nil]
    have em : a'.allDown.filter freeing =
        a.allDown.filter freeing ++ [IpSpec.Message.releaseDelivery d] := by
      rw [hd, List.filter_append]
      rfl
    rw [hf, em, ev]
    exact t.append (.released hp .nil)
  | request w m nv hb hf hh hd hw hm hs =>
    have e1 : [w].filter isVerdict = [] := by simp [nv]
    have ev : verdicts a' = verdicts a := by
      unfold verdicts
      rw [hw, List.filter_append, e1, List.append_nil]
    have e2 : [m].filter freeing = [] := by simp [hm]
    rw [hf, hd, List.filter_append, e2, List.append_nil, ev]
    exact t
  | verdict w d v hb hf hh hd hw =>
    have hp : isPassed cfg d = true := by
      have m : d ∈ (taken a).filter (isPassed cfg) := by
        unfold Hold at h
        rw [← h, hh]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      exact (List.mem_filter.mp m).2
    have e1 : [w].filter isVerdict = [w] := by simp [v]
    have ev : verdicts a' = verdicts a ++ [w] := by
      unfold verdicts
      rw [hw, List.filter_append, e1]
    have e2 : [verdictMsg w d].filter freeing = [verdictMsg w d] := by
      simp [freeing_verdictMsg]
    rw [hf, hd, List.filter_append, e2, ev]
    exact t.append (.judged hp v .nil)
  | ignored w v hb hf hh hd hw =>
    exfalso
    rcases ok with same | bound
    · have l := congrArg List.length (hw.symm.trans same)
      rw [List.length_append] at l
      simp at l
    · have c := t.judged_length
      have hl : (a.freed.filter (isPassed cfg)).length =
          ((taken a).filter (isPassed cfg)).length := by
        unfold Hold at h
        rw [← h, hh.1, List.append_nil]
      have e1 : [w].filter isVerdict = [w] := by simp [v]
      have ev : (verdicts a').length = (verdicts a).length + 1 := by
        unfold verdicts
        rw [hw, List.filter_append, e1, List.length_append]
        rfl
      rw [hb] at bound
      omega

theorem takesBelow_tight {cfg : IpSpec.Config} {addresses : List UdpSpec.Address}
    {room : State → Prop} {now : U64} {a a' : State} {xs : List IpSpec.Output} {did : Bool}
    (h : Spec.Takes (transition cfg addresses) (fun _ => Sum.inl) room tick now a xs did a')
    (i : Inv cfg a) (t : Tight cfg a) : Tight cfg a' := by
  induction h with
  | done tk => obtain ⟨-, rfl⟩ := tk; exact t
  | take _ step _ ih =>
    have e := effect_transition step
    obtain ⟨-, rfl⟩ := step
    exact ih (i.effect e) (t.effect i.hold e
      (.inl (TcpIpAgreement.Seam.below_trace cfg addresses _ _).2.2.2))

theorem takesUdp_tight {cfg : IpSpec.Config} {addresses : List UdpSpec.Address}
    {room : State → Prop} {now : U64} {a a' : State} {ws : List UdpSpec.IpOutput} {did : Bool}
    (h : Spec.Takes (transition cfg addresses) (fun _ w => Sum.inr (Sum.inr w)) room tick now
      a ws did a')
    (i : Inv cfg a) (t : Tight cfg a)
    (bound : (verdicts a').length ≤ ((taken a).filter (isPassed cfg)).length) :
    Tight cfg a' := by
  induction h with
  | done tk => obtain ⟨-, rfl⟩ := tk; exact t
  | @take a a₁ a' x xs did _ step rest ih =>
    have e := effect_transition step
    obtain ⟨-, rfl⟩ := step
    obtain ⟨-, -, -, ha⟩ := TcpIpAgreement.Seam.takeUdp_fields cfg addresses rest
    have tb : taken (fromUdp a x) = taken a := by
      unfold taken
      rw [(TcpIpAgreement.Seam.udp_trace a x).1]
    have mono : (verdicts (fromUdp a x)).length ≤ (verdicts a').length := by
      unfold verdicts
      rw [ha, List.filter_append, List.length_append]
      exact Nat.le_add_right _ _
    exact ih (i.effect e)
      (t.effect i.hold e (.inr (by rw [tb]; exact Nat.le_trans mono bound)))
      (by rw [tb]; exact bound)

theorem datagram_up (cfg : IpSpec.Config) (addresses : List UdpSpec.Address)
    (o : IpSpec.Output) :
    (upOf cfg addresses o).bind datagramUp = (deliveryOf o).bind (datagramOf cfg) := by
  cases o
  case deliver d =>
    show ((datagramOf cfg d).map UdpSpec.IpInput.datagram).bind datagramUp = datagramOf cfg d
    cases datagramOf cfg d <;> rfl
  case transportError e =>
    show ((errorOf addresses e).map UdpSpec.IpInput.icmp).bind datagramUp = none
    cases errorOf addresses e <;> rfl
  all_goals rfl

/-- The datagrams among what the face makes of IP's outputs are, in order,
the datagrams of the deliveries taken. -/
theorem datagrams_up (cfg : IpSpec.Config) (addresses : List UdpSpec.Address)
    (bs : List IpSpec.Output) :
    (bs.filterMap (upOf cfg addresses)).filterMap datagramUp =
      (bs.filterMap deliveryOf).filterMap (datagramOf cfg) := by
  rw [List.filterMap_filterMap, List.filterMap_filterMap]
  exact congrArg (fun f => List.filterMap f bs) (funext (datagram_up cfg addresses))

theorem passed_length (cfg : IpSpec.Config) (l : List Delivery) :
    (l.filterMap (datagramOf cfg)).length = (l.filter (isPassed cfg)).length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases h : datagramOf cfg d with
    | none =>
      rw [List.filterMap_cons_none h, List.filter_cons_of_neg (by simp [isPassed, h])]
      exact ih
    | some p =>
      rw [List.filterMap_cons_some h, List.filter_cons_of_pos (by simp [isPassed, h])]
      exact congrArg (· + 1) ih

/-- In an ordered state UDP's verdicts are no more than the deliveries
passed to it. -/
theorem bounded {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a : State}
    (u : UdpUp cfg addresses a) (o : Ordered a) :
    (verdicts a).length ≤ ((taken a).filter (isPassed cfg)).length := by
  have e := congrArg (fun l => (l.filterMap datagramUp).length) u
  simp only [List.filterMap_append, List.length_append] at e
  rw [datagrams_up, passed_length] at e
  unfold Ordered at o
  unfold taken
  omega

theorem giveUdp_above {a a' : State} {o : Option UdpSpec.IpInput} (h : udpOut.give a o a') :
    a'.udpAbove = a.udpAbove := by
  obtain ⟨-, rfl⟩ := h
  rfl

theorem giveDown_above {a a' : State} {o : Option IpSpec.Message} (h : downOut.give a o a') :
    a'.udpAbove = a.udpAbove := by
  obtain ⟨-, rfl⟩ := h
  rfl

/-- In a run of the UDP face in which UDP gives a verdict only for a
datagram the seam has given it, no verdict is lost. -/
theorem run_tight {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    (start : (udpSpec cfg addresses).init a) (run : (udpSpec cfg addresses).Run a a')
    (ordered : ∀ b, (udpSpec cfg addresses).Run a b → (udpSpec cfg addresses).Run b a' →
      Ordered b) : Tight cfg a' := by
  induction run with
  | start =>
    have s : a = TcpIpAgreement.Seam.empty := start
    rw [s]
    exact Log.nil
  | fromBelow r h ih =>
    exact takesBelow_tight h (run_inv start r)
      (ih (fun b r₁ r₂ => ordered b r₁ (.fromBelow r₂ h)))
  | fromAbove r h ih =>
    have t := ih (fun b r₁ r₂ => ordered b r₁ (.fromAbove r₂ h))
    have si : SpecInv cfg addresses _ :=
      (TcpIpAgreement.Seam.udp_laws cfg addresses).run_inv
        ((TcpIpAgreement.Seam.udp_laws cfg addresses).inv_init start) (.fromAbove r h)
    have ob := bounded si.2 (ordered _ (.fromAbove r h) (.start _))
    have hb := (TcpIpAgreement.Seam.takeUdp_fields cfg addresses h).1
    unfold taken at ob
    rw [hb] at ob
    exact takesUdp_tight h (run_inv start r) t ob
  | giveUp r h ih =>
    exact (ih (fun b r₁ r₂ => ordered b r₁ (.giveUp r₂ h))).effect (run_inv start r).hold
      (effect_giveUdp h) (.inl (giveUdp_above h))
  | giveDown r h ih =>
    exact (ih (fun b r₁ r₂ => ordered b r₁ (.giveDown r₂ h))).effect (run_inv start r).hold
      (effect_giveDown h) (.inl (giveDown_above h))

/-- `released`, for the UDP face. In a run in which UDP gives a verdict only
for a datagram the seam has given it (`Ordered`, in every state on the way):

* the deliveries the seam freed, the messages it queued or gave IP that free
  a delivery, and the verdicts UDP gave it line up (`Log`): a delivery not
  passed to UDP was released, by its own release; the delivery passed to UDP
  at each verdict's position was freed by that verdict, with the Port
  Unreachable request for it when UDP asked for one and with its release
  when UDP released it (`Log.frees`: each by its own message, one for one);
* the seam still holds exactly the deliveries passed to UDP after the last
  verdict, oldest first.

So each handle of a datagram passed to UDP ends in exactly one release or
one Port Unreachable request, the one UDP's verdict on that datagram names,
and until then the seam holds it. -/
theorem released {cfg : IpSpec.Config} {addresses : List UdpSpec.Address} {a a' : State}
    (start : (udpSpec cfg addresses).init a) (run : (udpSpec cfg addresses).Run a a')
    (ordered : ∀ b, (udpSpec cfg addresses).Run a b → (udpSpec cfg addresses).Run b a' →
      Ordered b) :
    Log cfg a'.freed (a'.allDown.filter freeing) (verdicts a') ∧
    a'.held = ((taken a').filter (isPassed cfg)).drop (verdicts a').length := by
  have t := run_tight start run ordered
  refine ⟨t, ?_⟩
  have c := t.judged_length
  have h := (run_inv start run).hold
  unfold Hold at h
  rw [← h, ← c, List.drop_left]

/-! ## Free -/

/-- `Free` for the seam's UDP face and any machine above it: the seam has no
room above only while it holds a message for IP, and that is an output of
the pair. So the two never wait on each other. -/
theorem free (cfg : IpSpec.Config) (addresses : List UdpSpec.Address)
    {A₂ X' U W Y' : Type} (Sp₂ : Spec A₂ X' U W Y') (f : UdpSpec.IpInput → X')
    (g : Y' → UdpSpec.IpOutput) : (udpSpec cfg addresses).Free Sp₂ f g := by
  intro a _ _ _ _ full
  exact Or.inr (Or.inl full)

#print axioms held_passed
#print axioms sent
#print axioms held_given
#print axioms run_tight
#print axioms released
#print axioms Log.frees
#print axioms Log.judged_length
#print axioms free

end UdpIpAgreement.Face
