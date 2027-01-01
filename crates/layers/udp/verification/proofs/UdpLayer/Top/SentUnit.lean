import UdpLayer.Top.Form.Retained
import UdpLayer.Lemmas.Bridge
import UdpLayer.Effect.Prepare

/-! # The units UDP hands down

A log of `retainedUdpForm` makes one IP send for each unit UDP handed down, in order. `SentAt` names
the event that made the unit at a place, the run before it, and the SEND request it is for.
`sent_units_as_asked`: each unit has such an event, and is what that request asked for: its
destination, its source when the request named one, UDP's protocol number, the request's TOS, hop
limit and fragment policy, a payload of the IP options, the 8 octet header and the data, and a zero
source exactly when it is an initialization send. `udp_prepare_receiver_limit_none`: every header
`Layer.prepare` hands down asks IP for no receiver limit and UDP's protocol number. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- The SEND request whose datagram this event gives to IP. -/
def RetainedUdpEvent.sentRequest : RetainedUdpEvent → Option Udp.Host.SendRequest
  | .configured (.pull (.base (.ordinary (.send _ req _ _)))) => some req
  | .configured (.pull (.base (.ordinary (.step (.send _ req) (.send (.sent _ _)))))) => some req
  | .retainedSend _ req _ _ => some req
  | _ => none

/-- In the log `l`, the IP output number `place` is made by the event `e` at the run `q`, for the
request `req`, which a SEND call asked for no later than `e`. -/
structure SentAt (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (l : List RetainedUdpEvent) (place : Nat)
    (q : RunWithConfig) (e : RetainedUdpEvent) (req : Udp.Host.SendRequest) : Prop where
  /-- `e` stands in the log after `place` outputs, at a run the events before it reach. -/
  here : ∃ before after q', l = before ++ e :: after ∧
    ((retainedUdpForm facts₀ c₀).madeDown before).length = place ∧
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) before q ∧
    RetainedUdpEvent.step facts₀ c₀ q e q' ∧
    .inl (.send req) ∈ (before ++ [e]).flatMap (retainedUdpForm facts₀ c₀).above
  /-- `e` gives the datagram of `req` to IP. -/
  request : e.sentRequest = some req

/-- The unit asks IP for what the SEND request asked for. Its receiver limit is not among these: what
a unit stands for (`UnitSend`) does not depend on it (see `udp_prepare_receiver_limit_none` for
`Layer.prepare`). -/
structure UnitAsAsked (req : Udp.Host.SendRequest) (unit : Rd) : Prop where
  destination : toAddress unit.destination = req.destination
  source_named : ∀ a, req.source = some a → toAddress unit.source = a
  protocol : unit.protocol = 17#u8
  tos : unit.tos.val = Udp.Host.sendTos req.tos
  hop_limit : unit.hop_limit.map (·.val) = req.ttl.map UInt8.toNat
  df_mode : Udp.Host.udpDfMode unit.df_mode = req.dfMode
  payload : unit.payload.val = (Udp.Host.optionOctets req).length + (8 + req.data.length)
  source_zero : (toAddress unit.source).zero = unit.initializing

/-- A unit that is not an initialization send has a nonzero source address. -/
theorem UnitAsAsked.source {req : Udp.Host.SendRequest} {unit : Rd}
    (asked : UnitAsAsked req unit) (ordinary : unit.initializing = false) :
    (toAddress unit.source).zero = false :=
  asked.source_zero.trans ordinary

private theorem address_eq_of_octets {a b : Udp.Host.Address} (h : a.octets = b.octets) :
    a = b := by
  cases a with
  | v4 oa ha =>
    cases b with
    | v4 ob hb => cases h; rfl
    | v6 ob hb =>
      have := congrArg List.length h
      dsimp [Udp.Host.Address.octets] at this
      omega
  | v6 oa ha =>
    cases b with
    | v4 ob hb =>
      have := congrArg List.length h
      dsimp [Udp.Host.Address.octets] at this
      omega
    | v6 ob hb => cases h; rfl

/-- What the event of `SentAt` gives to IP is a send the RFC allows for its request, from the
source it names or the one reported for it, by the settings of the run before it. -/
theorem allowed_of_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q q' : RunWithConfig}
    {e : RetainedUdpEvent} {req : Udp.Host.SendRequest}
    (step : RetainedUdpEvent.step facts₀ c₀ q e q') (request : e.sentRequest = some req) :
    ∃ f rep o committed, (retainedUdpForm facts₀ c₀).down e = [.send o] ∧
      f.hostAddresses = ((effectiveConfigFacts facts₀ c₀ q.live).sendFacts
        q.res.udp.host.ports q.res.udp.host.bootstrap req).hostAddresses ∧
      (∀ s, committed = some s →
        ∃ packet ∈ q.res.pending, packet.request = req ∧ packet.reportedSource = some s) ∧
      Udp.Host.SendAllowed f (committedReq req committed) (.sent o rep) := by
  unfold RetainedUdpEvent.sentRequest at request
  split at request
  · cases request
    obtain ⟨-, -, -, factual, run, -⟩ := step
    exact ⟨_, _, _, none, rfl, congrArg _ factual, (fun _ h => by cases h),
      (Udp.Host.runStep_send_iff.mp run).step.1⟩
  · cases request
    obtain ⟨-, -, -, factual, run, -⟩ := step
    exact ⟨_, _, _, none, rfl, by rw [factual], (fun _ h => by cases h),
      (Udp.Host.runStep_step_iff.mp run).step.1⟩
  · cases request
    obtain ⟨-, -, -, facts, _, packet, _, was, asked, ended, -, allowed, -⟩ := step
    simp only [RetainedSendAllowed, Udp.Host.PendingSend.taken, ended, heldFacts] at allowed
    obtain ⟨rfl, reported⟩ := Prod.mk.inj asked
    rw [reported] at allowed
    refine ⟨_, _, _, some _, rfl, congrArg _ facts, ?_, allowed⟩
    intro s eq
    cases eq
    exact ⟨packet, by rw [was]; simp, rfl, reported⟩
  · cases request

/-- The one new send a step can leave waiting is the one its event asked for above, with any
reported source matching the request's named source. -/
theorem pending_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q q' : RunWithConfig}
    {e : RetainedUdpEvent} (step : RetainedUdpEvent.step facts₀ c₀ q e q')
    {packet : Udp.Host.PendingSend} (waits : packet ∈ q'.res.pending) :
    (∃ old ∈ q.res.pending,
        old.request = packet.request ∧ old.reportedSource = packet.reportedSource) ∨
      (.inl (.send packet.request) ∈ (retainedUdpForm facts₀ c₀).above e ∧
        ∀ a s, packet.request.source = some a → packet.reportedSource = some s → s = a) := by
  have kept {before : List Udp.Host.PendingSend} {earlier later : List Udp.Host.PendingSend}
      {sent : Udp.Host.PendingSend} (was : before = earlier ++ sent :: later)
      (mem : packet ∈ earlier ++ later) :
      ∃ old ∈ before,
        old.request = packet.request ∧ old.reportedSource = packet.reportedSource :=
    ⟨packet, by subst was; simp only [List.mem_append, List.mem_cons] at mem ⊢; tauto, rfl, rfl⟩
  cases e with
  | refresh lv => obtain rfl : _ = _ := step; exact .inl ⟨packet, waits, rfl, rfl⟩
  | retainedSend _ _ _ _ =>
    obtain ⟨-, -, -, -, _, _, _, was, -, -, -, -, now, -⟩ := step
    exact .inl (kept was (now ▸ waits))
  | retainedRefuse _ _ _ _ _ =>
    obtain ⟨-, -, -, -, _, _, _, was, -, -, -, -, now, -⟩ := step
    exact .inl (kept was (now ▸ waits))
  | configured e =>
    rcases e with (e | _) | _ | _ | _
    · obtain ⟨-, -, -, step⟩ := step
      cases e with
      | notice input =>
        obtain ⟨-, step⟩ := step
        generalize q'.res.pending = now at step waits
        generalize q.res.pending = was at step
        cases step with
        | waiting recorded =>
          cases recorded with
          | wait before after sent _ =>
            simp only [List.mem_append, List.mem_cons] at waits
            rcases waits with mem | rfl | mem
            · exact .inl ⟨packet, by simp [mem], rfl, rfl⟩
            · exact .inl ⟨sent, by simp, rfl, rfl⟩
            · exact .inl ⟨packet, by simp [mem], rfl, rfl⟩
        | failed =>
          obtain ⟨old, mem, rfl⟩ := List.mem_map.1 waits
          exact .inl ⟨old, mem, rfl, rfl⟩
      | refill =>
        generalize q'.res.pending = now at step waits
        generalize q'.res.udp = next at step
        generalize q.res.pending = was at step
        cases step with
        | queue _ _ _ _ _ _ _ => exact .inl (kept rfl waits)
      | ordinary e =>
        obtain ⟨-, runStep, step⟩ := step
        cases e with
        | step _ _ =>
          rw [show q'.res.pending = _ from step] at waits
          obtain ⟨old, mem, rfl⟩ := List.mem_map.1 waits
          exact .inl ⟨old, mem, rfl, rfl⟩
        | bound _ _ _ _ _ _ _ =>
          rw [show q'.res.pending = _ from step] at waits
          exact .inl ⟨packet, waits, rfl, rfl⟩
        | take _ req source _ =>
          rw [show q'.res.pending = _ from step] at waits
          rcases List.mem_append.1 waits with mem | mem
          · exact .inl ⟨packet, mem, rfl, rfl⟩
          · cases List.mem_singleton.1 mem
            refine .inr ⟨List.mem_singleton.2 rfl, fun a s named rep => ?_⟩
            obtain ⟨o, allowed⟩ := (Udp.Host.runStep_take_iff.1 runStep).allowed
            obtain ⟨src, allowed⟩ := UdpClause.sent_allowed_iff.1 allowed
            dsimp only at named rep
            have hsrc := allowed.source
            rw [Udp.Host.sendSource, named] at hsrc
            cases hsrc
            exact allowed.reported_eq s rep
        | send _ _ _ _ | failSend _ _ _ _ | failEnded _ _ _ _ =>
          obtain ⟨_, _, _, was, -, -, -, now⟩ := step
          exact .inl (kept was (now ▸ waits))
        | takeError _ | deliverError _ | upperRefusal =>
          rw [show q'.res.pending = _ from step] at waits
          exact .inl ⟨packet, waits, rfl, rfl⟩
    · cases step; exact .inl ⟨packet, waits, rfl, rfl⟩
    · obtain rfl : _ = _ := step; exact .inl ⟨packet, waits, rfl, rfl⟩
    · obtain rfl : _ = _ := step; exact .inl ⟨packet, waits, rfl, rfl⟩
    · obtain ⟨_, _, rfl⟩ := step; exact .inl ⟨packet, waits, rfl, rfl⟩

/-- Every send still waiting was asked for by a SEND call in the log. -/
theorem pending_asked {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l : List RetainedUdpEvent}
    {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q) :
    ∀ packet ∈ q.res.pending,
      .inl (.send packet.request) ∈ l.flatMap (retainedUdpForm facts₀ c₀).above := by
  induction run with
  | nil start => obtain ⟨-, rfl⟩ := start; intro _ waits; cases waits
  | snoc _ step ih =>
    intro packet waits
    rw [List.flatMap_append, List.mem_append]
    rcases pending_step step waits with ⟨old, mem, agree, -⟩ | ⟨asked, -⟩
    · exact .inl (agree ▸ ih old mem)
    · exact .inr (by simpa using asked)

/-- Every send still waiting whose request names a source has that source as its reported source,
when one was reported. -/
theorem pending_source_named {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l : List RetainedUdpEvent}
    {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q) :
    ∀ packet ∈ q.res.pending, ∀ a s,
      packet.request.source = some a → packet.reportedSource = some s → s = a := by
  induction run with
  | nil start => obtain ⟨-, rfl⟩ := start; intro _ waits; cases waits
  | snoc _ step ih =>
    intro packet waits a s named rep
    rcases pending_step step waits with ⟨old, mem, eqReq, eqRep⟩ | ⟨-, agrees⟩
    · exact ih old mem a s ((congrArg Udp.Host.SendRequest.source eqReq).trans named) (eqRep.trans rep)
    · exact agrees a s named rep

/-- The request an event gives to IP was waiting, or the event itself is the SEND call for it. -/
theorem asked_of_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q q' : RunWithConfig}
    {e : RetainedUdpEvent} {req : Udp.Host.SendRequest}
    (step : RetainedUdpEvent.step facts₀ c₀ q e q') (request : e.sentRequest = some req) :
    (∃ packet ∈ q.res.pending, packet.request = req) ∨
      .inl (.send req) ∈ (retainedUdpForm facts₀ c₀).above e := by
  unfold RetainedUdpEvent.sentRequest at request
  split at request
  · cases request
    obtain ⟨-, -, -, -, -, _, packet, _, was, asked, -⟩ := step
    exact .inl ⟨packet, by rw [was]; simp, congrArg Prod.fst asked⟩
  · cases request
    exact .inr (List.mem_singleton.2 rfl)
  · cases request
    obtain ⟨-, -, -, -, _, packet, _, was, asked, -⟩ := step
    exact .inl ⟨packet, by rw [was]; simp, congrArg Prod.fst asked⟩
  · cases request

/-- An event makes no output down, one Port Unreachable, or the send of its `sentRequest`. -/
theorem down_cases (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (e : RetainedUdpEvent) :
    (retainedUdpForm facts₀ c₀).down e = [] ∨
      (∃ a, (retainedUdpForm facts₀ c₀).down e = [.portUnreachable a]) ∨
      ∃ o req, (retainedUdpForm facts₀ c₀).down e = [.send o] ∧ e.sentRequest = some req := by
  cases e with
  | refresh _ | retainedRefuse _ _ _ _ _ => exact .inl rfl
  | retainedSend _ req _ o => exact .inr (.inr ⟨o, req, rfl, rfl⟩)
  | configured e =>
    rcases e with (e | _) | _ | _ | _
    · cases e with
      | notice _ | refill => exact .inl rfl
      | ordinary e =>
        change e.down = [] ∨ (∃ a, e.down = [.portUnreachable a]) ∨ _
        unfold Udp.Host.Ev.down
        split
        · exact .inr (.inl ⟨_, rfl⟩)
        · exact .inr (.inr ⟨_, _, rfl, rfl⟩)
        · exact .inr (.inr ⟨_, _, rfl, rfl⟩)
        · exact .inl rfl
    all_goals exact .inl rfl

/-- Where each element makes at most one output, the output at a place has its element. -/
theorem flatMap_at {α β : Type} {f : α → List β} (one : ∀ a, (f a).length ≤ 1) {l : List α}
    {made₁ made₂ : List β} {b : β} (at_ : l.flatMap f = made₁ ++ b :: made₂) :
    ∃ before a after, l = before ++ a :: after ∧ before.flatMap f = made₁ ∧ f a = [b] := by
  induction l generalizing made₁ with
  | nil => simp at at_
  | cons a l ih =>
    have := one a
    rcases fa : f a with _ | ⟨x, _ | _⟩
    · rw [List.flatMap_cons, fa, List.nil_append] at at_
      obtain ⟨before, a', after, rfl, made, is⟩ := ih at_
      exact ⟨a :: before, a', after, rfl, by simp [fa, made], is⟩
    · rw [List.flatMap_cons, fa] at at_
      cases made₁ with
      | nil => cases at_; exact ⟨[], a, l, rfl, rfl, fa⟩
      | cons y made₁ =>
        obtain ⟨rfl, rest⟩ := List.cons.inj at_
        obtain ⟨before, a', after, rfl, made, is⟩ := ih (made₁ := made₁) rest
        exact ⟨a :: before, a', after, rfl, by simp [fa, made], is⟩
    · simp [fa] at this

private theorem down_one (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (e : RetainedUdpEvent) :
    ((retainedUdpForm facts₀ c₀).down e).length ≤ 1 := by
  rcases down_cases facts₀ c₀ e with none_ | ⟨_, one⟩ | ⟨_, _, one, -⟩ <;> simp [*]

/-- What stands at a place of one list stands for what is at that place of the other. -/
theorem forall₂_at {α β : Type} {R : α → β → Prop} {xs ys : List α} {a : α} {zs : List β}
    (all : List.Forall₂ R (xs ++ a :: ys) zs) :
    ∃ front b back, zs = front ++ b :: back ∧ front.length = xs.length ∧ R a b := by
  induction xs generalizing zs with
  | nil => cases all with | cons item _ => exact ⟨[], _, _, rfl, rfl, item⟩
  | cons x xs ih =>
    cases all with
    | cons _ rest =>
      obtain ⟨front, b, back, rfl, long, item⟩ := ih rest
      exact ⟨_ :: front, b, back, rfl, by simp [long], item⟩

/-- A run over a log goes through a state before each of its events. -/
theorem runs_at {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {l before after : List E}
    {e : E} {last : Q} (run : Rfc.Runs init step l last) (at_ : l = before ++ e :: after) :
    ∃ q q', Rfc.Runs init step before q ∧ step q e q' := by
  induction run generalizing after with
  | nil _ => simp at at_
  | snoc run now ih =>
    rcases List.eq_nil_or_concat after with rfl | ⟨after, x, rfl⟩
    · obtain ⟨rfl, agree⟩ := List.append_inj' at_ rfl
      cases agree
      exact ⟨_, _, run, now⟩
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at at_
      exact ih (List.append_inj' at_ rfl).1

/-- Each send that a run gives to IP has UDP's protocol number. -/
private theorem made_send_protocol {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l : List RetainedUdpEvent}
    (allowed : (retainedUdpForm facts₀ c₀).Allowed l) {o : Udp.Host.IpSend}
    (made : .send o ∈ (retainedUdpForm facts₀ c₀).madeDown l) : o.protocol = 17 := by
  obtain ⟨_, _, split⟩ := List.append_of_mem made
  obtain ⟨_, e, _, rfl, -, gives⟩ := flatMap_at (down_one facts₀ c₀) split
  obtain ⟨_, run⟩ := allowed
  obtain ⟨_, _, _, step⟩ := runs_at run rfl
  rcases down_cases facts₀ c₀ e with none_ | ⟨_, one⟩ | ⟨_, _, -, request⟩
  · cases none_.symm.trans gives
  · cases one.symm.trans gives
  · obtain ⟨_, _, _, _, is, -, -, allowed⟩ := allowed_of_step step request
    cases is.symm.trans gives
    obtain ⟨_, allowed⟩ := UdpClause.sent_allowed_iff.1 allowed
    exact allowed.protocol

section Units

variable {A N Q Ur : Type} {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
  {rd : Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput) (Sum (Udp.Host.Up Msg) UdpSaid)
    (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp (Took Bl N) (Told Ab A N) (Asked layer.NoUnit Ur Q)
    (Item Rd Rf)}
  {l : List RetainedUdpEvent} {h : List (Calls.Ev Bl Ab layer.NoUnit Ur Rd Rf Q A N)}
  {earlier later : List (Item Rd Rf)} {unit : Rd} {wire : List U8}

/-- The event at a unit's place gives IP a send that the unit stands for and the RFC allows. -/
theorem SentAt.allowed (kept : Kept (retainedUdpForm facts₀ c₀) rd l h)
    (reads : rd.down = udpPullReading.down)
    (handed : downs h = earlier ++ .unit unit wire :: later)
    {q : RunWithConfig} {e : RetainedUdpEvent} {req : Udp.Host.SendRequest}
    (sent : SentAt facts₀ c₀ l earlier.length q e req) :
    ∃ f rep o committed, UnitSend unit wire o ∧
      f.hostAddresses = ((effectiveConfigFacts facts₀ c₀ q.live).sendFacts
        q.res.udp.host.ports q.res.udp.host.bootstrap req).hostAddresses ∧
      (∀ a s, committed = some s → req.source = some a → s = a) ∧
      Udp.Host.SendAllowed f (committedReq req committed) (.sent o rep) := by
  obtain ⟨before, after, q', rfl, place, run, step, -⟩ := sent.here
  obtain ⟨f, rep, o, committed, made, host, pending, allowed⟩ := allowed_of_step step sent.request
  refine ⟨f, rep, o, committed, ?_, host, ?_, allowed⟩
  · have down := kept.down
    rw [handed] at down
    obtain ⟨front, b, back, all, long, item⟩ := forall₂_at down
    rw [Rfc.madeDown, List.flatMap_append, List.flatMap_cons, made] at all
    obtain ⟨-, all⟩ := List.append_inj all (place.trans long.symm)
    obtain ⟨rfl, -⟩ := List.cons.inj all
    rw [reads] at item
    exact (udpReading_down_iff (.unit unit wire) (.send o)).1 item
  · intro a s eq named
    obtain ⟨packet, mem, eqReq, eqRep⟩ := pending s eq
    exact pending_source_named run packet mem a s ((congrArg Udp.Host.SendRequest.source eqReq).trans named) eqRep

/-- Each unit UDP handed down was made by one event of the log, at the unit's place, for a request
a SEND call asked for (`SentAt`); and the event at that place makes the unit what the request asked
for. -/
theorem sent_units_as_asked (kept : Kept (retainedUdpForm facts₀ c₀) rd l h)
    (reads : rd.down = udpPullReading.down)
    (handed : downs h = earlier ++ .unit unit wire :: later) :
    (∃ q e req, SentAt facts₀ c₀ l earlier.length q e req) ∧
      ∀ q e req, SentAt facts₀ c₀ l earlier.length q e req → UnitAsAsked req unit := by
  constructor
  · have down := kept.down
    rw [handed] at down
    obtain ⟨front, o, back, made, long, item⟩ := forall₂_at down
    rw [reads] at item
    obtain ⟨before, e, after, rfl, is, gives⟩ := flatMap_at (down_one facts₀ c₀) made
    obtain ⟨last, run⟩ := kept.allowed
    obtain ⟨q, q', run, step⟩ := runs_at run rfl
    obtain ⟨req, request⟩ : ∃ req, e.sentRequest = some req := by
      rcases down_cases facts₀ c₀ e with none_ | ⟨a, one⟩ | ⟨_, req, -, request⟩
      · rw [none_] at gives; cases gives
      · rw [one] at gives; cases gives; exact ((udpReading_down_iff (.unit unit wire) (.portUnreachable a)).1 item).elim
      · exact ⟨req, request⟩
    refine ⟨q, e, req, ⟨before, after, q', rfl, ?_, run, step, ?_⟩, request⟩
    · rw [Rfc.madeDown, is]; exact long
    · rw [List.flatMap_append, List.mem_append]
      rcases asked_of_step step request with ⟨packet, waits, rfl⟩ | asked
      · exact .inl (pending_asked run packet waits)
      · exact .inr (by simpa using asked)
  · intro q e req sent
    obtain ⟨f, rep, o, committed, stands, -, sameSource, allowed⟩ := sent.allowed kept reads handed
    obtain ⟨src, allowed⟩ := UdpClause.sent_allowed_iff.1 allowed
    have agree : (committedReq req committed).destination = req.destination ∧
        (committedReq req committed).tos = req.tos ∧
        (committedReq req committed).ttl = req.ttl ∧
        (committedReq req committed).dfMode = req.dfMode ∧
        (committedReq req committed).data = req.data ∧
        Udp.Host.optionOctets (committedReq req committed) = Udp.Host.optionOctets req := by
      cases committed <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨addrs, -, encodes⟩ := allowed.encoded
    obtain ⟨-, -, -, _, octets, -⟩ := encodes
    refine
      { destination := ?_
        source_named := ?_
        protocol := UScalar.eq_of_val_eq (stands.protocol.symm.trans allowed.protocol)
        tos := by rw [← stands.tos, allowed.tos, agree.2.1]
        hop_limit := by rw [← stands.hop_limit, allowed.hop_limit, agree.2.2.1]
        df_mode := by rw [← stands.df_mode, allowed.df_mode, agree.2.2.2.1]
        payload := ?_
        source_zero := ?_ }
    · have dstOcts : (toAddress unit.destination).octets = req.destination.octets :=
        Eq.trans (by cases unit.destination <;> rfl)
          (stands.destination.symm.trans (allowed.addressed.2.2.trans (congrArg _ agree.1)))
      exact address_eq_of_octets dstOcts
    · intro a named
      have srcEq : src = a := by
        have hsrc := allowed.source
        cases committed with
        | none =>
          simp only [committedReq, Udp.Host.sendSource, named, Option.some.injEq] at hsrc
          exact hsrc.symm
        | some s =>
          have eqA : s = a := sameSource a s rfl named
          simp only [committedReq, Udp.Host.sendSource, eqA, Option.some.injEq] at hsrc
          exact hsrc.symm
      have srcOcts : (toAddress unit.source).octets = a.octets := by
        rw [← srcEq]
        exact Eq.trans (by cases unit.source <;> rfl) (stands.source.symm.trans allowed.addressed.2.1)
      exact address_eq_of_octets srcOcts
    · have long := congrArg List.length (stands.payload.symm.trans octets)
      have few := congrArg List.length (allowed.options.trans agree.2.2.2.2.2)
      rw [stands.options] at few
      rw [stands.length, ← agree.2.2.2.2.1, ← few]
      simp only [Udp.layout, Udp.beBytes, List.length_append, Wire.length_beBytes,
        List.length_map, List.length_drop, List.length_take] at long ⊢
      omega
    · have srcOcts : (toAddress unit.source).octets = src.octets :=
        Eq.trans (by cases unit.source <;> rfl) (stands.source.symm.trans allowed.addressed.2.1)
      rw [Udp.Host.Address.zero, srcOcts]
      cases hinit : unit.initializing with
      | false =>
        have notInit : Udp.Host.InitializationSend f src _ = false :=
          allowed.initializing.symm.trans (stands.initializing.trans hinit)
        exact (allowed.source_ok.resolve_right (by simp [notInit])).2.2
      | true =>
        have isInit : Udp.Host.InitializationSend f src _ = true :=
          allowed.initializing.symm.trans (stands.initializing.trans hinit)
        simp only [Udp.Host.InitializationSend, Bool.and_eq_true] at isInit
        exact isInit.1.2

/-- What UDP asks IP to send, whether IP takes it or not, has UDP's protocol number. -/
theorem asked_protocol (kept : Kept (retainedUdpForm facts₀ c₀) rd l h) (reads : rd.down = udpPullReading.down)
    {item : Item Rd Rf} (gave : item ∈ downs h) (is : item = .request unit ∨ item = .unit unit wire) :
    unit.protocol = 17#u8 := by
  obtain ⟨_, _, split⟩ := List.append_of_mem gave
  have down := kept.down
  rw [split] at down
  obtain ⟨_, o, _, made, -, stands⟩ := forall₂_at down
  rw [reads] at stands
  have stands := (udpReading_down_iff item o).1 stands
  rcases is with rfl | rfl <;> cases o <;> first
    | exact UScalar.eq_of_val_eq (stands.protocol.symm.trans (made_send_protocol kept.allowed (by simp [made])))
    | exact stands.elim

/-- Where every SEND call in the log asks for TOS 0 or names none, each unit asks IP for TOS 0. -/
theorem sent_units_tos_zero (kept : Kept (retainedUdpForm facts₀ c₀) rd l h)
    (reads : rd.down = udpPullReading.down)
    (handed : downs h = earlier ++ .unit unit wire :: later)
    (asks : ∀ req, .inl (.send req) ∈ l.flatMap (retainedUdpForm facts₀ c₀).above →
      Udp.Host.sendTos req.tos = 0) : unit.tos = 0#u8 := by
  obtain ⟨⟨q, e, req, sent⟩, units⟩ := sent_units_as_asked kept reads handed
  obtain ⟨before, after, _, rfl, -, -, -, asked⟩ := sent.here
  refine UScalar.eq_of_val_eq ((units q e req sent).tos.trans (asks req ?_))
  simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, List.flatMap_nil,
    List.append_nil] at asked ⊢
  tauto

end Units

/-- Every header `Layer.prepare` gives down asks IP for no receiver limit and UDP's protocol 17.
(`UnitSend` does not constrain `receiver_limit`, so this is proved directly of `Layer.prepare`
rather than from `Kept (retainedUdpForm ...)`.) -/
theorem udp_prepare_receiver_limit_none {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (now : U64)
    (hd : fictionet_core.layer.Header Rd)
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 :=
  UdpEffect.prepare_fixed mem s s' now hd prepared

/-- Every header `Layer.prepare` gives down asks IP for the octets it names, up to the largest `u32`. -/
theorem udp_prepare_payload {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {s s' : Udp X M P R AD} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem s now = ok (some hd, s')) : hd.requested.payload.val = min hd.len.val 4294967295 :=
  UdpEffect.prepare_payload prepared

#print axioms sent_units_as_asked
#print axioms asked_protocol
#print axioms sent_units_tos_zero
#print axioms udp_prepare_receiver_limit_none
#print axioms udp_prepare_payload

end UdpLayerTop
