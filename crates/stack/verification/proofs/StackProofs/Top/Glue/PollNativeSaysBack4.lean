import IpLayer.Top.Form.HandBack
import IpLayer.Top.Form.TakenSelf
import StackProofs.Top.Glue.PollAnyIpV4Arrival
import StackProofs.Top.Glue.PollNativeHanded4

/-! # What the host says of an IPv4 datagram that the transport hands back

`SaysBack4`: it owes a Destination Unreachable or none, as the rules want, or its memory refused the octets of one that was due.
Either is one event of an arrival (`SaysBack4.step`), counted (`SaysBack4.counts`) and answered as the rules say
(`SaysBack4.answer`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the host says at `at_` of the datagram `p`, which came as `link` and is handed back for `why`, when it owes what `left` says:
the event, and what it owes after. `cfg` is the host that has the destination of `p`. The limit on the rate of errors goes from `limit`
to `limit'`, the counters of Identifications from `i` to `i'`. -/
inductive SaysBack4 (c : Config) (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (left : Whole.State) (at_ : Nat)
    (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) (limit limit' : icmp.Limit) (i i' : Whole.Ids4) :
    Whole.Ev → Whole.State → Prop
  | owes {owe : List StackBoundary.Frame}
      (step : Whole.Step cfg ipChoices left (.handBack4 at_ p link why owe) { left with owed := left.owed ++ owe })
      (ids : IdsOwe c left.owed i owe i') (message : RefusedMessage4 cfg r4 r6 left at_ p link false limit limit' owe) :
      SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' (.handBack4 at_ p link why owe)
        { left with owed := left.owed ++ owe }
  | lost {no : Machines.Storage.Refusal} (asks : left.Asks (longestError p) ∧ left.MayAsk (left.kept + longestError p) no) (unmoved : i' = i)
      (same : limit' = limit) (due : ¬ NoErrorBack4 cfg r4 r6 left at_ p link false []) :
      SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' (.refused (.handedBack at_ p link why) no)
        { left with refused := left.refused ++ [no] }

variable {c c₀ : Config} {cfg base : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6} {left q' : Whole.State} {at_ : Nat}
  {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack} {limit limit' : icmp.Limit} {i i' : Whole.Ids4} {ev : Whole.Ev}

/-- The event reads as a datagram handed back at `at_`, and as no other. -/
theorem SaysBack4.reads (said : SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' ev q') :
    ipNativeRoutedBelow c₀ (.evolved (.normal ev)) = [] ∧ ipNativeRoutedAbove c₀ (.evolved (.normal ev)) = [.handBack p link why] ∧
      ipNativeRoutedUp c₀ (.evolved (.normal ev)) = [] ∧ ipNativeRoutedDown c₀ (.evolved (.normal ev)) = [] ∧
      ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some at_ := by
  cases said <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SaysBack4.ordinary (said : SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' ev q') : ¬ ev.Reconfig := by
  cases said <;> exact id

/-- Only the messages owed change, or the record of refusals. -/
theorem SaysBack4.kept (said : SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' ev q') :
    q'.paths = left.paths ∧ q'.reasm = left.reasm := by
  cases said <;> exact ⟨rfl, rfl⟩

/-- It is an event of the host, whatever address the host takes in for `p`. -/
theorem SaysBack4.step {st : IpEvolvedState} {t : U64} {address : TakenAddress} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128}
    (said : SaysBack4 c (hostConfigTaking (hostOf c e4 e6 g4 g6) address) r4 r6 left t.val p link why limit limit' i i' ev q')
    (host : ({ st with q := left } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (none_ : address.v4 = none → address = {}) (taking : ({ st with q := left } : IpEvolvedState).Taking c₀ t address none) :
    IpNativeRoutedStep c₀ { st with q := left } (arrivalEv4 ev t address none) { st with q := q' } := by
  cases said with
  | owes step => exact arrivalEv4_step host id (.inr rfl) none_ taking nofun step
  | lost asks => exact arrivalEv4_step host id (.inr rfl) none_ taking nofun ⟨asks.1, asks.2, rfl⟩

/-- The counters may have moved on with the clock before. -/
theorem SaysBack4.ids {i₀ : Whole.Ids4} (said : SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' ev q') (idle : i₀.Idle i)
    (key : c.ipv4_id_key = c₀.ipv4_id_key) : IdsStep c₀ left i₀ ev q' i' := by
  cases said with
  | owes _ ids => exact (ids.after idle).of_key key
  | lost _ unmoved => exact .silent rfl (unmoved ▸ idle)

theorem SaysBack4.rule {st : IpEvolvedState} {t : U64} {address : TakenAddress}
    (said : SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' ev q') :
    AnswerRule4 c₀ { st with q := left } (arrivalEv4 ev t address none) { st with q := q' } := by
  cases said <;> exact answerRule4_quiet trivial rfl

/-- The call that says it counts the error it owes, among events that owe none. -/
theorem SaysBack4.counts {before : Nat} {t : U64} {address : TakenAddress} {pre tail : List IpNativeRoutedEv}
    (said : SaysBack4 c cfg r4 r6 left at_ p link why limit limit' i i' ev q') (le : before ≤ at_) (quietPre : errorTimes4 pre = [])
    (quietTail : errorTimes4 tail = []) (past : List Nat) (counted : ErrorsCounted limit before past) :
    ErrorsCounted limit' at_ (past ++ errorTimes4 (pre ++ [arrivalEv4 ev t address none] ++ tail)) := by
  cases said with
  | owes _ _ message => exact message.counts le quietPre quietTail past counted
  | lost _ _ same =>
    rw [errorTimes4_append, errorTimes4_append, quietPre, quietTail, errorTimes4, List.filterMap_cons, errorTime4_arrivalEv4, same]
    simpa [errorOf4] using counted.kept le

/-- And answers as the rules say. -/
theorem SaysBack4.answer {im : IpMemory} {host : StackDifftest.StackHost im} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} {st : IpEvolvedState} {t : U64} {past : List Nat}
    (said : SaysBack4 c (hostTaking4 c e4 e6 g4 g6 host p) r4 r6 st.q t.val p link why limit limit' i i' ev q')
    (config : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (routes4 : st.tried4 = r4) (routes6 : st.tried6 = r6)
    (taken : takenFor4 host p = st.takenFor4 t p) (version : byteAt p 0 / 16 = 4)
    (handed : (hostTaking4 c e4 e6 g4 g6 host p).local4 (destination4 p) = true → Handed4 (hostTaking4 c e4 e6 g4 g6 host p) p)
    (counted : ErrorsCounted limit t.val past) : BackSaid4 c₀ st past t p link why ev q' := by
  cases said with
  | owes _ _ message => exact .owes (message.answer config routes4 routes6 taken version handed counted)
  | lost _ _ _ due =>
    refine .lost version ?_
    rw [routes4, routes6, config, ← taken]
    exact due

end StackGlue.Poll
