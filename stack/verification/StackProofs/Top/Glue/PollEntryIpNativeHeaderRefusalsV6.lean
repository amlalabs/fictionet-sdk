import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsHops
import StackProofs.Top.Glue.PollAnyIpSend6Event

/-! An IPv6 send the host refuses as too large, from any source it sends from: the packet it may
send but for its size, and the one event of the relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
  {rq : IpSend U32 Unit} {da : Std.Array U8 16#usize} {most6 : U32}

/-- The host refuses an IPv6 send as too large only after its argument checks passed. -/
theorem IpNativeEvolvedInv.tooLarge_arguments6 {times : IpTimes} {q : Whole.State}
    (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most6))) :
    ∃ sa, SendArguments6 c e6 r6 s.host.now rq sa da := by
  have route : ∃ hop, Host.route6_for (ipMem R MB) s.host rq (core.num.U128.from_be_bytes da) =
      ok (.Ok (some hop)) := by
    cases (IpEffect.header_for_effect (ipMem R MB) s.host rq (.Never (.TooLarge most6))).mp header with
    | unspecified other | held other | anyIp other => rw [destination] at other; cases other
    | v6 same found answer =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans same)
      cases (IpEffect.hop6_for_effect (ipMem R MB) s.host rq _ _).mp found with
      | noHop =>
        cases (IpEffect.header_to_effect rq v6.HEADER s.host.payload_max.2 none _).mp answer
      | fits route => exact ⟨_, route⟩
    | v6Refused same found =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans same)
      cases (IpEffect.hop6_for_effect (ipMem R MB) s.host rq _ _).mp found with
      | refused route =>
        cases (IpEffect.route6_for_effect (ipMem R MB) s.host rq _ _).mp route with
        | checked _ _ _ _ _ _ _ pick =>
          cases pick with
          | lookup _ _ answer => cases answer
      | tooLarge route => exact ⟨_, route⟩
  obtain ⟨_, route⟩ := route
  exact inv.sendArguments6 destination route

/-- Any IPv6 `.Never (.TooLarge most6)` answer from `Host.header_for` passes all IPv6 argument
checks and therefore yields the `Ipv6Built` and oversize witness required by
`SendResultUp6 ... .tooLarge`, at the host with the source among its own. -/
theorem ipNative_header_tooLarge_v6_built {times : IpTimes} {q : Whole.State} {sa : Std.Array U8 16#usize}
    (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (destination : rq.destination = .V6 da) (source : rq.source = .V6 sa)
    (over : most6.val < rq.payload.val)
    (limit : most6.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
        ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩)))
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most6))) :
    ∀ pay : List UInt8, pay.length = rq.payload.val →
      ((∃ fr, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) (sendOf rq pay) fr) ∧
        ∀ fr, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) (sendOf rq pay) fr →
          min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
            (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (sendKey (sendOf rq pay))) <
              fr.bytes.length) ∨
      ((sendOf rq pay).payload.length > 65535 ∧
        ∃ fr, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) { sendOf rq pay with payload := [] } fr) := by
  obtain ⟨sa', args⟩ := inv.tooLarge_arguments6 destination header
  obtain rfl := addresses.Address.V6.inj (source.symm.trans args.source)
  intro pay length
  by_cases fits : rq.payload.val ≤ 65535
  · left
    obtain ⟨_, built, _⟩ := args.packet e4 g4 g6 r4 0#u128 pay (by omega)
    refine ⟨⟨_, built⟩, fun fr other => ?_⟩
    have least := ipv6_built_bytes_ge _ _ _ other
    rw [show (sendOf rq pay).payload.length = rq.payload.val from length] at least
    rw [args.key]
    omega
  · right
    obtain ⟨_, built, _⟩ := args.packet e4 g4 g6 r4 0#u128 [] (by simp)
    exact ⟨by change pay.length > 65535; omega, _, built⟩

/-- A too-large IPv6 send is one untimed event on the same state. The host reads only the IPv6
entries of the route cache: `entries` are any that answer as those of the state do. -/
theorem SendView.tooLarge6_step {times : IpTimes} {st : IpEvolvedState} {entries : List RouteEntry}
    (view : SendView c₀ c e4 e6 r4 r6 g4 g6 st)
    (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s
      { st.q with paths := { st.q.paths with routes := entries } })
    (cache : ∀ {cfg : HostConfig} {k : PathKey} {hop : List UInt8}, k.ipv6 = true →
      FirstHop cfg { st.q.paths with routes := entries } k hop → FirstHop cfg st.q.paths k hop)
    (fresh : Last6Fresh r6 s) (aged : st.q.aged = s.host.now.val) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most6))) :
    ∃ selected, IpNativeEvolvedStep c₀ st
      (sendEv (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge) s.host.now
        (senderOf c e4 e6 r4 r6 s.host.now rq) none selected) st := by
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 inv fresh aged destination
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans header)
  have refused := post.never (.TooLarge most6) rfl
  simp only [NativeHeaderRefusal, destination] at refused
  rcases refused with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, same, over, sa, nh, source, hop, limit⟩
  · cases bad
  · cases bad
  cases same
  obtain ⟨sa', args⟩ := inv.tooLarge_arguments6 destination header
  obtain rfl := addresses.Address.V6.inj (source.symm.trans args.source)
  have built := ipNative_header_tooLarge_v6_built inv destination source over limit header
  set dst := core.num.U128.from_be_bytes da
  have chosen : ∃ selected : Option U128,
      (∀ router, selected = some router →
        LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv s.host.now.val (some router.bv)) ∧
      ∃ first, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected) st.q.paths
        ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩ first := by
    rcases ipNative_firstHop6_of_configuredHop6_some (e4 := e4) (g4 := g4) (g6 := g6)
        (src := wire sa.val) (tos := rq.tos.val) inv.paths hop with ⟨first, found⟩ | ⟨router, longest, found⟩
    · exact ⟨none, (fun _ h => nomatch h), first, cache rfl found⟩
    · exact ⟨some router, (fun _ h => by cases h; exact longest), _, cache rfl found⟩
  obtain ⟨selected, longest, first, found⟩ := chosen
  refine ⟨selected, view.send6_step (q' := st.q) (by simp [Whole.Ev.Reconfig]) rfl rfl aged longest
    (Whole.StepSend6RefusedFacts.step ⟨fun pay length => ?_, rfl⟩)⟩
  exact ⟨args.family pay, (fun bad => by cases bad),
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, built pay length,
      ⟨first, by
        rw [RfcFormIpReading.ipRequestOf_send, args.key, Whole.firstHop_cfg6]
        exact (firstHop6_taking rfl).mpr found⟩⟩))⟩,
    (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    (fun _ _ _ bad => by cases bad)⟩

#print axioms IpNativeEvolvedInv.tooLarge_arguments6
#print axioms ipNative_header_tooLarge_v6_built
#print axioms SendView.tooLarge6_step

end StackGlue.Poll
