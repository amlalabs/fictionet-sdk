import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Transport

/-! Native no-output IPv6 terminals on the routed whole-packet relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem terminalBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- The actual IPv6 delivery terminal returns Done with no host mutation
for No Next Header, IPsec, and an upper payload past the native U32 bound. -/
theorem native_v6_arrive_terminal_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool)
    (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨
      (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    v6.arrive (ipMem R MB) s now link p = ok (.Done, s) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q := by
  dsimp only
  let cfg := hostOf c e4 e6 g4 g6
  let c1280 : Config := { c with mtu := 1280#usize }
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  let mem := ipMem R MB
  have cfgOk : ConfigOk c1280 e4 e6 g4 g6 := inv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨wf, limit, _, source, destination, jumbo, walk⟩ :=
    native_v6_decode_ok_readback p header decode
  have view := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo
  obtain ⟨valid, sourceRun, validIff⟩ := ok_of_spec (source_ok_spec header.source)
  obtain ⟨ours, destinationRun, oursEq⟩ := ok_of_spec
    (for_us6_native_addr_groups inv.addr6 (by rw [inv.cfgEq]; exact inv.anyIpOff) inv.groups6Len inv.groups6Take
      (fun g member => (inv.cfgOk.groups6_ok g member).1) header.destination)
  have addressed1280 := (hostOf_with_mtu_addressed6 c 1280#usize e4 e6 g4 g6 (wire p.val)).mpr addressed
  rw [addressed6_iff c1280 e4 e6 g4 g6 cfgOk (wire p.val), source6_eq _ wf.1,
    destination6_eq _ wf.1, ← source, ← destination] at addressed1280
  have validTrue : valid = true := validIff.mpr addressed1280.1
  have oursTrue : ours = true := oursEq.trans addressed1280.2
  have arrive (nonFragment : ∀ at_, header.tail ≠ .Fragment at_)
      (deliver : v6.deliver mem s.host now header link false p = ok (.Done, s.host)) :
      v6.arrive mem s now link p = ok (.Done, s) := by
    unfold v6.arrive
    refine terminalBind decode (terminalBind (a := some (header.source, header.destination)) rfl ?_)
    dsimp only
    refine terminalBind sourceRun ?_
    rw [ite_eq_left validTrue]
    refine terminalBind destinationRun ?_
    rw [ite_eq_left oursTrue]
    cases tail : header.tail with
    | Fragment at_ => exact False.elim (nonFragment at_ tail)
    | Upper _ _ | Ipsec _ _ | NoNext _ => exact terminalBind deliver rfl
  rcases terminal with ⟨at_, tail⟩ | ⟨pr, at_, tail⟩ | ⟨pr, at_, tail, size⟩
  · rw [tail] at walk
    have noNext := view.no_next at_.val walk
    have noAccepted (protocol pos : Nat) (accepted : Accepted6 cfg (wire p.val) protocol pos) : False := by
      have impossible := accepted.2.2
      rw [noNext] at impossible
      cases impossible
    exact ⟨arrive (by intro offset; simp [tail]) (by unfold v6.deliver; rw [tail]),
      ⟨Or.inl ⟨fun ⟨pr, pos, accepted, _⟩ => noAccepted pr pos accepted,
        fun ⟨pos, accepted⟩ => noAccepted 58 pos accepted⟩, rfl⟩⟩
  · rw [tail] at walk
    obtain ⟨known, viewIpsec⟩ := view.ipsec pr.val at_.val walk
    have sameProtocol (protocol pos : Nat) (accepted : Accepted6 cfg (wire p.val) protocol pos) : protocol = pr.val := by
      have equal := accepted.2.2
      rw [viewIpsec] at equal
      injection equal with same _
      exact same.symm
    have step : Whole.Step cfg ipChoices q (.recv6 (wire p.val) mc .none) q := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨protocol, pos, accepted, _, notEsp, notAh, _⟩
        have exactPr := sameProtocol protocol pos accepted
        rcases known with esp | ah <;> omega
      · rintro ⟨pos, accepted⟩
        have exactPr := sameProtocol 58 pos accepted
        rcases known with esp | ah <;> omega
    exact ⟨arrive (by intro offset; simp [tail]) (by unfold v6.deliver; rw [tail]), step⟩
  · have maxVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    have oversized : header.end > UScalar.cast .Usize core.num.U32.MAX := by
      change (UScalar.cast .Usize core.num.U32.MAX : Usize).val < header.end.val
      rw [maxVal]
      exact size
    have sizeLimit : 2 ^ 32 ≤ limit6 (wire p.val) := by
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      rw [← limit]
      omega
    exact ⟨arrive (by intro offset; simp [tail]) (by
      unfold v6.deliver
      rw [tail]
      simp only [lift, bind_ok, oversized, ↓reduceIte]), ⟨Or.inr ⟨rfl, rfl, sizeLimit⟩, rfl⟩⟩

/-- The exact whole IPv6 no-output terminals record the native conditional
route clock update and their ordinary receive on the routed relation. -/
theorem ipNativeRoutedAt_arrive_v6_terminal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨
      (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  apply ipNativeRoutedAt_arrive_v6_done now p mc atSt hMono
  intro _ _ inv
  exact native_v6_arrive_terminal_routed inv (callNow now) p mc header decode addressed terminal

end StackGlue.Poll
