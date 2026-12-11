import StackProofs.Lemmas.Driven.UdpEthReady
import StackProofs.Lemmas.Driven.OwnAfter
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Tx.EmitUdpEth

/-! # Step `udpEthEmit`: UDP's datagram written on Ethernet

`net` prepares UDP's next datagram (`prepare_udp_eth`) and, given a buffer of
the plan's frame length, writes it (`emit_udp_eth`,
`StackDriven.Call.udpEthEmit`): UDP's octets into `out[hdr..total]`, IP's
header into `out[14..total]`, the link's Ethernet header over `out[..total]`
(`wrap_resolved` to the address `send_to` found, the link's `wrap` by bridge
L2), the stack's deadline synced after an IPv6 hop, and zeros up to
`MIN_FRAME`.

`udp_eth_emit_keeps`: on Ethernet (`net` calls it only there), the prepare
and the emit keep the relation, and exactly the frame written goes down,
zero-padded to 60 octets as the link's header asks (RFC 894). Hypotheses as
`udp_eth_keeps`, and `IpHeaderFacts`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

local notation "LKM" =>
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₁ E₂ E₃ E₄ Q₂ A₂ Q₃ X₃ : Type}
  {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
  {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
      (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
      (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (Item Device Device)}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
      (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
      (Item LinkReq fictionet_interface_packets.Taken)}
  {rd₃ : Reading B₃ U₃ W₃ D₃ (Took IpUp Refusal) (Told TcpUp X₃ Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError Q₃)
      (Item IpReq Unreachable)}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took IpUp Refusal)
      (Told UdpUp (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item IpReq Unreachable)}
  {ipApi : Api (IpState R MB) Q₂ A₂} {tcpTakes : TcpTakes M Bf Rn Rw Ow}
  {tcpApi : Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) Q₃ X₃}
  {b₁ b₂ b₃ b₄ : Nat} {back : Device → Frame → Prop}
  {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop}
  {u₃ : fictionet_interface_streams.tcp.TcpError → TcpUp → Prop}
  {u₄ : fictionet_interface_datagrams_with_ports.RecvError → UdpUp → Prop}
  {sz₀ : Device → Nat → Prop} {sz₁ : LinkReq → Nat → Prop} {sz₂ : IpReq → Nat → Prop}
  {sz₃ sz₄ : fictionet_core.layer.NoUnit → Nat → Prop}
  {Rel₁ : LinkState → List E₁ →
    List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer) → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`udpEthEmit` keeps the relation**, on Ethernet. -/
theorem udp_eth_emit_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (hf : IpHeaderFacts Rel₂) (ko : IpKeepsOwn R MB) (lk : LinkKeepsOwn) (l2 : BridgeL2)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (hmed : s.stack.link.medium = .Ethernet)
    {st₁ st' : (Stack R MB)} {udp₁ udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.EthPlan}
    {out out' : Slice U8}
    (hp : tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁))
    (hlen : out.length = plan.frame_len.val)
    (he : tx.Stack.emit_udp_eth umem st₁ udp₁ plan out = ok (st', udp', out')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
        ⟨st', { s.up with udp := udp' }⟩ H' ∧ Crossed (.wrote out') H H' := by
  obtain ⟨hg, o⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨l₁, l₂, l₃, L₄, h₁, h₂, hpl, h₃, h₄, hd, ipHd, mac, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄,
    emitC, szd, ha, hs, eip, enow, edue, vhdr, vtot, vfl, emac, eipr, elr⟩ :=
    udp_eth_prepare_emit m₂ m₄ hg hp
  have h14 : fictionet_layer_link.HEADER.val = 14 := by unfold fictionet_layer_link.HEADER; rfl
  have h60 : fictionet_layer_link.MIN_FRAME.val = 60 := by unfold fictionet_layer_link.MIN_FRAME; rfl
  have outLen : out.val.length = plan.frame_len.val := hlen
  -- the emit's guard holds
  rw [StackEffect.Tx.emit_udp_eth_eq] at he
  have c1 : fictionet_layer_link.HEADER ≤ plan.hdr_len := by
    show fictionet_layer_link.HEADER.val ≤ plan.hdr_len.val
    omega
  have c2 : plan.hdr_len ≤ plan.total := by show plan.hdr_len.val ≤ plan.total.val; omega
  have c3 : plan.total ≤ plan.frame_len := by show plan.total.val ≤ plan.frame_len.val; omega
  have c4 : plan.frame_len ≤ Slice.len out := by
    show plan.frame_len.val ≤ (Slice.len out).val
    simp only [Slice.len_val]
    omega
  simp only [c1, c2, c3, c4, decide_true, Bool.and_self, ↓reduceIte] at he
  -- UDP's octets into `out[hdr..total]`
  obtain ⟨body, back₁, idx₁, bodyVal, backVal₁⟩ :=
    range_write out plan.hdr_len plan.total c2 (by omega)
  have bodyLen : body.length = hd.len.val := by
    change body.val.length = _
    rw [bodyVal]
    simp only [List.length_take, List.length_drop]
    omega
  obtain ⟨u₂, bOut, es', hem, bOutLen, i₄₂, at'', on''⟩ := emitC body bodyLen
  have hem' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      umem udp₁ s.stack.last_now body = ok (u₂, bOut) := hem
  rw [enow, idx₁, bind_ok] at he
  simp only [Aeneas.Std.uncurry, hem', bind_ok] at he
  have bOutLen' : bOut.val.length = hd.len.val := bOutLen
  set P := out.val.take plan.hdr_len.val with hP
  set D := out.val.drop plan.total.val with hD
  have PLen : P.length = plan.hdr_len.val := by rw [hP, List.length_take]; omega
  have out1Val : (back₁ bOut).val = P ++ (bOut.val ++ D) := by
    rw [backVal₁ bOut (by rw [bOutLen]; omega), List.append_assoc]
  have out1Len : (back₁ bOut).length = plan.frame_len.val := by
    change (back₁ bOut).val.length = _
    rw [out1Val, List.length_append, List.length_append, PLen, bOutLen', hD, List.length_drop]
    omega
  -- IP's header into `out[14..total]`
  obtain ⟨ipIn, back₂, idx₂, ipInVal, backVal₂⟩ :=
    range_write (back₁ bOut) fictionet_layer_link.HEADER plan.total (by omega) (by omega)
  have ipInEq : ipIn.val = P.drop 14 ++ bOut.val := by
    rw [ipInVal, out1Val, h14, List.drop_append_of_le_length (by omega), ← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, List.length_drop, PLen, bOutLen']; omega)
  have ipInLen : ipIn.length = plan.total.val - 14 := by
    change ipIn.val.length = _
    rw [ipInEq, List.length_append, List.length_drop, PLen, bOutLen']
    omega
  have ipInDrop : ipIn.val.drop ipHd.len.val = bOut.val := by
    rw [ipInEq]
    exact List.drop_left' (by rw [List.length_drop, PLen]; omega)
  obtain ⟨o₂, ho₂, nowC, -, -⟩ := m₂.header hd.requested i₂
  rw [ha] at ho₂
  have eo₂ : fictionet_core.layer.Sending.Now ipHd = o₂ := Result.ok_injective ho₂
  subst eo₂
  obtain ⟨wlen, -, wrapC, -⟩ := nowC ipHd rfl
  obtain ⟨fam, bytesLe, leastLe⟩ := hf _ _ _ _ _ i₂ ha
  have szi : sz₂ hd.requested (ipIn.length - ipHd.len.val) := by
    have : ipIn.length - ipHd.len.val = hd.len.val := by omega
    rw [this]
    exact szd
  obtain ⟨ip', ipOut, es₂, hw, ipOutLen, ipOutDrop, szl, i₂', at₂, on₂⟩ :=
    wrapC s.stack.last_now ipIn (by omega) szi
  have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.stack.ip s.stack.last_now hd.requested ipIn = ok (ip', ipOut) := hw
  rw [idx₂, bind_ok] at he
  simp only [Aeneas.Std.uncurry, eip, eipr, hw', bind_ok] at he
  have ipOutLen' : ipOut.val.length = plan.total.val - 14 := by
    change ipOut.length = _
    rw [ipOutLen, ipInLen]
  have out2Val : (back₂ ipOut).val = P.take 14 ++ (ipOut.val ++ D) := by
    rw [backVal₂ ipOut (by rw [ipOutLen, ipInLen, h14]), out1Val, h14, List.append_assoc]
    congr 1
    · exact List.take_append_of_le_length (by omega)
    · congr 1
      rw [← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, PLen, bOutLen']; omega)
  have out2Len : (back₂ ipOut).length = plan.frame_len.val := by
    change (back₂ ipOut).val.length = _
    rw [out2Val, List.length_append, List.length_append, List.length_take, ipOutLen', hD,
      List.length_drop]
    omega
  -- the link's Ethernet header over `out[..total]`
  obtain ⟨pre, back₃, idx₃, preVal, backVal₃⟩ := prefix_write (back₂ ipOut) plan.total (by omega)
  have preEq : pre.val = P.take 14 ++ ipOut.val := by
    rw [preVal, out2Val, ← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, List.length_take, ipOutLen']; omega)
  have preLen : pre.length = plan.total.val := by
    change pre.val.length = _
    rw [preEq, List.length_append, List.length_take, ipOutLen']
    omega
  have preDrop : pre.val.drop 14 = ipOut.val := by
    rw [preEq]
    exact List.drop_left' (by rw [List.length_take]; omega)
  obtain ⟨hd₁, hh₁, shape, weq⟩ := l2.now _ _ _ _ hs
  obtain ⟨hlen₁, hleast₁⟩ := shape hmed
  obtain ⟨o₁, ho₁, nowL, -, -⟩ := m₁.header ipHd.requested i₁
  rw [hh₁] at ho₁
  have eo₁ : fictionet_core.layer.Sending.Now hd₁ = o₁ := Result.ok_injective ho₁
  subst eo₁
  obtain ⟨-, -, wrapL, -⟩ := nowL hd₁ rfl
  have padIp : pad ipHd.least.val ipOut.val = ipOut.val := pad_of_le (by omega)
  have szk : sz₁ ipHd.requested (pre.length - hd₁.len.val) := by
    have e : pre.length - hd₁.len.val = (pad ipHd.least.val ipOut.val).length := by
      rw [padIp, hlen₁, h14, preLen, ipOutLen']
    rw [e]
    exact szl
  obtain ⟨link₂, lOut, es₁, hwl, lOutLen, -, -, i₁', at₁, on₁⟩ :=
    wrapL s.stack.last_now pre (by rw [hlen₁, h14, preLen]; omega) szk
  have hwr : fictionet_layer_link.Link.wrap_resolved LKM st₁.link s.stack.last_now ipHd.requested mac pre =
      ok (link₂, lOut) := by rw [← weq]; exact hwl
  have lw := lk.wrap _ _ _ _ _ _ hwl
  rw [idx₃, bind_ok] at he
  simp only [Aeneas.Std.uncurry, elr, emac, hwr, bind_ok] at he
  have lOutLen' : lOut.val.length = plan.total.val := by change lOut.length = _; rw [lOutLen, preLen]
  have out3Val : (back₃ lOut).val = lOut.val ++ D := by
    rw [backVal₃ lOut (by rw [lOutLen, preLen]), out2Val, ← List.append_assoc]
    congr 1
    exact List.drop_left' (by rw [List.length_append, List.length_take, ipOutLen']; omega)
  have out3Len : (back₃ lOut).length = plan.frame_len.val := by
    change (back₃ lOut).val.length = _
    rw [out3Val, List.length_append, lOutLen', hD, List.length_drop]
    omega
  -- what went down: the link's frame, padded to the least frame
  have written : ∀ (X : (Stack R MB)) (Y : fictionet_layer_udp.Udp UX UM UP UR UAD),
      (if plan.total < plan.frame_len then (do
        let (s6, index_mut_back3) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) (back₃ lOut)
          { start := plan.total, «end» := plan.frame_len }
        let s7 ← core.slice.Slice.fill core.clone.CloneU8 s6 0#u8
        ok (X, Y, index_mut_back3 s7))
      else ok (X, Y, back₃ lOut)) = ok (st', udp', out') →
      st' = X ∧ udp' = Y ∧ out'.val = pad hd₁.least.val lOut.val := by
    intro X Y hw4
    rw [hleast₁, h60]
    by_cases short : plan.total < plan.frame_len
    · rw [ite_eq_left_of_eq_true _ _ (eq_true short)] at hw4
      have short' : plan.total.val < plan.frame_len.val := short
      obtain ⟨tail, back₄, idx₄, tailVal, backVal₄⟩ :=
        range_write (back₃ lOut) plan.total plan.frame_len c3 (by omega)
      have tailLen : tail.length = plan.frame_len.val - plan.total.val := by
        change tail.val.length = _
        rw [tailVal]
        simp only [List.length_take, List.length_drop]
        have : (back₃ lOut).val.length = (back₃ lOut).length := rfl
        omega
      obtain ⟨zeros, filled, zerosLen, zerosVal⟩ := StackDifftest.ok_of_spec
        (core.slice.Slice.fill.spec core.clone.CloneU8 tail 0#u8 (by simp [liftFun1]))
      rw [idx₄, bind_ok] at hw4
      simp only [Aeneas.Std.uncurry, filled, bind_ok] at hw4
      obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Result.ok_injective hw4)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
      refine ⟨rfl, rfl, ?_⟩
      have zerosShape : zeros.val = List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
        have tl : tail.val.length = plan.frame_len.val - plan.total.val := tailLen
        simpa only [Slice.length, tl] using zerosVal
      rw [backVal₄ zeros (by rw [zerosLen, tailLen]), out3Val, List.take_left' lOutLen']
      have : (lOut.val ++ D).drop plan.frame_len.val = [] := List.drop_eq_nil_of_le (by
        rw [List.length_append, lOutLen', hD, List.length_drop]
        omega)
      rw [this, List.append_nil, zerosShape, pad, lOutLen']
      have : plan.frame_len.val = 60 := by omega
      rw [this]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false short)] at hw4
      obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Result.ok_injective hw4)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
      refine ⟨rfl, rfl, ?_⟩
      have short' : ¬ plan.total.val < plan.frame_len.val := short
      have dnil : D = [] := List.drop_eq_nil_of_le (by omega)
      rw [out3Val, dnil, List.append_nil, pad_of_le (by omega)]
  -- the joins
  rw [ipInDrop, padIp] at i₂'
  rw [hlen₁, h14, preDrop] at i₁'
  obtain ⟨ep, j'⟩ := joins_unit_down j hd.requested bOut.val ipHd.requested ipOut.val hd₁.requested
    (pad hd₁.least.val lOut.val)
  have grown : ∀ st₂ : (Stack R MB), st₂.link = link₂ → st₂.ip = ip' →
      Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g s.stack.last_now st₂.link st₂.ip s.up.tcp u₂
        (H ++ [.down (.unit hd₁.requested (pad hd₁.least.val lOut.val))]) := by
    intro st₂ el ei
    rw [el, ei]
    exact ⟨l₁ ++ es₁, l₂ ++ es₂, l₃, L₄ ++ es', _, _, _, h₃, _, i₁', i₂', i₃, i₄₂, j',
      stamped_grow t₁ at₁ on₁, stamped_grow t₂ at₂ on₂, t₃, stamped_grow t₄ at'' on''⟩
  cases hnh : ipHd.requested.next_hop with
  | V4 a =>
    simp only [hnh, bind_ok, Aeneas.Std.uncurry, Bool.false_eq_true, ↓reduceIte] at he
    obtain ⟨e1, e2, wv⟩ := written _ _ he
    rw [e1, e2]
    obtain ⟨due₂, arp₂⟩ := lw.2 ⟨a, hnh⟩
    refine ⟨_, Grown.finish (grown _ rfl rfl) (own_after o rfl rfl lw.1 (ko.wrap _ _ _ _ _ _ hw) ?_),
      by simp, hd₁.requested, ?_⟩
    · show st₁.link_due.val = min link₂.due.val link₂.arp_due.val
      rw [edue, due₂, arp₂]
      exact o.link_due
    · simp [wv]
  | V6 a =>
    simp only [hnh, bind_ok, Aeneas.Std.uncurry, ↓reduceIte] at he
    obtain ⟨st₂, hsy, he⟩ := bind_ok_inv he
    obtain ⟨st₃, hsy', sl, si, sn, sd⟩ := sync_keeps
      { st₁ with last_now := s.stack.last_now, link := link₂, ip := ip' }
    rw [hsy'] at hsy
    obtain rfl := Result.ok_injective hsy
    obtain ⟨e1, e2, wv⟩ := written _ _ he
    rw [e1, e2]
    refine ⟨_, Grown.finish (grown _ sl si)
      (own_after o sn rfl (by show LinkOwnKept _ st₃.link _; rw [sl]; exact lw.1)
        (by show IpOwnKept _ st₃.ip _; rw [si]; exact ko.wrap _ _ _ _ _ _ hw) sd), by simp,
      hd₁.requested, ?_⟩
    simp [wv]

/-- **`udpEthEmit` returns**: the emit on the prepare's plan and a buffer of
the plan's frame length returns, on Ethernet (`r₃` is any spec of the TCP
part; the emit does not read it). -/
theorem udp_eth_emit_returns
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃) (hf : IpHeaderFacts Rel₂) (l2 : BridgeL2)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (hmed : s.stack.link.medium = .Ethernet)
    {st₁ : (Stack R MB)} {udp₁ : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.EthPlan}
    {out : Slice U8}
    (hp : tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁))
    (hlen : out.length = plan.frame_len.val)
    : ∃ r, tx.Stack.emit_udp_eth umem st₁ udp₁ plan out = ok r := by
  obtain ⟨hg, -⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨l₁, l₂, l₃, L₄, h₁, h₂, hpl, h₃, h₄, hd, ipHd, mac, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄,
    emitC, szd, ha, hs, eip, enow, edue, vhdr, vtot, vfl, emac, eipr, elr⟩ :=
    udp_eth_prepare_emit m₂ m₄ hg hp
  have h14 : fictionet_layer_link.HEADER.val = 14 := by unfold fictionet_layer_link.HEADER; rfl
  have h60 : fictionet_layer_link.MIN_FRAME.val = 60 := by unfold fictionet_layer_link.MIN_FRAME; rfl
  have outLen : out.val.length = plan.frame_len.val := hlen
  -- the emit's guard holds
  rw [StackEffect.Tx.emit_udp_eth_eq]
  have c1 : fictionet_layer_link.HEADER ≤ plan.hdr_len := by
    show fictionet_layer_link.HEADER.val ≤ plan.hdr_len.val
    omega
  have c2 : plan.hdr_len ≤ plan.total := by show plan.hdr_len.val ≤ plan.total.val; omega
  have c3 : plan.total ≤ plan.frame_len := by show plan.total.val ≤ plan.frame_len.val; omega
  have c4 : plan.frame_len ≤ Slice.len out := by
    show plan.frame_len.val ≤ (Slice.len out).val
    simp only [Slice.len_val]
    omega
  simp only [c1, c2, c3, c4, decide_true, Bool.and_self, ↓reduceIte]
  -- UDP's octets into `out[hdr..total]`
  obtain ⟨body, back₁, idx₁, bodyVal, backVal₁⟩ :=
    range_write out plan.hdr_len plan.total c2 (by omega)
  have bodyLen : body.length = hd.len.val := by
    change body.val.length = _
    rw [bodyVal]
    simp only [List.length_take, List.length_drop]
    omega
  obtain ⟨u₂, bOut, es', hem, bOutLen, i₄₂, at'', on''⟩ := emitC body bodyLen
  have hem' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      umem udp₁ s.stack.last_now body = ok (u₂, bOut) := hem
  rw [enow, idx₁, bind_ok]
  simp only [Aeneas.Std.uncurry, hem', bind_ok]
  have bOutLen' : bOut.val.length = hd.len.val := bOutLen
  set P := out.val.take plan.hdr_len.val with hP
  set D := out.val.drop plan.total.val with hD
  have PLen : P.length = plan.hdr_len.val := by rw [hP, List.length_take]; omega
  have out1Val : (back₁ bOut).val = P ++ (bOut.val ++ D) := by
    rw [backVal₁ bOut (by rw [bOutLen]; omega), List.append_assoc]
  have out1Len : (back₁ bOut).length = plan.frame_len.val := by
    change (back₁ bOut).val.length = _
    rw [out1Val, List.length_append, List.length_append, PLen, bOutLen', hD, List.length_drop]
    omega
  -- IP's header into `out[14..total]`
  obtain ⟨ipIn, back₂, idx₂, ipInVal, backVal₂⟩ :=
    range_write (back₁ bOut) fictionet_layer_link.HEADER plan.total (by omega) (by omega)
  have ipInEq : ipIn.val = P.drop 14 ++ bOut.val := by
    rw [ipInVal, out1Val, h14, List.drop_append_of_le_length (by omega), ← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, List.length_drop, PLen, bOutLen']; omega)
  have ipInLen : ipIn.length = plan.total.val - 14 := by
    change ipIn.val.length = _
    rw [ipInEq, List.length_append, List.length_drop, PLen, bOutLen']
    omega
  have ipInDrop : ipIn.val.drop ipHd.len.val = bOut.val := by
    rw [ipInEq]
    exact List.drop_left' (by rw [List.length_drop, PLen]; omega)
  obtain ⟨o₂, ho₂, nowC, -, -⟩ := m₂.header hd.requested i₂
  rw [ha] at ho₂
  have eo₂ : fictionet_core.layer.Sending.Now ipHd = o₂ := Result.ok_injective ho₂
  subst eo₂
  obtain ⟨wlen, -, wrapC, -⟩ := nowC ipHd rfl
  obtain ⟨fam, bytesLe, leastLe⟩ := hf _ _ _ _ _ i₂ ha
  have szi : sz₂ hd.requested (ipIn.length - ipHd.len.val) := by
    have : ipIn.length - ipHd.len.val = hd.len.val := by omega
    rw [this]
    exact szd
  obtain ⟨ip', ipOut, es₂, hw, ipOutLen, ipOutDrop, szl, i₂', at₂, on₂⟩ :=
    wrapC s.stack.last_now ipIn (by omega) szi
  have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.stack.ip s.stack.last_now hd.requested ipIn = ok (ip', ipOut) := hw
  rw [idx₂, bind_ok]
  simp only [Aeneas.Std.uncurry, eip, eipr, hw', bind_ok]
  have ipOutLen' : ipOut.val.length = plan.total.val - 14 := by
    change ipOut.length = _
    rw [ipOutLen, ipInLen]
  have out2Val : (back₂ ipOut).val = P.take 14 ++ (ipOut.val ++ D) := by
    rw [backVal₂ ipOut (by rw [ipOutLen, ipInLen, h14]), out1Val, h14, List.append_assoc]
    congr 1
    · exact List.take_append_of_le_length (by omega)
    · congr 1
      rw [← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, PLen, bOutLen']; omega)
  have out2Len : (back₂ ipOut).length = plan.frame_len.val := by
    change (back₂ ipOut).val.length = _
    rw [out2Val, List.length_append, List.length_append, List.length_take, ipOutLen', hD,
      List.length_drop]
    omega
  -- the link's Ethernet header over `out[..total]`
  obtain ⟨pre, back₃, idx₃, preVal, backVal₃⟩ := prefix_write (back₂ ipOut) plan.total (by omega)
  have preEq : pre.val = P.take 14 ++ ipOut.val := by
    rw [preVal, out2Val, ← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, List.length_take, ipOutLen']; omega)
  have preLen : pre.length = plan.total.val := by
    change pre.val.length = _
    rw [preEq, List.length_append, List.length_take, ipOutLen']
    omega
  have preDrop : pre.val.drop 14 = ipOut.val := by
    rw [preEq]
    exact List.drop_left' (by rw [List.length_take]; omega)
  obtain ⟨hd₁, hh₁, shape, weq⟩ := l2.now _ _ _ _ hs
  obtain ⟨hlen₁, hleast₁⟩ := shape hmed
  obtain ⟨o₁, ho₁, nowL, -, -⟩ := m₁.header ipHd.requested i₁
  rw [hh₁] at ho₁
  have eo₁ : fictionet_core.layer.Sending.Now hd₁ = o₁ := Result.ok_injective ho₁
  subst eo₁
  obtain ⟨-, -, wrapL, -⟩ := nowL hd₁ rfl
  have padIp : pad ipHd.least.val ipOut.val = ipOut.val := pad_of_le (by omega)
  have szk : sz₁ ipHd.requested (pre.length - hd₁.len.val) := by
    have e : pre.length - hd₁.len.val = (pad ipHd.least.val ipOut.val).length := by
      rw [padIp, hlen₁, h14, preLen, ipOutLen']
    rw [e]
    exact szl
  obtain ⟨link₂, lOut, es₁, hwl, lOutLen, -, -, i₁', at₁, on₁⟩ :=
    wrapL s.stack.last_now pre (by rw [hlen₁, h14, preLen]; omega) szk
  have hwr : fictionet_layer_link.Link.wrap_resolved LKM st₁.link s.stack.last_now ipHd.requested mac pre =
      ok (link₂, lOut) := by rw [← weq]; exact hwl
  rw [idx₃, bind_ok]
  simp only [Aeneas.Std.uncurry, elr, emac, hwr, bind_ok]
  have lOutLen' : lOut.val.length = plan.total.val := by change lOut.length = _; rw [lOutLen, preLen]
  have out3Len : (back₃ lOut).length = plan.frame_len.val := by
    change (back₃ lOut).val.length = _
    rw [backVal₃ lOut (by rw [lOutLen, preLen]), List.length_append, lOutLen', List.length_drop]
    change plan.total.val + ((back₂ ipOut).length - plan.total.val) = _
    rw [out2Len]
    omega
  have pad : ∀ (X : (Stack R MB)) (Y : fictionet_layer_udp.Udp UX UM UP UR UAD),
      ∃ r, (if plan.total < plan.frame_len then (do
        let (s6, index_mut_back3) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) (back₃ lOut)
          { start := plan.total, «end» := plan.frame_len }
        let s7 ← core.slice.Slice.fill core.clone.CloneU8 s6 0#u8
        ok (X, Y, index_mut_back3 s7))
      else ok (X, Y, back₃ lOut)) = ok r := by
    intro X Y
    by_cases short : plan.total < plan.frame_len
    · rw [ite_eq_left_of_eq_true _ _ (eq_true short)]
      obtain ⟨tail, back₄, idx₄, -, -⟩ := range_write (back₃ lOut) plan.total plan.frame_len c3 (by omega)
      obtain ⟨zeros, filled, -⟩ := StackDifftest.ok_of_spec
        (core.slice.Slice.fill.spec core.clone.CloneU8 tail 0#u8 (by simp [liftFun1]))
      rw [idx₄, bind_ok]
      simp only [Aeneas.Std.uncurry, filled, bind_ok]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false short)]
      exact ⟨_, rfl⟩
  cases hnh : ipHd.requested.next_hop with
  | V4 a =>
    simp only [bind_ok, Aeneas.Std.uncurry, Bool.false_eq_true, ↓reduceIte]
    exact pad _ _
  | V6 a =>
    simp only [bind_ok, Aeneas.Std.uncurry, ↓reduceIte]
    obtain ⟨st₃, hsy', -⟩ := sync_keeps
      { st₁ with last_now := s.stack.last_now, link := link₂, ip := ip' }
    rw [hsy', bind_ok]
    exact pad _ _

end StackDriven
