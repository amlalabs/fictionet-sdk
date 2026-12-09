import StackProofs.Lemmas.Driven.UdpIpPrepare
import StackProofs.Lemmas.Driven.OwnAfter
import StackProofs.Lemmas.Driven.SliceWrite
import StackProofs.Effect.Tx.EmitUdpIp
import LinkLayer.Step.Driven.BareIp

/-! # Step `udpIpEmit`: UDP's datagram written on a bare IP link

`net` prepares UDP's next datagram (`prepare_udp_ip`) and, given a buffer of
the plan's length, writes it (`emit_udp_ip`): UDP's octets into
`out[hdr..total]`, IP's header over `out[..total]`
(`StackDriven.Call.udpIpEmit`). The bare link writes nothing in front
(bridge L5, `header_bare`, `wrap_bare`), so the link's log takes the IP
packet and hands it down as the frame.

`udp_ip_emit_keeps`: on a bare IP link (`net` calls it only there), the
prepare and the emit keep the relation, and exactly the octets written go
down (`Crossed (.wrote out')`). Hypotheses as `udp_ip_keeps`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

/-- Two addresses of one family are both carried by the link, or neither. -/
theorem supports_same_family {s : LinkState} {a b : fictionet_core.addresses.Address}
    (fam : SameFamily a b) :
    fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s a =
      fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s b := by
  rw [LinkEffect.supports_family_eq, LinkEffect.supports_family_eq]
  cases a <;> cases b <;> simp_all [SameFamily]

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
  {ipApi : Api IpState Q₂ A₂} {tcpTakes : TcpTakes M Bf Rn Rw Ow}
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
  {Rel₂ : IpState → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`udpIpEmit` keeps the relation**, on a bare IP link. -/
theorem udp_ip_emit_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (hf : IpHeaderFacts Rel₂) (ko : IpKeepsOwn)
    {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (hmed : s.stack.link.medium = .Ip)
    {st₁ st' : Stack} {udp₁ udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.IpPlan}
    {out out' : Slice U8}
    (hp : tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁))
    (hlen : out.length = plan.total.val)
    (he : tx.Stack.emit_udp_ip umem st₁ udp₁ plan out = ok (st', udp', out')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
        ⟨st', { s.up with udp := udp' }⟩ H' ∧ Crossed (.wrote out') H H' := by
  obtain ⟨⟨l₁, l₂, l₃, l₄, h₁, h₂, hpl, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩, o⟩ :=
    Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨ou, u₁, es, hpr, i₄₁, at', clSome, -⟩ := m₄.prepare s.stack.last_now i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem s.up.udp s.stack.last_now = ok (ou, u₁) := hpr
  rw [StackEffect.Tx.prepare_udp_ip_eq, hpr', bind_ok] at hp
  cases ou with
  | none =>
    have := Prod.mk.inj (Result.ok_injective hp)
    cases this.1
  | some hd =>
  obtain ⟨-, szd, on, emitC, -, -⟩ := clSome hd rfl
  simp only [Aeneas.Std.uncurry] at hp
  obtain ⟨r, hr', hp⟩ := bind_ok_inv hp
  obtain ⟨a, ha, cases⟩ := tx_ip_header_cases hr'
  obtain ⟨o₂, ho₂, nowC, -, -⟩ := m₂.header hd.requested i₂
  rw [ha] at ho₂
  have eo : a = o₂ := Result.ok_injective ho₂
  subst eo
  -- only IP's `Now` to a family the link carries plans an emit
  obtain ⟨ipHd, rfl, carried⟩ : ∃ ipHd, a = .Now ipHd ∧
      fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.stack.link hd.requested.destination = ok true := by
    cases r with
    | Now ipHd =>
      rcases cases with ⟨c, rfl⟩ | ⟨-, ⟨-, e⟩ | ⟨n, rfl⟩⟩
      · exact ⟨ipHd, rfl, c⟩
      · cases e
      · exact absurd rfl (n ipHd)
    | Later =>
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      cases (Prod.mk.inj (Result.ok_injective hp)).1
    | Never why =>
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      cases (Prod.mk.inj (Result.ok_injective hp)).1
  rcases cases with ⟨-, rfl⟩ | ⟨c, -⟩
  swap
  · rw [carried] at c
    cases Result.ok_injective c
  obtain ⟨wlen, -, wrapC, -⟩ := nowC ipHd rfl
  obtain ⟨fam, bytesLe, leastLe⟩ := hf _ _ _ _ _ i₂ ha
  obtain ⟨i, hi, hp⟩ := bind_ok_inv hp
  have hiv : i.val = ipHd.len.val + hd.len.val := add_ok_val hi
  have hp := Prod.mk.inj (Result.ok_injective hp)
  obtain ⟨hplan, hst⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
  have hplan := tx.UdpIpStep.Emit.inj hplan
  subst hplan
  -- the emit: UDP's octets, then IP's header
  rw [StackEffect.Tx.emit_udp_ip_eq] at he
  have hlen' : out.length = i.val := hlen
  have c1 : ipHd.len ≤ i := by
    show ipHd.len.val ≤ i.val
    omega
  have c2 : i ≤ Slice.len out := by
    show i.val ≤ (Slice.len out).val
    simp only [Slice.len_val]
    omega
  simp only [c1, c2, decide_true, Bool.and_self, ↓reduceIte] at he
  obtain ⟨body, back₁, idx₁, bodyVal, backVal₁⟩ :=
    range_write out ipHd.len i (by omega) (by omega)
  have bodyLen : body.length = hd.len.val := by
    change body.val.length = _
    rw [bodyVal]
    simp only [List.length_take, List.length_drop]
    have : out.val.length = out.length := rfl
    omega
  obtain ⟨u₂, bOut, es', hem, bOutLen, i₄₂, at'', on''⟩ := emitC body bodyLen
  have hem' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      umem u₁ s.stack.last_now body = ok (u₂, bOut) := hem
  rw [idx₁, bind_ok] at he
  simp only [Aeneas.Std.uncurry, hem', bind_ok] at he
  have out1Val : (back₁ bOut).val = out.val.take ipHd.len.val ++ bOut.val := by
    rw [backVal₁ bOut (by rw [bOutLen]; omega)]
    have : out.val.drop i.val = [] := List.drop_eq_nil_of_le (by
      have : out.val.length = out.length := rfl
      omega)
    rw [this, List.append_nil]
  have out1Len : (back₁ bOut).length = i.val := by
    change (back₁ bOut).val.length = _
    rw [out1Val, List.length_append, List.length_take]
    have : out.val.length = out.length := rfl
    have : bOut.val.length = bOut.length := rfl
    omega
  obtain ⟨pre, back₂, idx₂, preVal, backVal₂⟩ := prefix_write (back₁ bOut) i (by omega)
  have preEq : pre.val = (back₁ bOut).val := by
    rw [preVal, List.take_of_length_le]
    change (back₁ bOut).length ≤ i.val
    omega
  have preLen : pre.length = i.val := by
    change pre.val.length = _
    rw [preEq]
    exact out1Len
  have preDrop : pre.val.drop ipHd.len.val = bOut.val := by
    rw [preEq, out1Val, List.drop_append_of_le_length (by
      rw [List.length_take]
      have : out.val.length = out.length := rfl
      omega)]
    rw [List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
  -- IP's header over `out[..total]`
  have szi : sz₂ hd.requested (pre.length - ipHd.len.val) := by
    have : pre.length - ipHd.len.val = hd.len.val := by omega
    rw [this]
    exact szd
  obtain ⟨ip', pOut, es₂, hw, pOutLen, pOutDrop, szl, i₂', at₂, on₂⟩ :=
    wrapC s.stack.last_now pre (by omega) szi
  have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      s.stack.ip s.stack.last_now hd.requested pre = ok (ip', pOut) := hw
  rw [idx₂, bind_ok] at he
  simp only [Aeneas.Std.uncurry, hw', bind_ok] at he
  obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Result.ok_injective he)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
  have out2Val : (back₂ pOut).val = pOut.val := by
    rw [backVal₂ pOut (by rw [pOutLen, preLen])]
    have : (back₁ bOut).val.drop i.val = [] := List.drop_eq_nil_of_le (by
      change (back₁ bOut).length ≤ i.val
      omega)
    rw [this, List.append_nil]
  have padIp : pad ipHd.least.val pOut.val = pOut.val := pad_of_le (by
    have : pOut.val.length = pOut.length := rfl
    omega)
  -- the bare link: no header in front, nothing written
  have sup : fictionet_layer_link.Link.supports_family
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s.stack.link ipHd.requested.next_hop = ok true := by
    rw [supports_same_family fam]
    exact carried
  have fits : fictionet_layer_link.Link.fits_mtu
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s.stack.link ipHd.requested = ok true := by
    rw [LinkEffect.fits_mtu_eq]
    obtain ⟨dm, lm⟩ := o.ip_fits_link hmed
    congr 1
    apply decide_eq_true
    show ipHd.requested.bytes.val ≤ (LinkEffect.sendMtu s.stack.link ipHd.requested.next_hop).val
    cases ipHd.requested.next_hop <;> simp only [LinkEffect.sendMtu] <;> omega
  have lh : linkTakes.LayerInst.header s.stack.link ipHd.requested = ok (.Now LinkDriven.bareHeader) :=
    (LinkDriven.header_bare_iff fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.stack.link hmed ipHd.requested).mpr ⟨sup, fits⟩
  obtain ⟨o₁, ho₁, nowL, -, -⟩ := m₁.header ipHd.requested i₁
  rw [lh] at ho₁
  have eo₁ : fictionet_core.layer.Sending.Now LinkDriven.bareHeader = o₁ := Result.ok_injective ho₁
  subst eo₁
  obtain ⟨-, -, wrapL, -⟩ := nowL _ rfl
  have szk : sz₁ ipHd.requested ((back₂ pOut).length - LinkDriven.bareHeader.len.val) := by
    have e : (back₂ pOut).length - LinkDriven.bareHeader.len.val = (pad ipHd.least.val pOut.val).length := by
      rw [padIp]
      change (back₂ pOut).val.length - 0 = _
      rw [out2Val]
      rfl
    rw [e]
    exact szl
  obtain ⟨s₁, lo, es₁, hwl, -, -, -, i₁', at₁, on₁⟩ :=
    wrapL s.stack.last_now (back₂ pOut) (by simp [LinkDriven.bareHeader]) szk
  have hwb := LinkDriven.wrap_bare fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.stack.link hmed s.stack.last_now ipHd.requested (back₂ pOut)
  have hwl' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s.stack.link s.stack.last_now ipHd.requested (back₂ pOut) = ok (s₁, lo) := hwl
  rw [hwb] at hwl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hwl')
  -- the joins: UDP's octets down through IP and the bare link, out of the stack
  rw [preDrop, padIp] at i₂'
  have pad0 : pad LinkDriven.bareHeader.least.val (back₂ pOut).val = pOut.val := by
    rw [out2Val]
    exact pad_of_le (by simp [LinkDriven.bareHeader])
  have drop0 : (back₂ pOut).val.drop LinkDriven.bareHeader.len.val = pOut.val := by
    rw [out2Val]
    simp [LinkDriven.bareHeader]
  rw [drop0, pad0] at i₁'
  obtain ⟨ep, j'⟩ := joins_unit_down j hd.requested bOut.val ipHd.requested pOut.val
    LinkDriven.bareHeader.requested pOut.val
  refine ⟨_, Grown.finish (s := ⟨{ s.stack with ip := ip' }, { s.up with udp := u₂ }⟩)
    ⟨l₁ ++ es₁, l₂ ++ es₂, l₃, l₄ ++ es ++ es', _, _, _, h₃, _, i₁', i₂', i₃, i₄₂, j', stamped_grow t₁ at₁ on₁,
      stamped_grow t₂ at₂ on₂, t₃, stamped_grow (stamped_grow t₄ at' on) at'' on''⟩
    (own_after (s' := ⟨{ s.stack with ip := ip' }, { s.up with udp := u₂ }⟩) o rfl rfl
      (LinkOwnKept.refl _ _) (ko.wrap _ _ _ _ _ _ hw) o.link_due), by simp,
    LinkDriven.bareHeader.requested, ?_⟩
  simp [out2Val]


/-- **`udpIpEmit` returns**: the emit on the prepare's plan and a buffer of
the plan's length returns. -/
theorem udp_ip_emit_returns
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (hf : IpHeaderFacts Rel₂) (ko : IpKeepsOwn)
    {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {st₁ : Stack} {udp₁ : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.IpPlan}
    {out : Slice U8}
    (hp : tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁))
    (hlen : out.length = plan.total.val)
    : ∃ r, tx.Stack.emit_udp_ip umem st₁ udp₁ plan out = ok r := by
  obtain ⟨⟨l₁, l₂, l₃, l₄, h₁, h₂, hpl, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩, o⟩ :=
    Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨ou, u₁, es, hpr, i₄₁, at', clSome, -⟩ := m₄.prepare s.stack.last_now i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem s.up.udp s.stack.last_now = ok (ou, u₁) := hpr
  rw [StackEffect.Tx.prepare_udp_ip_eq, hpr', bind_ok] at hp
  cases ou with
  | none =>
    have := Prod.mk.inj (Result.ok_injective hp)
    cases this.1
  | some hd =>
  obtain ⟨-, szd, on, emitC, -, -⟩ := clSome hd rfl
  simp only [Aeneas.Std.uncurry] at hp
  obtain ⟨r, hr', hp⟩ := bind_ok_inv hp
  obtain ⟨a, ha, cases⟩ := tx_ip_header_cases hr'
  obtain ⟨o₂, ho₂, nowC, -, -⟩ := m₂.header hd.requested i₂
  rw [ha] at ho₂
  have eo : a = o₂ := Result.ok_injective ho₂
  subst eo
  -- only IP's `Now` to a family the link carries plans an emit
  obtain ⟨ipHd, rfl, carried⟩ : ∃ ipHd, a = .Now ipHd ∧
      fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.stack.link hd.requested.destination = ok true := by
    cases r with
    | Now ipHd =>
      rcases cases with ⟨c, rfl⟩ | ⟨-, ⟨-, e⟩ | ⟨n, rfl⟩⟩
      · exact ⟨ipHd, rfl, c⟩
      · cases e
      · exact absurd rfl (n ipHd)
    | Later =>
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      cases (Prod.mk.inj (Result.ok_injective hp)).1
    | Never why =>
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      cases (Prod.mk.inj (Result.ok_injective hp)).1
  rcases cases with ⟨-, rfl⟩ | ⟨c, -⟩
  swap
  · rw [carried] at c
    cases Result.ok_injective c
  obtain ⟨wlen, -, wrapC, -⟩ := nowC ipHd rfl
  obtain ⟨fam, bytesLe, leastLe⟩ := hf _ _ _ _ _ i₂ ha
  obtain ⟨i, hi, hp⟩ := bind_ok_inv hp
  have hiv : i.val = ipHd.len.val + hd.len.val := add_ok_val hi
  have hp := Prod.mk.inj (Result.ok_injective hp)
  obtain ⟨hplan, hst⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
  have hplan := tx.UdpIpStep.Emit.inj hplan
  subst hplan
  -- the emit: UDP's octets, then IP's header
  rw [StackEffect.Tx.emit_udp_ip_eq]
  have hlen' : out.length = i.val := hlen
  have c1 : ipHd.len ≤ i := by
    show ipHd.len.val ≤ i.val
    omega
  have c2 : i ≤ Slice.len out := by
    show i.val ≤ (Slice.len out).val
    simp only [Slice.len_val]
    omega
  simp only [c1, c2, decide_true, Bool.and_self, ↓reduceIte]
  obtain ⟨body, back₁, idx₁, bodyVal, backVal₁⟩ :=
    range_write out ipHd.len i (by omega) (by omega)
  have bodyLen : body.length = hd.len.val := by
    change body.val.length = _
    rw [bodyVal]
    simp only [List.length_take, List.length_drop]
    have : out.val.length = out.length := rfl
    omega
  obtain ⟨u₂, bOut, es', hem, bOutLen, i₄₂, at'', on''⟩ := emitC body bodyLen
  have hem' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      umem u₁ s.stack.last_now body = ok (u₂, bOut) := hem
  rw [idx₁, bind_ok]
  simp only [Aeneas.Std.uncurry, hem', bind_ok]
  have out1Val : (back₁ bOut).val = out.val.take ipHd.len.val ++ bOut.val := by
    rw [backVal₁ bOut (by rw [bOutLen]; omega)]
    have : out.val.drop i.val = [] := List.drop_eq_nil_of_le (by
      have : out.val.length = out.length := rfl
      omega)
    rw [this, List.append_nil]
  have out1Len : (back₁ bOut).length = i.val := by
    change (back₁ bOut).val.length = _
    rw [out1Val, List.length_append, List.length_take]
    have : out.val.length = out.length := rfl
    have : bOut.val.length = bOut.length := rfl
    omega
  obtain ⟨pre, back₂, idx₂, preVal, backVal₂⟩ := prefix_write (back₁ bOut) i (by omega)
  have preEq : pre.val = (back₁ bOut).val := by
    rw [preVal, List.take_of_length_le]
    change (back₁ bOut).length ≤ i.val
    omega
  have preLen : pre.length = i.val := by
    change pre.val.length = _
    rw [preEq]
    exact out1Len
  have szi : sz₂ hd.requested (pre.length - ipHd.len.val) := by
    have : pre.length - ipHd.len.val = hd.len.val := by omega
    rw [this]
    exact szd
  obtain ⟨ip', pOut, es₂, hw, -⟩ := wrapC s.stack.last_now pre (by omega) szi
  have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      s.stack.ip s.stack.last_now hd.requested pre = ok (ip', pOut) := hw
  rw [idx₂, bind_ok]
  simp only [Aeneas.Std.uncurry, hw', bind_ok]
  exact ⟨_, rfl⟩

end StackDriven
