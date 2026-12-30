import StackProofs.Top.Glue.PollNativeUnifiedIpHeader4

/-! # A datagram wrapped for the link is no event inside the host -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams
open IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- **IP wraps a datagram for the link**, and what goes on the record crosses no datagram inside the host. -/
theorem IpNativeUnifiedRel.wrap_outside {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} {s prepared s' : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {hd : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64} {out out' : Slice U8}
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) (admitted : s.host.now.val ≤ callTime now)
    (header : (ipTakes im).LayerInst.header s rq = ok (.Now hd, prepared)) (fits : hd.len.val ≤ out.length)
    (sized : out.length - hd.len.val = rq.payload.val) (run : (ipTakes im).LayerInst.wrap prepared now rq out = ok (s', out')) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
      es.any StackAccept.insideOnly = false ∧ r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨answer, found, same⟩ := Library.bind_ok_inv header
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  obtain ⟨_, least, bytes⟩ := IpLayerPads.header_shape (ipMem im) _ rq hd found
  have length : out.length = hd.requested.bytes.val := by omega
  rw [pad_of_le (by rw [least]; exact Nat.zero_le _)]
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := rel
  cases to_ : rq.destination with
  | V4 =>
    obtain ⟨_, _, es, _, ran, -, -, -, -, -, outside, reached, timed, onTime⟩ := atSt.wrap_v4_quiet tail to_ found now out length
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    exact ⟨es, reached, outside, timed, onTime _ le_rfl⟩
  | V6 =>
    obtain ⟨_, _, es, ran, -, -, -, outside, reached, timed, onTime⟩ :=
      atSt.wrap_v6_quiet tail to_ found now admitted out length
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    exact ⟨es, reached, outside, timed, onTime _ le_rfl⟩

/-- **The link refuses a datagram of a transport**, and what goes on the record gives the link no message the host owed. -/
theorem IpNativeUnifiedRel.refuses_outside {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} {s prepared : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {hd : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64} {why g : SendRefusal}
        {selected : Bool}
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (header : (ipTakes im).LayerInst.header s rq = ok (.Now hd, prepared))
    (run : headerRefusal (ipTakes im).LayerInst prepared hd.len selected why = ok g) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ prepared (l ++ es)
        (h ++ [.above (.request rq), .down (.request hd.requested), .unsent why, .up (.never g)]) ∧
      ipOffTurn es = [] ∧ r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨answer, found, same⟩ := Library.bind_ok_inv header
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  obtain ⟨rel, tail⟩ := rel
  obtain ⟨_, _, _, _, atSt⟩ := rel.at_live_routes rfl
  cases to_ : rq.destination with
  | V4 =>
    obtain ⟨_, ran, _, each⟩ := atSt.headerRefusal_v4_quiet tail to_ found why selected
    obtain ⟨es, reached, silent, timed, onTime⟩ := each now
    exact ⟨es, Library.ok_inj (ran.symm.trans run) ▸ reached, silent, timed, onTime _ le_rfl⟩
  | V6 =>
    obtain ⟨_, ran, _, each⟩ := atSt.headerRefusal_v6_quiet tail to_ found why selected
    obtain ⟨es, reached, silent, timed, onTime⟩ := each now
    exact ⟨es, Library.ok_inj (ran.symm.trans run) ▸ reached, silent, timed, onTime _ le_rfl⟩

#print axioms IpNativeUnifiedRel.wrap_outside
#print axioms IpNativeUnifiedRel.refuses_outside

end StackGlue.Poll
