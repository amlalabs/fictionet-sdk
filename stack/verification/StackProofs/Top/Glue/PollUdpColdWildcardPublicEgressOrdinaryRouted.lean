import StackProofs.Top.Glue.PollNativeUnifiedIpHeader4
import StackProofs.Top.Glue.PollDeviceGrantLengths

/-! # One native IP wrap of a transport datagram, in the routed IP history

`header_for` and `wrap` are the two calls the step made. The wrap leaves the
datagram's octets alone and adds the SEND and the packet to the history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6 Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem ip_wrap_routed_of_run {ip ip' : StackDriven.IpState R MB} {now : U64}
    {rq : IpSend U32 Unit} {header : layer.Header (Frame U32)} {packet out data : Slice U8}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
    (fresh : Last6Fresh (liveRoutes6 ip) ip) (admitted : ip.host.now.val ≤ callTime now)
    (ready : Host.header_for (ipMem R MB) ip.host rq = ok (.Now header))
    (size : packet.length = header.len.val + rq.payload.val)
    (payload : packet.val.drop header.len.val = data.val)
    (run : (ipLayer R MB).wrap ip now rq packet = ok (ip', out)) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    out.length = packet.length ∧ out.val.drop header.len.val = data.val ∧
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip' (l ++ es)
        (h ++ [.above (.unit rq data.val), .down (.unit header.requested out.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨o, checked, wrap, _, _⟩ := live.header rq fresh
  have answer : o = .Now header := Library.ok_inj (checked.symm.trans ready)
  obtain ⟨ip₁, out₁, es, actual, suffix, reached, timed, ordered⟩ :=
    (wrap header answer).1 now admitted packet (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans run)
  rw [payload] at suffix reached
  exact ⟨ip_wrap_length run, suffix, es, reached, timed, ordered⟩

#print axioms ip_wrap_routed_of_run

end StackGlue.Poll
