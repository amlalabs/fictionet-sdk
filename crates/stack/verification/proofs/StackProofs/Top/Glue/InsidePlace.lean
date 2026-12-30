import FictionetStack.Groups.tx_can_wrap_local_len
import IpLayer.Top.Inside.HeaderSize
import IpLayer.Top.Inside.Scratch
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted

/-! # A packet that IP gives a header inside the host finds its place there

It is no longer than the MTU, and IP's memory has room for one such packet behind the datagrams it puts back together. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- **A packet with a header inside the host is of one family, fits its length field, and finds room.** -/
theorem IpNativeUnifiedAt.place (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {head : layer.Header (fictionet_interface_packets.Frame U32)}
    (run : Host.header_local (ipMem im) s.host rq = ok (.Now head)) {len total : Usize}
    (payload : rq.payload.val = min len.val 4294967295) (sum : head.len + len = ok total) :
    fictionet_stack.tx.can_wrap_local_len rq total = ok true ∧
      ∃ place stop, reasm.Reassembly.local_scratch (ipMem im) s.reasm total = ok (some place) ∧ place + total = ok stop ∧
        ∀ octets, im.reassemblyRef.as_ref s.reasm.memory = ok octets → stop.val ≤ octets.length := by
  have most := at_.inv.pmax
  have least : 68 ≤ c.mtu.val := by have := at_.inv.cfgOk.mtu_ge; split_ifs at this <;> omega
  have top := at_.inv.cfgOk.mtu_le
  have added := UScalar.add_equiv head.len len
  rw [sum] at added
  have whole : total.val = head.len.val + len.val := added.2.1
  have full : (UScalar.cast .Usize core.num.U16.MAX : Usize).val = 65535 := by simp [core.num.U16.MAX, U16.rMax]
  have within : total.val ≤ c.mtu.val ∧ fictionet_stack.tx.can_wrap_local_len rq total = ok true := by
    rcases (header_local_size run).family with ⟨_, _, aim, source, long, short⟩ | ⟨_, _, aim, source, long, short⟩
    · rw [most.payload4] at short
      have least : total ≥ 20#usize := by scalar_tac
      have fits : total ≤ UScalar.cast .Usize core.num.U16.MAX := by scalar_tac
      exact ⟨by omega, by simp only [fictionet_stack.tx.can_wrap_local_len, aim, source, least, fits, lift, bind_ok, decide_true, ↓reduceIte]⟩
    · rw [most.payload6] at short
      have link := most.mtu6_le
      have least : total ≥ 40#usize := by scalar_tac
      obtain ⟨rest, sub, value, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := total) (y := 40#usize) (by scalar_tac))
      have fits : rest ≤ UScalar.cast .Usize core.num.U16.MAX := by scalar_tac
      exact ⟨by omega, by simp only [fictionet_stack.tx.can_wrap_local_len, aim, source, least, sub, fits, lift, bind_ok, decide_true, ↓reduceIte]⟩
  have data : min (max 576 c.mtu.val) 65535 ≤ s.reasm.data_max.val + 20 := at_.inv.dataRoom.1
  obtain ⟨place, stop, found⟩ := at_.routedAt.finds_place (total := total) (by have := within.1; omega)
  exact ⟨within.2, place, stop, found⟩

end StackGlue.Poll
