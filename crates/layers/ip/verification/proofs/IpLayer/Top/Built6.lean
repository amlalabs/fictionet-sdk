import IpLayer.Lemmas.Send.Ipv6BuiltOfWrite
import IpLayer.Top.Arguments6
import IpLayer.Top.Form.HostView
import IpLayer.Top.Runs.TakenState

/-! # The packet of an IPv6 send is one that the host may send

An address that the host only takes in counts as its own for the send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {view : IpHostView} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Std.Array U8 16#usize}

/-- The source as an address taken in: none when the host holds it or does not take it in. -/
def IpAdmissionView.takenFrom6 (view : IpAdmissionView) (source : U128) : TakenAddress :=
  if view.takes6 source && !view.holds6 source then { v6 := some source } else {}

/-- **The packet written for such a send** is one that the host may send, with an address that it only takes in counted as its
own. -/
theorem Arguments6.written (args : Arguments6 c.loopback rq sa da)
    (from_ : SendsFrom6 view.toIpAdmissionView rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da))
    (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (next : U128) (out : Slice U8) (header : 40 ≤ out.length)
    (fits : out.length - 40 ≤ 65535) :
    ∃ e6 out', Ipv6BuiltOfWrite c e4 e6 g4 g6 rq sa da next out out' ∧
      Ipv6Built (hostConfigTaking (hostOf c e4 view.addresses6 g4 g6) (view.takenFrom6 (core.num.U128.from_be_bytes sa)))
        (sendOf rq (wire (out.val.drop 40))) ⟨natBytes 16 next.val, wire out'.val, rq.tos.val⟩ := by
  have starting (asked : initialization6 rq (core.num.U128.from_be_bytes da) = ok true) :
      Initialization6Send (sendOf rq []) = true :=
    Library.ok_inj ((initialization6_eq rq rq da [] args.destination rfl rfl rfl).symm.trans asked)
  have write (e6 : Addresses6) (may) := ipv6_built_of_write c e4 e6 g4 g6 rq sa da next out args.source args.destination args.bare
    header fits args.p0 args.p43 args.p44 args.p46 args.p50 args.p51 args.p59 args.p60 args.d0 args.d1 args.multicast args.s1
    args.unicast may
  generalize src_ : core.num.U128.from_be_bytes sa = src at *
  have named (set : src ≠ 0#u128) : src.val ≠ 0 := fun zero => set (UScalar.eq_of_val_eq zero)
  by_cases only_ : view.takes6 src && !view.holds6 src
  · rw [IpAdmissionView.takenFrom6, ite_eq_left only_]
    obtain ⟨set, -⟩ := from_.resolve_left fun ⟨zero, _⟩ => by subst zero; simp [IpAdmissionView.takes6, unicastSource6] at only_
    obtain ⟨out', written⟩ := write { held := [⟨src, 128#u8⟩], configured := [], duplicates := [] } (.inr ⟨named set, by simp⟩)
    refine ⟨_, out', written, ?_⟩
    obtain ⟨packet, off, fields⟩ := written.built.fields
    refine Ipv6BuiltFields.spec (pk := packet) (off := off) { fields with
      encodes := fields.encodes, hop_limit_eq := fields.hop_limit_eq, may_send := ?_ }
    refine ⟨fields.may_send.1.imp (fun own => ?_) id, fields.may_send.2⟩
    simp only [nodeAddresses, hostOf_own6, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at own
    show (hostConfigTaking _ _).own6 (natBytes 16 packet.header.src.toNat) = true
    simp [hostConfigTaking, TakenAddress.names6, own]
  · rw [IpAdmissionView.takenFrom6, ite_eq_right only_, hostConfigTaking_none]
    obtain ⟨out', written⟩ := write view.addresses6 (from_.imp (fun is => ⟨by rw [is.1]; rfl, starting is.2⟩) fun is => by
      refine ⟨named is.1, ?_⟩
      have own := is.2
      rw [IpAdmissionView.sends6_eq] at own
      have own : view.holds6 src = true := by cases held : view.holds6 src <;> simp_all
      simpa [IpAdmissionView.holds6, beq_eq_decide] using own)
    exact ⟨_, out', written, written.built⟩

/-- So for every payload that fits an IPv6 packet there is one. -/
theorem Arguments6.built (args : Arguments6 c.loopback rq sa da)
    (from_ : SendsFrom6 view.toIpAdmissionView rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da))
    (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (next : U128) (payload : List UInt8) (fits : payload.length ≤ 65535) :
    ∃ bytes, Ipv6Built (hostConfigTaking (hostOf c e4 view.addresses6 g4 g6) (view.takenFrom6 (core.num.U128.from_be_bytes sa)))
      (sendOf rq payload) ⟨natBytes 16 next.val, bytes, rq.tos.val⟩ ∧ bytes.length = 40 + payload.length := by
  have bound : 40 + payload.length ≤ Usize.max := by scalar_tac
  have size := mkBuf_length 40 payload bound
  obtain ⟨_, out, written, built⟩ := args.written from_ e4 g4 g6 next (mkBuf 40 payload bound) (by omega) (by omega)
  rw [wire_drop, mkBuf_drop] at built
  exact ⟨_, built, by rw [wire_length, ← size]; exact written.length_eq⟩

end IpLayerTop
