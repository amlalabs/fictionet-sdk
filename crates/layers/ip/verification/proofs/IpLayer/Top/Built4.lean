import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Top.Arguments4
import IpLayer.Top.Form.HostView
import IpLayer.Top.HostSettings

/-! # The datagram of an IPv4 send is one that the host may send

An address that the host only takes in counts as its own for the send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {view : IpHostView}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Std.Array U8 4#usize}

/-- The address `src` alone, as the one that a host holds. -/
private theorem alone_ok {src : U32} (unicast : unicastSource4 src = true) : Addr4Ok [⟨src, 32#u8⟩] ⟨src, 32#u8⟩ := by
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicast
  obtain ⟨⟨⟨zero, loopback⟩, multicast⟩, linkLocal⟩ := unicast
  have narrow : ¬ ((32#u8 : U8).val < 31) := by decide
  refine ⟨(by show (32#u8 : U8).val ≤ 32; decide), zero, loopback, ?_, linkLocal, fun less => absurd less narrow,
    fun f inside less => ?_⟩
  · show src.val / 16777216 < 224
    omega
  · obtain rfl := List.mem_singleton.mp inside
    exact absurd less narrow

/-- **The datagram written for such a send** is one that the host may send, with an address that it only takes in counted as its
own. -/
theorem Arguments4.written (args : Arguments4 view.config.hop_limit rq sa da)
    (held : ∀ e ∈ view.addresses4, Addr4Ok view.addresses4 e)
    (from_ : SendsFrom4 view.toIpAdmissionView rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (out : Slice U8) (clock : Nat) (header : 20 ≤ out.length)
    (fits : out.length ≤ 65535) (floorHeld : Bool) (identification : U16) (now : U64) :
    ∃ e4 out' dg, Ipv4BuiltOfWrite view.config e4 e6 g4 g6 rq sa da out clock out' dg floorHeld identification now ∧
      Ipv4Built (hostConfigTaking (hostOf view.config view.addresses4 e6 g4 g6)
          (view.takenFrom4 (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))) clock
        (sendOf rq (wire (out.val.drop 20))) dg floorHeld := by
  have lives : (rq.hop_limit.getD view.config.hop_limit).val ≠ 0 := fun zero => args.lives (UScalar.eq_of_val_eq zero)
  have write {e4 : List Cidr4} (ok : ∀ e ∈ e4, Addr4Ok e4 e) (may) :=
    ipv4_built_of_write view.config e4 e6 g4 g6 ok rq sa da out clock args.source args.destination header fits lives may
      args.defined args.outside floorHeld identification now
  generalize src_ : core.num.U32.from_be_bytes sa = src at *
  generalize dst_ : core.num.U32.from_be_bytes da = dst at *
  by_cases only_ : view.takes4 src && !view.holds4 src
  · rw [IpAdmissionView.takenFrom4, ite_eq_left only_]
    obtain ⟨takes, free⟩ : view.takes4 src = true ∧ view.holds4 src = false := by simpa using only_
    obtain ⟨named, sends⟩ := from_.resolve_left fun ⟨zero, _⟩ => by
      subst zero; simp [IpAdmissionView.takes4, unicastSource4] at takes
    have unicast : unicastSource4 src = true := by simp only [IpAdmissionView.takes4, Bool.and_eq_true] at takes; exact takes.1.2
    have narrow : bcast4 view.addresses4 src = false := by
      unfold IpAdmissionView.sends4 at sends
      simpa [takes, free] using sends
    obtain ⟨out', dg, written⟩ := write (e4 := [⟨src, 32#u8⟩])
      (fun e inside => by obtain rfl := List.mem_singleton.mp inside; exact alone_ok unicast) (.inr ⟨named, by simp⟩)
    refine ⟨_, out', dg, written, ?_⟩
    have fields := written.built.fields
    have value : dg.header.src.toNat = src.val := by
      have read := fields.src_eq
      simp only [RfcFormIpReading.ipSendOf, args.source, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] at read
      rw [← u32_from_be_bytes_wire sa, addr4_natBytes, src_] at read
      rw [read]; rfl
    obtain ⟨ttl, source, destination, away, _⟩ := fields.may_send
    refine Ipv4BuiltFields.spec { fields with
      ttl_eq := fields.ttl_eq, may_send := ⟨ttl, ?_, destination, away, nofun⟩ }
    refine source.imp_left fun ⟨_, network, limited, _, multicast⟩ => ⟨?_, network, limited, ?_, multicast⟩
    · show (hostConfigTaking _ _).local4 (natBytes 4 dg.header.src.toNat) = true
      rw [value]
      simp [hostConfigTaking, TakenAddress.names4]
    · show ¬ (hostOf view.config view.addresses4 e6 g4 g6).broadcast4 (natBytes 4 dg.header.src.toNat) = true
      rw [value, hostOf_broadcast4]
      intro wide
      obtain ⟨cidr, inside, same⟩ := List.any_eq_true.mp wide
      simp only [bcast4, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at narrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at same
      exact narrow.2 cidr inside ⟨same.1, (natBytes4_inj _ _ (u32_lt src) (directed cidr).isLt same.2).symm⟩
  · rw [IpAdmissionView.takenFrom4, ite_eq_right only_, hostConfigTaking_none]
    obtain ⟨out', dg, written⟩ := write held (by
      rcases from_ with ⟨rfl, booting, protocol, rfl⟩ | ⟨named, sends⟩
      · exact .inl ⟨rfl, booting, by rw [protocol, UDP]; rfl, rfl, rfl⟩
      · refine .inr ⟨named, ?_⟩
        have own : view.holds4 src = true := by
          unfold IpAdmissionView.sends4 at sends
          cases is : view.holds4 src <;> simp_all
        simpa [IpAdmissionView.holds4, beq_eq_decide] using own)
    exact ⟨_, out', dg, written, written.built⟩

/-- So for every payload that fits an IPv4 datagram there is one. -/
theorem Arguments4.built (args : Arguments4 view.config.hop_limit rq sa da)
    (held : ∀ e ∈ view.addresses4, Addr4Ok view.addresses4 e)
    (from_ : SendsFrom4 view.toIpAdmissionView rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (floorHeld : Bool) (payload : List UInt8)
    (fits : 20 + payload.length ≤ 65535) :
    ∃ dg, Ipv4Built (hostConfigTaking (hostOf view.config view.addresses4 e6 g4 g6)
        (view.takenFrom4 (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))) 0 (sendOf rq payload) dg floorHeld ∧
      dg.header.totalLength.toNat = 20 + payload.length := by
  have bound : 20 + payload.length ≤ Usize.max := fits.trans (by scalar_tac)
  have size := mkBuf_length 20 payload bound
  obtain ⟨_, _, dg, written, built⟩ := args.written held from_ e6 g4 g6 (mkBuf 20 payload bound) 0 (by omega) (by omega)
    floorHeld 0#u16 0#u64
  rw [wire_drop, mkBuf_drop] at built
  exact ⟨dg, built, written.total_length.trans size⟩

/-- So every unit has one, or its options and payload are too long for any: what the rules ask of a refusal for its length. -/
theorem built_or_long4 {cfg : HostConfig} {floorHeld : Bool}
    (built : ∀ unit, 20 + unit.length ≤ 65535 → ∃ dg, Ipv4Built cfg 0 (sendOf rq unit) dg floorHeld) (unit : List UInt8) :
    (∃ dg, Ipv4Built cfg 0 (sendOf rq unit) dg floorHeld) ∨
      (20 + (sendOf rq unit).options.length + (sendOf rq unit).payload.length > 65535 ∧
        ∃ dg, Ipv4Built cfg 0 { sendOf rq unit with payload := [] } dg floorHeld) := by
  by_cases fits : 20 + unit.length ≤ 65535
  · exact .inl (built unit fits)
  · have size := sendOf_length rq unit
    refine .inr ⟨by omega, sendOf_front rq unit ▸ built _ ?_⟩
    unfold Whole.optionsLength
    split <;> simp
    omega

end IpLayerTop
