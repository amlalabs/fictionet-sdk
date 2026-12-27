import StackProofs.Top.Glue.PollEntryIpNativePrepareV6Report
import IpLayer.Top.Join.HostParts

/-! # The ICMPv6 report at a changed reassembly timeout

Nothing that writes or limits a report reads the reassembly timeout: a run on the host with
another timeout is the same run with the timeout put back (`withLife`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section Frame

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host with another reassembly timeout. -/
abbrev withLife (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (timeout : U64) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { h with config := { h.config with reassembly_timeout_ms := timeout } }

private theorem next_hop6_loop_withLife (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {timeout : U64} {i i1 first : Usize} {t : R6} {to_ : U128} {now : U64} {addresses : Slice Cidr6} :
    ∀ n (at_ : Usize), i.val - at_.val ≤ n →
      Host.next_hop6_at_loop mem { c with reassembly_timeout_ms := timeout } i i1 first t to_ now addresses at_ =
        Host.next_hop6_at_loop mem c i i1 first t to_ now addresses at_ := by
  intro n
  induction n with
  | zero =>
    intro at_ left
    unfold Host.next_hop6_at_loop
    have done : ¬ at_ < i := by scalar_tac
    simp only [done, ↓reduceIte]
  | succ n ih =>
    intro at_ left
    unfold Host.next_hop6_at_loop
    by_cases inside : at_ < i
    · obtain ⟨next, step, value⟩ := Library.usize_add_ok at_ 1#usize (by scalar_tac)
      simp only [inside, ↓reduceIte]
      have below : at_.val < i.val := inside
      have value' : next.val = at_.val + 1 := by simpa using value
      simp only [step, bind_ok, ih next (by omega)]
    · simp only [inside, ↓reduceIte]

theorem next_hop6_withLife (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (to_ : U128) (timeout : U64) :
    Host.next_hop6 mem (withLife h timeout) to_ = Host.next_hop6 mem h to_ := by
  unfold Host.next_hop6 Host.next_hop6_at
  simp only [next_hop6_loop_withLife mem _ _ le_rfl]

theorem v6_send_withLife (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ends : U128 × U128)
    (msg : fictionet_proto_ip.icmp.Message) (body : Array (Slice U8) 3#usize) (room : Usize) (timeout : U64) :
    v6.send mem (withLife h timeout) ends msg body room =
      Std.bind (v6.send mem h ends msg body room) (fun r => ok (withLife r timeout)) := by
  unfold v6.send; frame_steps [next_hop6_withLife]

theorem v6_report_withLife (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (invoking : Array (Slice U8) 3#usize) (kind : v6.Report6) (timeout : U64) :
    v6.report mem (withLife h timeout) now cast invoking kind =
      Std.bind (v6.report mem h now cast invoking kind) (fun r => ok (withLife r timeout)) := by
  unfold v6.report
  frame_steps [next_hop6_withLife, ← v6_send_withLife]

end Frame

variable {R MB : Usize}

/-- `native_v6_report_time_exceeded_3` on a host whose reassembly timeout was set. -/
theorem native_v6_report_time_exceeded_3_within {stored : U64}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (host : StackHost R MB) (q : Whole.State) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws (ipMem R MB)) (hcfg : host.config = { c with reassembly_timeout_ms := stored }) (hok : RoutedConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6.held)
    (networks : e6.configured = configuredCidrs host.six)
    (howes : Owes (ipMem R MB) host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6) (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1) :
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    ∃ (h' : StackHost R MB) (owe : Option StackBoundary.Frame),
      v6.report (ipMem R MB) host now cast (Array.make 3#usize [inv0, inv1, inv2])
        { error := .V6TimeExceeded 1#u8, group := false } = ok h' ∧
      HostSameCore host h' ∧
      (h'.routes4 = host.routes4 ∧ h'.routes6 = host.routes6 ∧ h'.last6_until = host.last6_until) ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes (ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      ∀ f, owe = some f →
        v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
        v6IsMulticast (v6Src (wire inv0.val)) = false ∧
        (v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∧
        Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
        f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
        v6Dst f.bytes = v6Src (wire inv0.val) ∧
        Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6))
          (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
        ∃ pk x,
          x = .timeExceeded (1#u8).bv (fullInv.take 1232) ∧
          (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
          Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
          pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
          Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  obtain ⟨h', owe, run, core, routes, last, owes, count, size, limit, wrote⟩ :=
    native_v6_report_time_exceeded_3 { host with config := c } q now cast hml rfl hok haddr6 networks howes
        hsz_ge hadd_cap
      hlim hmono inv0 inv1 inv2 h40 hv6 hdst_nl
  have same : withLife { host with config := c } stored = host := by
    show { host with config := { c with reassembly_timeout_ms := stored } } = host
    rw [← hcfg]
  refine ⟨withLife h' stored, owe, ?_, { core with config := ?_ }, routes, last, owes, count, size, limit, wrote⟩
  · have frame := v6_report_withLife (ipMem R MB) { host with config := c } now cast
      (Array.make 3#usize [inv0, inv1, inv2]) { error := .V6TimeExceeded 1#u8, group := false } stored
    rw [same, run, bind_ok] at frame
    exact frame
  · show { h'.config with reassembly_timeout_ms := stored } = host.config
    rw [core.config, hcfg]

#print axioms v6_report_withLife
#print axioms native_v6_report_time_exceeded_3_within

end StackGlue.Poll
