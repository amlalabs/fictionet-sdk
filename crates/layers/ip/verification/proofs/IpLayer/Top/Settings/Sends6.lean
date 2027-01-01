import IpLayer.Top.Built6
import IpLayer.Top.HeaderArguments6
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.SelectedHop6
import IpLayer.Top.Routed.TakenHop6
import IpLayer.Top.Routes.SameRows
import IpLayer.Top.Runs.TakenState

/-! # What the rules say of an IPv6 send whose arguments IP allows -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpHostView}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {da : Std.Array U8 16#usize}

/-- The address that the host only takes in may count as its own for the send. -/
theorem RoutedAt.taking6 (at_ : RoutedAt mem c₀ h s st) (reads : IpReads mem s view) (source : U128) :
    st.Taking c₀ s.host.now (view.takenFrom6 source) none := by
  obtain ⟨config, addresses, tried⟩ := at_.inv.reads6 reads
  unfold IpAdmissionView.takenFrom6
  split
  · rename_i only_
    obtain ⟨takes, free⟩ : view.takes6 source = true ∧ view.holds6 source = false := by simpa using only_
    refine ⟨nofun, fun _ is => ?_, nofun⟩
    cases is
    rw [← reads.stored, IpEvolvedState.takes6_view (config ▸ at_.anyIp.symm) (addresses ▸ at_.inv.six.held)
      (addresses ▸ at_.marked_duplicate) (tried.trans at_.routes6.symm), at_.host, hostOf_own6]
    refine ⟨takes, ?_⟩
    rw [IpAdmissionView.holds6, addresses, List.any_eq_false] at free
    exact List.any_eq_false.mpr fun e inside same => free e inside (decide_eq_true
      (UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) (eq_of_beq same)).symm))
  · exact ⟨nofun, nofun, nofun⟩

/-- What the rules say of an IPv6 send that IP neither refuses for its arguments nor puts off: under the router `selected` of the
static routes, and with `address` counted among the host's own, its first hop is `hop`, and a packet is built for every payload
that fits one. -/
structure Sends6 (c₀ : Config) (st : IpEvolvedState) (clock : U64) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (selected : Option U128) (address : TakenAddress) (hop : Option U128) : Prop where
  bare : rq.options.len = 0#u8
  taking : st.Taking c₀ clock address none
  longest : LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 (RfcFormIpReading.ipAddrOf rq.destination)) clock.val
    (selected.map UScalar.bv)
  first : ∀ payload next, hop = some next →
    FirstHop (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none selected) address) st.q.paths
      (sendKey (sendOf rq payload)) (natBytes 16 next.val)
  none_ : ∀ payload, hop = none →
    ¬ ∃ next, FirstHop (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none selected) address) st.q.paths
      (sendKey (sendOf rq payload)) next
  built : ∀ payload, payload.length ≤ 65535 → ∃ f,
    Ipv6Built (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none selected) address) (sendOf rq payload) f ∧
      f.bytes.length = 40 + payload.length

/-- From the source `sa` the rules say of such a send what IP reads of its host. -/
theorem RoutedAt.sends_at6 (at_ : RoutedAt mem c₀ h s st) (reads : IpReads mem s view) {sa da : Std.Array U8 16#usize}
    (args : Arguments6 h.config.loopback rq sa da)
    (from_ : SendsFrom6 view.toIpAdmissionView rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da)) :
    Sends6 c₀ st s.host.now rq (selectRoute6 view.tried6 (core.num.U128.from_be_bytes da) s.host.now)
      (view.takenFrom6 (core.num.U128.from_be_bytes sa)) (view.nextHop6 s.host.now (core.num.U128.from_be_bytes da)) := by
  have to_ := args.destination
  obtain ⟨config, addresses, tried⟩ := at_.inv.reads6 reads
  have to6 : addr6 (RfcFormIpReading.ipAddrOf rq.destination) = (core.num.U128.from_be_bytes da).bv := by
    rw [to_, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, ← u128_from_be_bytes_wire, addr6_natBytes]
  have key (payload : List UInt8) : sendKey (sendOf rq payload) = ⟨true, natBytes 16 (core.num.U128.from_be_bytes sa).val,
      natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩ := by
    simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, args.source, to_, RfcFormIpReading.ipAddrOf,
      IpLayerSend.ipWire_eq_wire, ← u128_from_be_bytes_wire]
  have hops := at_.inv.paths.selected_hop6 at_.entries6 (core.num.U128.from_be_bytes da) s.host.now h.addresses4 h.addresses6
    h.groups4 h.groups6 (natBytes 16 (core.num.U128.from_be_bytes sa).val) rq.tos.val
  have next : view.nextHop6 s.host.now (core.num.U128.from_be_bytes da) =
      hop6Of (router6 h.config h.routes6 (core.num.U128.from_be_bytes da) s.host.now) h.addresses6
        (core.num.U128.from_be_bytes da) := by
    unfold IpAdmissionView.nextHop6; rw [config, addresses, tried]
  refine ⟨args.bare, at_.taking6 reads (core.num.U128.from_be_bytes sa), ?_, fun payload _ some_ => ?_, fun payload none_ => ?_,
      fun payload fits => ?_⟩
  · rw [to6]
    exact longest6_set (first := st.default6) ((at_.routes6.trans tried.symm) ▸ selectRoute6_longest _ _ _)
  · rw [← next, some_] at hops
    rw [key, at_.host, tried, firstHop6_taking rfl]
    exact hops
  · rw [← next, none_] at hops
    rw [key, at_.host, tried]
    simpa only [firstHop6_taking] using hops
  · obtain ⟨bytes, built, length⟩ := args.built from_ h.addresses4 h.groups4 h.groups6 0#u128 payload fits
    rw [at_.host]
    rw [addresses] at built
    exact ⟨_, built, length⟩

/-- IP answers such a send by that hop. -/
theorem RoutedAt.sends6 (at_ : RoutedAt mem c₀ h s st) (to_ : rq.destination = .V6 da) {answer}
    (run : Host.header_for mem s.host rq = ok answer) (legal : answer ≠ .Never .Arguments) (now : answer ≠ .Later) :
    ∃ selected address hop, Sends6 c₀ st s.host.now rq selected address hop ∧ AnswersHop6 hop answer := by
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  obtain ⟨sa, args, from_, answers⟩ := at_.inv.header_arguments6 reads to_ run legal now
  exact ⟨_, _, _, at_.sends_at6 reads args from_, answers⟩

end IpLayerTop
