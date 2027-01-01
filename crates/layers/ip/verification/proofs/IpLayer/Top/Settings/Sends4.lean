import IpLayer.Top.Built4
import IpLayer.Top.HeaderArguments4
import IpLayer.Top.RecordHop4
import IpLayer.Top.Routed.At
import IpLayer.Top.Routes.SameRows
import IpLayer.Top.Runs.TakenState

/-! # What the rules say of an IPv4 send whose arguments IP allows -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpHostView}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {da : Std.Array U8 4#usize}

/-- The address that the host only takes in may count as its own for the send. -/
theorem RoutedAt.taking4 (at_ : RoutedAt mem c₀ h s st) (reads : IpReads mem s view) (source destination : U32) :
    st.Taking c₀ s.host.now (view.takenFrom4 source destination) none := by
  obtain ⟨config, addresses, tried⟩ := at_.inv.reads4 reads
  unfold IpAdmissionView.takenFrom4
  split
  · rename_i only_
    obtain ⟨takes, free⟩ : view.takes4 source = true ∧ view.holds4 source = false := by simpa using only_
    refine ⟨fun _ is => ?_, nofun, nofun⟩
    cases is
    rw [← reads.stored, IpEvolvedState.takes4_view (config ▸ at_.anyIp.symm) (addresses.trans at_.addresses4.symm)
      (tried.trans at_.routes4.symm), at_.host]
    exact ⟨takes, (at_.inv.record_holds4 reads source).trans free⟩
  · exact ⟨nofun, nofun, nofun⟩

/-- What the rules say of an IPv4 send that IP does not refuse for its arguments: under the router `selected` of the static
routes, and with `address` counted among the host's own, its first hop is `hop`, and a datagram is built for every payload that
fits one. -/
structure Sends4 (c₀ : Config) (st : IpEvolvedState) (clock : U64) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (selected : Option U32) (address : TakenAddress) (hop : Option U32) : Prop where
  taking : st.Taking c₀ clock address none
  longest : LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 (RfcFormIpReading.ipAddrOf rq.destination)) clock.val
    (selected.map UScalar.bv)
  first : ∀ payload next, FirstHop (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) selected none) address) st.q.paths
    (sendKey (sendOf rq payload)) next ↔ ∃ y, hop = some y ∧ next = natBytes 4 y.val
  built : ∀ floorHeld payload, 20 + payload.length ≤ 65535 → ∃ dg,
    Ipv4Built (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) selected none) address) 0 (sendOf rq payload) dg
      floorHeld ∧ dg.header.totalLength.toNat = 20 + payload.length

/-- From the source `sa` the rules say of such a send what IP reads of its host. -/
theorem RoutedAt.sends_at4 (at_ : RoutedAt mem c₀ h s st) (reads : IpReads mem s view) {sa da : Std.Array U8 4#usize}
    (args : Arguments4 h.config.hop_limit rq sa da)
    (from_ : SendsFrom4 view.toIpAdmissionView rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da)) :
    Sends4 c₀ st s.host.now rq (selectRoute4 view.tried4 (core.num.U32.from_be_bytes da) s.host.now)
      (view.takenFrom4 (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
      (view.nextHop4 s.host.now (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) rq.tos) := by
  have to_ := args.destination
  obtain ⟨config, addresses, tried⟩ := at_.inv.reads4 reads
  have order := selectRoute4_ordered view.tried4 (core.num.U32.from_be_bytes da) s.host.now
  have to4 : addr4 (RfcFormIpReading.ipAddrOf rq.destination) = (core.num.U32.from_be_bytes da).bv := by
    rw [to_, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, ← u32_from_be_bytes_wire, addr4_natBytes]
  rw [← config] at args
  refine ⟨at_.taking4 reads (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da), ?_, fun payload next => ?_,
    fun floorHeld payload fits => ?_⟩
  · rw [to4]
    exact longest4_set (first := st.default4) ((at_.routes4.trans tried.symm) ▸ order.toLongestPrefixRoute4)
  · have key : sendKey (sendOf rq payload) = ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
        natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, args.source, to_, RfcFormIpReading.ipAddrOf,
        IpLayerSend.ipWire_eq_wire, ← u32_from_be_bytes_wire]
    have view_ : { view.toIpAdmissionView with stored := s.host.now } = view.toIpAdmissionView := by rw [← reads.stored]
    have hops := at_.inv.record_taken_hop4 (e6 := h.addresses6) (g4 := h.groups4) (g6 := h.groups6) (now := s.host.now)
      (or_iff_not_imp_left.mpr at_.entries4) reads (source := core.num.U32.from_be_bytes sa)
      (destination := core.num.U32.from_be_bytes da) (tos := rq.tos) (hop := next)
    rw [view_] at hops
    rw [key, at_.host]
    exact (orderedFirstHop4_iff (cfg := hostConfigTaking h.host _) at_.inv.paths.failed
      (by rw [addr4_natBytes, ← tried]; exact order)).symm.trans hops
  · rw [at_.host]
    have := args.built (addresses ▸ at_.inv.cfgOk.addrs4_ok) from_ h.addresses6 h.groups4 h.groups6 floorHeld payload fits
    rw [config, addresses] at this
    exact this

/-- IP answers such a send by that hop. -/
theorem RoutedAt.sends4 (at_ : RoutedAt mem c₀ h s st) (to_ : rq.destination = .V4 da) {answer}
    (run : Host.header_for mem s.host rq = ok answer) (legal : answer ≠ .Never .Arguments) :
    ∃ selected address hop, Sends4 c₀ st s.host.now rq selected address hop ∧ AnswersHop4 hop answer := by
  obtain ⟨view, reads⟩ := IpReads.exists at_.inv.memLaws s
  obtain ⟨sa, args, from_, answers⟩ := at_.inv.header_arguments4 reads to_ run legal
  exact ⟨_, _, _, at_.sends_at4 reads args from_, answers⟩

end IpLayerTop
