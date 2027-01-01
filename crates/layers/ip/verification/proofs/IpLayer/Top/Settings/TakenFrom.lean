import IpLayer.Top.HostReading
import IpLayer.Top.Settings.Sends4
import IpLayer.Top.Settings.Sends6

/-! # The source of a send that the host only takes in -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The source of `request`, when the host does not hold it but takes it in at `at_`. The host then counts it as its own for the
send. -/
def IpEvolvedState.takenFrom (c₀ : Config) (st : IpEvolvedState) (at_ : U64) (request : IpSend U32 fictionet_interface_datagrams.Leading) : TakenAddress :=
  match request.source, request.destination with
  | .V4 source, .V4 destination =>
    let source := core.num.U32.from_be_bytes source
    if st.takes4 at_ source && !st.holds4 source then
      { v4 := some source, connected := takenDirect4 st.addrs4 source (core.num.U32.from_be_bytes destination) }
    else {}
  | .V6 source, .V6 _ =>
    let source := core.num.U128.from_be_bytes source
    if st.takes6 at_ source && !(st.hostConfig c₀).own6 (natBytes 16 source.val) then { v6 := some source } else {}
  | _, _ => {}

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpHostView}
  {request : IpSend U32 fictionet_interface_datagrams.Leading}

theorem RoutedAt.takenFrom4 (at_ : RoutedAt mem c₀ h s st) (reads : IpReads mem s view) {source destination : Std.Array U8 4#usize}
    (from_ : request.source = .V4 source) (to_ : request.destination = .V4 destination) :
    st.takenFrom c₀ s.host.now request =
      view.takenFrom4 (core.num.U32.from_be_bytes source) (core.num.U32.from_be_bytes destination) := by
  obtain ⟨config, addresses, tried⟩ := at_.inv.reads4 reads
  have same := addresses.trans at_.addresses4.symm
  simp only [IpEvolvedState.takenFrom, from_, to_, IpAdmissionView.takenFrom4, ← reads.stored,
    IpEvolvedState.takes4_view (config ▸ at_.anyIp.symm) same (tried.trans at_.routes4.symm), IpEvolvedState.holds4,
    IpAdmissionView.holds4, same]

theorem RoutedAt.takenFrom6 (at_ : RoutedAt mem c₀ h s st) (reads : IpReads mem s view) {source destination : Std.Array U8 16#usize}
    (from_ : request.source = .V6 source) (to_ : request.destination = .V6 destination) :
    st.takenFrom c₀ s.host.now request = view.takenFrom6 (core.num.U128.from_be_bytes source) := by
  obtain ⟨config, addresses, tried⟩ := at_.inv.reads6 reads
  simp only [IpEvolvedState.takenFrom, from_, to_, IpAdmissionView.takenFrom6, ← reads.stored,
    IpEvolvedState.takes6_view (config ▸ at_.anyIp.symm) (addresses ▸ at_.inv.six.held) (addresses ▸ at_.marked_duplicate)
      (tried.trans at_.routes6.symm), at_.host, at_.inv.record_holds6 reads]

end IpLayerTop
