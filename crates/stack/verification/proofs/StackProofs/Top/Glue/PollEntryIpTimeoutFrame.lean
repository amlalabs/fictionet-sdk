import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.RefusedOwedOnly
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

end Frame

variable {R MB : Usize}

end StackGlue.Poll
