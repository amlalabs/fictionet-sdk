import RfcAcceptanceCore
import StackProofs.Acceptance.ProgramTrace

/-! `StackAccept.MeetsRfc` speaks of every finite sequence of public calls (`StackGlue.Poll.ProgramTrace`), so what a
sequence is, is part of the statement. Here is its pin, made as `#rfc_acceptance` makes one (`RfcPins.lean`): every
definition it rests on outside the translation of the Rust, with its module and the hash of its meaning. The hash of a
type covers its constructors and its fields. A change to one of them fails this file, and the new pin goes in with the
commit that changes the text. -/

open Lean

/-- A definition or a type: the hash of its type covers a constructor and a field. -/
def written (env : Environment) (entry : RfcPins.Entry) : Bool :=
  let c := entry.constant.toName
  !(env.isConstructor c || env.isProjectionFn c || c.isInternal)

/--
info: theorem StackGlue.Poll.ProgramTrace
statement 2203681539
other TcpLayer.Top.StorageLaws TcpLayerTopInv.TcpStorageLaws 12425308418632378003
other UdpLayer.Top.AddressList UdpEffect.AddressLists 4020698726019107891
other UdpLayer.Top.AddressList UdpEffect.ReadsAs 13505668261032261747
framework StorageLaws Machines.Storage.RowsLawful 16459838221774935357
framework StorageLaws Machines.Storage.SliceLawful 13626883316247844845
other StackProofs.Acceptance.PublicProfile StackEffect.StorageSliceVec.UdpAddresses 3286168287396952282
other StackProofs.Acceptance.PublicProfile StackEffect.StorageSliceVec.UdpStorageLaws 10364186767810518579
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.EgressState 304455459940912347
other StackProofs.Acceptance.ProgramTrace StackGlue.Poll.ProgramTrace 8593059542428131806
other StackProofs.Acceptance.PublicCall StackGlue.Poll.PublicCall 6009787380038004856
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.PublicProfile 11977648963465249910
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.PublicStorageLaws 11860153847215931427
other StackProofs.Acceptance.PublicCall StackGlue.Poll.loanReturned 11568369492276212110
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.EgressState.toTuple 16765613135709405000
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.EgressState.withIface 8465178942911257527
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.EgressState.withSockets 11831607656055674286
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.EgressState.withStack 12462089679482126069
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.EgressState.withTcp 7574974425932539141
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.EgressState.withUdp 10029382162334143535
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.PublicProfile.Iface 12771292105238470671
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.PublicProfile.Sockets 9357884027354044083
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.PublicProfile.State 13221136304153230949
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.PublicProfile.TcpTable 16902774974838917194
other StackProofs.Acceptance.PublicProfile StackGlue.Poll.PublicProfile.UdpTable 477520730807194383
other StackProofs.Acceptance.ProgramTrace StackGlue.Poll.PublicProfile.on 10268439730408177138
other StackProofs.Acceptance.PublicCall StackGlue.Poll.loanReturned.match_1 12888899022172018779
-/
#guard_msgs in
run_cmd
  let trace := `StackGlue.Poll.ProgramTrace
  let context ← RfcAcceptance.context
  let pin ← Elab.Command.liftCoreM <| RfcAcceptance.pinSection context trace (.const trace [])
  let env ← getEnv
  logInfo { pin with entries := pin.entries.filter (written env) }.text
