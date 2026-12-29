import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall

/-! # The model beside the recording device

No part of the model reads the device. So a model of `p` is one of `p.recording`, with the
same parts, and what holds at a state holds at it with a list beside its device. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

def PublicBase.recording (b : PublicBase p) : PublicBase p.recording := { b with }

def PublicBase.plain (b : PublicBase p.recording) : PublicBase p := { b with }

def PublicModel.recording (m : PublicModel p) : PublicModel p.recording := { m with base := m.base.recording }

def PublicModel.plain (m : PublicModel p.recording) : PublicModel p := { m with base := m.base.plain }

theorem PublicReached.recording {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (entries : List (PublicDeviceEntry p.D)) :
    PublicReached p.recording (PublicProfile.withEntries state entries) m.recording where
  lower := { reached.lower with owed := { reached.lower.owed with } }
  tcp := reached.tcp
  udp := { reached.udp with }
  crossed := { reached.crossed with }
  synced := reached.synced
  linkLeft := reached.linkLeft

theorem PublicReached.plain {state : p.State} {entries : List (PublicDeviceEntry p.D)} {m : PublicModel p.recording}
    (reached : PublicReached p.recording (PublicProfile.withEntries state entries) m) :
    PublicReached p state m.plain where
  lower := { reached.lower with owed := { reached.lower.owed with } }
  tcp := reached.tcp
  udp := { reached.udp with }
  crossed := { reached.crossed with }
  synced := reached.synced
  linkLeft := reached.linkLeft

/-- A write as the device of `p` sees it. -/
def DeviceTransmitFrame.plain {D L : Type} : DeviceTransmitFrame (D × L) → DeviceTransmitFrame D
  | .throughLink op => .throughLink ⟨op.devIn.1, op.len, op.grantBuf, op.emitted, op.writtenBuf, op.devOut.1⟩
  | .fromIp op => .fromIp ⟨op.devIn.1, op.len, op.grantBuf, op.emitted, op.writtenBuf, op.devOut.1⟩

theorem DeviceTransmitFrame.plain_operation {D L : Type} (write : DeviceTransmitFrame (D × L)) :
    write.plain.operation = ⟨write.operation.devIn.1, write.operation.len, write.operation.grantBuf,
      write.operation.emitted, write.operation.writtenBuf, write.operation.devOut.1⟩ := by
  cases write <;> rfl

def PublicObservation.plain : PublicObservation p.recording → PublicObservation p
  | .received f => .received f
  | .overLimit f => .overLimit f
  | .transmitted w => .transmitted w.plain
  | .linkStep e => .linkStep e
  | .link e => .link e
  | .ipStep e => .ipStep e
  | .ip e => .ip e
  | .tcpStep e => .tcpStep e
  | .tcp e => .tcp e
  | .udpStep e => .udpStep e
  | .udp e => .udp e
  | .udpEnded id o => .udpEnded id o

namespace PublicObservation

variable (seen : List (PublicObservation p.recording))

local macro "same_parts" : tactic => `(tactic| (
  rw [List.filterMap_map]
  exact List.filterMap_congr fun o _ => by cases o <;> rfl))

theorem plain_linkSteps : linkSteps (seen.map plain) = linkSteps seen := by unfold linkSteps; same_parts
theorem plain_links : links (seen.map plain) = links seen := by unfold links; same_parts
theorem Unread.plain {seen : List (PublicObservation p.recording)} (unread : Unread seen) : Unread (seen.map plain) :=
  (congrArg Machines.Calls.arrivals (plain_links seen)).trans unread
theorem plain_ipSteps : ipSteps (seen.map plain) = ipSteps seen := by unfold ipSteps; same_parts
theorem plain_ips : ips (seen.map plain) = ips seen := by unfold ips; same_parts
theorem plain_tcpSteps : tcpSteps (seen.map plain) = tcpSteps seen := by unfold tcpSteps; same_parts
theorem plain_tcps : tcps (seen.map plain) = tcps seen := by unfold tcps; same_parts
theorem plain_udpSteps : udpSteps (seen.map plain) = udpSteps seen := by unfold udpSteps; same_parts
theorem plain_udps : udps (seen.map plain) = udps seen := by unfold udps; same_parts
theorem plain_udpEnds : udpEnds (seen.map plain) = udpEnds seen := by unfold udpEnds; same_parts
theorem plain_framesRead : framesRead (seen.map plain) = framesRead seen := by unfold framesRead; same_parts
theorem plain_framesOverLimit : framesOverLimit (seen.map plain) = framesOverLimit seen := by
  unfold framesOverLimit; same_parts

theorem plain_deviceLinkFrames : deviceLinkFrames (seen.map plain) = deviceLinkFrames seen := by
  unfold deviceLinkFrames
  rw [List.filterMap_map]
  exact List.filterMap_congr fun o _ => by
    cases o with
    | transmitted w => cases w <;> rfl
    | _ => rfl

theorem plain_device : device (seen.map plain) = (device seen).map fun
    | .received f => .received f
    | .transmitted w => .transmitted w.plain := by
  unfold device
  rw [List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun o _ => by cases o <;> rfl

end PublicObservation

open PublicObservation in
theorem PublicModel.Follows.plain {start : PublicModel p} {next : PublicModel p.recording}
    {seen : List (PublicObservation p.recording)} (follows : start.recording.Follows seen next) :
    start.Follows (seen.map PublicObservation.plain) next.plain where
  base := congrArg PublicBase.plain follows.base
  linkLog := by rw [plain_linkSteps]; exact follows.linkLog
  linkEvents := by rw [plain_links]; exact follows.linkEvents
  ipLog := by rw [plain_ipSteps]; exact follows.ipLog
  ipEvents := by rw [plain_ips]; exact follows.ipEvents
  tcpLog := by rw [plain_tcpSteps]; exact follows.tcpLog
  tcpEvents := by rw [plain_tcps]; exact follows.tcpEvents
  udpRun := by rw [plain_udpSteps]; exact follows.udpRun
  udpLog := by rw [plain_udps]; exact follows.udpLog
  ended := by rw [plain_udpEnds]; exact follows.ended
  ledgerKept := follows.ledgerKept
  udpRows := by rw [plain_udpSteps]; exact follows.udpRows

#print axioms PublicReached.recording
#print axioms PublicReached.plain
#print axioms PublicModel.Follows.plain

end StackGlue.Poll
