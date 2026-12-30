import StackProofs.Top.Accept.DialsBefore
import StackProofs.Top.Accept.DialsKept
import StackProofs.Top.Accept.DialSyns
import StackProofs.Top.Accept.SentInFrame
import TcpLayer.Top.Calls.SentPair

/-! # What a dialled connection sent, on record, went out after the dial

`DialsSent medium g r`: every segment on the record of a dial is in a frame that went out after it, or it went to the host
itself, or TCP held it back
(`SegmentWent`). The start has it (`DialsSent.start`), and every call keeps it (`DialsSent.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- What came of every segment on the record of a dial. -/
def DialsSent (medium : fictionet_layer_link.Medium) (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, ∀ x ∈ recordOf r (tcpNameId d.nm), ∀ tx more, x.ev = .entry (.sent tx more) →
    SegmentWent medium (tcpNameId d.nm) d.toFlow.pair tx ((g.sent.drop d.sent).map Prod.snd) r.ipLog r.tcpLog

theorem DialsSent.start (s : Settings) : DialsSent s.medium { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled => (List.not_mem_nil dialled).elim

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}

/-- **Every call keeps it.** `syns` is of the ledger after the call: it has the OPEN of the dial. -/
theorem DialsSent.step {o : Offsets} {s : Settings} {n tcpNow : Nat} {g told : Program} {r : Records} {step : Step}
    {items : List UdpItem} (kept : DialsSent s.medium g r) (dials : DialsKept s g r) (records : RecordsOf n m r)
    (medium : s.medium = m.base.medium) (reached : PublicReached p before m) (saw : call.Saw m next seen)
    (ordered : call.Ordered m next seen entries calls) (there : PublicReached p after next) (ran : RunStepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (syns : DialSyns s.medium (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) :
    DialsSent s.medium (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d dialled x inside tx more sent
  have follows := ordered.valid.follows
  have was := dial_was_or_new reached there follows records tells dialled
  have early : d.sent ≤ g.sent.length := was.elim (fun here => (dials.each d here).sent) (·.2.1.le)
  have frames : ((told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).sent.drop
      d.sent).map Prod.snd = (g.sent.drop d.sent).map Prod.snd ++ step.wrote := by
    simp [Program.after, tells.dials.2.1, List.drop_append_of_le_length early, Function.comp_def]
  rw [frames]
  have entry := Uniq.mem_subLog inside
  rw [recordOf_and] at inside
  rcases List.mem_append.mp inside with past | now
  · have here := was.resolve_right fun ⟨_, _, none_⟩ => by rw [none_] at past; cases past
    exact (kept d here x past tx more sent).mono (List.subset_append_left ..) (List.subset_append_left ..)
      (List.subset_append_left ..)
  · obtain ⟨before_, later, split, quiet, -⟩ := syns d dialled
    obtain ⟨_, _, _, _, opened⟩ := quiet.opened
    have rel := there.tcp.1
    rw [follows.tcpLog, ← records.tcpLog] at rel
    have onRecord := List.mem_append_left (toHostLog (project later)) opened
    rw [← toHostLog_append, ← TcpLayerTopJoin.project_append, ← split] at onRecord
    rw [medium]
    exact (went_of_sent reached there saw ordered ran (Uniq.mem_subLog now) sent
      (TcpTop.sent_pair rel onRecord entry sent)).mono (List.subset_append_right ..) (List.subset_append_right ..)
      (List.subset_append_right ..)

#print axioms DialsSent.step

end StackAccept
