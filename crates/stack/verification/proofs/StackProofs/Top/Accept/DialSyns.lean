import StackProofs.Top.Accept.DialSynGiven
import StackProofs.Top.Accept.DialsKept
import StackProofs.Top.Accept.DialsTold
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpGrewRan

/-! # A SYN of a dial is on the record of the dial

`DialSyns medium g r`: since the active OPEN of each dial, a frame that carries a SYN of the dial's flow has a segment
that TCP gave IP (`GaveSyn`), and when the OPEN was answered no SYN of the flow waited. The start has it
(`DialSyns.start`) and every call keeps it (`DialSyns.step`), since the SYNs in its own frames are TCP's (`gave_syn`).

So no such dial goes to a loopback address, to a group or to an address of "this network" (`DialSyns.to_host`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project IsRefused segmentsOf SynBetween TcpSettleCall TcpSettleAnswer TcpSettleEv)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- Since its OPEN, each SYN of a dial's flow in a frame is one that TCP gave IP, and the flow leaves the host. -/
def DialSyns (medium : fictionet_layer_link.Medium) (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, ∃ past later, r.tcpLog = past ++ later ∧ TcpTop.OpenQuiet past d.nm d.toFlow.pair ∧
    ∀ x ∈ g.sent.drop d.sent, ∀ seq, CarriesSyn medium x.2 d.toFlow seq →
      GaveSyn later d.toFlow seq (windowIn medium x.2 d.toFlow) ∧ d.toFlow.LeavesHost

theorem DialSyns.start (s : Settings) : DialSyns s.medium { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled => (List.not_mem_nil dialled).elim

/-- The active OPEN of a dial is on the record. -/
theorem DialSyns.opened {medium : fictionet_layer_link.Medium} {g : Program} {r : Records} (syns : DialSyns medium g r)
    {d : Dial} (dialled : d ∈ g.dials) : ∃ ends t b route, .conn (tcpNameId d.nm)
      ⟨ends, some (.active d.toFlow.pair.localSocket.port d.toFlow.pair.remoteSocket),
        .entry (.user t (.openActive (some d.toFlow.pair.localSocket.address) b route))⟩ ∈
      toHostLog (project r.tcpLog) := by
  obtain ⟨past, later, split, quiet, -⟩ := syns d dialled
  obtain ⟨ends, t, b, route, opened⟩ := quiet.opened
  refine ⟨ends, t, b, route, ?_⟩
  rw [split, TcpLayerTopJoin.project_append, toHostLog_append]
  exact List.mem_append_left _ opened

/-- An active OPEN on record is a host call that was answered with the name. -/
theorem call_of_opened {calls : List (TcpSettleCall × TcpSettleAnswer)} {row : Usize}
    {la ra : addresses.Address} {lp rp : U16} {nm : fictionet_interface_streams.tcp.TcpName}
    (opened : .opened (.OpenActive row la lp ra rp) nm ∈ userCalls (tcpHostEvents calls)) :
    ∃ data out, (.inl (.OpenActive row la lp ra rp, data), .inl (.Named nm, out)) ∈ calls := by
  induction calls with
  | nil => cases opened
  | cons c rest ih =>
    obtain ⟨⟨_, data⟩ | _, ⟨_, out⟩ | _⟩ := c
    · rw [userCalls_tcpHostEvents_cons_inl] at opened
      rcases List.mem_cons.mp opened with is | later
      · unfold userCallOf at is
        split at is <;> cases is
        exact ⟨data, out, .head _⟩
      · exact (ih later).imp fun _ => Exists.imp fun _ => .tail _
    · exact (ih ((List.mem_cons.mp opened).resolve_left nofun)).imp fun _ => Exists.imp fun _ => .tail _
    all_goals exact (ih opened).imp fun _ => Exists.imp fun _ => .tail _

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {o : Offsets} {s : Settings} {n : Nat}
  {g told : Program} {r : Records}

/-- A call that opened a connection for a dial wrote no frame, put the OPEN on record, and right after it no SYN of the flow
waited. The OPEN is one of the calls that it made on the TCP table. -/
theorem opened_quiet {step : Step} (saw : call.Saw m next seen) (shown : StepOf call step)
    (tells : TellsOne o s r (recordsSeen seen items) g told step)
    {row : Usize} {flow : Flow} {nm : fictionet_interface_streams.tcp.TcpName}
    (opened : .opened (.OpenActive row flow.source flow.port flow.remote.address flow.remote.port) nm ∈
      userCalls (recordsSeen seen items).tcpEvents) :
    step.wrote = [] ∧ (∃ x, .conn (tcpNameId nm) x ∈ toHostLog (TcpLayerTopJoin.project (recordsSeen seen items).tcpLog) ∧
      x.ev.isOpen = true) ∧ ∃ past later, (recordsSeen seen items).tcpLog = past ++ later ∧
      TcpTop.OpenQuiet (m.tcpLog ++ past) nm flow.pair ∧ ∃ opens calls data out,
        TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp ∧
        (.inl (.OpenActive row flow.source flow.port flow.remote.address flow.remote.port, data),
          .inl (.Named nm, out)) ∈ calls := by
  have none_ : userCalls (recordsSeen seen items).tcpEvents ≠ [] := List.ne_nil_of_mem opened
  have told_ := tells.1
  rw [shown.said] at told_
  cases saw with
  | nothing | receiveLimit => cases opened
  | tcp _ calls named steps _ _ onRecord _ grown ran =>
    have is := recordsSeen_tcpRanSeen (p := p) steps calls
    rw [show (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpEvents = tcpHostEvents calls from
      congrArg Records.tcpEvents is] at opened
    obtain ⟨_, _, asked⟩ := call_of_opened opened
    obtain ⟨past, later, split, quiet⟩ := onRecord.quiet _ _ _ _ _ _ _ _ asked
    obtain ⟨_, _, user, _, asks, on⟩ := onRecord.opened _ _ _ asked
    have log : (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpLog = steps := congrArg Records.tcpLog is
    refine ⟨?_, ⟨_, by rw [log]; exact on, by cases user <;> first | rfl | cases asks⟩, past, later, log.trans split, quiet, _, _,
      _, _, ⟨_, _, grown, ran⟩, asked⟩
    obtain ⟨_, -, -, device⟩ := shown.device
    cases call <;> first | exact (named : False).elim | exact device.2.2
  | poll _ polls => cases call <;> first | exact (none_ told_).elim | cases polls
  | taken => exact (none_ told_).elim
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    cases call <;> first | exact (none_ told_).elim | exact (named : False).elim

/-- **Every call keeps it.** -/
theorem DialSyns.step {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {step : Step}
    (syns : DialSyns s.medium g r) (kept : DialsKept s g r) (records : RecordsOf n m r)
    (medium : s.medium = m.base.medium) (saw : call.Saw m next seen)
    (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step)
    (tells : TellsOne o s r (recordsSeen seen items) g told step)
    (tcpNow : Nat) :
    DialSyns s.medium (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d dialled
  obtain ⟨-, went, -, from_⟩ := tells.dials
  have frames : (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).sent =
      g.sent ++ step.wrote.map (step.now, ·) := congrArg (· ++ _) went
  rw [frames]
  rcases from_ d dialled with old | ⟨-, sent, -, _, opened⟩
  · obtain ⟨past, later, split, quiet, syns⟩ := syns d old
    refine ⟨past, later ++ (recordsSeen seen items).tcpLog, ?_, quiet, fun x inside seq carries => ?_⟩
    · rw [← List.append_assoc, ← split]; rfl
    · rw [List.drop_append_of_le_length (kept.each d old).sent] at inside
      rcases List.mem_append.mp inside with was | now
      · exact (syns x was seq carries).imp_left (·.mono (List.subset_append_left ..))
      · obtain ⟨frame, wrote, rfl⟩ := List.mem_map.mp now
        rw [medium] at carries ⊢
        exact (gave_syn ordered ran wrote carries).imp_left (·.mono (List.subset_append_right ..))
  · obtain ⟨none_, -, past, later, split, quiet, -⟩ := opened_quiet (flow := d.toFlow) saw ran.shown tells opened
    refine ⟨r.tcpLog ++ past, later, ?_, records.tcpLog ▸ quiet, fun x inside => ?_⟩
    · rw [List.append_assoc, ← split]; rfl
    · rw [none_, sent] at inside
      simp at inside

/-- **A dial over IPv4 with a SYN in a frame** went to one host, neither on this network nor at a loopback address. -/
theorem DialSyns.to_host (syns : DialSyns s.medium g r) {d : Dial} (dialled : d ∈ g.dials) {x : Int × List U8}
    (inside : x ∈ g.sent.drop d.sent) {seq : Nat} (carries : CarriesSyn s.medium x.2 d.toFlow seq)
    (ipv4 : isV6 d.remote.address = false) :
    valueOf d.remote.address / 2 ^ 24 ≠ 0 ∧ valueOf d.remote.address / 2 ^ 24 ≠ 127 ∧
      valueOf d.remote.address / 2 ^ 28 ≠ 14 ∧ valueOf d.remote.address ≠ 2 ^ 32 - 1 := by
  obtain ⟨_, _, -, quiet, syns⟩ := syns d dialled
  have leaves := (syns x inside seq carries).2
  have single := quiet.unicast
  cases there : d.remote.address with
  | V6 a => rw [there] at ipv4; cases ipv4
  | V4 a => exact ⟨(leaves a there).1, (leaves a there).2, single _ (congrArg tcpToAddr there)⟩

end StackAccept
