import StackProofs.Top.Accept.DialSynGiven
import StackProofs.Top.Accept.DialsKept
import StackProofs.Top.Accept.DialsTold
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpReadable
import StackProofs.Top.Glue.PollNetTraceSaw

/-! # A SYN of a dial is on the record of the dial

`DialSyns medium g r`: since the active OPEN of each dial, a frame that carries a SYN of the dial's flow has a segment
that TCP gave IP (`GaveSyn`), and when the OPEN was answered no SYN of the flow waited. The start has it
(`DialSyns.start`) and every call keeps it (`DialSyns.step`), since the SYNs in its own frames are TCP's (`gave_syn`).

So the SYN is a segment on the record of the dial, or the connection of the dial is over (`DialSyns.on_record`): after
an ABORT the program may dial the same two sockets again under another name. And no such dial goes to a loopback address or to a
group (`DialSyns.to_host`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project IsPathLimited segmentsOf SynBetween TcpSettleCall TcpSettleAnswer TcpSettleEv)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- Since its OPEN, each SYN of a dial's flow in a frame is one that TCP gave IP, and the flow leaves the host. -/
def DialSyns (medium : fictionet_layer_link.Medium) (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, ∃ past later, r.tcpLog = past ++ later ∧ TcpTop.OpenQuiet past d.nm d.toFlow.pair ∧
    ∀ x ∈ g.sent.drop d.sent, ∀ seq, CarriesSyn medium x.2 d.toFlow seq →
      GaveSyn later d.toFlow seq ∧ d.toFlow.LeavesHost

theorem DialSyns.start (s : Settings) : DialSyns s.medium { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled => (List.not_mem_nil dialled).elim

/-- An active OPEN on record is a host call that was answered with the name. -/
private theorem call_of_opened {calls : List (TcpSettleCall × TcpSettleAnswer)} {row : Usize}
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

/-- A call that opened a connection for a dial wrote no frame, and right after the OPEN no SYN of the flow waited. -/
private theorem opened_quiet {step : Step} (saw : call.Saw m next seen) (shown : StepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    {row : Usize} {flow : Flow} {nm : fictionet_interface_streams.tcp.TcpName}
    (opened : .opened (.OpenActive row flow.source flow.port flow.remote.address flow.remote.port) nm ∈
      userCalls (recordsSeen seen items).tcpEvents) :
    step.wrote = [] ∧ ∃ past later, (recordsSeen seen items).tcpLog = past ++ later ∧
      TcpTop.OpenQuiet (m.tcpLog ++ past) nm flow.pair := by
  have none_ : userCalls (recordsSeen seen items).tcpEvents ≠ [] := List.ne_nil_of_mem opened
  have told_ := tells.1
  rw [shown.said] at told_
  cases saw with
  | nothing | receiveLimit => cases opened
  | tcp _ calls named steps _ _ onRecord =>
    have is := recordsSeen_tcpRanSeen (p := p) steps calls
    rw [show (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpEvents = tcpHostEvents calls from
      congrArg Records.tcpEvents is] at opened
    obtain ⟨_, _, asked⟩ := call_of_opened opened
    obtain ⟨past, later, split, quiet⟩ := onRecord.quiet _ _ _ _ _ _ _ _ asked
    refine ⟨?_, past, later, (congrArg Records.tcpLog is).trans split, quiet⟩
    obtain ⟨_, -, -, device⟩ := shown.device
    cases call <;> first | exact (named : False).elim | exact device.2.2
  | poll _ polls => cases call <;> first | exact (none_ told_).elim | cases polls
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    cases call <;> first | exact (none_ told_).elim | exact (named : False).elim

/-- **Every call keeps it.** -/
theorem DialSyns.step {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {step : Step}
    (syns : DialSyns s.medium g r) (kept : DialsKept s g r) (records : RecordsOf n m r)
    (medium : s.medium = m.base.medium) (saw : call.Saw m next seen)
    (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (tcpNow : Nat) :
    DialSyns s.medium (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d dialled
  obtain ⟨-, went, from_⟩ := tells.dials
  have frames : (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).sent =
      g.sent ++ step.wrote.map (step.now, ·) := congrArg (· ++ _) went
  rw [frames]
  rcases from_ d dialled with old | ⟨-, sent, _, opened⟩
  · obtain ⟨past, later, split, quiet, syns⟩ := syns d old
    refine ⟨past, later ++ (recordsSeen seen items).tcpLog, ?_, quiet, fun x inside seq carries => ?_⟩
    · rw [← List.append_assoc, ← split]; rfl
    · rw [List.drop_append_of_le_length (kept.each d old).sent] at inside
      rcases List.mem_append.mp inside with was | now
      · exact (syns x was seq carries).imp_left (·.mono (List.subset_append_left ..))
      · obtain ⟨frame, wrote, rfl⟩ := List.mem_map.mp now
        exact (gave_syn ordered ran wrote (medium ▸ carries)).imp_left (·.mono (List.subset_append_right ..))
  · obtain ⟨none_, past, later, split, quiet⟩ := opened_quiet (flow := d.toFlow) saw ran.shown tells opened
    refine ⟨r.tcpLog ++ past, later, ?_, records.tcpLog ▸ quiet, fun x inside => ?_⟩
    · rw [List.append_assoc, ← split]; rfl
    · rw [none_, sent] at inside
      simp at inside

/-- **A SYN of a dial's flow in a frame since the dial** is a segment on the record of the dial, or the connection of
the dial is over. -/
theorem DialSyns.on_record {set : p.TcpTable} (syns : DialSyns s.medium g r)
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu set.host s.mtu) r.tcpLog r.tcpEvents) :
    ∀ d ∈ g.dials, ∀ x ∈ g.sent.drop d.sent, ∀ seq, CarriesSyn s.medium x.2 d.toFlow seq →
      (∃ y tx more, .conn (tcpNameId d.nm) y ∈ toHostLog (project r.tcpLog) ∧ y.ev = .entry (.sent tx more) ∧
        tx.seg.header.flags.syn = true ∧ tx.seg.header.seq.toNat = seq) ∨
      ConnectionNow codeOffsets s r d.nm fun _ log => ended (proj (entries log)) = true := by
  intro d dialled x inside seq carries
  obtain ⟨past, later, split, quiet, syns⟩ := syns d dialled
  obtain ⟨⟨e, among, whole, sent, down, syn, rfl⟩, -⟩ := syns x inside seq carries
  rw [split] at rel
  rcases TcpTop.dial_syn rel quiet among whole down syn with ⟨y, tx, more, entry, ev, header⟩ | over
  · exact .inl ⟨y, tx, more, split ▸ entry, ev, header ▸ syn.syn, by rw [header]⟩
  · exact .inr (connectionNow_of_log (split ▸ over))

/-- **A dial over IPv4 with a SYN in a frame** went to one host, and not to a loopback address. -/
theorem DialSyns.to_host (syns : DialSyns s.medium g r) {d : Dial} (dialled : d ∈ g.dials) {x : Int × List U8}
    (inside : x ∈ g.sent.drop d.sent) {seq : Nat} (carries : CarriesSyn s.medium x.2 d.toFlow seq)
    (ipv4 : isV6 d.remote.address = false) :
    valueOf d.remote.address / 2 ^ 24 ≠ 127 ∧ valueOf d.remote.address / 2 ^ 28 ≠ 14 ∧
      valueOf d.remote.address ≠ 2 ^ 32 - 1 := by
  obtain ⟨_, _, -, quiet, syns⟩ := syns d dialled
  have leaves := (syns x inside seq carries).2
  have single := quiet.unicast
  cases there : d.remote.address with
  | V6 a => rw [there] at ipv4; cases ipv4
  | V4 a => exact ⟨leaves a there, single _ (congrArg tcpToAddr there)⟩

end StackAccept
